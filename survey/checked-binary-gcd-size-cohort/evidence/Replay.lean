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
s 1
+ 301 10
= 302 8
imp 303 39
all 304
imp 305 39
s 14
+ 307 10
+ 8 8
+ 309 15
= 308 310
imp 311 39
all 312
imp 313 39
imp 136 314
imp 291 315
imp 306 316
all 317
all 318
all 319
all 320
= 8 13
= 98 15
imp 323 39
all 324
imp 325 39
imp 326 314
imp 322 327
all 328
all 329
all 330
all 331
+ 100 10
= 333 141
imp 334 39
all 335
imp 336 39
imp 286 337
all 338
all 339
= 77 13
imp 341 39
all 342
imp 343 39
imp 344 39
imp 326 345
all 346
all 347
imp 217 39
imp 326 349
all 350
all 351
imp 59 39
all 353
imp 354 39
imp 355 345
imp 345 355
imp 357 39
imp 356 358
imp 359 39
all 360
all 361
= 77 100
imp 363 39
all 364
imp 365 39
* 100 15
+ 367 10
= 368 138
imp 369 39
imp 366 370
imp 371 39
imp 366 372
all 373
all 374
= 180 13
imp 376 39
all 377
imp 378 39
s 310
+ 380 10
= 381 93
imp 382 39
all 383
imp 384 39
imp 136 385
imp 379 386
all 387
all 388
all 389
= 302 13
imp 391 39
all 392
imp 393 39
= 180 15
imp 395 39
all 396
imp 397 39
s 185
+ 399 10
= 400 164
imp 401 39
all 402
imp 403 39
imp 398 404
imp 394 405
all 406
all 407
all 408
all 409
s 164
+ 411 10
= 412 99
imp 413 39
all 414
imp 415 39
= 15 49
imp 416 417
imp 355 418
all 419
all 420
= 159 4
imp 422 39
all 423
imp 424 39
+ 4 10
= 426 1
imp 427 39
all 428
imp 429 39
= 196 8
* 4 1
s 432
+ 433 10
* 100 8
= 434 435
imp 436 39
all 437
imp 438 39
* 15 4
s 440
+ 441 10
= 442 8
imp 443 39
all 444
imp 445 39
imp 439 446
imp 431 447
imp 194 448
imp 430 449
imp 425 450
all 451
all 452
all 453
all 454
all 455
= 98 4
imp 457 39
all 458
imp 459 39
* 1 13
+ 461 15
= 462 8
* 15 10
= 464 4
imp 465 39
all 466
imp 467 39
= 464 1
imp 469 39
all 470
imp 471 39
= 464 3
imp 473 39
all 474
imp 475 39
= 464 13
imp 477 39
all 478
imp 479 39
imp 468 480
imp 476 481
all 482
imp 483 39
imp 472 484
imp 485 39
imp 486 39
imp 468 487
imp 488 39
= 464 8
imp 490 39
all 491
imp 492 39
imp 476 480
imp 493 494
all 495
imp 496 39
imp 468 497
imp 498 39
imp 499 39
imp 480 500
imp 501 39
imp 489 502
imp 463 503
imp 460 504
all 505
all 506
all 507
all 508
all 509
= 464 49
imp 511 39
all 512
imp 513 39
= 464 15
imp 515 39
all 516
imp 517 39
imp 480 480
imp 514 519
all 520
imp 521 39
imp 518 522
imp 523 39
imp 524 39
imp 514 525
imp 526 39
all 527
imp 493 480
imp 472 529
all 530
imp 531 39
imp 480 532
imp 533 39
imp 534 39
imp 493 535
imp 536 39
imp 472 480
imp 493 538
all 539
imp 540 39
imp 493 541
imp 542 39
imp 543 39
imp 480 544
imp 545 39
imp 537 546
all 547
all 548
all 549
* 99 15
s 551
= 333 552
imp 553 39
all 554
imp 555 39
* 10 552
+ 557 99
= 13 558
imp 559 39
all 560
imp 561 39
imp 562 39
imp 556 563
imp 564 39
= 98 3
imp 566 39
all 567
imp 568 39
* 97 8
s 570
= 77 571
imp 572 39
all 573
imp 574 39
* 10 571
+ 576 15
= 1 577
imp 578 39
all 579
imp 580 39
imp 581 39
imp 575 582
imp 583 39
* 15 0
s 585
+ 586 10
s 97
* 588 8
s 589
= 587 590
imp 591 39
all 592
imp 593 39
* 10 590
+ 595 585
= 1 596
imp 597 39
all 598
imp 599 39
imp 600 39
imp 594 601
imp 602 39
imp 584 603
imp 569 604
all 605
all 606
* 301 15
s 608
= 180 609
imp 610 39
all 611
imp 612 39
* 10 609
+ 614 8
= 13 615
imp 616 39
all 617
imp 618 39
imp 619 39
imp 613 620
imp 621 39
imp 622 39
imp 607 623
imp 624 39
imp 625 39
imp 565 626
imp 627 39
imp 628 39
all 629
imp 630 39
imp 631 39
all 632
imp 633 39
imp 634 39
all 635
imp 636 39
all 637
all 638
+ 1 10
= 640 8
imp 641 39
all 642
imp 643 39
v n8
= 98 645
imp 646 39
all 647
imp 648 39
v n9
* 15 650
s 651
+ 652 10
= 653 590
imp 654 39
all 655
imp 656 39
+ 595 651
= 1 658
imp 659 39
all 660
imp 661 39
imp 662 39
imp 657 663
imp 664 39
imp 584 665
imp 649 666
all 667
all 668
s 3
* 670 15
s 671
= 302 672
imp 673 39
all 674
imp 675 39
* 10 672
+ 677 1
= 13 678
imp 679 39
all 680
imp 681 39
imp 682 39
imp 676 683
imp 684 39
imp 685 39
imp 669 686
imp 687 39
imp 688 39
imp 565 689
imp 690 39
imp 691 39
all 692
imp 693 39
imp 694 39
all 695
imp 696 39
= 98 0
imp 698 39
all 699
imp 700 39
imp 701 666
all 702
all 703
s 4
* 705 15
s 706
= 180 707
imp 708 39
all 709
imp 710 39
* 10 707
+ 712 8
= 13 713
imp 714 39
all 715
imp 716 39
imp 717 39
imp 711 718
imp 719 39
imp 720 39
imp 704 721
imp 722 39
imp 723 39
imp 565 724
imp 725 39
imp 726 39
all 727
imp 728 39
imp 729 39
all 730
imp 731 39
imp 732 355
imp 697 733
imp 644 734
imp 425 735
all 736
all 737
all 738
all 739
all 740
imp 569 666
all 742
all 743
imp 744 623
imp 745 39
imp 746 39
imp 565 747
imp 748 39
imp 749 39
all 750
imp 751 39
imp 752 39
all 753
imp 754 39
+ 645 3
= 98 756
imp 757 39
all 758
imp 759 39
imp 760 666
all 761
all 762
* 4 8
s 764
+ 765 10
+ 3 1
s 767
* 768 15
s 769
= 766 770
imp 771 39
all 772
imp 773 39
* 10 770
+ 775 764
= 13 776
imp 777 39
all 778
imp 779 39
imp 780 39
imp 774 781
imp 782 39
imp 783 39
imp 763 784
imp 785 39
imp 786 39
imp 565 787
imp 788 39
imp 789 39
all 790
imp 791 39
imp 792 39
all 793
imp 794 39
imp 755 795
all 796
all 797
imp 634 798
all 799
all 800
all 801
imp 802 39
imp 741 803
imp 804 39
imp 805 39
imp 639 806
imp 807 39
imp 808 39
imp 550 809
imp 810 39
imp 811 39
imp 528 812
imp 813 39
imp 814 39
imp 510 815
imp 816 39
imp 817 39
imp 456 818
imp 819 39
imp 820 39
imp 421 821
imp 822 39
imp 823 39
imp 410 824
imp 825 39
imp 826 39
imp 390 827
imp 828 39
imp 829 39
imp 375 830
imp 831 39
imp 832 39
imp 362 833
imp 834 39
imp 835 39
imp 352 836
imp 837 39
imp 838 39
imp 348 839
imp 840 39
imp 841 39
imp 340 842
imp 843 39
imp 844 39
imp 332 845
imp 846 39
imp 847 39
imp 321 848
imp 849 39
imp 850 39
imp 300 851
imp 852 39
imp 853 39
imp 282 854
imp 855 39
imp 856 39
imp 266 857
imp 858 39
imp 859 39
imp 243 860
imp 861 39
imp 862 39
imp 220 863
imp 864 39
imp 865 39
imp 213 866
imp 867 39
imp 868 39
imp 178 869
imp 870 39
imp 871 39
imp 158 872
imp 873 39
imp 874 39
imp 125 875
imp 876 39
imp 877 39
imp 92 878
imp 879 39
imp 880 39
imp 71 881
imp 882 39
imp 883 39
imp 58 884
imp 885 39
imp 886 39
imp 34 887
imp 888 39"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
v n7
+ 226 137
v n6
v n5
+ 228 229
= 227 230
+ 229 229
+ 232 122
+ 233 1
+ 137 137
+ 235 17
+ 236 5
= 234 237
+ 226 226
+ 239 122
+ 240 1
+ 228 228
+ 242 17
+ 243 5
= 241 244
imp 238 245
imp 231 246
all 247
all 248
all 249
all 250
all 251
all 252
all 253
all 254
= 8 0
imp 256 89
all 257
imp 258 89
imp 259 201
all 260
= 25 122
imp 262 89
all 263
imp 264 89
imp 265 211
imp 127 201
imp 267 89
imp 266 268
imp 269 89
imp 211 270
all 271
all 272
all 273
+ 5 0
= 275 17
imp 265 276
= 0 0
imp 127 278
imp 279 89
imp 277 280
imp 281 89
imp 115 282
all 283
all 284
all 285
+ 5 5
* 17 287
+ 1 288
= 289 122
= 7 122
imp 291 89
all 292
imp 293 89
+ 288 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 294 299
imp 290 300
all 301
all 302
all 303
all 304
s 145
+ 306 1
= 307 18
imp 308 89
all 309
imp 310 89
s 122
+ 312 1
= 313 17
imp 314 89
all 315
imp 316 89
imp 311 317
all 318
all 319
all 320
+ 17 17
* 122 322
+ 5 323
= 324 137
s 51
* 326 137
= 179 327
imp 328 89
all 329
imp 330 89
= 7 137
imp 332 89
all 333
imp 334 89
s 322
* 122 336
+ 337 1
= 338 137
imp 339 89
imp 335 340
imp 341 89
imp 128 342
imp 331 343
imp 325 344
all 345
all 346
all 347
all 348
all 349
= 179 137
imp 351 89
all 352
imp 353 89
* 122 17
+ 355 5
= 356 137
= 8 51
imp 358 89
all 359
imp 360 89
+ 235 1
+ 287 1
+ 363 323
= 362 364
+ 322 5
s 366
+ 367 1
= 368 327
imp 369 89
all 370
imp 371 89
imp 372 89
imp 365 373
imp 374 89
imp 361 375
imp 357 376
imp 354 377
all 378
all 379
all 380
all 381
all 382
+ 51 1
= 384 5
imp 385 89
all 386
imp 387 89
imp 388 207
all 389
= 384 6
imp 391 89
all 392
imp 393 89
all 394
= 7 312
imp 396 89
all 397
imp 398 89
* 312 1
+ 400 5
= 401 17
imp 402 89
all 403
imp 404 89
imp 405 89
imp 399 406
imp 407 89
imp 408 89
all 409
imp 410 89
all 411
all 412
+ 69 1
= 414 122
imp 415 89
imp 294 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
imp 388 424
all 425
all 426
= 7 17
imp 428 89
all 429
imp 430 89
imp 210 431
all 432
all 433
s 137
+ 435 1
s 229
= 436 437
imp 438 89
all 439
imp 440 89
* 435 5
+ 442 122
= 443 229
* 435 1
+ 445 17
= 446 229
imp 447 214
imp 444 448
imp 441 449
all 450
all 451
all 452
all 453
all 454
all 455
= 313 229
imp 457 89
all 458
imp 459 89
* 137 122
+ 461 17
= 462 229
imp 463 89
imp 460 464
imp 465 89
= 7 229
imp 467 89
all 468
imp 469 89
* 137 5
+ 471 1
= 472 229
imp 473 89
imp 470 474
imp 475 89
= 122 5
= 17 1
imp 478 89
imp 477 479
imp 480 89
imp 476 481
imp 466 482
all 483
all 484
all 485
all 486
all 487
all 488
+ 5 51
+ 1 51
= 490 491
imp 492 114
all 493
all 494
* 122 1
= 496 17
imp 497 89
all 498
imp 499 89
= 496 18
imp 501 89
all 502
imp 503 89
= 496 5
imp 505 89
all 506
imp 507 89
imp 504 508
imp 500 509
all 510
all 511
all 512
imp 504 500
imp 508 514
all 515
all 516
all 517
+ 17 158
+ 0 496
= 519 520
imp 521 89
all 522
imp 523 89
imp 524 89
all 525
imp 526 89
= 70 5
imp 528 89
all 529
imp 530 89
imp 527 531
all 532
all 533
imp 531 527
all 535
all 536
imp 535 89
imp 532 538
imp 539 89
all 540
all 541
imp 278 278
= 384 0
imp 544 89
all 545
imp 546 89
= 7 0
imp 548 89
all 549
imp 550 89
* 0 0
+ 552 1
= 553 5
imp 554 89
imp 551 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 547 560
imp 561 89
imp 543 562
imp 563 89
all 564
= 1 1
imp 278 566
+ 48 5
= 568 5
imp 569 89
all 570
imp 571 89
imp 572 89
imp 551 573
imp 574 89
imp 547 575
imp 576 89
imp 567 577
imp 578 89
all 579
= 384 17
imp 581 89
all 582
imp 583 89
imp 584 385
= 25 51
imp 586 89
all 587
imp 588 89
imp 589 201
imp 590 89
imp 585 591
imp 592 89
= 491 5
imp 584 594
imp 593 595
all 596
all 597
= 436 122
imp 599 89
all 600
imp 601 89
s 236
+ 603 1
+ 122 122
+ 605 5
= 604 606
imp 607 89
all 608
imp 609 89
imp 361 610
imp 589 611
imp 602 612
all 613
all 614
all 615
all 616
s 143
+ 618 1
= 619 145
imp 620 89
all 621
imp 622 89
imp 118 623
imp 602 624
all 625
all 626
all 627
all 628
= 122 17
imp 196 610
imp 630 631
all 632
all 633
all 634
all 635
+ 326 1
= 637 366
imp 638 89
all 639
imp 640 89
imp 584 641
all 642
all 643
imp 431 89
imp 196 645
all 646
all 647
imp 196 89
imp 649 214
all 650
all 651
imp 118 645
imp 645 118
imp 654 89
imp 653 655
imp 656 89
all 657
all 658
= 7 326
imp 660 89
all 661
imp 662 89
* 326 5
+ 664 1
= 665 363
imp 666 89
imp 663 667
imp 668 89
imp 663 669
all 670
all 671
s 606
+ 673 1
= 674 322
imp 675 89
all 676
imp 677 89
imp 361 678
imp 317 679
all 680
all 681
all 682
s 156
+ 684 1
= 685 158
imp 686 89
all 687
imp 688 89
imp 118 689
imp 584 690
imp 602 691
all 692
all 693
all 694
all 695
= 384 69
imp 697 89
all 698
imp 699 89
imp 388 700
imp 584 701
all 702
all 703
= 436 17
imp 705 89
all 706
imp 707 89
= 313 5
imp 709 89
all 710
imp 711 89
s 461
+ 713 1
= 714 69
imp 715 89
all 716
imp 717 89
imp 712 718
imp 708 719
all 720
all 721
all 722
all 723
s 69
+ 725 1
= 726 51
imp 727 89
all 728
imp 729 89
= 5 0
imp 730 731
imp 118 732
all 733
all 734
s 158
+ 736 1
= 737 69
imp 738 89
all 739
imp 740 89
imp 741 317
all 742
all 743
all 744
= 384 229
imp 746 89
all 747
imp 748 89
+ 229 1
= 750 137
imp 751 89
all 752
imp 753 89
= 472 122
* 229 137
s 756
+ 757 1
* 326 122
= 758 759
imp 760 89
all 761
imp 762 89
* 5 229
s 764
+ 765 1
= 766 122
imp 767 89
all 768
imp 769 89
imp 763 770
imp 755 771
imp 470 772
imp 754 773
imp 749 774
all 775
all 776
all 777
all 778
all 779
* 229 5
+ 137 781
* 229 1
+ 122 783
= 782 784
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
+ 122 781
+ 17 783
= 792 793
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
= 782 793
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 800 807
imp 791 808
all 809
all 810
all 811
all 812
+ 122 471
* 137 1
+ 17 815
= 814 816
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
+ 17 471
+ 122 815
= 824 825
imp 826 89
all 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 823 832
all 833
all 834
all 835
= 815 122
imp 837 89
all 838
imp 839 89
imp 823 800
imp 840 841
all 842
all 843
all 844
all 845
= 59 122
imp 847 89
all 848
imp 849 89
= 59 137
imp 851 89
all 852
imp 853 89
= 59 229
imp 855 89
all 856
imp 857 89
= 59 17
imp 859 89
all 860
imp 861 89
imp 858 862
imp 854 863
all 864
imp 865 89
imp 854 866
imp 867 89
imp 868 89
imp 850 869
imp 870 89
imp 850 863
all 872
imp 873 89
imp 854 874
imp 875 89
imp 876 89
imp 862 877
imp 878 89
imp 871 879
imp 791 880
all 881
all 882
all 883
all 884
imp 850 862
imp 854 886
all 887
imp 888 89
imp 862 889
imp 890 89
imp 891 89
imp 850 892
imp 893 89
imp 854 862
imp 850 895
all 896
imp 897 89
imp 850 898
imp 899 89
imp 900 89
imp 862 901
imp 902 89
imp 894 903
all 904
all 905
all 906
= 179 229
imp 908 89
all 909
imp 910 89
+ 156 5
= 912 122
= 59 228
imp 914 89
all 915
imp 916 89
imp 917 863
all 918
imp 919 89
imp 854 920
imp 921 89
imp 922 89
imp 858 923
imp 924 89
imp 917 862
imp 850 926
all 927
imp 928 89
imp 858 929
imp 930 89
imp 931 89
imp 862 932
imp 933 89
imp 925 934
imp 913 935
imp 911 936
all 937
all 938
all 939
all 940
all 941
imp 862 862
imp 97 943
all 944
imp 945 89
imp 92 946
imp 947 89
imp 948 89
imp 97 949
imp 950 89
all 951
* 51 5
s 953
= 637 954
imp 955 89
all 956
imp 957 89
* 1 954
+ 959 51
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 958 965
imp 966 89
= 179 0
imp 968 89
all 969
imp 970 89
* 178 122
s 972
= 7 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 5
= 137 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
s 178
* 987 122
s 988
= 766 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 764
= 137 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 986 1002
imp 971 1003
all 1004
all 1005
imp 967 89
imp 1006 1007
imp 1008 89
imp 1009 89
imp 967 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
all 1018
= 496 69
imp 1020 89
all 1021
imp 1022 89
imp 500 1023
all 1024
all 1025
all 1026
imp 183 118
all 1028
all 1029
= 25 69
imp 1031 89
all 1032
imp 1033 89
imp 388 1034
all 1035
all 1036
= 8 122
imp 1038 89
all 1039
imp 1040 89
imp 1041 862
imp 388 1042
all 1043
imp 131 89
imp 1044 1045
imp 1046 89
imp 1047 89
imp 388 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
all 1053
all 1054
* 973 1
+ 1056 5
= 1057 137
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 977 1062
imp 1063 89
imp 1064 986
all 1065
all 1066
all 1067
all 1068
imp 986 89
all 1070
imp 1071 89
all 1072
all 1073
all 1074
* 5 5
* 5 1076
s 1077
= 58 1078
imp 1079 89
all 1080
imp 1081 89
imp 388 1082
all 1083
* 355 59
* 158 70
= 1085 1086
all 1087
all 1088
all 1089
all 1090
= 384 137
imp 1092 89
all 1093
imp 1094 89
= 8 137
imp 1096 89
all 1097
imp 1098 89
imp 1099 858
imp 388 1100
all 1101
* 178 229
s 1103
* 1104 5
* 312 229
s 1106
* 1107 1
s 1108
= 1105 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 431 1116
imp 265 1117
imp 1102 1118
imp 1095 1119
all 1120
all 1121
all 1122
all 1123
s 70
* 5 1125
+ 1126 1
* 17 1127
s 1128
* 725 1125
= 1129 1130
all 1131
all 1132
all 1133
imp 214 850
imp 388 1135
all 1136
* 6 137
s 1138
* 1139 1
* 312 137
s 1141
* 1142 17
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
imp 294 1148
all 1149
imp 1150 89
all 1151
imp 1152 89
imp 1137 1153
imp 584 1154
all 1155
all 1156
s 400
* 1158 356
+ 17 1159
* 1 356
+ 1161 17
* 1162 312
+ 1163 5
= 1160 1164
all 1165
all 1166
all 1167
all 1168
= 179 1142
imp 1170 89
all 1171
imp 1172 89
* 1 1142
+ 1174 17
= 229 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
* 1142 1
= 1183 5
imp 1184 89
all 1185
imp 1186 89
+ 229 5
= 1188 1175
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1173 1193
imp 1194 89
imp 1187 1195
imp 1182 1196
all 1197
all 1198
all 1199
all 1200
all 1201
= 384 122
imp 1203 89
all 1204
imp 1205 89
imp 1041 854
imp 388 1207
all 1208
= 5 1175
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1173 1214
imp 1215 89
* 178 228
s 1217
= 7 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 5
= 226 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
= 122 1224
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1222 1236
imp 1237 89
imp 1231 1238
imp 911 1239
all 1240
all 1241
imp 1242 89
imp 1216 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1041 1248
imp 1209 1249
imp 1206 1250
all 1251
all 1252
all 1253
all 1254
imp 986 1099
all 1256
all 1257
all 1258
all 1259
= 179 312
imp 1261 89
all 1262
imp 1263 89
+ 400 17
= 1265 137
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1264 1270
imp 1271 89
= 401 137
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 399 1277
imp 1278 89
imp 1279 114
imp 1272 1280
all 1281
all 1282
all 1283
all 1284
imp 986 1064
all 1286
all 1287
all 1288
all 1289
= 7 1142
imp 1291 89
all 1292
imp 1293 89
+ 1174 5
= 229 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1294 1300
imp 1301 89
imp 1302 114
imp 1182 1303
all 1304
all 1305
all 1306
all 1307
all 1308
= 138 5
imp 1310 89
all 1311
imp 1312 89
* 178 137
s 1314
= 7 1315
imp 1316 89
all 1317
imp 1318 89
* 1 1315
+ 1320 5
= 122 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1319 1326
imp 1327 89
imp 1231 1328
imp 911 1329
all 1330
all 1331
imp 1332 89
all 1333
imp 1334 89
imp 1313 1335
imp 1044 1336
imp 388 1337
all 1338
all 1339
all 1340
all 1341
s 442
= 313 1343
imp 1344 89
all 1345
imp 1346 89
* 1 1343
+ 1348 122
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1347 1354
imp 1355 89
= 179 228
imp 1357 89
all 1358
imp 1359 89
* 178 226
s 1361
= 7 1362
imp 1363 89
all 1364
imp 1365 89
v n8
* 1 1362
+ 1368 5
= 1367 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1366 1374
imp 1375 89
imp 1376 986
imp 1360 1377
all 1378
all 1379
imp 1380 89
imp 1356 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
all 1389
all 1390
all 1391
all 1392
* 178 1367
s 1394
= 7 1395
imp 1396 89
all 1397
imp 1398 89
v n9
* 1 1395
+ 1401 5
= 1400 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1399 1407
imp 1408 89
imp 1409 1231
imp 911 1410
all 1411
all 1412
= 179 122
imp 1414 89
all 1415
imp 1416 89
= 229 1321
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1319 1422
imp 1423 89
imp 1424 1231
imp 1417 1425
imp 1413 1426
all 1427
all 1428
all 1429
all 1430
all 1431
all 1432
all 1433
* 5 226
s 1435
+ 1436 1
= 1437 989
imp 1438 89
all 1439
imp 1440 89
+ 994 1435
= 137 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 986 1449
imp 1360 1450
all 1451
all 1452
imp 1356 89
imp 1453 1454
imp 1455 89
imp 1456 89
imp 967 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
s 228
= 179 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 1450
all 1471
all 1472
* 122 229
s 1474
+ 1475 1
s 435
* 1477 5
s 1478
= 1476 1479
imp 1480 89
all 1481
imp 1482 89
* 1 1479
+ 1484 1474
= 17 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1483 1490
imp 1491 89
imp 1492 89
imp 1473 1493
imp 1494 89
imp 1495 89
imp 967 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1465 1504
all 1505
all 1506
all 1507
imp 1465 89
all 1509
imp 1510 89
all 1511
all 1512
imp 202 118
imp 531 1514
all 1515
all 1516
* 5 228
s 1518
+ 1519 1
= 1520 989
imp 1521 89
all 1522
imp 1523 89
+ 994 1518
= 137 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1524 1530
imp 1531 89
imp 986 1532
imp 971 1533
all 1534
all 1535
= 313 954
imp 1537 89
all 1538
imp 1539 89
+ 959 122
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1540 1546
imp 1547 89
imp 1548 89
imp 1536 1549
imp 1550 89
imp 1551 89
imp 967 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
= 1 51
imp 1560 1561
all 1562
all 1563
= 313 1479
imp 1565 89
all 1566
imp 1567 89
+ 1484 122
= 17 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1568 1574
imp 1575 89
imp 1576 89
imp 1473 1577
imp 1578 89
imp 1579 89
imp 967 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 179 226
imp 1589 89
all 1590
imp 1591 89
* 5 1367
s 1593
+ 1594 1
= 1595 989
imp 1596 89
all 1597
imp 1598 89
+ 994 1593
= 137 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
imp 986 1607
imp 1592 1608
all 1609
all 1610
* 437 5
s 1612
= 313 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 122
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1611 1627
imp 1628 89
imp 1629 89
imp 967 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
* 1 122
= 5 1639
imp 1640 89
imp 1638 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1588 1646
all 1647
all 1648
all 1649
= 436 1613
imp 1651 89
all 1652
imp 1653 89
+ 1618 137
= 17 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1654 1660
imp 1661 89
imp 1662 89
imp 1611 1663
imp 1664 89
imp 1665 89
imp 967 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1638 114
imp 1674 1675
all 1676
all 1677
all 1678
all 1679
* 5 1400
s 1681
+ 1682 1
= 1683 989
imp 1684 89
all 1685
imp 1686 89
+ 994 1681
= 137 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1694 89
imp 986 1695
imp 1360 1696
all 1697
all 1698
imp 1699 1454
imp 1700 89
imp 1701 89
imp 967 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
+ 1367 228
= 179 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 1696
all 1716
all 1717
* 229 122
s 1719
+ 1720 1
+ 228 137
s 1722
* 1723 5
s 1724
= 1721 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 1719
= 17 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
imp 1738 89
imp 1718 1739
imp 1740 89
imp 1741 89
imp 967 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1710 1750
all 1751
all 1752
imp 1465 1753
all 1754
all 1755
all 1756
= 179 1367
imp 1758 89
all 1759
imp 1760 89
imp 1761 1696
all 1762
all 1763
* 1466 5
s 1765
= 436 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 137
= 17 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
imp 1779 89
imp 1764 1780
imp 1781 89
imp 1782 89
imp 967 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1592 1696
all 1792
all 1793
imp 1794 1627
imp 1795 89
imp 1796 89
imp 967 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 531
imp 1791 1806
imp 142 1807
all 1808
all 1809
all 1810
all 1811
all 1812
imp 1465 388
all 1814
all 1815
imp 388 1816
all 1817
imp 1805 118
imp 1791 1819
imp 142 1820
imp 749 1821
all 1822
all 1823
all 1824
all 1825
all 1826
imp 1757 89
imp 1827 1828
imp 1829 89
imp 1830 89
imp 1513 1831
imp 1832 89
imp 1833 89
imp 907 1834
imp 1835 89
imp 1836 89
imp 952 1837
imp 1838 89
imp 1839 89
imp 942 1840
imp 1841 89
imp 1842 89
imp 780 1843
imp 1844 89
imp 1845 89
imp 735 1846
imp 1847 89
imp 1848 89
imp 724 1849
imp 1850 89
imp 1851 89
imp 683 1852
imp 1853 89
imp 1854 89
imp 672 1855
imp 1856 89
imp 1857 89
imp 659 1858
imp 1859 89
imp 1860 89
imp 200 1861
imp 1862 89
imp 1863 89
imp 648 1864
imp 1865 89
imp 1866 89
imp 644 1867
imp 1868 89
imp 1869 89
imp 636 1870
imp 1871 89
imp 1872 89
imp 617 1873
imp 1874 89
imp 1875 89
imp 598 1876
imp 1877 89
imp 1878 89
imp 580 1879
imp 1880 89
imp 1881 89
imp 565 1882
imp 1883 89
imp 1884 89
imp 542 1885
imp 1886 89
imp 1887 89
imp 495 1888
imp 1889 89
imp 1890 89
imp 489 1891
imp 1892 89
imp 1893 89
imp 427 1894
imp 1895 89
imp 1896 89
imp 383 1897
imp 1898 89
imp 1899 89
imp 350 1900
imp 1901 89
imp 1902 89
imp 305 1903
imp 1904 89
imp 1905 89
imp 286 1906
imp 1907 89
imp 1908 89
imp 274 1909
imp 1910 89
hyp
mp 255 1912 1912
mp 274 1912 1912
mp 286 1912 1912
mp 305 1912 1912
mp 350 1912 1912
mp 383 1912 1912
mp 427 1912 1912
mp 489 1912 1912
mp 495 1912 1912
mp 542 1912 1912
mp 565 1912 1912
mp 580 1912 1912
mp 598 1912 1912
mp 617 1912 1912
mp 636 1912 1912
mp 644 1912 1912
mp 648 1912 1912
mp 200 1912 1912
mp 659 1912 1912
mp 672 1912 1912
mp 683 1912 1912
mp 724 1912 1912
mp 735 1912 1912
mp 780 1912 1912
mp 942 1912 1912
mp 952 1912 1912
mp 907 1912 1912
mp 1513 1912 1912
mp 1827 1912 1912
mp 1757 1941 1912
intro 1942
mp 1830 1940 1943
intro 1944
mp 1833 1939 1945
intro 1946
mp 1836 1938 1947
intro 1948
mp 1839 1937 1949
intro 1950
mp 1842 1936 1951
intro 1952
mp 1845 1935 1953
intro 1954
mp 1848 1934 1955
intro 1956
mp 1851 1933 1957
intro 1958
mp 1854 1932 1959
intro 1960
mp 1857 1931 1961
intro 1962
mp 1860 1930 1963
intro 1964
mp 1863 1929 1965
intro 1966
mp 1866 1928 1967
intro 1968
mp 1869 1927 1969
intro 1970
mp 1872 1926 1971
intro 1972
mp 1875 1925 1973
intro 1974
mp 1878 1924 1975
intro 1976
mp 1881 1923 1977
intro 1978
mp 1884 1922 1979
intro 1980
mp 1887 1921 1981
intro 1982
mp 1890 1920 1983
intro 1984
mp 1893 1919 1985
intro 1986
mp 1896 1918 1987
intro 1988
mp 1899 1917 1989
intro 1990
mp 1902 1916 1991
intro 1992
mp 1905 1915 1993
intro 1994
mp 1908 1914 1995
intro 1996
mp 1911 1913 1997
intro 1998
intro 1999
imp 202 131
imp 508 2001
spec 1516 5 1912
spec 2002 1 2003
= 179 1400
imp 2005 89
all 2006
imp 2007 89
v n10
* 5 2009
s 2010
+ 2011 1
= 2012 989
imp 2013 89
all 2014
imp 2015 89
+ 994 2010
= 137 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2016 2022
imp 2023 89
imp 986 2024
imp 2008 2025
all 2026
all 2027
+ 437 1
s 226
* 2030 5
s 2031
= 2029 2032
imp 2033 89
all 2034
imp 2035 89
* 1 2032
+ 2037 229
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2036 2043
imp 2044 89
imp 2045 89
imp 2028 2046
imp 2047 89
imp 2048 89
imp 967 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 1761 2025
all 2058
all 2059
= 313 1766
imp 2061 89
all 2062
imp 2063 89
+ 1771 122
= 17 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
imp 2072 89
imp 2060 2073
imp 2074 89
imp 2075 89
imp 967 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 508
imp 2057 2085
imp 754 2086
+ 228 1
= 2088 229
imp 2089 89
all 2090
imp 2091 89
= 179 2009
imp 2093 89
all 2094
imp 2095 89
v n11
* 5 2097
s 2098
+ 2099 1
= 2100 989
imp 2101 89
all 2102
imp 2103 89
+ 994 2098
= 137 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2104 2110
imp 2111 89
imp 986 2112
imp 2096 2113
all 2114
all 2115
s 1367
* 2117 5
s 2118
= 436 2119
imp 2120 89
all 2121
imp 2122 89
* 1 2119
+ 2124 137
= 17 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2123 2130
imp 2131 89
imp 2132 89
imp 2116 2133
imp 2134 89
imp 2135 89
imp 967 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2008 2113
all 2145
all 2146
= 313 2032
imp 2148 89
all 2149
imp 2150 89
+ 2037 122
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2151 2157
imp 2158 89
imp 2159 89
imp 2147 2160
imp 2161 89
imp 2162 89
imp 967 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 531
imp 2144 2172
imp 2092 2173
all 2174
+ 226 1
= 2176 122
imp 2177 89
all 2178
imp 2179 89
= 179 2097
imp 2181 89
all 2182
imp 2183 89
v n12
* 5 2185
s 2186
+ 2187 1
= 2188 989
imp 2189 89
all 2190
imp 2191 89
+ 994 2186
= 137 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 986 2200
imp 2184 2201
all 2202
all 2203
s 1400
* 2205 5
s 2206
= 436 2207
imp 2208 89
all 2209
imp 2210 89
* 1 2207
+ 2212 137
= 17 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2211 2218
imp 2219 89
imp 2220 89
imp 2204 2221
imp 2222 89
imp 2223 89
imp 967 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 1592 2201
all 2233
all 2234
imp 2235 1627
imp 2236 89
imp 2237 89
imp 967 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 531
imp 2232 2247
imp 2180 2248
all 2249
all 2250
v n13
* 5 2252
s 2253
+ 2254 1
= 2255 989
imp 2256 89
all 2257
imp 2258 89
+ 994 2253
= 137 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2259 2265
imp 2266 89
imp 986 2267
imp 1761 2268
all 2269
all 2270
imp 2271 1780
imp 2272 89
imp 2273 89
imp 967 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 1592 2268
all 2283
all 2284
imp 2285 1627
imp 2286 89
imp 2287 89
imp 967 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 531
imp 2282 2297
imp 142 2298
all 2299
all 2300
all 2301
spec 1812 137 1912
spec 2302 122 2303
spec 2251 17 2304
spec 2175 5 2305
spec 2087 1 2306
mp 142 2307 1912
mp 1791 2308 1912
mp 1805 2309 1912
mp 531 2004 2310
= 0 1
imp 2312 89
imp 388 2313
spec 199 0 1912
spec 2314 1 2315
imp 2084 388
imp 1360 2113
all 2318
all 2319
imp 2320 1454
imp 2321 89
imp 2322 89
imp 967 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 388
all 2332
spec 1817 137 1912
mp 749 2334 1912
spec 2333 17 2335
spec 2317 1 2336
mp 1805 2337 1912
mp 388 2316 2338
= 1 5
refl 1
law 2341
subst 2340 1 0 1912 2342
mp 2312 2339 2343
intro 2344
mp 202 2311 2345
intro 2346
intro 2347
intro 2348
intro 2349
gen 2350
gen 2351
gen 2352
gen 2353
gen 2354
mp 1827 2000 2355
intro 2356
imp 1588 388
all 2358
imp 1815 2359
all 2360
imp 1560 388
all 2362
ind 1815
imp 971 1450
all 2365
all 2366
imp 2367 1549
imp 2368 89
imp 2369 89
imp 967 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 1561
spec 1563 5 1912
spec 2379 1 2380
mp 1560 2381 1912
subst 2340 1 51 2382 2342
spec 102 51 1912
subst 388 51 1 2383 2384
intro 2385
gen 2386
mp 2363 2364 2387
= 179 2030
imp 2389 89
all 2390
imp 2391 89
imp 2392 1608
all 2393
all 2394
s 437
* 2396 5
s 2397
= 313 2398
imp 2399 89
all 2400
imp 2401 89
* 1 2398
+ 2403 122
= 17 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2402 2409
imp 2410 89
imp 2411 89
imp 2395 2412
imp 2413 89
imp 2414 89
imp 967 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 1764 2073
imp 2424 89
imp 2425 89
imp 967 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
* 1 137
= 5 2435
imp 2436 89
imp 2434 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2423 2442
imp 1470 1696
all 2444
all 2445
imp 2446 1577
imp 2447 89
imp 2448 89
imp 967 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 1592 2025
all 2458
all 2459
imp 2460 1627
imp 2461 89
imp 2462 89
imp 967 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
* 1 229
= 5 2472
imp 2473 89
imp 2471 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2457 2479
all 2480
spec 1649 17 1912
spec 2481 5 2482
spec 2443 1 2483
mp 1588 2484 1912
= 1 17
mp 1640 1912 1912
intro 2487
intro 2488
mp 1642 1912 2489
intro 2490
dne 2491
refl 5
law 2493
subst 2486 5 1639 2492 2494
spec 703 1 1912
spec 702 122 2496
imp 2434 388
spec 2498 1 1912
mp 1638 1912 1912
intro 2500
intro 2501
mp 1642 1912 2502
intro 2503
dne 2504
mp 1638 2499 2505
mp 388 2497 2506
mp 1095 2507 1912
subst 388 1639 5 2495 2508
mp 584 1912 2509
intro 2510
gen 2511
mp 1645 2485 2512
intro 2513
dne 2514
intro 2515
gen 2516
intro 2517
gen 2518
mp 2361 2388 2519
intro 2520
gen 2521
mp 1818 2357 2522
intro 2523
imp 2331 89
all 2525
imp 1360 2201
all 2527
all 2528
imp 2529 1454
imp 2530 89
imp 2531 89
imp 967 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
spec 1512 229 1912
spec 2543 1 2544
= 783 5
imp 2546 89
all 2547
imp 2548 89
imp 2147 2046
imp 2550 89
imp 2551 89
imp 967 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
* 228 122
s 2561
+ 2562 1
= 2563 2032
imp 2564 89
all 2565
imp 2566 89
+ 2037 2561
= 17 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2567 2573
imp 2574 89
imp 2575 89
imp 2147 2576
imp 2577 89
imp 2578 89
imp 967 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2096 2201
all 2588
all 2589
* 226 137
s 2591
+ 2592 1
= 2593 2119
imp 2594 89
all 2595
imp 2596 89
+ 2124 2591
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2597 2603
imp 2604 89
imp 2605 89
imp 2590 2606
imp 2607 89
imp 2608 89
imp 967 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
= 313 2119
imp 2618 89
all 2619
imp 2620 89
+ 2124 122
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 89
imp 2590 2630
imp 2631 89
imp 2632 89
imp 967 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
= 471 1
imp 2641 2642
imp 2617 2643
imp 2184 2268
all 2645
all 2646
imp 2647 2221
imp 2648 89
imp 2649 89
imp 967 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
= 313 2207
imp 2659 89
all 2660
imp 2661 89
+ 2212 122
= 17 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2662 2668
imp 2669 89
imp 2670 89
imp 2647 2671
imp 2672 89
imp 2673 89
imp 967 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 114
imp 2658 2683
all 2684
v n14
* 5 2686
s 2687
+ 2688 1
= 2689 989
imp 2690 89
all 2691
imp 2692 89
+ 994 2687
= 137 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 2693 2699
imp 2700 89
imp 986 2701
imp 1592 2702
all 2703
all 2704
imp 2705 1663
imp 2706 89
imp 2707 89
imp 967 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2705 1627
imp 2717 89
imp 2718 89
imp 967 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 114
imp 2716 2728
all 2729
all 2730
spec 1679 228 1912
spec 2731 137 2732
spec 2685 496 2733
spec 2644 17 2734
imp 911 2201
all 2736
all 2737
* 312 5
s 2739
= 2593 2740
imp 2741 89
all 2742
imp 2743 89
* 1 2740
+ 2745 2591
= 17 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
imp 2753 89
imp 2738 2754
imp 2755 89
imp 2756 89
imp 967 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
+ 2097 226
= 179 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 2201
all 2771
all 2772
* 226 122
s 2774
+ 2775 1
+ 1400 229
s 2777
* 2778 5
s 2779
= 2776 2780
imp 2781 89
all 2782
imp 2783 89
* 1 2780
+ 2785 2774
= 17 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2784 2791
imp 2792 89
imp 2793 89
imp 2773 2794
imp 2795 89
imp 2796 89
imp 967 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2246 2805
imp 1360 2268
all 2807
all 2808
imp 2809 1454
imp 2810 89
imp 2811 89
imp 967 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
+ 2185 228
= 179 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 2268
all 2826
all 2827
* 1367 122
s 2829
+ 2830 1
+ 2009 137
s 2832
* 2833 5
s 2834
= 2831 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 2829
= 17 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
imp 2848 89
imp 2828 2849
imp 2850 89
imp 2851 89
imp 967 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2820 2860
all 2861
+ 1466 1
= 2863 2119
imp 2864 89
all 2865
imp 2866 89
+ 2124 228
= 17 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2867 2873
imp 2874 89
imp 2875 89
imp 2116 2876
imp 2877 89
imp 2878 89
imp 967 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2204 2671
imp 2888 89
imp 2889 89
imp 967 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 1360 2702
all 2899
all 2900
imp 2901 1454
imp 2902 89
imp 2903 89
imp 967 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
+ 2252 228
= 179 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 2702
all 2918
all 2919
+ 2097 137
s 2921
* 2922 5
s 2923
= 1721 2924
imp 2925 89
all 2926
imp 2927 89
* 1 2924
+ 2929 1719
= 17 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
imp 2937 89
imp 2920 2938
imp 2939 89
imp 2940 89
imp 967 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2912 2949
all 2950
all 2951
imp 2898 2952
v n15
* 5 2954
s 2955
+ 2956 1
= 2957 989
imp 2958 89
all 2959
imp 2960 89
+ 994 2955
= 137 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
imp 986 2969
imp 1360 2970
all 2971
all 2972
imp 2973 1454
imp 2974 89
imp 2975 89
imp 967 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 1715 2970
all 2985
all 2986
imp 2987 1739
imp 2988 89
imp 2989 89
imp 967 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2984 2998
all 2999
all 3000
imp 2820 3001
all 3002
spec 1756 228 1912
spec 3003 229 3004
spec 2953 122 3005
mp 2887 3006 1912
spec 2862 5 3007
spec 2806 1 3008
mp 2331 3009 1912
subst 2765 1188 137 1912 3010
mp 2587 2735 3011
mp 2560 3012 1912
= 496 496
= 815 471
imp 3015 89
spec 3016 1 1912
refl 496
law 3018
mp 3014 3017 3019
intro 3020
subst 2549 496 17 3013 3021
mp 840 1912 3022
intro 3023
gen 3024
mp 2526 2545 3025
intro 3026
dne 3027
mp 500 1912 3028
intro 3029
gen 3030
mp 141 1912 3031
intro 3032
dne 3033
intro 3034
intro 3035
intro 3036
gen 3037
gen 3038
gen 3039
gen 3040
gen 3041
mp 1813 2524 3042
intro 3043
+ 1367 1466
= 179 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 1696
all 3050
all 3051
+ 228 435
s 3053
* 3054 5
s 3055
= 1721 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 1719
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
imp 3069 89
imp 3052 3070
imp 3071 89
imp 3072 89
imp 967 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 2457 3081
all 3082
imp 1752 3083
all 3084
imp 971 1608
all 3086
all 3087
imp 3088 1549
imp 3089 89
imp 3090 89
imp 967 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
+ 226 0
= 179 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 1608
all 3105
all 3106
+ 229 0
s 3108
* 3109 5
s 3110
= 714 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 461
= 17 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
imp 3124 89
imp 3107 3125
imp 3126 89
imp 3127 89
imp 967 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3099 3136
all 3137
ind 1752
+ 1367 0
= 179 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 1696
all 3145
all 3146
+ 228 0
s 3148
* 3149 5
s 3150
= 313 3151
imp 3152 89
all 3153
imp 3154 89
* 1 3151
+ 3156 122
= 17 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3155 3162
imp 3163 89
imp 3164 89
imp 3147 3165
imp 3166 89
imp 3167 89
imp 967 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
= 1 69
= 70 17
imp 971 1696
all 3179
all 3180
imp 3181 1549
imp 3182 89
imp 3183 89
imp 967 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 1561
spec 1563 122 1912
spec 3193 1 3194
mp 3099 3195 1912
subst 2340 1 51 3196 2342
spec 53 5 1912
subst 3178 51 1 3197 3198
refl 59
law 3200
subst 3177 59 5 3199 3201
imp 911 1696
all 3203
all 3204
= 2029 2740
imp 3206 89
all 3207
imp 3208 89
+ 2745 229
= 17 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3209 3215
imp 3216 89
imp 3217 89
imp 3205 3218
imp 3219 89
imp 3220 89
imp 967 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
+ 17 0
+ 122 0
= 1 3231
add0 17
law 3233
refl 3230
law 3235
subst 3232 3230 17 3234 3236
subst 3229 17 3230 3237 1912
subst 3176 5 59 3202 3238
intro 3239
gen 3240
mp 3138 3139 3241
imp 2392 2025
all 3243
all 3244
imp 3245 2412
imp 3246 89
imp 3247 89
imp 967 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 1761 2113
all 3257
all 3258
imp 3259 2073
imp 3260 89
imp 3261 89
imp 967 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
* 1 228
= 5 3271
imp 3272 89
imp 3270 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3256 3278
imp 1470 2113
all 3280
all 3281
imp 3282 1577
imp 3283 89
imp 3284 89
imp 967 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
* 1 226
= 5 3294
imp 3295 89
imp 2246 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3293 3301
all 3302
spec 1649 137 1912
spec 3303 5 3304
spec 3279 1 3305
mp 2457 3306 1912
+ 1400 2030
= 179 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 2025
all 3313
all 3314
* 228 137
s 3316
+ 3317 1
+ 226 437
s 3319
* 3320 5
s 3321
= 3318 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 3316
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
imp 3335 89
imp 3315 3336
imp 3337 89
imp 3338 89
imp 967 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
+ 2009 2117
= 179 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 2113
all 3353
all 3354
s 3045
* 3356 5
s 3357
= 313 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 122
= 17 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
imp 3371 89
imp 3355 3372
imp 3373 89
imp 3374 89
imp 967 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
* 496 229
* 471 228
= 3385 1
* 122 2472
* 137 1518
= 3388 815
subst 2486 5 2472 1912 2494
refl 3387
law 3391
subst 3389 2472 5 3390 3392
* 1 1474
= 1 3388
= 3388 1
* 1639 229
* 5 137
* 3398 1
* 5 815
= 3399 3400
spec 86 1 1912
spec 85 122 3402
spec 3401 229 3403
= 3385 3271
= 815 2435
spec 66 122 1912
spec 3406 1 3407
refl 3384
law 3409
subst 3405 496 1639 3408 3410
= 1 3385
* 471 1
* 137 59
= 3413 3414
* 781 1
* 229 59
= 3416 3417
all 3418
spec 86 122 1912
spec 3419 1 3420
spec 3415 229 3421
subst 3412 3384 3387 3422 3410
subst 3396 3384 3397 3411 3423
subst 3396 3397 3394 3404 3424
subst 3395 3387 3394 3425 3392
subst 3386 3397 3394 3404 3411
subst 3386 3394 3387 3426 3427
subst 3386 3387 158 3393 3428
imp 911 2113
all 3430
all 3431
* 2591 1400
s 3433
+ 3434 1
= 3435 2740
imp 3436 89
all 3437
imp 3438 89
+ 2745 3433
= 17 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3439 3445
imp 3446 89
imp 3447 89
imp 3432 3448
imp 3449 89
imp 3450 89
imp 967 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
+ 137 178
+ 229 122
s 3461
= 3462 1
+ 17 137
+ 51 3464
+ 229 312
= 1 3466
= 3466 1
+ 51 17
+ 137 3469
+ 51 122
+ 229 3471
= 3472 1
+ 51 143
+ 51 3461
= 3475 384
+ 1 229
= 750 3477
spec 15 137 1912
spec 3478 17 3479
refl 3474
law 3481
subst 3476 143 3464 3480 3482
+ 229 384
+ 51 750
= 3484 3485
+ 228 8
+ 5 2088
= 3487 3488
all 3489
spec 34 137 1912
spec 3490 51 3491
spec 3486 17 3492
subst 3473 3474 3465 3483 3493
= 3466 750
= 312 1
+ 17 51
+ 1 122
= 123 3498
spec 15 17 1912
spec 3499 51 3500
+ 122 51
= 1 3502
= 3502 1
s 3230
s 3231
= 3506 203
refl 3505
law 3508
subst 3507 3230 17 3234 3509
addS 17 0
law 3511
subst 3504 3505 178 3510 3512
refl 3497
law 3514
subst 3503 3497 178 3513 3515
subst 3496 3497 3469 3501 3516
refl 3460
law 3518
subst 3495 178 3469 3517 3519
subst 3468 3470 3465 3494 3520
subst 3467 3460 3465 3521 3519
+ 3464 51
+ 122 229
+ 3524 51
= 3525 1
+ 51 137
+ 17 3527
+ 122 384
+ 51 123
= 3529 3530
+ 137 8
+ 5 138
= 3532 3533
all 3534
spec 34 17 1912
spec 3535 51 3536
spec 3531 137 3537
+ 137 51
+ 17 3539
+ 229 51
+ 122 3541
= 3542 123
spec 3478 51 3479
refl 3540
law 3545
subst 3543 3539 3527 3544 3546
+ 3524 1
+ 122 750
= 3548 3549
+ 137 5
+ 3551 1
= 3552 3532
all 3553
spec 23 17 1912
spec 3554 137 3555
spec 3550 51 3556
subst 3526 3540 3528 3547 3557
subst 3526 3528 3465 3538 3558
s 3464
= 1 3525
+ 3464 0
s 3562
+ 3524 0
s 3564
= 3565 203
add0 3464
law 3567
refl 3563
law 3569
subst 3566 3562 3464 3568 3570
addS 3464 0
law 3572
subst 3526 3563 3560 3571 3573
refl 3523
law 3575
subst 3561 3523 3560 3574 3576
= 3462 203
refl 618
law 3579
subst 3578 143 3464 3480 3580
subst 3463 3560 3523 3577 3581
subst 3463 3523 3465 3559 3582
subst 3463 3465 3460 3522 3583
+ 1400 226
= 179 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 2025
all 3590
all 3591
+ 226 229
s 3593
* 3594 5
s 3595
= 2563 3596
imp 3597 89
all 3598
imp 3599 89
* 1 3596
+ 3601 2561
= 17 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3600 3607
imp 3608 89
imp 3609 89
imp 3592 3610
imp 3611 89
imp 3612 89
imp 967 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
+ 2009 1367
= 179 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 2113
all 3627
all 3628
s 1711
* 3630 5
s 3631
= 313 3632
imp 3633 89
all 3634
imp 3635 89
* 1 3632
+ 3637 122
= 17 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3636 3643
imp 3644 89
imp 3645 89
imp 3629 3646
imp 3647 89
imp 3648 89
imp 967 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
s 3622
= 179 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 2113
all 3663
all 3664
* 122 1400
s 3666
+ 3667 1
s 3630
* 3669 5
s 3670
= 3668 3671
imp 3672 89
all 3673
imp 3674 89
* 1 3671
+ 3676 3666
= 17 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3675 3682
imp 3683 89
imp 3684 89
imp 3665 3685
imp 3686 89
imp 3687 89
imp 967 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3657 3696
imp 1470 2201
all 3698
all 3699
* 122 2009
s 3701
+ 3702 1
= 3703 1479
imp 3704 89
all 3705
imp 3706 89
+ 1484 3701
= 17 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3707 3713
imp 3714 89
imp 3715 89
imp 3700 3716
imp 3717 89
imp 3718 89
imp 967 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 2540 3727
all 3728
spec 1507 229 1912
spec 3729 143 3730
spec 3697 496 3731
= 2776 3632
imp 3733 89
all 3734
imp 3735 89
+ 3637 2774
= 17 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3736 3742
imp 3743 89
imp 3744 89
imp 3629 3745
imp 3746 89
imp 3747 89
imp 967 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3270 3756
spec 3757 1 1912
mp 2471 3758 1912
mp 3621 3732 3759
subst 3459 618 3460 3584 3760
subst 3383 3384 158 3429 3761
intro 3762
mp 2473 1912 1912
intro 3764
intro 3765
mp 2475 1912 3766
intro 3767
dne 3768
mp 2473 3763 3769
intro 3770
mp 2471 1912 1912
intro 3772
intro 3773
mp 2475 1912 3774
intro 3775
dne 3776
mp 2471 3771 3777
intro 3778
mp 2476 3779 1912
mp 3347 1912 3780
intro 3781
gen 3782
mp 2478 3307 3783
intro 3784
dne 3785
intro 3786
gen 3787
intro 3788
gen 3789
mp 3085 3242 3790
intro 3791
gen 3792
gen 3793
gen 3794
mp 1757 3044 3795
intro 3796
= 436 2398
imp 3798 89
all 3799
imp 3800 89
+ 2403 137
= 17 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3801 3807
imp 3808 89
imp 3809 89
imp 2395 3810
imp 3811 89
imp 3812 89
imp 967 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 2423 114
imp 3821 3822
all 3823
all 3824
imp 1678 3825
all 3826
= 436 954
imp 3828 89
all 3829
imp 3830 89
+ 959 137
= 17 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 3831 3837
imp 3838 89
imp 3839 89
imp 2367 3840
imp 3841 89
imp 3842 89
imp 967 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 2378 114
imp 3851 3852
all 3853
all 3854
ind 1678
imp 3099 1561
spec 1563 17 1912
spec 3857 1 3858
mp 2378 3859 1912
subst 2340 1 51 3860 2342
spec 3857 5 3858
mp 3851 3862 1912
subst 478 51 1 3861 3863
intro 3864
intro 3865
gen 3866
gen 3867
mp 3855 3856 3868
= 17 2435
imp 3870 89
imp 2434 3871
imp 3872 89
imp 3873 89
all 3874
= 179 2117
imp 3876 89
all 3877
imp 3878 89
imp 3879 1696
all 3880
all 3881
s 1466
* 3883 5
s 3884
= 313 3885
imp 3886 89
all 3887
imp 3888 89
* 1 3885
+ 3890 122
= 17 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3889 3896
imp 3897 89
imp 3898 89
imp 3882 3899
imp 3900 89
imp 3901 89
imp 967 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 2028 2160
imp 3911 89
imp 3912 89
imp 967 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 2474
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3910 3926
imp 1470 2025
all 3928
all 3929
imp 3930 1577
imp 3931 89
imp 3932 89
imp 967 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 1592 2113
all 3942
all 3943
imp 3944 1627
imp 3945 89
imp 3946 89
imp 967 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 3273
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3941 3960
all 3961
spec 1649 122 1912
spec 3962 17 3963
spec 3927 5 3964
mp 3821 3965 1912
= 17 2472
imp 3967 89
imp 3921 3968
imp 3969 89
imp 3970 89
all 3971
= 436 3885
imp 3973 89
all 3974
imp 3975 89
+ 3890 137
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3976 3982
imp 3983 89
imp 3984 89
imp 3882 3985
imp 3986 89
imp 3987 89
imp 967 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
= 179 2205
imp 3997 89
all 3998
imp 3999 89
imp 4000 2025
all 4001
all 4002
s 2030
* 4004 5
s 4005
= 313 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 122
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
imp 4019 89
imp 4003 4020
imp 4021 89
imp 4022 89
imp 967 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 2116 2630
imp 4032 89
imp 4033 89
imp 967 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 3273
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4031 4047
spec 3303 122 3304
spec 4048 5 4049
mp 3996 4050 1912
= 137 1
* 17 228
= 4053 1
= 1 122
mp 3967 1912 1912
intro 4056
intro 4057
mp 3969 1912 4058
intro 4059
dne 4060
refl 17
law 4062
subst 4055 17 2472 4061 4063
= 4053 3271
= 436 2032
imp 4066 89
all 4067
imp 4068 89
+ 2037 137
= 17 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4069 4075
imp 4076 89
imp 4077 89
imp 2028 4078
imp 4079 89
imp 4080 89
imp 967 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
= 2029 2119
imp 4090 89
all 4091
imp 4092 89
+ 2124 229
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4093 4099
imp 4100 89
imp 4101 89
imp 2116 4102
imp 4103 89
imp 4104 89
imp 967 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4042 478
imp 4113 4114
imp 2898 114
imp 2232 4116
all 4117
spec 4118 5 1912
spec 4115 1 4119
= 122 764
imp 4121 89
imp 4089 4122
mp 4089 1912 1912
intro 4124
intro 4125
mp 4123 1912 4126
intro 4127
dne 4128
mp 4089 4120 4129
mp 3921 1912 1912
intro 4131
intro 4132
mp 3969 1912 4133
intro 4134
dne 4135
mp 3921 4130 4136
refl 764
law 4138
subst 4065 5 1 4137 4139
subst 4054 2472 17 4064 4140
mp 4121 1912 1912
intro 4142
intro 4143
mp 4123 1912 4144
intro 4145
dne 4146
subst 4052 764 17 4141 4147
mp 630 1912 4148
intro 4149
gen 4150
mp 3972 4051 4151
intro 4152
dne 4153
mp 37 1912 4154
intro 4155
gen 4156
mp 3875 3966 4157
intro 4158
dne 4159
intro 4160
intro 4161
gen 4162
gen 4163
intro 4164
gen 4165
mp 3827 3869 4166
gen 4167
mp 1680 3797 4168
intro 4169
imp 3875 89
= 122 2472
imp 4172 89
imp 3921 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
* 437 17
s 4179
= 7 4180
imp 4181 89
all 4182
imp 4183 89
* 1 4180
+ 4185 5
= 122 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4184 4191
imp 4192 89
imp 4193 89
all 4194
= 229 979
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 977 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
all 4205
spec 1074 5 1912
spec 4206 1 4207
spec 1072 122 4208
= 137 3271
imp 4210 89
imp 4042 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
spec 4214 1 1912
= 137 960
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 958 4222
imp 4223 89
= 228 979
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 977 4229
imp 4230 89
= 228 1688
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 1687 4236
imp 4237 89
imp 4231 4238
imp 1761 4239
all 4240
all 4241
= 179 1766
imp 4243 89
all 4244
imp 4245 89
+ 1771 17
= 137 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4246 4252
imp 4253 89
imp 4254 89
imp 4242 4255
imp 4256 89
imp 4257 89
imp 4224 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
spec 3919 17 1912
* 51 17
s 4265
= 637 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 51
= 122 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
* 987 137
s 4280
= 1595 4281
imp 4282 89
all 4283
imp 4284 89
* 1 4281
+ 4286 1593
= 229 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4285 4292
imp 4293 89
imp 1424 4294
imp 1592 4295
all 4296
all 4297
imp 4298 4194
imp 4299 89
imp 4300 89
imp 4279 4301
imp 4302 89
spec 4261 5 1912
mp 4279 1912 1912
= 313 2117
imp 4306 89
all 4307
imp 4308 89
= 7 1107
imp 4310 89
all 4311
imp 4312 89
* 1 1107
+ 4314 5
= 228 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4313 4320
imp 4321 89
s 312
* 4323 229
s 4324
= 1683 4325
imp 4326 89
all 4327
imp 4328 89
* 1 4325
+ 4330 1681
= 228 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4329 4336
imp 4337 89
imp 4322 4338
imp 4309 4339
* 987 228
s 4341
= 2012 4342
imp 4343 89
all 4344
imp 4345 89
* 1 4342
+ 4347 2010
= 226 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
imp 1231 4355
imp 4000 4356
all 4357
spec 4358 5 1912
spec 4340 1 4359
= 2176 2030
imp 4361 89
all 4362
imp 4363 89
= 313 1367
imp 4365 89
all 4366
imp 4367 89
+ 1367 1
= 4369 5
imp 4370 89
all 4371
imp 4372 89
imp 4373 712
imp 4368 4374
= 436 5
imp 4376 89
all 4377
imp 4378 89
imp 118 4379
imp 708 4380
all 4381
spec 135 6 1912
spec 4382 228 4383
spec 4375 1466 4384
mp 1592 4385 1912
spec 112 228 1912
mp 4364 4386 4387
mp 2392 4360 4388
mp 1424 4389 1912
intro 4390
intro 4391
gen 4392
gen 4393
mp 4298 1912 4394
mp 4193 4395 1912
intro 4396
mp 4300 4305 4397
intro 4398
mp 4303 4304 4399
intro 4400
mp 4263 4264 4401
intro 4402
mp 3921 1912 4403
* 2396 17
s 4405
= 1520 4406
imp 4407 89
all 4408
imp 4409 89
* 1 4406
+ 4411 1518
= 122 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
= 436 4406
imp 4420 89
all 4421
imp 4422 89
+ 4411 137
= 122 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4423 4429
imp 4430 89
* 3883 122
s 4432
= 2029 4433
imp 4434 89
all 4435
imp 4436 89
* 1 4433
+ 4438 229
= 137 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4437 4444
imp 4445 89
= 7 4433
imp 4447 89
all 4448
imp 4449 89
+ 4438 5
= 137 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4450 4456
imp 4457 89
imp 4458 4052
imp 4446 4459
* 4004 137
s 4461
= 179 4462
imp 4463 89
all 4464
imp 4465 89
* 1 4462
+ 4467 17
= 229 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4466 4473
imp 4474 89
= 7 4462
imp 4476 89
all 4477
imp 4478 89
+ 4467 5
= 229 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4479 4485
imp 4486 89
imp 4487 114
imp 4475 4488
all 4489
= 179 1107
imp 4491 89
all 4492
imp 4493 89
+ 4314 17
= 228 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4322 114
imp 4502 4503
all 4504
all 4505
= 226 1175
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 1173 4511
imp 4512 89
= 226 1295
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 1294 4518
imp 4519 89
imp 4520 114
imp 4513 4521
all 4522
all 4523
all 4524
spec 1308 17 1912
spec 4525 5 4526
spec 4506 435 4527
spec 4490 122 4528
spec 4460 2472 4529
mp 4431 4530 1912
= 2029 437
imp 4532 89
all 4533
imp 4534 89
= 2863 1466
imp 4536 89
all 4537
imp 4538 89
* 1466 122
s 4540
= 7 4541
imp 4542 89
all 4543
imp 4544 89
* 1 4541
+ 4546 5
= 137 4547
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 4545 4552
imp 4553 89
= 1437 4433
imp 4555 89
all 4556
imp 4557 89
+ 4438 1435
= 137 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4558 4564
imp 4565 89
imp 4554 4566
imp 4539 4567
imp 2392 4295
all 4569
spec 4570 137 1912
spec 4568 1 4571
spec 102 435 1912
mp 4535 4572 4573
mp 4193 4574 1912
mp 4419 4531 4575
mp 4172 4404 4576
intro 4577
mp 4175 4217 4578
intro 4579
mp 4216 1912 4580
intro 4581
gen 4582
mp 4195 4209 4583
intro 4584
dne 4585
intro 4586
mp 1576 1912 1912
intro 4588
intro 4589
mp 1578 1912 4590
intro 4591
dne 4592
mp 1576 4587 4593
intro 4594
mp 1473 1912 1912
intro 4596
intro 4597
mp 1578 1912 4598
intro 4599
dne 4600
mp 1473 4595 4601
intro 4602
mp 1579 1912 1912
intro 4604
intro 4605
mp 1581 1912 4606
intro 4607
dne 4608
mp 1579 4603 4609
intro 4610
mp 967 1912 1912
intro 4612
intro 4613
mp 1581 1912 4614
intro 4615
dne 4616
mp 967 4611 4617
intro 4618
mp 1582 4619 1912
mp 4178 1912 4620
intro 4621
gen 4622
mp 1584 1912 4623
intro 4624
dne 4625
mp 4171 1912 4626
intro 4627
gen 4628
mp 1587 1912 4629
intro 4630
dne 4631
intro 4632
gen 4633
gen 4634
gen 4635
mp 1650 4170 4636
intro 4637
= 5 51
= 17 51
= 436 4266
imp 4641 89
all 4642
imp 4643 89
+ 4271 137
= 122 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4644 4650
imp 4651 89
= 7 4266
imp 4653 89
all 4654
imp 4655 89
+ 4271 5
= 122 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
= 122 1
imp 4664 4665
imp 4652 4666
* 51 122
s 4668
= 179 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 17
= 137 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
= 7 4669
imp 4683 89
all 4684
imp 4685 89
+ 4674 5
= 137 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4686 4692
imp 4693 89
imp 4694 114
imp 4682 4695
all 4696
= 228 1175
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 1173 4702
imp 4703 89
= 228 1295
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 1294 4709
imp 4710 89
imp 4711 114
imp 4704 4712
all 4713
all 4714
all 4715
spec 1308 5 1912
spec 4716 1 4717
spec 1306 0 4718
spec 4697 17 4719
spec 4667 51 4720
mp 1548 4721 1912
mp 967 4722 1912
intro 4723
mp 1548 1912 1912
intro 4725
intro 4726
mp 1550 1912 4727
intro 4728
dne 4729
mp 1548 4724 4730
intro 4731
mp 1536 1912 1912
intro 4733
intro 4734
mp 1550 1912 4735
intro 4736
dne 4737
mp 1536 4732 4738
intro 4739
mp 1551 1912 1912
intro 4741
intro 4742
mp 1553 1912 4743
intro 4744
dne 4745
mp 1551 4740 4746
intro 4747
mp 1553 1912 4614
intro 4749
dne 4750
mp 967 4748 4751
intro 4752
mp 1554 4753 1912
mp 4640 1912 4754
intro 4755
gen 4756
mp 1556 1912 4757
intro 4758
dne 4759
mp 4639 1912 4760
intro 4761
gen 4762
mp 1559 1912 4763
intro 4764
dne 4765
intro 4766
gen 4767
gen 4768
mp 1564 4638 4769
intro 4770
+ 158 1
= 4772 17
imp 4773 89
all 4774
imp 4775 89
= 123 158
imp 4777 89
all 4778
imp 4779 89
= 138 156
imp 4781 89
all 4782
imp 4783 89
= 157 5
imp 4785 89
all 4786
imp 4787 89
imp 4788 1313
imp 4784 4789
= 750 17
imp 4791 89
all 4792
imp 4793 89
= 750 5
imp 4795 89
all 4796
imp 4797 89
imp 118 4798
imp 4794 4799
all 4800
spec 135 17 1912
spec 4801 70 4802
spec 4790 5 4803
= 138 471
imp 4805 89
all 4806
imp 4807 89
imp 388 4808
spec 1036 17 1912
spec 4809 1 4810
imp 2313 388
imp 107 4812
spec 220 0 1912
spec 4813 1 4814
spec 107 1 1912
mp 107 4815 4816
refl 0
law 4818
subst 201 0 1 1912 4819
mp 201 1912 4820
intro 4821
mp 2313 4817 4822
mp 388 4811 4823
mp 4780 4804 4824
= 158 1
imp 4826 4788
spec 120 70 1912
spec 4827 5 4828
mp 528 4829 1912
mp 4776 4825 4830
intro 4831
* 17 0
mul0 17
law 4834
= 158 496
refl 70
law 4837
subst 4836 1 0 1912 4838
subst 4826 4833 0 4835 4839
= 1 158
subst 4841 70 5 1912 4838
subst 478 70 0 4840 4842
mp 731 1912 4843
intro 4844
mp 202 4832 4845
mp 127 1912 4846
intro 4847
gen 4848
mp 530 1912 4849
intro 4850
dne 4851
intro 4852
intro 4853
gen 4854
gen 4855
mp 1517 4771 4856
intro 4857
imp 1588 89
all 4859
imp 4860 89
imp 1511 4861
all 4862
imp 1560 89
all 4864
imp 4865 89
ind 1511
spec 4864 51 1912
spec 1018 1 1912
mp 1018 4868 4869
intro 4870
mp 4866 4867 4871
imp 2423 89
all 4873
imp 4874 89
* 1 17
spec 4873 4876 1912
* 122 228
s 4878
+ 4879 1
= 4880 2398
imp 4881 89
all 4882
imp 4883 89
+ 2403 4878
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
imp 4892 89
imp 2395 4893
imp 4894 89
imp 4895 89
imp 967 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 1638 4904
* 122 226
s 4906
+ 4907 1
= 4908 1479
imp 4909 89
all 4910
imp 4911 89
+ 1484 4906
= 17 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4912 4918
imp 4919 89
imp 4920 89
imp 2446 4921
imp 4922 89
imp 4923 89
imp 967 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 1710 4932
all 4933
spec 1507 17 1912
spec 4934 5 4935
spec 4905 1 4936
mp 1465 4937 1912
mp 1504 4877 4938
intro 4939
mp 4875 1912 4940
intro 4941
gen 4942
mp 1510 1912 4943
intro 4944
dne 4945
intro 4946
gen 4947
mp 4863 4872 4948
gen 4949
mp 1513 4858 4950
intro 4951
* 137 228
s 4953
+ 4954 1
= 4955 2398
imp 4956 89
all 4957
imp 4958 89
+ 2403 4953
= 17 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4959 4965
imp 4966 89
imp 4967 89
imp 2395 4968
imp 4969 89
imp 4970 89
imp 967 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
* 229 226
s 4980
+ 4981 1
= 4982 3885
imp 4983 89
all 4984
imp 4985 89
+ 3890 4980
= 17 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4986 4992
imp 4993 89
imp 4994 89
imp 3882 4995
imp 4996 89
imp 4997 89
imp 967 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
= 7 1104
imp 5007 89
all 5008
imp 5009 89
* 1 1104
+ 5011 5
= 228 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
imp 5019 986
imp 3879 5020
all 5021
all 5022
imp 5023 89
imp 4994 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 1231 986
imp 4000 5032
all 5033
all 5034
imp 5035 89
imp 4019 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
* 17 137
= 1400 1369
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 1366 5050
imp 5051 89
imp 5052 986
imp 1360 5053
all 5054
all 5055
imp 5056 89
imp 1356 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
all 5065
all 5066
spec 1392 5 1912
spec 5067 1 5068
spec 1390 312 5069
spec 5044 5045 5070
* 228 1367
s 5072
+ 5073 1
= 5074 4006
imp 5075 89
all 5076
imp 5077 89
+ 4011 5072
= 17 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5078 5084
imp 5085 89
imp 5086 89
imp 4003 5087
imp 5088 89
imp 5089 89
imp 967 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
s 2009
= 179 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 2113
all 5104
all 5105
* 226 1400
s 5107
+ 5108 1
s 2117
* 5110 5
s 5111
= 5109 5112
imp 5113 89
all 5114
imp 5115 89
* 1 5112
+ 5117 5107
= 17 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5116 5123
imp 5124 89
imp 5125 89
imp 5106 5126
imp 5127 89
imp 5128 89
imp 967 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
= 122 960
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 958 5142
imp 5143 89
= 229 2017
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 2016 5149
imp 5150 89
imp 4202 5151
imp 4000 5152
all 5153
all 5154
= 122 5079
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5078 5160
imp 5161 89
imp 5162 89
imp 5155 5163
imp 5164 89
imp 5165 89
imp 5144 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
spec 5135 5 1912
spec 5169 1 1912
= 637 4669
imp 5174 89
all 5175
imp 5176 89
+ 4674 51
= 137 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5177 5183
imp 5184 89
= 384 1466
imp 5186 89
all 5187
imp 5188 89
= 384 2030
imp 5190 89
all 5191
imp 5192 89
* 51 137
s 5194
= 7 5195
imp 5196 89
all 5197
imp 5198 89
* 1 5195
+ 5200 5
= 229 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5199 5206
imp 5207 89
imp 5208 4664
imp 5193 5209
spec 5022 0 1912
spec 5210 51 5211
spec 394 229 1912
mp 5189 5212 5213
mp 5185 5214 1912
mp 967 1912 5215
= 5 226
imp 5217 89
* 987 229
s 5219
= 1683 5220
imp 5221 89
all 5222
imp 5223 89
* 1 5220
+ 5225 1681
= 228 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5224 5231
imp 5232 89
+ 987 1
= 5234 2117
imp 5235 89
all 5236
imp 5237 89
+ 4323 1
= 5239 2205
imp 5240 89
all 5241
imp 5242 89
* 4323 228
s 5244
= 7 5245
imp 5246 89
all 5247
imp 5248 89
* 1 5245
+ 5250 5
= 226 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5249 5256
imp 5257 89
* 4323 137
s 5259
= 7 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 5
= 229 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
imp 5258 5273
imp 5243 5274
* 1 1367
imp 1376 5019
imp 5103 5277
all 5278
spec 5279 6 1912
spec 5275 5276 5280
= 5239 6
imp 5282 89
all 5283
imp 5284 89
imp 712 5285
spec 185 6 1912
spec 5286 226 5287
mp 1761 5288 1912
mp 5238 5281 5289
= 313 1400
imp 5291 89
all 5292
imp 5293 89
* 312 228
s 5295
= 7 5296
imp 5297 89
all 5298
imp 5299 89
* 1 5296
+ 5301 5
= 226 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5300 5307
imp 5308 89
= 2012 5245
imp 5310 89
all 5311
imp 5312 89
+ 5250 2010
= 226 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5313 5319
imp 5320 89
imp 5309 5321
imp 5294 5322
* 987 226
s 5324
= 2100 5325
imp 5326 89
all 5327
imp 5328 89
* 1 5325
+ 5330 2098
= 1367 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5329 5336
imp 5337 89
imp 1376 5338
imp 2096 5339
all 5340
spec 5341 5 1912
spec 5323 1 5342
mp 1761 5343 1912
all 5279
s 2097
= 179 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 1410
all 5351
all 5352
= 313 2205
imp 5354 89
all 5355
imp 5356 89
imp 1302 5309
imp 5357 5358
imp 5353 5359
s 2185
= 179 5361
imp 5362 89
all 5363
imp 5364 89
* 178 1400
s 5366
= 7 5367
imp 5368 89
all 5369
imp 5370 89
* 1 5367
+ 5372 5
= 2009 5373
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 5371 5378
imp 5379 89
imp 5380 1376
imp 5365 5381
all 5382
all 5383
imp 5019 1376
imp 5103 5385
imp 5384 5386
all 5387
* 178 2009
s 5389
= 7 5390
imp 5391 89
all 5392
imp 5393 89
* 1 5390
+ 5395 5
= 2097 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
imp 5403 1409
imp 911 5404
all 5405
all 5406
imp 1231 1409
imp 1417 5408
imp 5407 5409
all 5410
all 5411
* 178 2097
s 5413
= 7 5414
imp 5415 89
all 5416
imp 5417 89
* 1 5414
+ 5419 5
= 2185 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 5418 5425
imp 5426 89
= 2009 1224
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 1222 5432
imp 5433 89
imp 5427 5434
imp 911 5435
all 5436
all 5437
= 1367 1321
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 1319 5443
imp 5444 89
imp 5445 5380
imp 1417 5446
imp 5438 5447
all 5448
all 5449
all 5450
* 178 2185
s 5452
= 7 5453
imp 5454 89
all 5455
imp 5456 89
* 1 5453
+ 5458 5
= 2252 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5457 5464
imp 5465 89
imp 5466 1231
imp 911 5467
all 5468
all 5469
imp 1424 5403
imp 1417 5471
imp 5470 5472
all 5473
all 5474
all 5475
all 5476
= 2686 1402
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 1399 5482
imp 5483 89
imp 5484 1231
imp 911 5485
all 5486
all 5487
= 2185 1224
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 1222 5493
imp 5494 89
imp 1424 5495
imp 1417 5496
imp 5488 5497
all 5498
all 5499
all 5500
all 5501
all 5502
spec 1433 229 1912
spec 5503 137 5504
spec 5477 122 5505
spec 5451 17 5506
spec 5412 2030 5507
spec 5388 5 5508
spec 5360 1 5509
mp 5345 5510 1912
mp 3879 5511 1912
mp 986 5512 1912
mp 5019 5344 5513
mp 5233 5290 5514
intro 5515
= 25 1367
imp 5517 89
all 5518
imp 5519 89
imp 479 712
imp 131 5521
spec 220 5 1912
spec 5522 226 5523
= 313 6
imp 5525 89
all 5526
imp 5527 89
imp 5528 131
spec 1029 5 1912
spec 5529 226 5530
mp 3879 5531 1912
mp 5520 5524 5532
mp 5218 5533 1912
mp 1761 5516 5534
mp 1695 1912 5535
intro 5536
* 17 2009
s 5538
+ 5539 1
s 6
* 5541 137
s 5542
= 5540 5543
imp 5544 89
all 5545
imp 5546 89
* 1 5543
+ 5548 5538
= 229 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5547 5554
imp 5555 89
subst 2486 5 226 1912 2494
s 2205
* 5558 137
s 5559
= 2012 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 2010
= 229 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
* 2117 122
s 5574
= 7 5575
imp 5576 89
all 5577
imp 5578 89
* 1 5575
+ 5580 5
= 137 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
+ 2030 1
= 5589 5575
imp 5590 89
all 5591
imp 5592 89
+ 5580 226
= 137 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5593 5599
imp 5600 89
+ 2117 1
* 2205 137
s 5603
= 5602 5604
imp 5605 89
all 5606
imp 5607 89
* 1 5604
+ 5609 1367
= 229 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5608 5615
imp 5616 89
= 7 5604
imp 5618 89
all 5619
imp 5620 89
+ 5609 5
= 229 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5621 5627
imp 5628 89
= 226 1
imp 5629 5630
imp 5617 5631
* 5099 229
s 5633
= 179 5634
imp 5635 89
all 5636
imp 5637 89
* 1 5634
+ 5639 17
= 228 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5638 5645
imp 5646 89
= 7 5634
imp 5648 89
all 5649
imp 5650 89
+ 5639 5
= 228 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5651 5657
imp 5658 89
imp 5659 114
imp 5647 5660
all 5661
= 179 5296
imp 5663 89
all 5664
imp 5665 89
+ 5301 17
= 226 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5666 5672
imp 5673 89
imp 5309 114
imp 5674 5675
all 5676
all 5677
= 1367 1175
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 1173 5683
imp 5684 89
= 1367 1295
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 1294 5690
imp 5691 89
imp 5692 114
imp 5685 5693
all 5694
all 5695
all 5696
spec 1308 122 1912
spec 5697 17 5698
spec 5678 226 5699
spec 5662 228 5700
spec 5632 1 5701
* 2117 229
s 5703
= 5589 5704
imp 5705 89
all 5706
imp 5707 89
* 1 5704
+ 5709 226
= 228 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 5708 5715
imp 5716 89
= 5602 2117
imp 5718 89
all 5719
imp 5720 89
+ 2205 1
= 5722 2205
imp 5723 89
all 5724
imp 5725 89
* 2205 228
s 5727
= 7 5728
imp 5729 89
all 5730
imp 5731 89
* 1 5728
+ 5733 5
= 226 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5732 5739
imp 5740 89
imp 5741 5629
imp 5726 5742
spec 5279 226 1912
spec 5743 228 5744
spec 102 2030 1912
mp 5721 5745 5746
mp 5717 5747 1912
mp 5601 5702 5748
= 179 1139
imp 5750 89
all 5751
imp 5752 89
* 1 1139
+ 5754 17
= 229 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
subst 5762 5 226 1912 1912
mp 5588 5749 5763
subst 5573 228 1 5764 1912
subst 5556 226 5 5557 5765
mp 1695 1912 5766
intro 5767
mp 5218 5537 5768
intro 5769
dne 5770
intro 5771
intro 5772
gen 5773
gen 5774
mp 3882 1912 5775
mp 4994 5776 1912
intro 5777
mp 4997 5216 5778
intro 5779
mp 5000 5173 5780
intro 5781
mp 5171 5172 5782
intro 5783
intro 5784
mp 5023 1912 1912
intro 5786
intro 5787
mp 5025 1912 5788
intro 5789
dne 5790
mp 5023 5785 5791
intro 5792
mp 4994 1912 1912
intro 5794
intro 5795
mp 5025 1912 5796
intro 5797
dne 5798
mp 4994 5793 5799
intro 5800
mp 5026 5801 1912
mp 5137 1912 5802
intro 5803
gen 5804
mp 5028 1912 5805
intro 5806
dne 5807
mp 5098 1912 5808
intro 5809
gen 5810
mp 5031 5071 5811
intro 5812
dne 5813
intro 5814
mp 1356 1912 1912
intro 5816
intro 5817
mp 1455 1912 5818
intro 5819
dne 5820
mp 1356 5815 5821
intro 5822
mp 1453 1912 1912
intro 5824
intro 5825
mp 1455 1912 5826
intro 5827
dne 5828
mp 1453 5823 5829
intro 5830
mp 1456 1912 1912
intro 5832
intro 5833
mp 1458 1912 5834
intro 5835
dne 5836
mp 1456 5831 5837
intro 5838
mp 1458 1912 4614
intro 5840
dne 5841
mp 967 5839 5842
intro 5843
mp 1459 5844 1912
mp 5006 1912 5845
intro 5846
gen 5847
mp 1461 1912 5848
intro 5849
dne 5850
mp 4979 1912 5851
intro 5852
gen 5853
mp 1464 1912 5854
intro 5855
dne 5856
intro 5857
gen 5858
gen 5859
gen 5860
mp 1508 4952 5861
intro 5862
* 312 226
s 5864
= 7 5865
imp 5866 89
all 5867
imp 5868 89
* 1 5865
+ 5870 5
= 1367 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5869 5876
imp 5877 89
imp 5878 89
all 5879
imp 1409 89
all 5881
imp 5882 89
= 2009 979
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 977 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
all 5893
spec 1074 228 1912
spec 5894 229 5895
spec 5883 5 5896
= 179 5865
imp 5898 89
all 5899
imp 5900 89
+ 5870 17
= 1367 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 5901 5907
imp 5908 89
* 435 1367
s 5910
= 7 5911
imp 5912 89
all 5913
imp 5914 89
* 1 5911
+ 5916 5
= 1400 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5915 5922
imp 5923 89
* 435 228
s 5925
= 179 5926
imp 5927 89
all 5928
imp 5929 89
* 1 5926
+ 5931 17
= 226 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5930 5937
imp 5938 89
= 7 5926
imp 5940 89
all 5941
imp 5942 89
+ 5931 5
= 226 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5943 5949
imp 5950 89
imp 5951 114
imp 5939 5952
* 437 226
s 5954
= 179 5955
imp 5956 89
all 5957
imp 5958 89
* 1 5955
+ 5960 17
= 1367 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5959 5966
imp 5967 89
= 7 5955
imp 5969 89
all 5970
imp 5971 89
+ 5960 5
= 1367 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5972 5978
imp 5979 89
imp 5980 114
imp 5968 5981
all 5982
* 312 1367
s 5984
= 179 5985
imp 5986 89
all 5987
imp 5988 89
* 1 5985
+ 5990 17
= 1400 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5989 5996
imp 5997 89
= 7 5985
imp 5999 89
all 6000
imp 6001 89
+ 5990 5
= 1400 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
imp 6010 114
imp 5998 6011
all 6012
all 6013
= 2009 1175
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 1173 6019
imp 6020 89
= 2009 1295
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 1294 6026
imp 6027 89
imp 6028 114
imp 6021 6029
all 6030
all 6031
all 6032
spec 1308 229 1912
spec 6033 137 6034
spec 6014 17 6035
spec 5983 1 6036
spec 5953 5 6037
= 313 137
imp 6039 89
all 6040
imp 6041 89
= 436 229
imp 6043 89
all 6044
imp 6045 89
imp 5924 5951
imp 6046 6047
imp 1360 5381
all 6049
spec 6050 17 1912
spec 6048 1 6051
mp 6042 6052 1912
mp 5878 6053 1912
mp 4322 6038 6054
mp 4502 6055 1912
subst 5924 1 5 6056 1912
mp 5909 1912 6057
intro 6058
gen 6059
mp 5880 5897 6060
intro 6061
dne 6062
intro 6063
intro 6064
intro 6065
gen 6066
gen 6067
gen 6068
gen 6069
gen 6070
gen 6071
gen 6072
mp 1434 5863 6073
intro 6074
imp 1099 862
imp 388 6076
all 6077
+ 229 17
+ 6079 1
= 6080 5
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6078 6085
imp 6086 89
imp 6087 89
imp 388 6088
imp 6089 89
imp 6090 89
all 6091
+ 228 122
+ 6093 1
= 6094 5
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 1044 6099
imp 6100 89
imp 6101 89
imp 388 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
spec 1054 123 1912
spec 6107 5 6108
imp 1409 986
imp 1592 6110
all 6111
all 6112
imp 6113 89
imp 1662 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 1376 1328
imp 1360 6123
all 6124
all 6125
imp 6126 89
all 6127
= 8 229
imp 6129 89
all 6130
imp 6131 89
imp 6132 862
imp 388 6133
all 6134
= 2088 5
imp 6136 89
all 6137
imp 6138 89
imp 1409 1328
imp 1592 6140
all 6141
all 6142
imp 6143 89
all 6144
imp 6145 89
imp 6139 6146
imp 6135 6147
imp 388 6148
= 2176 5
imp 6150 89
all 6151
imp 6152 89
imp 5380 1328
imp 911 6154
all 6155
all 6156
imp 6157 89
all 6158
imp 6159 89
imp 6153 6160
imp 1044 6161
imp 388 6162
all 6163
= 2097 1224
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 1222 6169
imp 6170 89
imp 6171 1328
imp 911 6172
all 6173
all 6174
imp 6175 89
all 6176
imp 6177 89
imp 4373 6178
imp 1044 6179
imp 388 6180
all 6181
all 6182
spec 1341 137 1912
spec 6183 122 6184
spec 6164 17 6185
spec 6149 1 6186
mp 388 6187 1912
mp 6078 6188 1912
= 750 6079
imp 6190 89
all 6191
imp 6192 89
= 2088 6093
imp 6194 89
all 6195
imp 6196 89
imp 6098 6139
imp 6197 6198
= 2176 17
imp 6200 89
all 6201
imp 6202 89
imp 118 6153
imp 6203 6204
all 6205
spec 135 137 1912
spec 6206 3551 6207
spec 6199 1 6208
= 3551 3551
spec 6191 5 1912
refl 3551
law 6212
mp 6210 6211 6213
intro 6214
mp 6193 6209 6215
mp 6084 6216 1912
mp 4798 6189 6217
= 2029 1766
imp 6219 89
all 6220
imp 6221 89
+ 1771 229
= 17 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6222 6228
imp 6229 89
imp 5380 986
imp 1761 6231
all 6232
all 6233
imp 6234 89
imp 6230 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
* 437 122
s 6244
= 436 6245
imp 6246 89
all 6247
imp 6248 89
* 1 6245
+ 6250 137
= 5 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6249 6256
imp 6257 89
= 137 5012
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 5010 6263
imp 6264 89
= 122 5012
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 5010 6270
imp 6271 89
imp 6265 6272
imp 1592 6273
all 6274
all 6275
imp 6276 89
imp 6258 6277
imp 6278 89
imp 6279 89
all 6280
imp 6132 850
imp 388 6282
all 6283
= 8 228
imp 6285 89
all 6286
imp 6287 89
imp 6288 854
imp 388 6289
all 6290
* 1466 137
s 6292
= 179 6293
imp 6294 89
all 6295
imp 6296 89
* 1 6293
+ 6298 17
= 5 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6297 6304
imp 6305 89
= 229 1224
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 1222 6311
imp 6312 89
imp 6313 1238
imp 1761 6314
all 6315
all 6316
imp 6317 89
imp 6306 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 1041 6323
imp 6291 6324
imp 1206 6325
imp 1041 858
imp 388 6327
all 6328
= 5 4495
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 4494 6334
imp 6335 89
= 228 1369
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 1366 6341
imp 6342 89
= 122 1369
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 1366 6348
imp 6349 89
imp 6343 6350
imp 911 6351
all 6352
all 6353
imp 6354 89
imp 6336 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 1099 6360
imp 6329 6361
imp 1095 6362
all 6363
spec 1254 1 1912
spec 1253 5 6365
spec 6364 122 6366
spec 6326 17 6367
mp 584 6368 1912
mp 6284 6369 1912
= 6094 17
imp 6371 89
all 6372
imp 6373 89
= 123 6093
imp 6375 89
all 6376
imp 6377 89
= 138 227
imp 6379 89
all 6380
imp 6381 89
+ 227 1
= 6383 5
imp 6384 89
all 6385
imp 6386 89
imp 6387 1313
imp 6382 6388
spec 4801 6079 4802
spec 6389 5 6390
+ 17 229
= 6392 6079
spec 6376 229 1912
spec 3499 229 3500
mp 6393 6394 6395
intro 6396
mp 6378 6391 6397
mp 6374 6398 1912
mp 127 6370 6399
= 2863 2032
imp 6401 89
all 6402
imp 6403 89
+ 2037 228
= 17 6405
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
imp 6404 6410
imp 6411 89
imp 5403 986
imp 2008 6413
all 6414
all 6415
imp 6416 89
imp 6412 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
spec 6423 1 1912
imp 1409 6272
imp 1592 6427
all 6428
all 6429
imp 6430 89
imp 6258 6431
imp 6432 89
spec 6238 17 1912
mp 6258 1912 1912
= 229 5302
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 5300 6440
imp 6441 89
= 137 5302
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 5300 6447
imp 6448 89
imp 6442 6449
imp 4368 6450
= 229 1369
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 1366 6456
imp 6457 89
imp 6343 6458
imp 2008 6459
all 6460
spec 6461 5 1912
spec 6451 1 6462
mp 1592 6463 1912
* 312 1400
s 6465
= 7 6466
imp 6467 89
all 6468
imp 6469 89
* 1 6466
+ 6471 5
= 2009 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6470 6477
imp 6478 89
imp 6479 6442
imp 4368 6480
imp 5403 6343
imp 2008 6482
all 6483
spec 6484 5 1912
spec 6481 1 6485
mp 1592 6486 1912
mp 1409 6487 1912
mp 6265 6464 6488
intro 6489
intro 6490
gen 6491
gen 6492
mp 6430 6435 6493
intro 6494
mp 6433 6434 6495
intro 6496
mp 6240 6426 6497
intro 6498
intro 6499
mp 6276 1912 1912
intro 6501
intro 6502
mp 6278 1912 6503
intro 6504
dne 6505
mp 6276 6500 6506
intro 6507
intro 6435
intro 6509
mp 6278 1912 6510
intro 6511
dne 6512
mp 6258 6508 6513
intro 6514
mp 6279 6515 1912
mp 6425 1912 6516
intro 6517
gen 6518
mp 6281 6400 6519
intro 6520
dne 6521
mp 6243 1912 6522
intro 6523
gen 6524
mp 6128 6218 6525
intro 6526
dne 6527
intro 6528
mp 6084 1912 1912
intro 6530
intro 6531
mp 6086 1912 6532
intro 6533
dne 6534
mp 6084 6529 6535
intro 6536
mp 6078 1912 1912
intro 6538
intro 6539
mp 6086 1912 6540
intro 6541
dne 6542
mp 6078 6537 6543
intro 6544
mp 6087 1912 1912
intro 6546
intro 6547
mp 6089 1912 6548
intro 6549
dne 6550
mp 6087 6545 6551
intro 6552
mp 388 1912 1912
intro 6554
intro 6555
mp 6089 1912 6556
intro 6557
dne 6558
mp 388 6553 6559
intro 6560
mp 6090 6561 1912
mp 6122 1912 6562
intro 6563
gen 6564
mp 6092 6109 6565
intro 6566
dne 6567
gen 6568
gen 6569
gen 6570
gen 6571
mp 1393 6075 6572
intro 6573
imp 1376 6272
imp 354 6575
all 6576
all 6577
imp 6578 89
all 6579
imp 6580 89
imp 1041 6581
all 6582
= 25 17
imp 6584 89
all 6585
imp 6586 89
spec 6582 5 1912
spec 102 5 1912
mp 6587 6588 6589
intro 6590
= 179 435
imp 6592 89
all 6593
imp 6594 89
imp 6595 6575
all 6596
all 6597
imp 6598 89
all 6599
imp 6600 89
imp 294 6601
imp 6582 6602
all 6603
= 2 17
imp 6605 89
all 6606
imp 6607 89
imp 971 1329
all 6609
all 6610
imp 6611 89
all 6612
imp 6613 89
imp 6608 6614
ind 6582
= 0 979
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 977 6621
imp 6622 89
imp 5019 6623
imp 971 6624
all 6625
all 6626
spec 6612 0 1912
= 179 17
imp 6629 89
all 6630
imp 6631 89
spec 191 5 1912
= 313 0
imp 6634 89
all 6635
imp 6636 89
imp 107 712
imp 6637 6638
spec 4382 0 4383
spec 6639 5 6640
mp 971 6641 1912
spec 107 5 1912
mp 6608 6642 6643
mp 6632 6633 6644
intro 6645
dne 6646
intro 6647
intro 6648
gen 6649
gen 6650
mp 6627 6628 6651
intro 6652
intro 6653
mp 6615 6616 6654
mp 1041 1912 1912
= 179 437
imp 6657 89
all 6658
imp 6659 89
imp 1409 1238
imp 6660 6661
all 6662
all 6663
imp 6664 89
all 6665
imp 6666 89
imp 5309 89
all 6668
imp 1376 89
all 6670
imp 6671 89
= 1400 979
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 977 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
all 6682
spec 1074 229 1912
spec 6683 137 6684
spec 6672 5 6685
imp 5380 6350
imp 1470 6687
all 6688
all 6689
imp 6690 89
all 6691
imp 6692 89
* 435 229
s 6694
= 179 6695
imp 6696 89
all 6697
imp 6698 89
* 1 6695
+ 6700 17
= 5 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6699 6706
imp 6707 89
imp 6458 6350
imp 1360 6709
all 6710
all 6711
imp 6712 89
imp 6708 6713
imp 6714 89
imp 6715 89
all 6716
imp 6132 917
imp 388 6718
all 6719
* 437 228
s 6721
= 179 6722
imp 6723 89
all 6724
imp 6725 89
* 1 6722
+ 6727 17
= 5 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 6726 6733
imp 6734 89
= 228 1402
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 1399 6740
imp 6741 89
= 122 1402
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 1399 6747
imp 6748 89
imp 6742 6749
imp 1592 6750
all 6751
all 6752
imp 6753 89
imp 6735 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6132 6759
imp 6720 6760
imp 749 6761
= 384 228
imp 6763 89
all 6764
imp 6765 89
= 59 226
imp 6767 89
all 6768
imp 6769 89
imp 1041 6770
imp 388 6771
all 6772
= 5 5902
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 5901 6778
imp 6779 89
= 226 5373
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 5371 6785
imp 6786 89
= 122 5373
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 5371 6792
imp 6793 89
imp 6787 6794
imp 911 6795
all 6796
all 6797
imp 6798 89
imp 6780 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6288 6804
imp 6773 6805
imp 6766 6806
all 6807
= 1367 1224
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 1222 6813
imp 6814 89
imp 6815 1238
imp 911 6816
all 6817
all 6818
imp 6819 89
imp 1216 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 1041 6825
imp 1209 6826
imp 1206 6827
all 6828
all 6829
spec 1254 5 1912
spec 6830 122 6831
spec 6808 17 6832
spec 6762 1 6833
mp 1095 6834 1912
= 8 226
imp 6836 89
all 6837
imp 6838 89
imp 6839 917
imp 388 6840
spec 6841 1 1912
mp 388 6842 1912
= 138 228
imp 6844 89
all 6845
imp 6846 89
= 25 229
imp 6848 89
all 6849
imp 6850 89
imp 4798 118
imp 6851 6852
spec 135 1 1912
spec 134 122 6854
spec 6853 229 6855
mp 1099 6856 1912
mp 6847 6857 1912
mp 6288 6843 6858
intro 6859
intro 6860
gen 6861
mp 1102 6835 6862
= 2176 137
imp 6864 89
all 6865
imp 6866 89
imp 4373 118
imp 5520 6868
spec 134 228 6854
spec 6869 122 6870
* 435 226
s 6872
= 7 6873
imp 6874 89
all 6875
imp 6876 89
* 1 6873
+ 6878 5
= 1367 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6877 6884
imp 6885 89
= 8 1367
imp 6887 89
all 6888
imp 6889 89
imp 6886 6890
= 8 1400
imp 6892 89
all 6893
imp 6894 89
imp 1409 6895
all 6896
= 8 2009
imp 6898 89
all 6899
imp 6900 89
imp 5890 6901
all 6902
all 6903
spec 1259 228 1912
spec 6904 229 6905
spec 6897 17 6906
spec 6891 1 6907
mp 5309 6908 1912
mp 6839 6871 6909
mp 6867 6910 1912
mp 1099 6863 6911
imp 5403 6749
imp 2392 6913
all 6914
all 6915
imp 6916 89
all 6917
imp 6918 89
spec 6917 1 1912
= 5 229
imp 6921 89
= 313 226
imp 6923 89
all 6924
imp 6925 89
= 228 6003
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6002 6931
imp 6932 89
= 137 6003
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6002 6938
imp 6939 89
imp 6933 6940
imp 6926 6941
= 229 5373
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 5371 6947
imp 6948 89
imp 6787 6949
imp 1761 6950
all 6951
spec 6952 5 1912
spec 6942 1 6953
mp 1360 6954 1912
* 312 2009
s 6956
= 7 6957
imp 6958 89
all 6959
imp 6960 89
* 1 6957
+ 6962 5
= 2097 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6961 6968
imp 6969 89
imp 6970 6933
imp 6926 6971
imp 5427 6787
imp 1761 6973
all 6974
spec 6975 5 1912
spec 6972 1 6976
mp 1360 6977 1912
mp 5380 6978 1912
mp 6458 6955 6979
intro 6980
= 25 228
imp 6982 89
all 6983
imp 6984 89
spec 5522 229 5523
spec 5529 229 5530
mp 1470 6987 1912
mp 6985 6986 6988
mp 6922 6989 1912
mp 1360 6981 6990
mp 6350 1912 6991
intro 6992
* 6 1367
s 6994
= 179 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 17
= 137 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
subst 2486 5 229 1912 2494
* 1466 1400
s 7010
= 7 7011
imp 7012 89
all 7013
imp 7014 89
* 1 7011
+ 7016 5
= 2009 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7015 7022
imp 7023 89
* 2030 1367
s 7025
= 7 7026
imp 7027 89
all 7028
imp 7029 89
* 1 7026
+ 7031 5
= 137 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 7030 7037
imp 7038 89
= 436 7011
imp 7040 89
all 7041
imp 7042 89
+ 7016 137
= 2009 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7043 7049
imp 7050 89
* 2030 2009
s 7052
= 2029 7053
imp 7054 89
all 7055
imp 7056 89
* 1 7053
+ 7058 229
= 2097 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7057 7064
imp 7065 89
= 7 7053
imp 7067 89
all 7068
imp 7069 89
+ 7058 5
= 2097 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7070 7076
imp 7077 89
imp 7078 4052
imp 7066 7079
* 2117 2097
s 7081
= 179 7082
imp 7083 89
all 7084
imp 7085 89
* 1 7082
+ 7087 17
= 2185 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7086 7093
imp 7094 89
= 7 7082
imp 7096 89
all 7097
imp 7098 89
+ 7087 5
= 2185 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7099 7105
imp 7106 89
imp 7107 114
imp 7095 7108
all 7109
* 312 2185
s 7111
= 179 7112
imp 7113 89
all 7114
imp 7115 89
* 1 7112
+ 7117 17
= 2252 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7116 7123
imp 7124 89
= 7 7112
imp 7126 89
all 7127
imp 7128 89
+ 7117 5
= 2252 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7129 7135
imp 7136 89
imp 7137 114
imp 7125 7138
all 7139
all 7140
= 2686 1175
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 1173 7146
imp 7147 89
= 2686 1295
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 1294 7153
imp 7154 89
imp 7155 114
imp 7148 7156
all 7157
all 7158
all 7159
spec 1308 1400 1912
spec 7160 1367 7161
spec 7141 229 7162
spec 7110 122 7163
spec 7080 1 7164
mp 7051 7165 1912
mp 7024 7166 1912
subst 7039 122 1 7167 1912
intro 7168
* 6 2009
s 7170
= 179 7171
imp 7172 89
all 7173
imp 7174 89
* 1 7171
+ 7176 17
= 2097 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7175 7182
imp 7183 89
= 1 228
refl 229
law 7186
subst 7185 229 5 7009 7187
subst 7184 5 229 7188 1912
mp 7024 7169 7189
subst 7008 229 5 7009 7190
mp 6350 1912 7191
intro 7192
mp 6922 6993 7193
intro 7194
dne 7195
intro 7196
intro 7197
gen 7198
gen 7199
mp 6690 6920 7200
intro 7201
intro 7202
mp 6712 1912 1912
intro 7204
intro 7205
mp 6714 1912 7206
intro 7207
dne 7208
mp 6712 7203 7209
intro 7210
mp 6708 1912 1912
intro 7212
intro 7213
mp 6714 1912 7214
intro 7215
dne 7216
mp 6708 7211 7217
intro 7218
mp 6715 7219 1912
mp 6919 1912 7220
intro 7221
gen 7222
mp 6717 6912 7223
intro 7224
dne 7225
mp 6693 1912 7226
intro 7227
gen 7228
mp 6669 6686 7229
intro 7230
dne 7231
mp 6667 1912 7232
intro 7233
gen 7234
mp 6580 6656 7235
intro 7236
dne 7237
intro 7238
= 25 178
imp 7240 89
all 7241
imp 7242 89
imp 196 118
imp 7243 7244
spec 134 203 6854
spec 7245 17 7246
spec 112 1 1912
mp 112 7247 7248
mp 294 7249 1912
mp 1041 7239 7250
intro 7251
intro 7252
gen 7253
mp 6604 6655 7254
mp 6583 6591 7255
intro 7256
intro 7257
intro 7258
gen 7259
gen 7260
gen 7261
gen 7262
mp 1342 6574 7263
intro 7264
+ 1183 5
= 7266 229
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 1294 7271
imp 7272 89
+ 1183 17
= 7274 229
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 1173 7279
imp 7280 89
= 313 6695
imp 7282 89
all 7283
imp 7284 89
* 6695 1
+ 7286 122
= 7287 228
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7285 7292
imp 7293 89
= 7 6695
imp 7295 89
all 7296
imp 7297 89
+ 7286 5
= 7299 228
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7298 7304
imp 7305 89
imp 7306 478
imp 7294 7307
* 6722 1
+ 7309 17
= 7310 226
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 6726 7315
imp 7316 89
= 7 6722
imp 7318 89
all 7319
imp 7320 89
+ 7309 5
= 7322 226
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 7321 7327
imp 7328 89
imp 7329 114
imp 7317 7330
all 7331
= 1265 1367
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 1264 7337
imp 7338 89
= 401 1367
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 399 7344
imp 7345 89
imp 7346 114
imp 7339 7347
all 7348
all 7349
spec 1284 137 1912
spec 7350 972 7351
spec 7332 5 7352
spec 7308 1 7353
+ 6700 5
= 228 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7298 7360
imp 7361 89
imp 7362 7306
* 1218 1
+ 7364 5
= 7365 226
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 1222 7370
imp 7371 89
imp 1231 7372
all 7373
= 1367 979
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 977 7379
imp 7380 89
= 1057 1367
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 977 7386
imp 7387 89
imp 7381 7388
all 7389
all 7390
spec 1289 137 1912
spec 7391 122 7392
spec 7374 17 7393
spec 7363 5 7394
mp 1182 7395 1912
mp 7281 7354 7396
spec 7363 1 7394
mp 1302 7398 1912
mp 7273 7397 7399
intro 7400
intro 7401
gen 7402
gen 7403
gen 7404
gen 7405
gen 7406
mp 1309 7265 7407
intro 7408
mp 977 1912 1912
intro 7410
intro 7411
mp 985 1912 7412
intro 7413
dne 7414
mp 977 1912 7415
mp 983 1912 1912
intro 7417
intro 7418
mp 985 1912 7419
intro 7420
dne 7421
spec 7276 1 1912
* 1142 5
+ 7424 17
= 7425 1
= 1 229
refl 137
law 7428
subst 7427 137 979 1912 7429
= 7425 42
= 1183 1174
spec 66 973 1912
spec 7432 1 7433
refl 1057
law 7435
subst 7431 1056 978 7434 7436
subst 7426 979 137 7430 7437
mp 1058 7423 7438
intro 7439
mp 7278 1912 7440
intro 7441
gen 7442
mp 982 7422 7443
intro 7444
dne 7445
mp 1061 7416 7446
intro 7447
intro 7448
gen 7449
gen 7450
gen 7451
gen 7452
mp 1290 7409 7453
intro 7454
imp 447 89
all 7456
+ 442 17
= 443 7458
+ 1 137
= 7460 3498
= 137 122
imp 7461 7462
= 3477 13
= 229 5
imp 7464 7465
all 7466
spec 46 122 1912
spec 7467 17 7468
spec 7463 442 7469
+ 4179 137
= 7471 1
= 228 1
* 437 1
+ 7474 122
+ 4179 122
= 7475 7476
imp 1041 478
imp 131 7478
spec 224 5 1912
spec 7479 1 7480
= 313 437
imp 7482 89
all 7483
imp 7484 89
= 436 1466
imp 7486 89
all 7487
imp 7488 89
+ 1612 122
= 7490 228
+ 7474 137
= 7492 228
imp 7493 214
imp 7491 7494
imp 7489 7495
= 2029 2030
imp 7497 89
all 7498
imp 7499 89
+ 1765 137
= 7501 226
* 1466 1
+ 7503 229
= 7504 226
imp 7505 214
imp 7502 7506
imp 7500 7507
all 7508
= 2863 2117
imp 7510 89
all 7511
imp 7512 89
+ 2031 229
= 7514 1367
* 2030 1
+ 7516 17
= 7517 1367
imp 7518 214
imp 7515 7519
imp 7513 7520
all 7521
all 7522
= 436 2205
imp 7524 89
all 7525
imp 7526 89
+ 2118 122
= 7528 1400
* 2117 1
+ 7530 17
= 7531 1400
imp 7532 214
imp 7529 7533
imp 7527 7534
all 7535
all 7536
all 7537
= 443 2009
= 446 2009
imp 7540 214
imp 7539 7541
imp 441 7542
all 7543
all 7544
all 7545
all 7546
spec 455 229 1912
spec 7547 137 7548
spec 7538 17 7549
spec 7523 122 7550
spec 7509 1 7551
spec 7496 5 7552
mp 7485 7553 1912
mp 447 7554 1912
mp 444 7555 1912
mp 118 7481 7556
= 2029 1466
imp 7558 89
all 7559
imp 7560 89
= 7471 228
= 7475 228
imp 7563 1041
imp 7562 7564
imp 7561 7565
= 2863 2030
imp 7567 89
all 7568
imp 7569 89
+ 1765 229
= 7571 226
+ 7503 137
= 7573 226
imp 7574 214
imp 7572 7575
imp 7570 7576
all 7577
= 5589 2117
imp 7579 89
all 7580
imp 7581 89
+ 2031 228
= 7583 1367
imp 7584 7519
imp 7582 7585
all 7586
all 7587
spec 7538 122 7549
spec 7588 17 7589
spec 7578 5 7590
spec 7566 1 7591
mp 441 7592 1912
mp 444 7593 1912
mp 447 7594 1912
mp 214 7557 7595
subst 2486 5 1 7596 2494
subst 2340 1 5 7597 2342
refl 7458
law 7599
subst 7477 5 1 7598 7600
= 1 7490
refl 446
law 7603
subst 7602 446 229 1912 7604
subst 7473 446 7458 7601 7605
subst 7472 229 7458 7606 1912
mp 7459 7470 7607
mp 630 1912 7608
intro 7609
gen 7610
mp 7457 1912 7611
intro 7612
dne 7613
mp 37 1912 7614
intro 7615
gen 7616
mp 1268 1912 7617
intro 7618
dne 7619
intro 7620
mp 1276 1912 1912
intro 7622
intro 7623
mp 1278 1912 7624
intro 7625
dne 7626
mp 1276 7621 7627
intro 7628
mp 399 1912 1912
intro 7630
intro 7631
mp 1278 1912 7632
intro 7633
dne 7634
mp 399 7629 7635
intro 7636
mp 1279 7637 1912
intro 7638
mp 1269 1912 1912
intro 7640
intro 7641
mp 1271 1912 7642
intro 7643
dne 7644
mp 1269 7639 7645
intro 7646
mp 1264 1912 1912
intro 7648
intro 7649
mp 1271 1912 7650
intro 7651
dne 7652
mp 1264 7647 7653
intro 7654
mp 1272 7655 1912
intro 7656
intro 7657
gen 7658
gen 7659
gen 7660
gen 7661
mp 1285 7455 7662
intro 7663
+ 5 978
= 7665 137
spec 6849 978 1912
* 5 1142
+ 17 7668
= 7669 1
= 25 42
spec 15 5 1912
spec 7671 978 7672
subst 7670 979 137 7430 7673
mp 7666 7667 7674
intro 7675
mp 6851 1912 7676
intro 7677
gen 7678
mp 982 7422 7679
intro 7680
dne 7681
intro 7682
gen 7683
gen 7684
gen 7685
gen 7686
mp 1260 7664 7687
intro 7688
* 6 229
s 7690
* 7691 1
* 6695 17
s 7693
= 7692 7694
imp 7695 89
all 7696
imp 7697 89
imp 335 7698
all 7699
imp 7700 89
all 7701
imp 214 858
imp 388 7703
all 7704
* 6 228
s 7706
* 7707 1
* 5296 17
s 7709
= 7708 7710
imp 7711 89
all 7712
imp 7713 89
imp 294 7714
all 7715
imp 7716 89
all 7717
imp 7718 89
imp 7705 7719
imp 1095 7720
spec 1156 17 1912
spec 7721 5 7722
mp 1206 7723 1912
mp 1209 7724 1912
+ 6700 122
= 5 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7285 7731
imp 7732 89
imp 1376 6350
imp 1360 7734
all 7735
all 7736
imp 7737 89
imp 7733 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
s 7424
* 1141 229
+ 7745 17
* 7744 7746
+ 229 7747
= 7748 1175
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 1173 7753
imp 7754 89
* 6722 122
s 7756
* 6721 226
+ 7758 137
* 7757 7759
+ 226 7760
= 7761 1224
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 1222 7766
imp 7767 89
imp 1231 7768
imp 911 7769
all 7770
all 7771
imp 7772 89
imp 7755 7773
imp 7774 89
s 1056
* 972 137
+ 7777 5
* 7776 7778
+ 137 7779
spec 7741 7780 1912
= 25 1141
imp 7782 89
all 7783
imp 7784 89
imp 131 5528
spec 185 5 1912
spec 7786 972 7787
= 138 1141
imp 7789 89
all 7790
imp 7791 89
= 25 137
imp 7793 89
all 7794
imp 7795 89
= 123 229
imp 7797 89
all 7798
imp 7799 89
imp 4798 131
imp 7800 7801
= 138 17
imp 7803 89
all 7804
imp 7805 89
imp 118 1313
imp 7806 7807
all 7808
spec 135 5 1912
spec 7809 122 7810
spec 7802 972 7811
mp 7796 7812 1912
+ 5194 1
= 7814 1141
imp 7815 89
all 7816
imp 7817 89
= 138 5194
imp 7819 89
all 7820
imp 7821 89
* 51 229
= 750 7823
imp 7824 89
all 7825
imp 7826 89
+ 7823 1
= 7828 5
imp 7829 89
all 7830
imp 7831 89
imp 7832 4798
imp 7827 7833
= 2088 17
imp 7835 89
all 7836
imp 7837 89
imp 118 6139
imp 7838 7839
all 7840
spec 135 122 1912
spec 7841 4668 7842
spec 7834 972 7843
= 122 4668
imp 4052 4798
spec 120 122 1912
spec 7846 4668 7847
= 1 5194
spec 56 122 1912
refl 4668
law 7851
subst 7849 4668 122 7850 7852
mp 7845 7848 7853
mp 7822 7844 7854
= 138 137
imp 7856 89
all 7857
imp 7858 89
= 384 312
imp 7860 89
all 7861
imp 7862 89
= 384 435
imp 7864 89
all 7865
imp 7866 89
= 7828 442
imp 7868 89
all 7869
imp 7870 89
imp 4798 7871
imp 7867 7872
= 384 437
imp 7874 89
all 7875
imp 7876 89
+ 4265 1
= 7878 1612
imp 7879 89
all 7880
imp 7881 89
imp 118 7882
imp 7877 7883
all 7884
= 7878 158
imp 7886 89
all 7887
imp 7888 89
imp 118 7889
imp 1206 7890
all 7891
all 7892
spec 167 51 1912
spec 7893 178 7894
spec 7885 122 7895
spec 7873 122 7896
spec 394 17 1912
mp 7863 7897 7898
spec 102 122 1912
mp 7859 7899 7900
mp 7818 7855 7901
mp 7792 7813 7902
mp 7785 7788 7903
mp 1173 1912 7904
* 1 7778
+ 7906 137
* 7907 973
+ 7908 5
= 7780 7909
spec 7750 7907 1912
s 1183
* 7912 7746
+ 229 7913
* 1 7746
+ 7915 229
* 7916 1142
+ 7917 17
= 7914 7918
s 7286
* 6694 228
+ 7921 5
* 7920 7922
+ 228 7923
* 1 7922
+ 7925 228
* 7926 6695
+ 7927 5
= 7924 7928
all 7929
s 7309
* 6721 17
+ 7932 5
* 7931 7933
+ 17 7934
* 1 7933
+ 7936 17
* 7937 6722
+ 7938 5
= 7935 7939
all 7940
all 7941
spec 1168 972 1912
spec 7942 137 7943
spec 7930 5 7944
spec 7919 1 7945
mp 7910 7911 7946
intro 7947
mp 7752 7905 7948
intro 7949
mp 7755 1912 7950
= 7364 7760
imp 7952 89
all 7953
imp 7954 89
* 5865 1
= 7956 5
imp 7957 89
all 7958
imp 7959 89
+ 1367 5
= 7961 5902
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 5901 7966
imp 7967 89
imp 7960 7968
imp 5909 7969
+ 7921 122
* 7694 7971
= 179 5911
imp 7973 89
all 7974
imp 7975 89
+ 5916 17
= 1400 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7976 7982
imp 7983 89
* 5911 1
= 7985 5
imp 7986 89
all 7987
imp 7988 89
+ 1400 5
= 7990 7977
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7976 7995
imp 7996 89
imp 7989 7997
imp 7984 7998
all 7999
= 179 6466
imp 8001 89
all 8002
imp 8003 89
+ 6471 17
= 2009 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8004 8010
imp 8011 89
* 6466 1
= 8013 5
imp 8014 89
all 8015
imp 8016 89
+ 2009 5
= 8018 8005
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8004 8023
imp 8024 89
imp 8017 8025
imp 8012 8026
all 8027
all 8028
= 2097 1175
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 1173 8034
imp 8035 89
+ 2097 5
= 8037 1175
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
imp 1173 8042
imp 8043 89
imp 1187 8044
imp 8036 8045
all 8046
all 8047
all 8048
spec 1201 228 1912
spec 8049 229 8050
spec 8029 5 8051
spec 8000 1 8052
spec 7970 7972 8053
mp 1231 8054 1912
= 7364 7757
imp 8056 89
all 8057
imp 8058 89
* 1466 226
s 8060
* 8061 137
s 8062
= 7956 8063
imp 8064 89
all 8065
imp 8066 89
* 8063 5
= 7956 8068
imp 8069 89
all 8070
imp 8071 89
imp 8067 8072
= 7985 17
imp 8074 89
all 8075
imp 8076 89
= 7985 69
imp 8078 89
all 8079
imp 8080 89
imp 8077 8081
all 8082
spec 1026 7691 1912
spec 8083 7694 8084
spec 8073 7971 8085
= 7 228
imp 8087 89
all 8088
imp 8089 89
* 6 226
s 8091
* 8092 1
= 8093 8063
imp 8094 89
all 8095
imp 8096 89
imp 8090 8097
spec 8098 5 1912
mp 911 8099 1912
mp 8059 8086 8100
mp 7955 8055 8101
intro 8102
intro 8103
gen 8104
gen 8105
mp 7772 7951 8106
intro 8107
mp 7775 7781 8108
intro 8109
mp 7743 1912 8110
intro 8111
gen 8112
mp 7702 7725 8113
intro 8114
dne 8115
intro 8116
intro 8117
intro 8118
gen 8119
gen 8120
gen 8121
gen 8122
mp 1255 7689 8123
intro 8124
mp 1173 1912 1912
intro 8126
intro 8127
mp 1181 1912 8128
intro 8129
dne 8130
mp 1173 1912 8131
mp 1179 1912 1912
intro 8133
intro 8134
mp 1181 1912 8135
intro 8136
dne 8137
+ 228 17
= 8139 7726
imp 8140 89
all 8141
imp 8142 89
= 7286 17
imp 8144 89
all 8145
+ 226 122
+ 6727 137
= 8147 8148
imp 8149 89
all 8150
imp 8151 89
* 8 6695
+ 8153 122
= 8139 8154
spec 8150 8 1912
* 18 6722
+ 8157 137
= 3498 8158
* 5 6695
+ 8160 122
= 1 226
refl 228
law 8163
subst 8162 228 8161 1912 8164
* 17 6722
+ 8166 137
+ 8167 1
= 8168 8158
* 6722 5
= 1 8170
refl 7286
law 8172
subst 8171 7286 17 1912 8173
subst 4055 17 7286 8174 4063
+ 8167 8170
= 8176 1
* 137 229
* 1 8178
* 5 8178
+ 764 122
+ 8180 8181
+ 5 8182
+ 2472 8183
+ 8179 8184
+ 1 8185
= 1 8158
= 8158 1
+ 8180 764
+ 5 8189
+ 2472 8190
+ 8179 8191
+ 1 8192
+ 8193 122
* 229 228
* 5 8195
* 17 8195
+ 8197 4053
+ 17 8198
+ 1518 8199
+ 8196 8200
+ 5 8201
+ 8202 137
= 8203 1
+ 8192 122
+ 1 8205
+ 8201 137
+ 5 8207
= 8208 8
= 8207 1
+ 8191 122
+ 8179 8211
+ 8200 137
+ 8196 8213
+ 8196 1
= 8214 8215
= 8213 1
+ 8190 122
+ 2472 8218
+ 8199 137
+ 1518 8220
+ 1518 1
= 8221 8222
= 8220 1
+ 8189 122
+ 5 8225
+ 8198 137
+ 17 8227
= 8228 25
+ 8198 1
+ 4053 1
+ 8197 8231
= 8230 8232
* 228 226
* 122 8234
+ 8235 5
+ 8236 1
+ 8235 8
= 8237 8238
all 8239
spec 23 8180 1912
spec 8240 764 8241
spec 8233 122 8242
refl 8226
law 8244
subst 8229 8225 8182 8243 8245
+ 8199 1
+ 17 8230
= 8247 8248
+ 122 8
= 169 8250
all 8251
spec 23 5 1912
spec 8252 8189 8253
spec 8249 122 8254
subst 8224 8226 8183 8246 8255
refl 8219
law 8257
subst 8223 8218 8183 8256 8258
+ 8200 1
+ 1518 8247
= 8260 8261
* 17 226
+ 8263 5
+ 8264 1
+ 8263 8
= 8265 8266
all 8267
spec 23 2472 1912
spec 8268 8190 8269
spec 8262 122 8270
subst 8217 8219 8184 8259 8271
refl 8212
law 8273
subst 8216 8211 8184 8272 8274
+ 8201 1
+ 8196 8260
= 8276 8277
* 17 8234
+ 8279 5
+ 8280 1
+ 8279 8
= 8281 8282
all 8283
spec 23 8179 1912
spec 8284 8191 8285
spec 8278 122 8286
subst 8210 8212 8185 8275 8287
refl 8206
law 8289
subst 8209 8205 8185 8288 8290
+ 8202 1
+ 5 8276
= 8292 8293
spec 23 1 1912
spec 22 8192 8295
spec 8294 122 8296
subst 8204 8206 8186 8291 8297
= 8158 7460
= 8157 1
+ 8178 229
+ 51 8301
* 13 8302
+ 5 17
+ 8195 228
+ 51 8305
* 8304 8306
= 8307 1
+ 8179 2472
+ 1 8309
+ 8310 8190
+ 8196 1518
+ 5 8312
+ 8313 8199
= 8314 1
+ 8309 8190
+ 1 8316
+ 8312 8199
+ 5 8318
= 8319 8
+ 8312 1
+ 8196 8222
= 8321 8322
spec 8284 2472 8285
spec 8323 8190 8324
refl 8317
law 8326
subst 8320 8316 8192 8325 8327
+ 8313 1
+ 5 8321
= 8329 8330
spec 22 8309 8295
spec 8331 8190 8332
subst 8315 8317 8193 8328 8333
* 1 8302
* 5 8302
+ 8335 8336
* 5 8306
* 17 8306
+ 8338 8339
= 8340 1
+ 8310 8336
+ 8313 8339
= 8343 8329
= 8339 1
* 5 51
* 5 8301
+ 8346 8347
* 17 51
* 17 8305
+ 8349 8350
= 8351 1
+ 5 8347
+ 17 8350
= 8354 25
+ 8195 1
* 17 8356
+ 8197 70
= 8357 8358
* 122 8
+ 158 496
= 8360 8361
all 8362
spec 74 5 1912
spec 8363 8178 8364
spec 8359 229 8365
refl 8353
law 8367
subst 8355 8347 8189 8366 8368
+ 1 8350
= 8351 8370
refl 8348
law 8372
subst 8371 8346 5 3198 8373
subst 8352 8353 8190 8369 8374
* 17 384
+ 8349 70
= 8376 8377
spec 8363 51 8364
spec 8378 8301 8379
subst 8345 8348 8190 8375 8380
refl 8342
law 8382
subst 8344 8336 8190 8381 8383
+ 1 8339
= 8340 8385
= 8338 1
* 1 8301
+ 52 8388
* 5 8305
+ 8346 8390
= 8391 1
+ 1 8388
+ 5 8390
= 8394 8
* 5 8356
+ 8196 59
= 8396 8397
spec 74 1 1912
spec 73 8178 8399
spec 8398 229 8400
refl 8393
law 8402
subst 8395 8388 8309 8401 8403
+ 1 8390
= 8391 8405
spec 53 1 1912
refl 8389
law 8408
subst 8406 52 1 8407 8409
subst 8392 8393 8310 8404 8410
* 5 384
+ 8346 59
= 8412 8413
spec 73 51 8399
spec 8414 8301 8415
subst 8387 8389 8310 8411 8416
refl 8337
law 8418
subst 8386 8335 8310 8417 8419
subst 8341 8342 8311 8384 8420
* 8304 1
+ 59 70
= 8422 8423
spec 80 1 1912
spec 79 5 8425
spec 8424 8302 8426
subst 8308 8337 8311 8421 8427
subst 8308 8311 8193 8334 8428
* 13 6695
* 8304 6722
= 8431 8422
= 6722 1
+ 8301 51
+ 8305 51
= 8435 1
+ 51 229
+ 8178 8437
+ 8195 384
+ 51 8356
= 8439 8440
+ 8234 8
+ 8234 1
+ 5 8443
= 8442 8444
all 8445
spec 34 8178 1912
spec 8446 51 8447
spec 8441 229 8448
+ 8178 3541
+ 228 51
+ 8195 8451
= 8452 8356
+ 1 228
= 2088 8454
spec 15 229 1912
spec 8455 51 8456
refl 8450
law 8458
subst 8453 3541 8437 8457 8459
+ 8305 1
+ 8195 2088
= 8461 8462
+ 8234 5
+ 8464 1
= 8465 8442
all 8466
spec 23 8178 1912
spec 8467 229 8468
spec 8463 51 8469
subst 8436 8450 8438 8460 8470
subst 8436 8438 8302 8449 8471
s 8301
= 1 8435
+ 8301 0
s 8475
+ 8305 0
s 8477
= 8478 203
add0 8301
law 8480
refl 8476
law 8482
subst 8479 8475 8301 8481 8483
addS 8301 0
law 8485
subst 8436 8476 8473 8484 8486
refl 8434
law 8488
subst 8474 8434 8473 8487 8489
= 6722 203
= 6721 1
* 3527 229
* 8437 228
= 8494 1
+ 229 8178
spec 8455 8178 8456
+ 7823 8178
* 51 228
+ 8499 8195
+ 1 8195
= 8500 8501
spec 56 229 1912
refl 8498
law 8504
subst 8502 7823 229 8503 8505
* 8437 1
+ 55 783
= 8507 8508
+ 51 5
* 8510 1
+ 55 59
= 8511 8512
all 8513
spec 80 51 1912
spec 8514 137 8515
spec 8509 229 8516
subst 8495 8498 8496 8506 8517
subst 8495 8496 8301 8497 8518
= 6721 3271
= 437 1
= 1 3541
= 3541 1
+ 137 0
s 8524
= 3109 203
add0 137
law 8527
refl 8525
law 8529
subst 8526 8524 137 8528 8530
addS 137 0
law 8532
subst 8523 8525 435 8531 8533
refl 3539
law 8535
subst 8522 3539 435 8534 8536
subst 8521 3539 3527 3544 8537
refl 6694
law 8539
subst 8520 435 3527 8538 8540
subst 8492 8493 8301 8519 8541
refl 6695
law 8543
subst 8491 6694 8301 8542 8544
subst 8433 8473 8434 8490 8545
subst 8433 8434 8302 8472 8546
refl 8430
law 8548
subst 8432 6695 8302 8547 8549
= 8157 6727
spec 7671 1 7672
refl 8153
law 8553
subst 8551 8 13 8552 8554
subst 8300 8430 8303 8550 8555
subst 8300 8303 8193 8429 8556
refl 8154
law 8558
subst 8299 8153 8193 8557 8559
subst 8188 8194 8186 8298 8560
subst 8187 8154 8186 8561 8559
+ 8183 8310
+ 4053 137
+ 8197 8564
+ 17 8565
+ 8566 8313
= 8567 1
+ 2472 8182
+ 8179 8569
+ 1 8570
+ 5 8571
+ 1518 8565
+ 8196 8573
+ 5 8574
+ 17 8575
= 8576 1
+ 5 8570
+ 1 8578
+ 17 8574
+ 5 8580
= 8581 8
= 8580 1
+ 5 8569
+ 8179 8584
+ 17 8573
+ 8196 8586
= 8587 8215
+ 17 8222
+ 1518 25
= 8589 8590
+ 5 123
= 8250 8592
all 8593
spec 34 5 1912
spec 8594 2472 8595
spec 8591 8182 8596
refl 8585
law 8598
subst 8588 8584 8184 8597 8599
+ 17 8215
+ 8196 25
= 8601 8602
spec 8594 8179 8595
spec 8603 8569 8604
subst 8583 8585 8185 8600 8605
refl 8579
law 8607
subst 8582 8578 8185 8606 8608
spec 8594 1 8595
spec 32 8570 8610
subst 8577 8579 8186 8609 8611
+ 8182 8310
+ 5 8613
+ 8565 8313
+ 17 8615
= 8616 25
= 8615 1
+ 2472 8181
+ 8179 8619
+ 1 8620
+ 8180 8621
+ 1518 8564
+ 8196 8623
+ 5 8624
+ 8197 8625
= 8626 1
+ 8180 8620
+ 1 8628
+ 8197 8624
+ 5 8630
= 8631 8
= 8630 1
+ 8180 8619
+ 8179 8634
+ 8197 8623
+ 8196 8636
= 8637 8215
+ 8197 8222
+ 8197 1
+ 1518 8640
= 8639 8641
+ 8235 1
+ 5 8643
= 8238 8644
all 8645
spec 34 8180 1912
spec 8646 2472 8647
spec 8642 8181 8648
refl 8635
law 8650
subst 8638 8634 8569 8649 8651
+ 8197 8215
+ 8196 8640
= 8653 8654
spec 8646 8179 8647
spec 8655 8619 8656
subst 8633 8635 8570 8652 8657
refl 8629
law 8659
subst 8632 8628 8570 8658 8660
+ 8197 8
+ 5 8640
= 8662 8663
spec 8646 1 8647
spec 8664 8620 8665
subst 8627 8629 8571 8661 8666
+ 8181 8310
+ 8180 8668
+ 8564 8313
+ 8197 8670
= 8671 8640
= 8670 1
+ 2472 122
+ 8179 8674
+ 1 8675
+ 764 8676
+ 1518 137
+ 8196 8678
+ 5 8679
+ 4053 8680
= 8681 1
+ 764 8675
+ 1 8683
+ 4053 8679
+ 5 8685
= 8686 8
= 8685 1
+ 764 8674
+ 8179 8689
+ 4053 8678
+ 8196 8691
= 8692 8215
+ 4053 8222
+ 1518 8231
= 8694 8695
+ 4906 8
+ 4906 1
+ 5 8698
= 8697 8699
all 8700
spec 34 764 1912
spec 8701 2472 8702
spec 8696 122 8703
refl 8690
law 8705
subst 8693 8689 8619 8704 8706
+ 4053 8215
+ 8196 8231
= 8708 8709
spec 8701 8179 8702
spec 8710 8674 8711
subst 8688 8690 8620 8707 8712
refl 8684
law 8714
subst 8687 8683 8620 8713 8715
+ 4053 8
+ 5 8231
= 8717 8718
spec 8701 1 8702
spec 8719 8675 8720
subst 8682 8684 8621 8716 8721
+ 122 8310
+ 764 8723
+ 137 8313
+ 4053 8725
= 8726 8231
= 8725 1
+ 122 8309
+ 1 8729
+ 137 8312
+ 5 8731
= 8732 8
= 8731 1
+ 122 2472
+ 8179 8735
+ 137 1518
+ 8196 8737
= 8738 8215
= 138 7460
spec 15 122 1912
spec 8740 2472 8741
refl 8736
law 8743
subst 8739 8735 8674 8742 8744
+ 137 8215
+ 8196 138
= 8746 8747
+ 229 8
+ 5 750
= 8749 8750
all 8751
spec 34 122 1912
spec 8752 8179 8753
spec 8748 2472 8754
subst 8734 8736 8675 8745 8755
refl 8730
law 8757
subst 8733 8729 8675 8756 8758
spec 8752 1 8753
spec 3534 8309 8760
subst 8728 8730 8676 8759 8761
refl 8724
law 8763
subst 8727 8723 8676 8762 8764
+ 8564 1
+ 4053 138
= 8766 8767
+ 4906 5
+ 8769 1
= 8770 8697
all 8771
spec 23 764 1912
spec 8772 122 8773
spec 8768 8310 8774
subst 8673 8724 8677 8765 8775
subst 8673 8677 8621 8722 8776
refl 8669
law 8778
subst 8672 8668 8621 8777 8779
+ 8565 1
+ 8197 8766
= 8781 8782
spec 8240 8181 8241
spec 8783 8310 8784
subst 8618 8669 8622 8780 8785
subst 8618 8622 8571 8667 8786
refl 8614
law 8788
subst 8617 8613 8571 8787 8789
+ 8566 1
+ 17 8781
= 8791 8792
spec 8252 8182 8253
spec 8793 8310 8794
subst 8568 8614 8572 8790 8795
subst 8568 8572 8186 8612 8796
+ 8183 7286
+ 8566 8170
= 8799 8791
= 8170 1
* 8302 1
* 8306 5
= 8803 1
* 8301 1
+ 55 8805
* 8305 5
+ 953 8807
= 8808 1
+ 1 8805
+ 5 8807
= 8811 8
= 8807 1
* 8178 1
+ 8814 783
* 8195 5
* 228 5
+ 8816 8817
= 8818 1
+ 8179 783
+ 8196 8817
= 8821 8215
* 228 1
= 8823 3271
spec 66 229 1912
spec 8824 1 8825
refl 8820
law 8827
subst 8822 783 2472 8826 8828
+ 1 8817
= 8818 8830
= 8816 1
* 137 2472
* 229 1518
= 8834 1
* 2435 229
* 764 1
* 5 783
= 8837 8838
spec 85 137 3402
spec 8839 229 8840
* 815 229
* 781 228
= 8843 3271
= 783 2472
spec 66 137 1912
spec 8845 1 8846
refl 8842
law 8848
subst 8844 815 2435 8847 8849
= 1 8843
* 8817 1
* 228 59
= 8852 8853
all 8854
spec 86 137 1912
spec 8855 1 8856
spec 3418 229 8857
subst 8851 8842 8833 8858 8849
subst 8835 8842 8836 8850 8859
subst 8835 8836 8179 8841 8860
* 137 783
* 229 8817
= 8863 783
refl 8862
law 8865
subst 8864 783 2472 8826 8866
* 8195 1
* 229 8823
= 8868 8869
spec 8855 229 8856
spec 8870 1 8871
subst 8832 8862 8833 8867 8872
subst 8832 8833 8179 8861 8873
refl 8815
law 8875
subst 8831 8814 8179 8874 8876
subst 8819 8820 8309 8829 8877
* 8305 1
+ 8868 8823
= 8879 8880
* 8464 1
* 8234 1
+ 8883 59
= 8882 8884
all 8885
spec 80 8178 1912
spec 8886 229 8887
spec 8881 1 8888
subst 8813 8815 8309 8878 8889
refl 8810
law 8891
subst 8812 8805 8309 8890 8892
+ 1 8807
= 8808 8894
spec 56 1 1912
refl 8806
law 8897
subst 8895 55 1 8896 8898
subst 8809 8810 8310 8893 8899
* 8306 1
+ 55 8879
= 8901 8902
spec 8514 8301 8515
spec 8903 1 8904
subst 8804 8806 8310 8900 8905
= 8170 64
subst 8907 6695 8302 8547 8173
subst 8801 8802 8310 8906 8908
refl 8798
law 8910
subst 8800 7286 8310 8909 8911
+ 1 8170
= 8176 8913
= 8167 1
= 8167 7460
= 8166 1
= 8166 70
refl 8160
law 8919
subst 8918 6695 8302 8547 8920
subst 8917 8336 8190 8381 8921
refl 8161
law 8923
subst 8916 8160 8190 8922 8924
subst 8915 8218 8183 8256 8925
+ 8161 7286
refl 8927
law 8928
subst 8914 8161 8183 8926 8929
subst 8177 8798 8563 8912 8930
subst 8177 8563 8186 8797 8931
subst 8177 8186 8154 8562 8932
subst 8169 7286 17 8175 8933
subst 8159 8161 228 8165 8934
mp 8155 8156 8935
intro 8936
mp 8152 1912 8937
intro 8938
gen 8939
mp 8146 1912 8940
intro 8941
dne 8942
mp 8143 1912 8943
intro 8944
gen 8945
mp 1178 8138 8946
intro 8947
dne 8948
mp 1192 8132 8949
intro 8950
intro 8951
intro 8952
gen 8953
gen 8954
gen 8955
gen 8956
gen 8957
mp 1202 8125 8958
intro 8959
* 1343 462
+ 122 8961
= 8962 1
* 5 122
* 1 8964
* 17 122
* 1 8966
* 122 122
* 17 8968
* 1 8969
+ 17 8966
+ 5 8971
+ 8970 8972
+ 8967 8973
+ 8965 8974
+ 64 8975
* 5 462
+ 8977 122
* 8978 435
+ 8979 17
= 1 8980
= 8980 1
+ 8970 8971
+ 8967 8983
+ 8965 8984
+ 64 8985
+ 8986 5
* 5 17
* 5 5045
* 122 137
* 5 8990
* 137 137
* 122 8992
* 5 8993
+ 122 8990
+ 8994 8995
+ 8991 8996
+ 8989 8997
+ 8988 8998
+ 8999 17
= 9000 1
+ 8985 5
+ 64 9002
+ 8998 17
+ 8988 9004
+ 8988 1
= 9005 9006
= 9004 1
+ 8984 5
+ 8965 9009
+ 8997 17
+ 8989 9011
+ 8989 1
= 9012 9013
= 9011 1
+ 8983 5
+ 8967 9016
+ 8996 17
+ 8991 9018
+ 8991 1
= 9019 9020
= 9018 1
+ 8971 5
+ 8970 9023
+ 8995 17
+ 8994 9025
+ 8994 1
= 9026 9027
= 9025 1
+ 5 8966
+ 17 9030
+ 122 25
+ 17 123
= 9032 9033
spec 3535 5 3536
spec 9034 8966 9035
+ 8966 5
+ 17 9037
+ 8990 17
+ 122 9039
= 9040 123
+ 8990 1
+ 1 8990
= 9042 9043
spec 15 8966 1912
spec 9044 5 9045
refl 9038
law 9047
subst 9041 9037 9030 9046 9048
+ 8995 1
+ 122 9042
= 9050 9051
spec 3554 8966 3555
spec 9052 5 9053
subst 9029 9038 9031 9049 9054
subst 9029 9031 8972 9036 9055
refl 9024
law 9057
subst 9028 9023 8972 9056 9058
+ 8996 1
+ 8994 9050
= 9060 9061
* 229 229
* 137 9063
* 17 9064
+ 9065 5
+ 9066 1
+ 9065 8
= 9067 9068
all 9069
spec 23 8970 1912
spec 9070 8971 9071
spec 9062 5 9072
subst 9022 9024 8973 9059 9073
refl 9017
law 9075
subst 9021 9016 8973 9074 9076
+ 8997 1
+ 8991 9060
= 9078 9079
* 17 8178
+ 9081 5
+ 9082 1
+ 9081 8
= 9083 9084
all 9085
spec 23 8967 1912
spec 9086 8983 9087
spec 9080 5 9088
subst 9015 9017 8974 9077 9089
refl 9010
law 9091
subst 9014 9009 8974 9090 9092
+ 8998 1
+ 8989 9078
= 9094 9095
* 17 1474
+ 9097 5
+ 9098 1
+ 9097 8
= 9099 9100
all 9101
spec 23 8965 1912
spec 9102 8984 9103
spec 9096 5 9104
subst 9008 9010 8975 9093 9105
refl 9003
law 9107
subst 9007 9002 8975 9106 9108
+ 8999 1
+ 8988 9094
= 9110 9111
+ 9037 1
+ 8966 8
= 9113 9114
all 9115
spec 23 64 1912
spec 9116 8985 9117
spec 9112 5 9118
subst 9001 9003 8976 9109 9119
= 8980 42
= 8979 1
+ 8967 17
+ 64 9123
* 9124 3471
+ 8991 122
+ 8988 9126
* 9127 3527
= 9128 1
+ 64 8965
+ 9130 8984
+ 8988 8989
+ 9132 1
+ 8988 9013
= 9133 9134
spec 9116 8965 9117
spec 9135 8984 9136
* 64 3471
* 9123 3471
+ 9138 9139
* 8988 3527
* 9126 3527
+ 9141 9142
= 9143 1
+ 9130 9139
+ 9132 9142
= 9146 9133
= 9142 1
+ 8967 8970
+ 9149 8971
+ 8991 8994
+ 9151 1
+ 8991 9027
= 9152 9153
spec 9086 8970 9087
spec 9154 8971 9155
* 8967 3471
* 17 3471
+ 9157 9158
* 8991 3527
* 122 3527
+ 9160 9161
= 9162 1
+ 9149 9158
+ 9151 9161
= 9165 9152
= 9161 1
+ 8349 8966
* 122 51
+ 9169 8990
= 9170 9043
spec 53 17 1912
refl 9168
law 9173
subst 9171 8349 17 9172 9174
* 122 384
+ 9169 496
= 9176 9177
* 137 8
+ 471 815
= 9179 9180
all 9181
spec 74 17 1912
spec 9182 51 9183
spec 9178 122 9184
subst 9167 9168 8971 9175 9185
refl 9164
law 9187
subst 9166 9158 8971 9186 9188
+ 1 9161
= 9162 9190
= 9160 1
* 8967 51
* 8967 122
+ 9193 9194
* 8991 51
* 8991 137
+ 9196 9197
= 9198 1
+ 8967 9194
+ 8991 9197
= 9201 9020
= 9197 1
* 8966 122
* 1 9204
* 8990 137
* 5 9206
= 9207 59
* 8990 1
* 122 815
= 9209 9210
all 3415
spec 86 17 1912
spec 9212 122 9213
spec 9211 122 9214
refl 9205
law 9216
subst 9208 9204 8969 9215 9217
* 8991 1
* 5 9209
= 9219 9220
spec 85 8966 3402
spec 9221 122 9222
subst 9203 9205 8970 9218 9223
refl 9200
law 9225
subst 9202 9194 8970 9224 9226
+ 1 9197
= 9198 9228
spec 53 8967 1912
refl 9195
law 9231
subst 9229 9193 8967 9230 9232
subst 9199 9200 9149 9227 9233
* 8991 384
+ 9196 9219
= 9235 9236
* 9081 8
* 9081 5
* 9081 1
+ 9239 9240
= 9238 9241
all 9242
spec 74 8967 1912
spec 9243 51 9244
spec 9237 122 9245
subst 9192 9195 9149 9234 9246
refl 9159
law 9248
subst 9191 9157 9149 9247 9249
subst 9163 9164 9150 9189 9250
* 9126 1
+ 9219 496
= 9252 9253
* 9082 1
+ 9240 59
= 9255 9256
all 9257
spec 80 8967 1912
spec 9258 17 9259
spec 9254 3471 9260
subst 9148 9159 9150 9251 9261
subst 9148 9150 8984 9156 9262
refl 9145
law 9264
subst 9147 9139 8984 9263 9265
+ 1 9142
= 9143 9267
= 9141 1
* 64 51
* 64 122
+ 9270 9271
* 8988 51
* 8988 137
+ 9273 9274
= 9275 1
+ 64 9271
+ 8988 9274
= 9278 9006
* 8988 1
* 5 70
= 9280 9281
spec 85 5 3402
spec 9282 122 9283
refl 9277
law 9285
subst 9279 9271 8965 9284 9286
+ 1 9274
= 9275 9288
spec 53 64 1912
refl 9272
law 9291
subst 9289 9270 64 9290 9292
subst 9276 9277 9130 9287 9293
* 8988 384
+ 9273 9280
= 9295 9296
* 8966 8
* 8966 5
* 8966 1
+ 9299 9300
= 9298 9301
all 9302
spec 74 64 1912
spec 9303 51 9304
spec 9297 122 9305
subst 9269 9272 9130 9294 9306
refl 9140
law 9308
subst 9268 9138 9130 9307 9309
subst 9144 9145 9131 9266 9310
* 9127 1
+ 9280 9252
= 9312 9313
* 9037 1
+ 9300 59
= 9315 9316
all 9317
spec 80 64 1912
spec 9318 9123 9319
spec 9314 3471 9320
subst 9129 9140 9131 9311 9321
subst 9129 9131 8986 9137 9322
* 9124 312
* 9127 435
= 9325 9312
= 435 1
spec 8740 51 8741
= 1 3539
= 3539 1
= 8525 203
add0 122
law 9332
refl 3506
law 9334
subst 9331 3231 122 9333 9335
addS 122 0
law 9337
subst 9330 3506 312 9336 9338
refl 3502
law 9340
subst 9329 3502 312 9339 9341
subst 9327 3502 3471 9328 9342
refl 9324
law 9344
subst 9326 312 3471 9343 9345
* 1 435
= 8979 9347
= 8978 1
+ 64 8967
+ 9350 17
+ 8988 8991
+ 9352 1
+ 8988 9020
= 9353 9354
spec 9116 8967 9117
spec 9355 17 9356
= 8978 3498
= 8977 1
* 1 9030
* 5 25
+ 8988 59
= 9361 9362
spec 73 5 8399
spec 9363 8966 9364
= 8977 59
= 462 1
= 462 42
spec 3406 17 3407
refl 356
law 9370
subst 9368 355 8966 9369 9371
subst 9367 9037 9030 9046 9372
refl 1161
law 9374
subst 9366 356 9030 9373 9375
subst 9359 9360 9350 9365 9376
refl 1162
law 9378
subst 9358 1161 9350 9377 9379
subst 9349 9351 9124 9357 9380
refl 1163
law 9382
subst 9348 1162 9124 9381 9383
subst 9122 9324 9125 9346 9384
subst 9122 9125 8986 9323 9385
refl 1164
law 9387
subst 9121 1163 8986 9386 9388
subst 8982 8987 8976 9120 9389
subst 8981 1164 8976 9390 9388
+ 8970 9030
+ 8967 9392
+ 8965 9393
+ 64 9394
+ 17 9395
+ 17 8990
+ 8994 9397
+ 8991 9398
+ 8989 9399
+ 8988 9400
+ 122 9401
= 9402 1
+ 17 9394
+ 64 9404
+ 122 9400
+ 8988 9406
= 9407 9006
= 9406 1
+ 17 9393
+ 8965 9410
+ 122 9399
+ 8989 9412
= 9413 9013
= 9412 1
+ 17 9392
+ 8967 9416
+ 122 9398
+ 8991 9418
= 9419 9020
= 9418 1
+ 8970 9031
+ 122 9397
+ 8994 9423
= 9424 9027
refl 9422
law 9426
subst 9425 9031 8972 9036 9427
+ 122 9027
+ 8994 123
= 9429 9430
spec 3535 8970 3536
spec 9431 9030 9432
subst 9421 9422 8973 9428 9433
refl 9417
law 9435
subst 9420 9416 8973 9434 9436
+ 122 9020
+ 8991 123
= 9438 9439
spec 3535 8967 3536
spec 9440 9392 9441
subst 9415 9417 8974 9437 9442
refl 9411
law 9444
subst 9414 9410 8974 9443 9445
+ 122 9013
+ 8989 123
= 9447 9448
spec 3535 8965 3536
spec 9449 9393 9450
subst 9409 9411 8975 9446 9451
refl 9405
law 9453
subst 9408 9404 8975 9452 9454
+ 122 9006
+ 8988 123
= 9456 9457
spec 3535 64 3536
spec 9458 9394 9459
subst 9403 9405 8976 9455 9460
= 8962 123
= 8961 1
+ 1 1639
+ 51 9464
* 9465 9030
+ 5 3398
+ 51 9467
* 9468 9397
= 9469 1
+ 8965 9149
+ 64 9471
+ 9030 9472
+ 8989 9151
+ 8988 9474
+ 9397 9475
= 9476 1
+ 8970 8966
+ 8967 9478
+ 8965 9479
+ 64 9480
+ 5 9481
+ 8994 8990
+ 8991 9483
+ 8989 9484
+ 8988 9485
+ 17 9486
= 9487 1
+ 5 9480
+ 64 9489
+ 17 9485
+ 8988 9491
= 9492 9006
= 9491 1
+ 5 9479
+ 8965 9495
+ 17 9484
+ 8989 9497
= 9498 9013
= 9497 1
+ 5 9478
+ 8967 9501
+ 17 9483
+ 8991 9503
= 9504 9020
+ 17 9027
+ 8994 25
= 9506 9507
spec 8594 8970 8595
spec 9508 8966 9509
refl 9502
law 9511
subst 9505 9501 9392 9510 9512
+ 17 9020
+ 8991 25
= 9514 9515
spec 8594 8967 8595
spec 9516 9478 9517
subst 9500 9502 9393 9513 9518
refl 9496
law 9520
subst 9499 9495 9393 9519 9521
+ 17 9013
+ 8989 25
= 9523 9524
spec 8594 8965 8595
spec 9525 9479 9526
subst 9494 9496 9394 9522 9527
refl 9490
law 9529
subst 9493 9489 9394 9528 9530
+ 17 9006
+ 8988 25
= 9532 9533
spec 8594 64 8595
spec 9534 9480 9535
subst 9488 9490 9395 9531 9536
+ 8966 9472
+ 5 9538
+ 8990 9475
+ 17 9540
= 9541 25
= 9540 1
+ 8966 9471
+ 64 9544
+ 8990 9474
+ 8988 9546
= 9547 9006
= 9546 1
+ 8966 9149
+ 8965 9550
+ 8990 9151
+ 8989 9552
= 9553 9013
= 9552 1
+ 8966 8970
+ 8967 9556
+ 8990 8994
+ 8991 9558
= 9559 9020
spec 9044 8970 9045
refl 9557
law 9562
subst 9560 9556 9478 9561 9563
+ 8990 9020
+ 8991 9042
= 9565 9566
+ 8178 8
+ 8178 1
+ 5 9569
= 9568 9570
all 9571
spec 34 8966 1912
spec 9572 8967 9573
spec 9567 8970 9574
subst 9555 9557 9479 9564 9575
refl 9551
law 9577
subst 9554 9550 9479 9576 9578
+ 8990 9013
+ 8989 9042
= 9580 9581
spec 9572 8965 9573
spec 9582 9149 9583
subst 9549 9551 9480 9579 9584
refl 9545
law 9586
subst 9548 9544 9480 9585 9587
+ 8990 9006
+ 8988 9042
= 9589 9590
spec 9572 64 9573
spec 9591 9471 9592
subst 9543 9545 9481 9588 9593
refl 9539
law 9595
subst 9542 9538 9481 9594 9596
+ 9397 1
+ 17 9042
= 9598 9599
spec 8252 8966 8253
spec 9600 9472 9601
subst 9477 9539 9482 9597 9602
subst 9477 9482 9395 9537 9603
* 51 9030
* 9464 9030
+ 9605 9606
* 51 9397
* 9467 9397
+ 9608 9609
= 9610 1
+ 9030 9606
+ 9397 9609
= 9613 9598
= 9609 1
+ 8965 8970
+ 9350 9616
+ 8989 8994
+ 9352 9618
= 9619 1
+ 8967 9616
+ 64 9621
+ 8991 9618
+ 8988 9623
= 9624 9006
+ 8991 9013
+ 8989 9020
= 9626 9627
+ 9081 1
+ 5 9629
= 9084 9630
all 9631
spec 34 8967 1912
spec 9632 8965 9633
spec 9628 8970 9634
refl 9622
law 9636
subst 9625 9621 9471 9635 9637
spec 9355 9616 9356
subst 9620 9622 9472 9638 9639
* 1639 9030
+ 9360 9641
* 5 9397
* 3398 9397
+ 9643 9644
= 9645 1
+ 9350 9641
+ 9352 9644
= 9648 9353
= 9644 1
* 1639 5
* 1639 8966
+ 9651 9652
* 3398 17
* 3398 8990
+ 9654 9655
= 9656 1
+ 8965 9652
+ 8989 9655
= 9659 9013
= 9655 1
* 122 8966
* 1 9662
* 137 8990
* 5 9664
= 9665 59
= 9664 1
* 355 122
* 461 137
= 9669 2435
refl 9668
law 9671
subst 9670 355 8966 9369 9672
= 1 9669
* 461 1
* 137 496
= 9675 9676
spec 3419 17 3420
spec 9677 122 9678
subst 9674 9668 9662 9679 9672
subst 9667 9668 9204 9673 9680
subst 9667 9204 8969 9215 9681
refl 9663
law 9683
subst 9666 9662 8969 9682 9684
spec 3401 8966 3403
subst 9661 9663 8970 9685 9686
refl 9658
law 9688
subst 9660 9652 8970 9687 9689
+ 1 9655
= 9656 9691
= 9654 1
* 1 158
* 5 156
= 9695 59
spec 3406 5 3407
refl 9694
law 9698
subst 9696 158 8964 9697 9699
spec 3401 5 3403
subst 9693 9694 8965 9700 9701
refl 9653
law 9703
subst 9692 9651 8965 9702 9704
subst 9657 9658 9616 9690 9705
* 3398 25
+ 9654 3399
= 9707 9708
* 17 229
* 9710 8
* 9710 5
* 9710 1
+ 9712 9713
= 9711 9714
all 9715
spec 74 1639 1912
spec 9716 5 9717
spec 9709 8966 9718
subst 9650 9653 9616 9706 9719
refl 9647
law 9721
subst 9649 9641 9616 9720 9722
+ 1 9644
= 9645 9724
refl 9642
law 9726
subst 9725 9360 9350 9365 9727
subst 9646 9647 9617 9723 9728
* 9467 1
+ 59 3399
= 9730 9731
spec 79 1639 8425
spec 9732 9030 9733
subst 9615 9642 9617 9729 9734
subst 9615 9617 9472 9640 9735
refl 9612
law 9737
subst 9614 9606 9472 9736 9738
+ 1 9609
= 9610 9740
= 9608 1
* 51 8966
+ 953 9743
* 51 8990
+ 4265 9745
= 9746 1
+ 5 9743
+ 17 9745
= 9749 25
spec 56 8966 1912
refl 9748
law 9752
subst 9750 9743 8966 9751 9753
+ 1 9745
= 9746 9755
spec 56 5 1912
refl 9744
law 9758
subst 9756 953 5 9757 9759
subst 9747 9748 9030 9754 9760
* 51 25
+ 4265 55
= 9762 9763
* 51 8
+ 953 55
= 9765 9766
all 9767
spec 74 51 1912
spec 9768 5 9769
spec 9764 8966 9770
subst 9742 9744 9030 9761 9771
refl 9607
law 9773
subst 9741 9605 9030 9772 9774
subst 9611 9612 9473 9739 9775
* 9468 1
+ 55 9730
= 9777 9778
spec 8514 9464 8515
spec 9779 9030 9780
subst 9470 9607 9473 9776 9781
subst 9470 9473 9395 9604 9782
* 9465 356
* 9468 462
= 9785 9777
refl 9784
law 9787
subst 9786 356 9030 9373 9788
* 1 462
= 8961 9790
= 1343 1
+ 9464 51
+ 9467 51
= 9794 1
+ 51 1639
+ 1 9796
+ 5 384
+ 51 8
= 9798 9799
spec 34 1 1912
spec 33 51 9801
spec 9800 1639 9802
+ 1639 51
+ 1 9804
+ 3398 51
+ 5 9806
= 9807 8
+ 3398 1
+ 1 3398
= 9809 9810
spec 15 1639 1912
spec 9811 51 9812
refl 9805
law 9814
subst 9808 9804 9796 9813 9815
+ 9467 1
+ 5 9809
= 9817 9818
spec 22 1639 8295
spec 9819 51 9820
subst 9795 9805 9797 9816 9821
subst 9795 9797 9465 9803 9822
s 9464
= 1 9794
+ 9464 0
s 9826
+ 9467 0
s 9828
= 9829 203
add0 9464
law 9831
refl 9827
law 9833
subst 9830 9826 9464 9832 9834
addS 9464 0
law 9836
subst 9795 9827 9824 9835 9837
refl 9793
law 9839
subst 9825 9793 9824 9838 9840
= 1343 203
= 442 1
* 3471 1
* 3527 5
= 9845 1
+ 55 496
+ 953 471
= 9848 1
+ 1 496
+ 5 471
= 9851 8
refl 9850
law 9853
subst 9852 496 1639 3408 9854
+ 1 471
= 9848 9856
refl 9847
law 9858
subst 9857 55 1 8896 9859
subst 9849 9850 9464 9855 9860
* 3527 1
+ 55 815
= 9862 9863
spec 8514 122 8515
spec 9864 1 9865
subst 9846 9847 9464 9861 9866
= 442 64
refl 400
law 9869
subst 9868 312 3471 9343 9870
subst 9843 9844 9464 9867 9871
refl 1158
law 9873
subst 9842 400 9464 9872 9874
subst 9792 9824 9793 9841 9875
subst 9792 9793 9465 9823 9876
refl 1159
law 9878
subst 9791 1158 9465 9877 9879
subst 9463 9784 9466 9789 9880
subst 9463 9466 9395 9783 9881
refl 1160
law 9883
subst 9462 1159 9395 9882 9884
subst 8963 9396 8976 9461 9885
subst 8963 8976 1164 9391 9886
gen 9887
gen 9888
gen 9889
gen 9890
mp 1169 8960 9891
intro 9892
imp 294 7698
all 9894
imp 9895 89
all 9896
imp 9897 89
imp 214 9898
all 9899
spec 9899 1 1912
spec 102 1 1912
mp 102 9901 9902
intro 9903
imp 399 7698
all 9905
imp 9906 89
all 9907
imp 9908 89
imp 431 9909
imp 9899 9910
all 9911
imp 551 1148
all 9913
imp 9914 89
all 9915
imp 9916 89
imp 107 9917
ind 9899
* 6 122
s 9920
* 9921 1
* 973 0
s 9923
= 9922 9924
imp 9925 89
all 9926
imp 9927 89
imp 551 9928
all 9929
spec 9915 0 1912
spec 191 1 1912
imp 107 196
imp 971 9933
imp 118 712
imp 317 9935
all 9936
spec 135 203 1912
spec 9937 0 9938
spec 9934 1 9939
mp 551 9940 1912
mp 107 9941 4816
mp 190 9932 9942
intro 9943
dne 9944
intro 9945
gen 9946
mp 9930 9931 9947
intro 9948
intro 9949
mp 9918 9919 9950
spec 7245 5 7246
mp 112 9952 7248
mp 431 9953 1912
mp 214 1912 9954
= 7 435
imp 9956 89
all 9957
imp 9958 89
* 6722 17
s 9960
= 7708 9961
imp 9962 89
all 9963
imp 9964 89
imp 9959 9965
all 9966
imp 9967 89
all 9968
imp 9969 89
* 1107 5
= 9971 7920
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
= 123 122
imp 9978 89
all 9979
imp 9980 89
* 1218 5
= 9982 7931
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 335 9989
imp 7859 9990
imp 6720 9991
imp 749 9992
imp 6288 6770
imp 388 9994
all 9995
* 1362 5
s 7956
= 9997 9998
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 431 10005
imp 6851 10006
imp 9996 10007
imp 6766 10008
all 10009
= 384 226
imp 10011 89
all 10012
imp 10013 89
= 59 1367
imp 10015 89
all 10016
imp 10017 89
imp 1099 10018
imp 388 10019
all 10020
* 1395 5
* 5985 1
s 10023
= 10022 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 431 10031
imp 265 10032
imp 10021 10033
imp 10014 10034
all 10035
all 10036
spec 1123 122 1912
spec 10037 17 10038
spec 10010 17 10039
spec 9993 5 10040
mp 1095 10041 1912
mp 1102 10042 1912
spec 102 17 1912
mp 9981 10043 10044
mp 1417 10045 1912
= 7 437
imp 10047 89
all 10048
imp 10049 89
* 8061 17
s 10051
= 8093 10052
imp 10053 89
all 10054
imp 10055 89
imp 10050 10056
all 10057
imp 10058 89
all 10059
imp 10060 89
= 7 1466
imp 10062 89
all 10063
imp 10064 89
* 6995 1
* 7026 17
s 10067
= 10066 10068
imp 10069 89
all 10070
imp 10071 89
imp 10065 10072
all 10073
imp 10074 89
all 10075
imp 10076 89
* 137 10052
+ 10078 17
* 8061 10079
s 10080
= 8093 10081
imp 10082 89
all 10083
imp 10084 89
imp 10050 10085
all 10086
* 17 7920
+ 10088 1
spec 10075 10089 1912
* 1395 1
= 10091 5
imp 10092 89
all 10093
imp 10094 89
s 8170
* 7757 10096
* 122 10096
+ 10098 5
* 6722 10099
s 10100
= 1 10081
* 8061 1
s 10103
* 137 10104
+ 10105 1
* 8061 10106
s 10107
* 8063 10104
= 10108 10109
* 7026 1
s 10111
* 5 10112
+ 10113 1
* 7026 10114
s 10115
* 7026 5
s 10117
* 10118 10112
= 10116 10119
all 10120
spec 1133 6722 1912
spec 10121 122 10122
spec 10110 5 10123
refl 10101
law 10125
subst 10102 10101 10097 10124 10126
= 1 137
imp 10128 89
* 8063 10052
= 8093 10130
imp 10131 89
all 10132
imp 10133 89
* 7026 229
s 10135
= 10091 10136
imp 10137 89
all 10138
imp 10139 89
* 10136 5
= 10091 10141
imp 10142 89
all 10143
imp 10144 89
imp 10140 10145
= 8013 17
imp 10147 89
all 10148
imp 10149 89
= 8013 69
imp 10151 89
all 10152
imp 10153 89
imp 10150 10154
all 10155
* 203 228
s 10157
spec 1026 10158 1912
spec 10156 7757 10159
spec 10146 10096 10160
= 10066 10136
imp 10162 89
all 10163
imp 10164 89
imp 8090 10165
spec 10166 1 1912
spec 220 1 1912
spec 219 137 10168
spec 1029 1 1912
spec 1028 137 10170
mp 10050 10171 1912
mp 6132 10169 10172
mp 10129 10173 1912
mp 470 10167 10174
mp 8097 10161 10175
mp 10134 1912 10176
intro 10177
* 7026 122
s 10179
* 10136 10180
= 10066 10181
imp 10182 89
all 10183
imp 10184 89
subst 2340 1 137 1912 2342
* 1466 1367
s 10187
* 10188 1
= 10189 5
imp 10190 89
all 10191
imp 10192 89
* 10096 7757
= 1 10130
* 8063 1
* 1 8063
= 10196 10197
spec 66 7757 1912
spec 10198 10096 10199
refl 10097
law 10201
subst 10195 10097 10194 10200 10202
* 5955 1
= 10204 10052
imp 10205 89
all 10206
imp 10207 89
= 10189 10180
imp 10209 89
all 10210
imp 10211 89
* 10180 5
= 10189 10213
imp 10214 89
all 10215
imp 10216 89
imp 10212 10217
* 2030 1400
s 10219
* 10220 1
= 10221 17
imp 10222 89
all 10223
imp 10224 89
= 10221 69
imp 10226 89
all 10227
imp 10228 89
imp 10225 10229
all 10230
spec 1026 5926 1912
spec 10231 10096 10232
spec 10218 7757 10233
* 5926 17
= 10235 10096
spec 10206 17 1912
mp 10236 10237 1912
intro 10238
mp 10208 10234 10239
subst 10193 10194 10097 10203 10240
subst 10185 137 1 10186 10241
mp 10134 1912 10242
intro 10243
mp 10129 10178 10244
intro 10245
dne 10246
subst 10095 10097 10101 10127 10247
intro 10248
gen 10249
mp 10087 10090 10250
intro 10251
mp 10077 1912 10252
intro 10253
gen 10254
mp 9974 1912 10255
intro 10256
dne 10257
mp 10061 1912 10258
intro 10259
gen 10260
mp 9977 10046 10261
intro 10262
dne 10263
mp 9970 1912 10264
intro 10265
gen 10266
mp 9897 9955 10267
intro 10268
dne 10269
intro 10270
intro 10271
gen 10272
mp 9912 9951 10273
mp 9900 9904 10274
intro 10275
intro 10276
gen 10277
gen 10278
mp 1157 9893 10279
intro 10280
* 17 736
+ 10282 5
* 122 10283
s 10284
= 10285 1
* 17 17
* 5 10287
* 1 10288
+ 4876 8988
+ 10289 10290
+ 51 10291
s 355
* 10293 736
= 1 10294
= 10294 1
+ 51 8988
+ 51 4876
* 10297 10298
+ 51 8966
+ 51 8964
* 10300 10301
= 10302 1
+ 10289 8988
+ 10298 10304
* 5 8969
+ 10306 8966
+ 10301 10307
= 10308 1
+ 4876 10304
+ 51 10310
+ 8964 10307
+ 51 10312
= 10313 384
+ 10306 1
+ 8964 10315
+ 8964 1
+ 10306 10317
= 10316 10318
+ 5045 8
+ 5045 1
+ 5 10321
= 10320 10322
all 10323
spec 34 4876 1912
spec 10324 10289 10325
spec 10319 8988 10326
refl 10311
law 10328
subst 10314 10310 10291 10327 10329
+ 10301 1
+ 51 10317
= 10331 10332
+ 8510 1
= 10334 9799
all 10335
spec 23 51 1912
spec 10336 4876 10337
spec 10333 10304 10338
subst 10309 10311 10292 10330 10339
* 51 10298
* 8988 10298
+ 10341 10342
* 51 10301
* 8966 10301
+ 10344 10345
= 10346 1
+ 10298 10342
+ 10301 10345
= 10349 10331
= 10345 1
+ 8988 10289
+ 8966 1
+ 1 8966
= 10353 10354
spec 15 8988 1912
spec 10355 10289 10356
* 8988 4876
+ 9273 10358
* 8966 51
* 8966 8964
+ 10360 10361
= 10362 1
+ 8988 10358
+ 8966 10361
= 10365 10353
= 10361 1
* 1 10287
* 5 10368
* 5 8968
* 17 10370
= 10371 1
* 64 10287
spec 9282 10287 9283
* 59 10287
* 69 8968
* 1 8968
= 10376 10377
= 70 4876
spec 66 5 1912
spec 10379 1 10380
refl 10375
law 10382
subst 10378 59 64 10381 10383
= 1 10376
* 158 1
* 122 59
= 10386 10387
all 10388
spec 86 5 1912
spec 10389 1 10390
spec 84 10287 10391
subst 10385 10375 10369 10392 10383
subst 10372 10375 10373 10384 10393
subst 10372 10373 10289 10374 10394
* 17 4876
* 5 10396
* 122 8964
* 17 10398
= 10399 70
= 10398 1
* 4876 17
* 8964 1
* 5 496
= 10403 10404
spec 85 17 3402
spec 10405 17 10406
* 70 17
* 158 122
= 10409 1639
= 496 1639
spec 66 17 1912
spec 10411 1 10412
refl 10408
law 10414
subst 10410 70 4876 10413 10415
= 1 10409
spec 9212 1 9213
spec 10388 17 10418
subst 10417 10408 10396 10419 10415
subst 10401 10408 10402 10416 10420
subst 10401 10402 10368 10407 10421
refl 10397
law 10423
subst 10400 10396 10368 10422 10424
* 17 496
= 9300 10426
spec 10389 17 10390
spec 10427 4876 10428
subst 10367 10397 10369 10425 10429
subst 10367 10369 10289 10395 10430
refl 10364
law 10432
subst 10366 10358 10289 10431 10433
+ 1 10361
= 10362 10435
spec 53 8988 1912
refl 10359
law 10438
subst 10436 9273 8988 10437 10439
subst 10363 10364 10352 10434 10440
* 8966 384
+ 10360 9300
= 10442 10443
* 8990 8
* 8990 5
+ 10446 9209
= 10445 10447
all 10448
spec 74 8988 1912
spec 10449 51 10450
spec 10444 4876 10451
subst 10351 10359 10352 10441 10452
subst 10351 10352 10304 10357 10453
refl 10348
law 10455
subst 10350 10342 10304 10454 10456
+ 1 10345
= 10346 10458
= 10344 1
* 51 51
* 51 4876
+ 10461 10462
* 51 8964
+ 10461 10464
= 10465 1
+ 51 10462
+ 51 10464
= 10468 384
spec 56 4876 1912
refl 10467
law 10471
subst 10469 10462 4876 10470 10472
+ 1 10464
= 10465 10474
spec 56 51 1912
refl 10463
law 10477
subst 10475 10461 51 10476 10478
subst 10466 10467 10298 10473 10479
* 51 384
+ 10461 55
= 10481 10482
spec 9768 51 9769
spec 10483 4876 10484
subst 10460 10463 10298 10480 10485
refl 10343
law 10487
subst 10459 10341 10298 10486 10488
subst 10347 10348 10305 10457 10489
* 10300 1
+ 55 9300
= 10491 10492
spec 8514 8988 8515
spec 10493 10298 10494
subst 10303 10343 10305 10490 10495
subst 10303 10305 10292 10340 10496
* 10297 1125
* 10300 736
= 10499 10491
= 736 1
+ 4876 51
+ 1 8964
= 10317 10503
spec 15 4876 1912
spec 10504 51 10505
s 4876
+ 8964 51
= 1 10508
= 10508 1
+ 4876 0
s 10511
+ 8964 0
s 10513
= 10514 203
add0 4876
law 10516
refl 10512
law 10518
subst 10515 10511 4876 10517 10519
addS 4876 0
law 10521
subst 10510 10512 10507 10520 10522
refl 10502
law 10524
subst 10509 10502 10507 10523 10525
= 736 203
refl 1125
law 10528
subst 10527 70 4876 10413 10529
subst 10501 10507 10502 10526 10530
subst 10501 10502 10298 10506 10531
refl 10498
law 10533
subst 10500 1125 10298 10532 10534
* 1 736
= 10294 10536
= 10293 1
+ 8988 51
spec 10355 51 10356
s 8988
+ 8966 51
= 1 10542
= 10542 1
+ 8988 0
s 10545
+ 8966 0
s 10547
= 10548 203
add0 8988
law 10550
refl 10546
law 10552
subst 10549 10545 8988 10551 10553
addS 8988 0
law 10555
subst 10544 10546 10541 10554 10556
refl 10539
law 10558
subst 10543 10539 10541 10557 10559
= 10293 203
spec 10411 5 10412
refl 725
law 10563
subst 10561 69 8988 10562 10564
subst 10538 10541 10539 10560 10565
subst 10538 10539 10297 10540 10566
refl 1130
law 10568
subst 10537 725 10297 10567 10569
subst 10296 10498 10299 10535 10570
subst 10296 10299 10292 10497 10571
subst 10295 1130 10292 10572 10569
+ 10291 51
+ 8964 8966
+ 10306 10575
+ 10576 51
= 10577 1
+ 51 10290
+ 10289 10579
+ 10306 384
+ 51 10315
= 10581 10582
* 17 8993
+ 10584 8
+ 10584 1
+ 5 10586
= 10585 10587
all 10588
spec 34 10289 1912
spec 10589 51 10590
spec 10583 10290 10591
+ 10290 51
+ 10289 10593
+ 10575 51
+ 10306 10595
= 10596 10315
= 10595 1
+ 4876 10297
+ 8964 384
= 10600 10332
spec 10324 51 10325
spec 10601 8988 10602
+ 4876 10539
+ 8964 10542
= 10605 10317
refl 10604
law 10607
subst 10606 10539 10297 10540 10608
+ 10575 1
+ 8964 10353
= 10610 10611
+ 5045 5
+ 10613 1
= 10614 10320
all 10615
spec 23 4876 1912
spec 10616 8988 10617
spec 10612 51 10618
subst 10598 10604 10599 10609 10619
subst 10598 10599 10579 10603 10620
refl 10594
law 10622
subst 10597 10593 10579 10621 10623
+ 10576 1
+ 10306 10610
= 10625 10626
+ 10584 5
+ 10628 1
= 10629 10585
all 10630
spec 23 10289 1912
spec 10631 10290 10632
spec 10627 51 10633
subst 10578 10594 10580 10624 10634
subst 10578 10580 10292 10592 10635
s 10291
= 1 10577
+ 10291 0
s 10639
+ 10576 0
s 10641
= 10642 203
add0 10291
law 10644
refl 10640
law 10646
subst 10643 10639 10291 10645 10647
addS 10291 0
law 10649
subst 10578 10640 10637 10648 10650
refl 10574
law 10652
subst 10638 10574 10637 10651 10653
= 10285 203
= 10284 1
* 1 8988
+ 10657 5
+ 1 10658
* 17 10659
* 5 8966
+ 10661 17
+ 5 10662
* 122 10663
= 10664 1
* 17 10658
+ 70 10666
* 122 10662
+ 158 10668
= 10669 1
+ 4876 10666
+ 8964 10668
= 10672 10317
= 10668 1
* 17 10657
+ 10675 69
* 122 10661
+ 10677 355
= 10678 1
+ 10289 69
+ 10306 355
= 10681 10315
refl 10680
law 10683
subst 10682 69 8988 10562 10684
+ 1 355
= 10678 10686
= 10677 1
* 17 8988
* 1 10689
* 5 9662
= 10691 59
= 9662 1
* 8988 17
spec 10427 17 10428
* 69 17
= 9668 1639
refl 10696
law 10698
subst 10697 69 8988 10562 10699
= 1 9668
* 355 1
* 122 70
= 10702 10703
spec 9212 5 9213
spec 10704 17 10705
subst 10701 10696 10689 10706 10699
subst 10693 10696 10694 10700 10707
subst 10693 10694 10288 10695 10708
refl 10690
law 10710
subst 10692 10689 10288 10709 10711
* 4876 8988
spec 10405 8988 10406
* 70 8988
* 158 8966
= 10716 8967
refl 10715
law 10718
subst 10717 70 4876 10413 10719
= 1 10716
spec 10388 8988 10418
subst 10721 10715 10675 10722 10719
subst 10688 10715 10713 10720 10723
subst 10688 10713 10690 10714 10724
subst 10688 10690 10289 10712 10725
refl 10676
law 10727
subst 10687 10675 10289 10726 10728
subst 10679 10680 10304 10685 10729
+ 10661 1
* 122 10731
+ 10677 496
= 10732 10733
spec 9182 10657 9183
spec 10734 5 10735
subst 10674 10676 10304 10730 10736
refl 10671
law 10738
subst 10673 10666 10304 10737 10739
+ 1 10668
= 10669 10741
refl 10667
law 10743
subst 10742 70 4876 10413 10744
subst 10670 10671 10310 10740 10745
spec 9182 1 9183
spec 8362 10658 10747
subst 10665 10667 10310 10746 10748
subst 10665 10310 10291 10327 10749
= 10284 496
= 10283 1
+ 10658 1
+ 10662 5
= 10754 1
+ 10657 13
+ 10661 8
+ 5 10731
= 10757 10758
* 17 8990
+ 10760 8
+ 10760 1
+ 5 10762
= 10761 10763
all 10764
spec 34 10657 1912
spec 10765 1 10766
spec 10759 5 10767
+ 10657 8
+ 10661 18
= 10770 10731
refl 10769
law 10772
subst 10771 8 13 8552 10773
+ 10662 1
+ 10661 25
= 10775 10776
+ 10760 5
+ 10778 1
= 10779 10761
all 10780
spec 23 10657 1912
spec 10781 5 10782
spec 10777 1 10783
subst 10755 10769 10756 10774 10784
subst 10755 10756 10659 10768 10785
= 10283 13
= 10282 1
* 5 10298
* 17 10301
= 10790 1
+ 5 10657
spec 7671 10657 7672
* 5 4876
+ 8346 10794
* 17 8964
+ 8349 10796
= 10797 1
+ 5 10794
+ 17 10796
= 10800 25
= 10796 1
* 64 17
spec 9282 17 9283
* 59 17
* 69 122
= 10806 1639
refl 10805
law 10808
subst 10807 59 64 10381 10809
= 1 10806
spec 84 17 10391
subst 10811 10805 10794 10812 10809
subst 10802 10805 10803 10810 10813
subst 10802 10803 10657 10804 10814
refl 10799
law 10816
subst 10801 10794 10657 10815 10817
+ 1 10796
= 10797 10819
refl 10795
law 10821
subst 10820 8346 5 3198 10822
subst 10798 10799 10792 10818 10823
spec 8378 4876 8379
subst 10791 10795 10792 10824 10825
subst 10791 10792 10658 10793 10826
= 10282 70
refl 1126
law 10829
subst 10828 1125 10298 10532 10830
subst 10788 10789 10658 10827 10831
refl 1127
law 10833
subst 10787 1126 10658 10832 10834
subst 10752 10753 10659 10786 10835
refl 1128
law 10837
subst 10751 1127 10659 10836 10838
subst 10656 10660 10291 10750 10839
refl 1129
law 10841
subst 10655 1128 10291 10840 10842
subst 10286 10637 10574 10654 10843
subst 10286 10574 10292 10636 10844
subst 10286 10292 1130 10573 10845
gen 10846
gen 10847
gen 10848
mp 1134 10281 10849
intro 10850
* 5296 5
* 5926 1
s 10853
= 10852 10854
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
= 58 229
imp 10862 89
all 10863
spec 6719 203 1912
spec 394 1 1912
mp 394 10865 10866
= 123 137
imp 10868 89
all 10869
imp 10870 89
imp 1313 196
imp 354 10872
spec 9937 17 9938
spec 10873 122 10874
+ 203 5
= 10876 17
spec 292 5 1912
+ 6 17
= 10879 1
+ 51 13
+ 178 5
= 1 10882
= 10882 1
+ 3469 5
= 10885 1
+ 51 18
= 10887 384
refl 9799
law 10889
subst 10888 8 13 8552 10890
+ 3469 1
+ 51 25
= 10892 10893
spec 10336 5 10337
spec 10894 1 10895
subst 10886 9799 10881 10891 10896
= 10882 13
= 178 1
spec 7671 51 7672
= 1 3497
= 3497 1
s 275
= 3505 203
add0 5
law 10905
refl 10903
law 10907
subst 10904 275 5 10906 10908
addS 5 0
law 10910
subst 10902 10903 6 10909 10911
refl 490
law 10913
subst 10901 490 6 10912 10914
subst 10899 490 8510 10900 10915
refl 7
law 10917
subst 10898 6 8510 10916 10918
subst 10884 10334 10881 10897 10919
subst 10883 7 10881 10920 10918
+ 384 5
spec 10336 1 10337
spec 10335 5 10923
= 10879 42
= 6 1
spec 15 1 1912
spec 14 51 10927
= 1 490
= 490 1
+ 1 0
s 10931
= 10903 203
add0 1
law 10934
refl 10932
law 10936
subst 10933 10931 1 10935 10937
addS 1 0
law 10939
subst 10930 10932 203 10938 10940
refl 491
law 10942
subst 10929 491 203 10941 10943
subst 10926 491 384 10928 10944
refl 10876
law 10946
subst 10925 203 384 10945 10947
subst 10880 10922 10881 10924 10948
subst 10880 10881 7 10921 10949
subst 10880 7 17 1912 10950
mp 10877 10878 10951
intro 10952
mp 294 10875 10953
mp 10871 10954 1912
mp 335 10867 10955
* 6873 5
s 10204
= 10957 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
* 5296 1
* 5295 5295
* 5295 10967
s 10968
= 10966 10969
imp 10970 89
all 10971
= 384 5295
imp 10973 89
all 10974
imp 10975 89
spec 1083 1103 1912
= 384 442
imp 10978 89
all 10979
imp 10980 89
imp 388 10981
imp 7867 10982
spec 703 178 1912
spec 10983 229 10984
mp 7863 10985 7898
mp 6766 10986 1912
mp 10976 10977 10987
* 437 1367
s 10989
* 10990 5
s 10189
= 10991 10992
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
* 435 17
* 435 6872
* 11000 11001
+ 11002 5
* 6873 11003
= 11004 10958
imp 11005 89
all 11006
imp 11007 89
* 312 5295
* 2739 11009
+ 11010 1
spec 10997 11011 1912
* 5296 11011
* 5926 11010
s 11014
= 11013 11015
spec 11006 11010 1912
= 11004 1
* 5296 11010
+ 11019 10966
* 6873 11002
+ 11021 10957
= 11022 1
+ 11019 10969
* 6872 6872
* 6872 11025
s 11026
+ 11021 11027
= 11028 1
* 1217 11010
s 11030
+ 11019 11031
* 5864 11002
s 11033
+ 11021 11034
= 11035 1
+ 5296 1217
* 11037 11010
s 11038
+ 6873 5864
* 11040 11002
s 11041
* 1 11002
s 11043
= 11042 11044
= 1 5955
= 5955 1
+ 312 178
* 11048 228
s 11049
+ 435 312
* 11051 226
s 11052
= 11053 1
+ 5295 1217
s 11055
= 1 11040
+ 6873 1
+ 6872 1
s 11059
= 11058 11060
spec 11 5295 1912
spec 11061 1217 11062
refl 11037
law 11064
subst 11057 11037 11056 11063 11065
= 11053 203
* 11051 1
+ 445 400
= 11068 11069
+ 437 5
* 11071 1
+ 7474 59
= 11072 11073
all 11074
spec 80 312 1912
spec 11075 178 11076
spec 11070 228 11077
refl 11050
law 11079
subst 11067 11049 11055 11078 11080
subst 11054 11056 11037 11066 11081
s 3294
= 5955 11083
+ 312 17
s 11085
= 1 11051
addS 312 17
law 11088
refl 11048
law 11090
subst 11087 11048 11086 11089 11091
= 437 203
+ 435 122
= 1 11094
refl 11085
law 11096
subst 11095 11085 137 1912 11097
refl 435
law 11099
subst 11093 137 11085 11098 11100
subst 8521 11086 11048 11092 11101
refl 5926
law 11103
subst 11084 435 11048 11102 11104
subst 11047 11050 11037 11082 11105
subst 11046 5926 11037 11106 11104
refl 11039
law 11108
subst 11045 11037 5926 11107 11109
+ 11019 11030
s 11111
+ 11021 11033
s 11113
= 11114 203
= 1 11041
* 11040 1
* 6873 1
* 5864 1
+ 11118 11119
= 11117 11120
+ 10990 5
* 11122 1
* 10990 1
+ 11124 59
= 11123 11125
all 11126
spec 80 5296 1912
spec 11127 1217 11128
spec 11121 11010 11129
refl 11038
law 11131
subst 11116 11038 11111 11130 11132
refl 11112
law 11134
subst 11115 11111 11038 11133 11135
addS 11019 11030
law 11137
subst 11036 11112 11039 11136 11138
subst 11036 11039 11015 11110 11139
+ 11021 203
= 11028 11141
= 1 11033
= 11033 1
* 178 2739
* 228 11009
* 11145 11146
* 226 11001
* 1 11148
= 11149 11026
* 312 11000
= 1 11151
= 11151 1
* 178 5
* 312 11154
* 312 17
* 435 11156
= 11157 445
refl 11155
law 11159
subst 11158 11154 228 1912 11160
+ 10661 8964
+ 8988 11162
+ 5 11163
= 1 11157
= 11157 1
+ 5 8988
* 3471 11167
* 3527 8971
= 11169 1
+ 11167 11162
+ 8971 1
+ 17 10353
= 11172 11173
spec 8252 8988 8253
spec 11174 11162 11175
* 51 11167
* 122 11167
+ 11177 11178
* 51 8971
* 137 8971
+ 11180 11181
= 11182 1
+ 11167 11178
+ 8971 11181
= 11185 11172
= 11181 1
+ 8964 10661
+ 1 5045
= 10321 11189
spec 15 8964 1912
spec 11190 10661 11191
* 122 8988
+ 158 11193
* 137 8966
+ 156 11195
= 11196 1
+ 8964 11193
+ 5045 11195
= 11199 10321
= 11195 1
* 5 355
* 17 461
= 11203 70
refl 11202
law 11205
subst 11204 355 8966 9369 11206
* 8964 17
* 5045 1
* 17 815
= 11209 11210
spec 10389 122 10390
spec 11211 17 11212
* 158 17
* 156 122
= 11215 1639
refl 11214
law 11217
subst 11216 158 8964 9697 11218
= 1 11215
* 156 1
* 137 70
= 11221 11222
spec 3419 5 3420
spec 11223 17 11224
subst 11220 11214 11193 11225 11218
subst 11201 11214 11208 11219 11226
subst 11201 11208 11202 11213 11227
subst 11201 11202 10661 11207 11228
refl 11198
law 11230
subst 11200 11193 10661 11229 11231
+ 1 11195
= 11196 11233
refl 11194
law 11235
subst 11234 158 8964 9697 11236
subst 11197 11198 11188 11232 11237
* 137 25
+ 156 815
= 11239 11240
* 229 8
+ 781 783
= 11242 11243
all 11244
spec 74 122 1912
spec 11245 5 11246
spec 11241 8988 11247
subst 11187 11194 11188 11238 11248
subst 11187 11188 11162 11192 11249
refl 11184
law 11251
subst 11186 11178 11162 11250 11252
+ 1 11181
= 11182 11254
= 11180 1
* 51 8988
+ 953 11257
+ 4265 9743
= 11259 1
+ 5 11257
+ 17 9743
= 11262 25
spec 56 8988 1912
refl 11261
law 11265
subst 11263 11257 8988 11264 11266
+ 1 9743
= 11259 11268
refl 11258
law 11270
subst 11269 953 5 9757 11271
subst 11260 11261 11167 11267 11272
spec 9764 8988 9770
subst 11256 11258 11167 11273 11274
refl 11179
law 11276
subst 11255 11177 11167 11275 11277
subst 11183 11184 11171 11253 11278
spec 9864 11167 9865
subst 11170 11179 11171 11279 11280
subst 11170 11171 11164 11176 11281
* 3471 11154
* 3527 11156
= 11284 9862
= 11156 1
* 3469 5
* 3471 17
= 11288 1
+ 953 69
+ 4265 355
= 11291 1
+ 5 69
+ 17 355
= 11294 25
refl 11293
law 11296
subst 11295 69 8988 10562 11297
= 11291 10686
refl 11290
law 11300
subst 11299 953 5 9757 11301
subst 11292 11293 11167 11298 11302
= 9844 9847
spec 8514 17 8515
spec 11304 5 11305
subst 11289 11290 11167 11303 11306
= 11156 4876
refl 11154
law 11309
subst 11308 178 3469 3517 11310
subst 11286 11287 11167 11307 11311
refl 11283
law 11313
subst 11285 11154 11167 11312 11314
* 1 11156
= 11157 11316
subst 11317 312 3471 9343 11160
subst 11166 11283 11168 11315 11318
subst 11166 11168 11164 11282 11319
subst 11165 11155 11164 11320 11160
+ 5 8964
* 3469 11322
+ 17 5045
* 3471 11324
= 11325 1
+ 8988 10661
+ 11322 11327
+ 8966 10760
+ 11324 11329
= 11330 1
+ 8964 11327
+ 5 11332
+ 5045 11329
+ 17 11334
= 11335 25
= 11334 1
+ 8988 11188
+ 5045 10760
+ 8966 11339
= 11340 10353
refl 11338
law 11342
subst 11341 11188 11162 11192 11343
+ 5045 10353
+ 8966 10321
= 11345 11346
+ 1474 8
+ 1474 1
+ 5 11349
= 11348 11350
all 11351
spec 34 8964 1912
spec 11352 8988 11353
spec 11347 10661 11354
subst 11337 11338 11163 11344 11355
refl 11333
law 11357
subst 11336 11332 11163 11356 11358
+ 11324 1
+ 17 10321
= 11360 11361
spec 8252 8964 8253
spec 11362 11327 11363
subst 11331 11333 11164 11359 11364
* 51 11322
* 17 11322
+ 11366 11367
* 51 11324
* 122 11324
+ 11369 11370
= 11371 1
+ 11322 11367
+ 11324 11370
= 11374 11360
= 11370 1
+ 69 10796
* 122 5045
+ 355 11378
= 11379 1
+ 8988 10796
+ 8966 11378
= 11382 10353
= 11378 1
* 8988 122
spec 10427 122 10428
* 355 137
= 11387 2435
refl 10806
law 11389
subst 11388 69 8988 10562 11390
= 1 11387
spec 10704 122 10705
subst 11392 10806 10796 11393 11390
subst 11384 10806 11385 11391 11394
subst 11384 11385 10661 11386 11395
refl 11381
law 11397
subst 11383 10796 10661 11396 11398
+ 1 11378
= 11379 11400
refl 11377
law 11402
subst 11401 69 8988 10562 11403
subst 11380 11381 11327 11399 11404
* 122 25
+ 355 496
= 11406 11407
spec 9182 5 9183
spec 11408 8964 11409
subst 11376 11377 11327 11405 11410
refl 11373
law 11412
subst 11375 11367 11327 11411 11413
+ 1 11370
= 11371 11415
= 11369 1
+ 953 10464
* 51 5045
+ 4265 11419
= 11420 1
+ 5 10464
+ 17 11419
= 11423 25
spec 56 8964 1912
refl 11422
law 11426
subst 11424 10464 8964 11425 11427
+ 1 11419
= 11420 11429
refl 11418
law 11431
subst 11430 953 5 9757 11432
subst 11421 11422 11322 11428 11433
spec 9764 8964 9770
subst 11417 11418 11322 11434 11435
refl 11368
law 11437
subst 11416 11366 11322 11436 11438
subst 11372 11373 11328 11414 11439
spec 11304 11322 11305
subst 11326 11368 11328 11440 11441
subst 11326 11328 11164 11365 11442
* 3469 2739
* 3471 11000
= 11445 9844
= 11000 1
* 3471 5
* 3527 17
= 11449 1
+ 953 158
+ 4265 156
= 11452 1
+ 5 158
+ 17 156
= 11455 25
refl 11454
law 11457
subst 11456 158 8964 9697 11458
+ 1 156
= 11452 11460
refl 11451
law 11462
subst 11461 953 5 9757 11463
subst 11453 11454 11322 11459 11464
spec 9864 5 9865
subst 11450 11451 11322 11465 11466
= 11000 4876
refl 2739
law 11469
subst 11468 312 3471 9343 11470
subst 11447 11448 11322 11467 11471
refl 11444
law 11473
subst 11446 2739 11322 11472 11474
* 1 11000
= 11151 11476
refl 11145
law 11478
subst 11477 178 3469 3517 11479
subst 11153 11444 11323 11475 11480
subst 11153 11323 11164 11443 11481
subst 11153 11164 11155 11321 11482
subst 11153 11155 5295 11161 11483
subst 11152 11145 5295 11484 11479
* 6872 1
= 11486 11026
= 1 11148
= 11148 1
* 228 312
* 11490 5295
* 226 435
* 11492 6872
* 1 6872
= 11493 11494
* 226 1
= 11496 3294
spec 66 228 1912
spec 11497 312 11498
refl 11491
law 11500
subst 11495 11490 5295 11499 11501
= 1 11493
* 11492 1
* 226 445
= 11504 11505
* 1367 5
* 11507 1
* 1367 59
= 11508 11509
all 11510
spec 86 228 1912
spec 11511 312 11512
spec 11506 5295 11513
subst 11503 11491 11146 11514 11501
subst 11489 11491 10967 11502 11515
refl 11146
law 11517
subst 11488 11146 10967 11516 11518
refl 10968
law 11520
subst 11487 10967 11146 11519 11521
subst 11150 5295 11145 11485 11522
* 11000 1
* 5864 11524
* 11151 11496
= 11525 11526
* 5910 59
* 1367 1
* 442 11529
= 11528 11530
all 11531
* 4179 59
* 1612 70
= 11533 11534
all 11535
all 11536
spec 1090 178 1912
spec 11537 228 11538
spec 11532 2739 11539
spec 11527 11009 11540
subst 11144 11147 10968 11523 11541
refl 11030
law 11543
subst 11143 11030 10968 11542 11544
refl 11024
law 11546
subst 11142 10968 11030 11545 11547
subst 11029 11032 11015 11140 11548
+ 11021 1
= 11022 11550
refl 11020
law 11552
subst 11551 10966 10969 1912 11553
subst 11023 11024 11015 11549 11554
+ 11002 1
* 6873 11556
+ 11021 11118
= 11557 11558
* 10990 8
+ 10991 11124
= 11560 11561
all 11562
spec 74 5296 1912
spec 11563 11010 11564
spec 11559 1 11565
subst 11018 11020 11015 11555 11566
mp 11016 11017 11567
intro 11568
mp 11008 11012 11569
intro 11570
mp 10999 1912 11571
intro 11572
gen 11573
mp 10972 10988 11574
intro 11575
dne 11576
mp 10965 1912 11577
intro 11578
gen 11579
mp 10864 10956 11580
intro 11581
dne 11582
mp 10861 1912 11583
intro 11584
gen 11585
mp 430 1912 11586
intro 11587
dne 11588
intro 11589
intro 11590
intro 11591
intro 11592
gen 11593
gen 11594
gen 11595
gen 11596
mp 1124 10851 11597
intro 11598
* 461 69
= 11600 1
* 122 83
* 122 69
* 137 11603
= 11604 1
* 122 9281
* 156 158
= 1 11607
spec 11223 70 11224
refl 1086
law 11610
subst 11608 1086 11606 11609 11611
= 11604 815
= 11603 1
* 17 158
= 1 11615
= 11615 1
= 11615 70
refl 9281
law 11619
subst 11618 70 4876 10413 11620
subst 11617 10794 10657 10815 11621
subst 11616 9281 10657 11622 11620
* 17 64
= 11193 1
* 1 69
= 11202 59
refl 11626
law 11628
subst 11627 69 8988 10562 11629
* 4876 5
spec 10405 5 10406
* 70 5
= 11214 4876
refl 11633
law 11635
subst 11634 70 4876 10413 11636
= 1 11214
spec 10388 5 10418
subst 11638 11633 11624 11639 11636
subst 11625 11633 11631 11637 11640
subst 11625 11631 11626 11632 11641
subst 11625 11626 10657 11630 11642
= 11603 496
refl 83
law 11645
subst 11644 59 64 10381 11646
subst 11614 11624 10657 11643 11647
subst 11614 10657 9281 11623 11648
refl 11602
law 11650
subst 11613 83 9281 11649 11651
subst 11605 11606 1086 11612 11652
spec 9677 59 9678
subst 11601 11602 1086 11653 11654
gen 11655
gen 11656
gen 11657
gen 11658
mp 1091 11599 11659
intro 11660
spec 389 1 1912
mp 388 11662 1912
* 178 1
* 17 10287
s 11665
= 11664 11666
imp 11667 89
all 11668
imp 11669 89
s 59
* 6 11671
= 11672 1078
spec 11668 11671 1912
s 64
* 203 11675
* 1 1
* 1 11677
s 11678
= 11676 11679
subst 2486 5 203 1912 2494
* 6 5
s 11682
* 5541 11683
= 11684 1
+ 11677 11678
+ 11677 11686
+ 11677 11687
+ 1 11688
+ 1 11689
+ 1 11690
+ 51 11691
+ 51 11692
* 203 203
* 203 11694
s 11695
* 6 6
* 6 11697
s 11698
= 1 11699
= 11699 1
+ 11692 51
+ 1076 1077
+ 1076 11703
+ 1076 11704
+ 5 11705
+ 5 11706
+ 5 11707
+ 51 11708
+ 11709 51
= 11710 1
+ 11691 51
+ 51 11712
+ 11708 51
+ 51 11714
= 11715 384
= 11714 1
+ 51 11690
+ 1 11718
spec 9800 11690 9802
+ 11690 51
+ 1 11721
+ 11707 51
+ 5 11723
= 11724 8
= 11723 1
+ 51 11689
+ 1 11727
spec 9800 11689 9802
+ 11689 51
+ 1 11730
+ 11706 51
+ 5 11732
= 11733 8
= 11732 1
+ 51 11688
+ 1 11736
spec 9800 11688 9802
+ 11688 51
+ 1 11739
+ 11705 51
+ 5 11741
= 11742 8
= 11741 1
+ 51 11687
+ 11677 11745
+ 1076 384
+ 1076 1
+ 51 11748
= 11747 11749
+ 10287 8
+ 10287 1
+ 5 11752
= 11751 11753
all 11754
spec 34 11677 1912
spec 11755 51 11756
spec 11750 11687 11757
+ 11687 51
+ 11677 11759
+ 11704 51
+ 1076 11761
= 11762 11748
= 11761 1
+ 51 11686
+ 11677 11765
spec 11750 11686 11757
+ 11686 51
+ 11677 11768
+ 11703 51
+ 1076 11770
= 11771 11748
= 11770 1
+ 51 11678
+ 11677 11774
spec 11750 11678 11757
+ 11678 51
+ 11677 11777
+ 1077 51
+ 1076 11779
= 11780 11748
+ 1077 1
+ 1 1077
= 11782 11783
spec 15 11678 1912
spec 11784 51 11785
refl 11778
law 11787
subst 11781 11777 11774 11786 11788
+ 11703 1
+ 1076 11782
= 11790 11791
+ 10287 5
+ 11793 1
= 11794 11751
all 11795
spec 23 11677 1912
spec 11796 11678 11797
spec 11792 51 11798
subst 11773 11778 11775 11789 11799
subst 11773 11775 11765 11776 11800
refl 11769
law 11802
subst 11772 11768 11765 11801 11803
+ 11704 1
+ 1076 11790
= 11805 11806
spec 11796 11686 11797
spec 11807 51 11808
subst 11764 11769 11766 11804 11809
subst 11764 11766 11745 11767 11810
refl 11760
law 11812
subst 11763 11759 11745 11811 11813
+ 11705 1
+ 1076 11805
= 11815 11816
spec 11796 11687 11797
spec 11817 51 11818
subst 11744 11760 11746 11814 11819
subst 11744 11746 11736 11758 11820
refl 11740
law 11822
subst 11743 11739 11736 11821 11823
+ 11706 1
+ 5 11815
= 11825 11826
spec 22 11688 8295
spec 11827 51 11828
subst 11735 11740 11737 11824 11829
subst 11735 11737 11727 11738 11830
refl 11731
law 11832
subst 11734 11730 11727 11831 11833
+ 11707 1
+ 5 11825
= 11835 11836
spec 22 11689 8295
spec 11837 51 11838
subst 11726 11731 11728 11834 11839
subst 11726 11728 11718 11729 11840
refl 11722
law 11842
subst 11725 11721 11718 11841 11843
+ 11708 1
+ 5 11835
= 11845 11846
spec 22 11690 8295
spec 11847 51 11848
subst 11717 11722 11719 11844 11849
subst 11717 11719 11692 11720 11850
refl 11713
law 11852
subst 11716 11712 11692 11851 11853
+ 11709 1
+ 51 11845
= 11855 11856
spec 10336 11691 10337
spec 11857 51 11858
subst 11711 11713 11693 11854 11859
s 11692
= 1 11710
+ 11692 0
s 11863
+ 11709 0
s 11865
= 11866 203
add0 11692
law 11868
refl 11864
law 11870
subst 11867 11863 11692 11869 11871
addS 11692 0
law 11873
subst 11711 11864 11861 11872 11874
refl 11702
law 11876
subst 11862 11702 11861 11875 11877
= 11699 203
= 11698 1
+ 1 11677
+ 1 11881
+ 51 11882
* 384 11883
+ 5 1076
+ 5 11885
+ 51 11886
* 8510 11887
= 11888 1
+ 1 11687
+ 11883 11890
+ 5 11704
+ 11887 11892
= 11893 1
+ 11882 11890
+ 51 11895
+ 11886 11892
+ 51 11897
= 11898 384
= 11897 1
+ 11881 11890
+ 1 11901
+ 11885 11892
+ 5 11903
= 11904 8
= 11903 1
+ 11677 11890
+ 1 11907
+ 1076 11892
+ 5 11909
= 11910 8
+ 1076 8
+ 5 11748
= 11912 11913
spec 11755 1 11756
spec 11914 11687 11915
refl 11908
law 11917
subst 11911 11907 11689 11916 11918
+ 11885 1
= 11920 11913
spec 22 11677 8295
spec 11921 11890 11922
subst 11906 11908 11690 11919 11923
refl 11902
law 11925
subst 11905 11901 11690 11924 11926
+ 11886 1
+ 5 11920
= 11928 11929
spec 22 11881 8295
spec 11930 11890 11931
subst 11900 11902 11691 11927 11932
refl 11896
law 11934
subst 11899 11895 11691 11933 11935
+ 11887 1
+ 51 11928
= 11937 11938
spec 10336 11882 10337
spec 11939 11890 11940
subst 11894 11896 11692 11936 11941
* 51 11883
* 1 11883
+ 11943 11944
* 51 11887
* 5 11887
+ 11946 11947
= 11948 1
+ 11883 11944
+ 11887 11947
= 11951 11937
= 11947 1
* 1 11882
+ 52 11954
* 5 11886
+ 8346 11956
= 11957 1
+ 1 11954
+ 5 11956
= 11960 8
= 11956 1
* 1 11881
+ 11677 11963
* 5 11885
+ 1076 11965
= 11966 11748
* 5 8
+ 1076 59
= 11968 11969
spec 73 1 8399
spec 11970 11677 11971
refl 11964
law 11973
subst 11967 11963 11686 11972 11974
spec 11970 11881 11971
subst 11962 11964 11687 11975 11976
refl 11959
law 11978
subst 11961 11954 11687 11977 11979
+ 1 11956
= 11957 11981
refl 11955
law 11983
subst 11982 52 1 8407 11984
subst 11958 11959 11890 11980 11985
spec 8414 11882 8415
subst 11953 11955 11890 11986 11987
refl 11950
law 11989
subst 11952 11944 11890 11988 11990
+ 1 11947
= 11948 11992
= 11946 1
* 51 11882
+ 10461 11995
* 51 11886
+ 10461 11997
= 11998 1
+ 51 11995
+ 51 11997
= 12001 384
= 11997 1
* 51 11881
+ 55 12004
* 51 11885
+ 953 12006
= 12007 1
+ 1 12004
+ 5 12006
= 12010 8
= 12006 1
* 51 11677
+ 55 12013
* 51 1076
+ 953 12015
= 12016 1
+ 1 12013
+ 5 12015
= 12019 8
spec 56 11677 1912
refl 12018
law 12022
subst 12020 12013 11677 12021 12023
+ 1 12015
= 12016 12025
refl 12014
law 12027
subst 12026 55 1 8896 12028
subst 12017 12018 11881 12024 12029
spec 9768 1 9769
spec 9767 11677 12031
subst 12012 12014 11881 12030 12032
refl 12009
law 12034
subst 12011 12004 11881 12033 12035
+ 1 12006
= 12007 12037
refl 12005
law 12039
subst 12038 55 1 8896 12040
subst 12008 12009 11882 12036 12041
spec 9767 11881 12031
subst 12003 12005 11882 12042 12043
refl 12000
law 12045
subst 12002 11995 11882 12044 12046
+ 1 11997
= 11998 12048
refl 11996
law 12050
subst 12049 10461 51 10476 12051
subst 11999 12000 11883 12047 12052
spec 10483 11882 10484
subst 11994 11996 11883 12053 12054
refl 11945
law 12056
subst 11993 11943 11883 12055 12057
subst 11949 11950 11891 11991 12058
spec 8514 1 8515
spec 8513 11883 12060
subst 11889 11945 11891 12059 12061
subst 11889 11891 11692 11942 12062
* 384 11694
* 8510 11697
= 12065 8511
= 11697 1
* 384 384
* 8510 8510
= 12069 1
+ 384 11881
spec 10335 11881 10923
* 1 384
+ 10481 12073
* 51 8510
* 5 8510
+ 12075 12076
= 12077 1
+ 384 12073
+ 8510 12076
= 12080 10334
= 12076 1
+ 52 11677
+ 8346 1076
+ 1 1076
= 12084 12085
refl 12083
law 12087
subst 12086 52 1 8407 12088
spec 8414 1 8415
subst 12082 12083 11881 12089 12090
refl 12079
law 12092
subst 12081 12073 11881 12091 12093
+ 1 12076
= 12077 12095
= 12075 1
+ 10461 953
= 12098 1
+ 51 55
+ 51 953
= 12101 384
refl 12100
law 12103
subst 12102 55 1 8896 12104
+ 1 953
= 12098 12106
refl 10482
law 12108
subst 12107 10461 51 10476 12109
subst 12099 12100 384 12105 12110
spec 10483 1 10484
subst 12097 10482 384 12111 12112
refl 12074
law 12114
subst 12096 10481 384 12113 12115
subst 12078 12079 12071 12094 12116
spec 8513 384 12060
subst 12070 12074 12071 12117 12118
subst 12070 12071 11883 12072 12119
* 384 203
* 8510 6
= 12122 8511
refl 12121
law 12124
subst 12123 203 384 10945 12125
* 1 6
= 11697 12127
refl 11694
law 12129
subst 12128 203 384 10945 12130
subst 12067 12121 12068 12126 12131
subst 12067 12068 11883 12120 12132
refl 12064
law 12134
subst 12066 11694 11883 12133 12135
* 1 11697
= 11698 12137
refl 11695
law 12139
subst 12138 203 384 10945 12140
subst 11880 12064 11884 12136 12141
subst 11880 11884 11692 12063 12142
refl 11696
law 12144
subst 11879 11695 11692 12143 12145
subst 11701 11861 11702 11878 12146
subst 11701 11702 11693 11860 12147
subst 11700 11696 11693 12148 12145
+ 51 384
+ 51 11881
* 12150 12151
+ 51 8510
+ 51 11885
* 12153 12154
= 12155 1
+ 1 11890
+ 51 12157
+ 12151 12158
+ 5 11892
+ 51 12160
+ 12154 12161
= 12162 1
+ 11881 12158
+ 51 12164
+ 11885 12161
+ 51 12166
= 12167 384
= 12166 1
+ 11677 12158
+ 1 12170
+ 1076 12161
+ 5 12172
= 12173 8
= 12172 1
+ 11677 12157
+ 51 12176
+ 1076 12160
+ 51 12178
= 12179 384
= 12178 1
spec 11914 11890 11915
subst 12181 11908 11690 11919 12182
refl 12177
law 12184
subst 12180 12176 11690 12183 12185
spec 11750 12157 11757
subst 12175 12177 11718 12186 12187
refl 12171
law 12189
subst 12174 12170 11718 12188 12190
spec 11921 12158 11922
subst 12169 12171 11719 12191 12192
subst 12169 11719 11692 11720 12193
refl 12165
law 12195
subst 12168 12164 11692 12194 12196
+ 12154 1
+ 51 11920
= 12198 12199
spec 10336 11881 10337
spec 12200 12158 12201
subst 12163 12165 11693 12197 12202
* 51 12151
* 384 12151
+ 12204 12205
* 51 12154
* 8510 12154
+ 12207 12208
= 12209 1
+ 12151 12205
+ 12154 12208
= 12212 12198
= 12208 1
+ 1 11686
+ 12151 12215
+ 5 11703
+ 12154 12217
= 12218 1
+ 11881 12215
+ 51 12220
+ 11885 12217
+ 51 12222
= 12223 384
= 12222 1
+ 11677 12215
+ 1 12226
+ 1076 12217
+ 5 12228
= 12229 8
spec 11914 11686 11915
refl 12227
law 12232
subst 12230 12226 11890 12231 12233
spec 11921 12215 11922
subst 12225 12227 12157 12234 12235
refl 12221
law 12237
subst 12224 12220 12157 12236 12238
spec 12200 12215 12201
subst 12219 12221 12158 12239 12240
* 1 12151
+ 12204 12242
* 5 12154
+ 12207 12244
= 12245 1
+ 12151 12242
+ 12154 12244
= 12248 12198
= 12244 1
+ 52 11963
+ 8346 11965
= 12252 1
+ 1 11963
+ 5 11965
= 12255 8
refl 12254
law 12257
subst 12256 11963 11686 11972 12258
+ 1 11965
= 12252 12260
refl 12251
law 12262
subst 12261 52 1 8407 12263
subst 12253 12254 12215 12259 12264
spec 8414 11881 8415
subst 12250 12251 12215 12265 12266
refl 12247
law 12268
subst 12249 12242 12215 12267 12269
+ 1 12244
= 12245 12271
= 12207 1
+ 10461 12004
+ 10461 12006
= 12275 1
+ 51 12004
+ 51 12006
= 12278 384
refl 12277
law 12280
subst 12279 12004 11881 12033 12281
= 12275 12037
refl 12274
law 12284
subst 12283 10461 51 10476 12285
subst 12276 12277 12151 12282 12286
spec 10483 11881 10484
subst 12273 12274 12151 12287 12288
refl 12243
law 12290
subst 12272 12204 12151 12289 12291
subst 12246 12247 12216 12270 12292
spec 8513 12151 12060
subst 12214 12243 12216 12293 12294
subst 12214 12216 12158 12241 12295
refl 12211
law 12297
subst 12213 12205 12158 12296 12298
+ 1 12208
= 12209 12300
refl 12206
law 12302
subst 12301 12204 12151 12289 12303
subst 12210 12211 12159 12299 12304
* 12153 1
+ 55 8511
= 12306 12307
spec 8514 384 8515
spec 12308 12151 12309
subst 12156 12206 12159 12305 12310
subst 12156 12159 11693 12203 12311
* 203 1
s 12313
* 12150 12314
* 12153 11683
= 12316 12306
= 11683 1
+ 11881 51
+ 11885 51
= 12320 1
+ 51 11677
+ 1 12322
spec 9800 11677 9802
+ 11677 51
+ 1 12325
+ 1076 51
+ 5 12327
= 12328 8
= 11748 12085
spec 15 11677 1912
spec 12330 51 12331
refl 12326
law 12333
subst 12329 12325 12322 12332 12334
spec 11921 51 11922
subst 12321 12326 12323 12335 12336
subst 12321 12323 12151 12324 12337
s 11881
= 1 12320
+ 11881 0
s 12341
+ 11885 0
s 12343
= 12344 203
add0 11881
law 12346
refl 12342
law 12348
subst 12345 12341 11881 12347 12349
addS 11881 0
law 12351
subst 12321 12342 12339 12350 12352
refl 12319
law 12354
subst 12340 12319 12339 12353 12355
= 11683 203
= 11682 1
* 384 1
* 8510 5
= 12360 1
+ 55 11677
+ 953 1076
= 12363 12085
refl 12362
law 12365
subst 12364 55 1 8896 12366
spec 8513 1 12060
subst 12361 12362 11881 12367 12368
= 11682 64
refl 12313
law 12371
subst 12370 203 384 10945 12372
subst 12358 12359 11881 12369 12373
refl 12314
law 12375
subst 12357 12313 11881 12374 12376
subst 12318 12339 12319 12356 12377
subst 12318 12319 12151 12338 12378
refl 12315
law 12380
subst 12317 12314 12151 12379 12381
* 1 11683
= 11684 12383
s 203
= 5541 1
+ 384 51
+ 8510 51
= 12388 1
+ 51 491
+ 51 490
= 12391 384
refl 12390
law 12393
subst 12392 491 384 10928 12394
spec 10335 51 10923
subst 12389 12390 12150 12395 12396
s 384
= 1 12388
+ 384 0
s 12400
+ 8510 0
s 12402
= 12403 203
add0 384
law 12405
refl 12401
law 12407
subst 12404 12400 384 12406 12408
addS 384 0
law 12410
subst 12389 12401 12398 12409 12411
refl 12387
law 12413
subst 12399 12387 12398 12412 12414
= 5541 203
refl 12385
law 12417
subst 12416 203 384 10945 12418
subst 12386 12398 12387 12415 12419
subst 12386 12387 12150 12397 12420
* 12385 12314
refl 12422
law 12423
subst 12384 12385 12150 12421 12424
subst 11685 12315 12152 12382 12425
subst 11685 12152 11693 12312 12426
subst 11685 11693 11696 12149 12427
subst 11680 203 5 11681 12428
mp 11673 11674 12429
intro 12430
mp 11670 1912 12431
intro 12432
gen 12433
mp 206 11663 12434
intro 12435
dne 12436
intro 12437
gen 12438
mp 1084 11661 12439
intro 12440
imp 1064 89
all 12442
= 7266 17
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 1294 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
* 203 5
spec 412 12454 1912
spec 12453 17 12455
imp 1302 89
all 12457
imp 12458 89
spec 12457 1 1912
imp 7273 1302
* 1104 1
+ 12462 5
= 12463 228
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 5010 12468
imp 12469 89
imp 12470 5019
all 12471
= 1057 226
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
imp 977 12477
imp 12478 89
= 226 979
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 977 12484
imp 12485 89
imp 12479 12486
all 12487
all 12488
spec 1068 122 1912
spec 12489 17 12490
spec 12472 5 12491
spec 12461 1 12492
mp 1064 12493 1912
mp 986 12460 12494
intro 12495
mp 12459 1912 12496
intro 12497
gen 12498
mp 12443 12456 12499
intro 12500
dne 12501
gen 12502
gen 12503
gen 12504
mp 1075 12441 12505
intro 12506
mp 1063 1912 7412
intro 12508
dne 12509
mp 977 1912 12510
mp 1061 1912 1912
intro 12512
intro 12513
mp 1063 1912 12514
intro 12515
dne 12516
spec 1177 1 1912
= 229 1
= 1 7425
subst 12520 1057 137 1912 7436
subst 12519 1057 979 7437 12521
mp 980 12518 12522
intro 12523
mp 1179 1912 12524
intro 12525
gen 12526
mp 1060 12517 12527
intro 12528
dne 12529
mp 983 12511 12530
intro 12531
intro 12532
gen 12533
gen 12534
gen 12535
gen 12536
mp 1069 12507 12537
intro 12538
= 8 312
imp 12540 89
all 12541
imp 12542 89
imp 12543 862
imp 388 12544
all 12545
imp 12546 1045
imp 12547 89
imp 12548 89
imp 388 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 1053 12554
all 12555
imp 259 862
imp 388 12557
all 12558
imp 12559 210
imp 12560 89
imp 12561 89
imp 388 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
ind 1053
= 59 178
imp 12569 89
all 12570
imp 12571 89
imp 259 12572
imp 388 12573
all 12574
imp 112 89
imp 12575 12576
imp 12577 89
imp 12578 89
imp 394 12579
imp 12580 89
spec 12565 203 1912
mp 394 1912 10866
spec 191 0 1912
imp 118 388
imp 584 12585
all 12586
spec 135 51 1912
spec 12587 1 12588
spec 12586 0 12589
mp 388 12590 1912
mp 259 12591 1912
mp 547 12584 12592
intro 12593
dne 12594
intro 12595
intro 12596
gen 12597
mp 12575 1912 12598
mp 112 12599 7248
intro 12600
mp 12578 12583 12601
intro 12602
mp 12581 12582 12603
intro 12604
mp 12567 12568 12605
= 8 435
imp 12607 89
all 12608
imp 12609 89
imp 12610 862
imp 388 12611
all 12612
imp 1313 89
imp 12613 12614
imp 12615 89
imp 12616 89
imp 388 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
* 5 178
= 384 12623
imp 12624 89
all 12625
imp 12626 89
* 17 312
= 59 12628
imp 12629 89
all 12630
imp 12631 89
imp 12543 12632
imp 388 12633
all 12634
= 123 12623
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 12635 12640
imp 12641 89
imp 12642 89
imp 12627 12643
imp 12644 89
spec 12620 12127 1912
= 384 178
imp 12647 89
all 12648
imp 12649 89
spec 702 6 2496
mp 388 12651 1912
spec 394 5 1912
mp 12650 12652 12653
mp 12627 1912 12654
= 1 178
imp 12656 89
= 70 122
imp 12658 89
all 12659
imp 12660 89
= 70 158
imp 12662 89
all 12663
imp 12664 89
imp 12661 12665
spec 1026 1 1912
spec 1025 5 12667
spec 12666 178 12668
imp 1099 850
imp 388 12670
spec 12671 1 1912
mp 388 12672 1912
spec 1028 17 10170
spec 219 178 10168
mp 12543 12675 1912
mp 12657 12676 1912
mp 399 12674 12677
mp 1041 12673 12678
mp 862 12669 12679
mp 12632 1912 12680
intro 12681
= 64 12623
spec 12630 5 1912
= 4876 12628
subst 2340 1 178 1912 2342
* 1 312
= 400 12687
spec 66 178 1912
spec 12688 5 12689
subst 12685 178 1 12686 12690
mp 12683 12684 12691
intro 12692
mp 12632 1912 12693
intro 12694
mp 12657 12682 12695
intro 12696
dne 12697
intro 12698
intro 12699
gen 12700
mp 12635 1912 12701
= 8 12623
imp 12703 89
all 12704
imp 12705 89
spec 4801 1 4802
spec 7808 12127 12707
mp 131 12708 1912
spec 1036 1 1912
spec 1035 6 12710
mp 12650 12711 12653
mp 12706 12709 12712
mp 12639 12702 12713
intro 12714
mp 12642 12655 12715
intro 12716
mp 12645 12646 12717
intro 12718
intro 12719
mp 131 1912 1912
intro 12721
intro 12722
mp 1046 1912 12723
intro 12724
dne 12725
mp 131 12720 12726
intro 12727
mp 1044 1912 1912
intro 12729
intro 12730
mp 1046 1912 12731
intro 12732
dne 12733
mp 1044 12728 12734
intro 12735
mp 1047 1912 1912
intro 12737
intro 12738
mp 1049 1912 12739
intro 12740
dne 12741
mp 1047 12736 12742
intro 12743
mp 1049 1912 6556
intro 12745
dne 12746
mp 388 12744 12747
intro 12748
mp 1050 12749 1912
mp 12622 1912 12750
intro 12751
gen 12752
mp 1052 1912 12753
intro 12754
dne 12755
intro 12756
gen 12757
mp 12556 12606 12758
gen 12759
mp 1055 12539 12760
intro 12761
+ 8349 1
= 12763 69
imp 12764 89
all 12765
imp 12766 89
= 25 8349
imp 12768 89
all 12769
imp 12770 89
= 123 9169
imp 12772 89
all 12773
imp 12774 89
+ 9169 1
= 12776 5
imp 12777 89
all 12778
imp 12779 89
imp 12780 131
imp 12775 12781
spec 7809 8346 7810
spec 12782 59 12783
= 5 8346
imp 478 131
spec 120 5 1912
spec 12786 8346 12787
= 1 8349
refl 8346
law 12790
subst 12789 8346 5 3198 12791
mp 12785 12788 12792
mp 12771 12784 12793
= 12776 158
imp 12795 89
all 12796
imp 12797 89
imp 388 12798
imp 9981 12799
= 157 471
imp 12801 89
all 12802
imp 12803 89
imp 118 12804
imp 7859 12805
all 12806
= 750 122
imp 12808 89
all 12809
imp 12810 89
* 229 17
+ 12812 1
= 12813 158
imp 12814 89
all 12815
imp 12816 89
imp 118 12817
imp 12811 12818
all 12819
all 12820
spec 167 5 1912
spec 12821 5 12822
spec 12807 51 12823
spec 12800 1 12824
mp 6587 12825 6589
mp 388 12826 1912
mp 12767 12794 12827
intro 12828
gen 12829
gen 12830
mp 1037 12762 12831
intro 12832
+ 3497 1
= 12834 490
imp 12835 89
all 12836
imp 12837 89
= 3552 18
imp 12839 89
all 12840
imp 12841 89
imp 12842 7806
all 12843
spec 176 5 1912
spec 12844 1 12845
spec 174 51 12846
= 179 490
imp 12848 89
all 12849
imp 12850 89
= 12834 178
imp 12852 89
all 12853
imp 12854 89
+ 3502 1
= 12856 312
imp 12857 89
all 12858
imp 12859 89
= 12856 5
imp 12861 89
all 12862
imp 12863 89
imp 712 12864
imp 12860 12865
+ 3539 1
= 12867 17
imp 12868 89
all 12869
imp 12870 89
= 12867 5
imp 12872 89
all 12873
imp 12874 89
imp 118 12875
imp 12871 12876
all 12877
spec 135 490 1912
spec 12878 6 12879
spec 12866 491 12880
= 490 6
imp 10902 12864
spec 120 490 1912
spec 12883 6 12884
refl 6
law 12886
subst 12656 6 8510 10916 12887
subst 10902 8510 6 12888 10900
mp 12882 12885 12889
mp 12855 12881 12890
= 7 490
imp 12892 89
all 12893
imp 12894 89
= 313 178
imp 12896 89
all 12897
imp 12898 89
imp 196 712
imp 12899 12900
spec 4382 203 4383
spec 12901 491 12902
mp 183 12903 1912
= 203 491
imp 10926 196
spec 120 203 1912
spec 12906 491 12907
subst 10929 491 384 10928 10943
subst 10926 384 491 12909 10945
mp 12905 12908 12910
mp 12895 12904 12911
mp 12851 12891 12912
mp 12838 12847 12913
intro 12914
gen 12915
gen 12916
mp 1030 12833 12917
intro 12918
= 815 355
imp 12920 89
all 12921
imp 12922 89
* 122 64
= 12924 69
spec 12921 64 1912
* 137 8988
= 12927 1
* 496 5
* 471 17
= 12930 4876
refl 12929
law 12932
subst 12931 496 17 1912 12933
= 1 12930
spec 3415 5 3421
subst 12935 12929 12924 12936 12933
subst 12928 12929 69 12934 12937
mp 12925 12926 12938
intro 12939
mp 12923 1912 12940
intro 12941
gen 12942
mp 499 1912 12943
intro 12944
dne 12945
intro 12946
gen 12947
gen 12948
gen 12949
mp 1027 12919 12950
intro 12951
= 51 960
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 958 12957
imp 12958 89
= 51 979
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 977 12964
imp 12965 89
s 3398
+ 12967 1
= 12968 989
imp 12969 89
all 12970
imp 12971 89
+ 994 3398
= 51 12973
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
imp 12972 12978
imp 12979 89
imp 12966 12980
imp 971 12981
all 12982
all 12983
imp 12959 89
imp 12984 12985
imp 12986 89
imp 12987 89
imp 12959 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
spec 1016 51 1912
s 10461
= 637 12995
imp 12996 89
all 12997
imp 12998 89
* 1 12995
+ 13000 51
= 51 13001
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 12999 13006
imp 13007 89
* 178 51
s 13009
= 7 13010
imp 13011 89
all 13012
imp 13013 89
* 1 13010
+ 13015 5
= 51 13016
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
imp 13014 13021
imp 13022 89
s 8964
+ 13024 1
* 987 51
s 13026
= 13025 13027
imp 13028 89
all 13029
imp 13030 89
* 1 13027
+ 13032 8964
= 51 13033
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
imp 13031 13038
imp 13039 89
imp 13023 13040
imp 971 13041
all 13042
all 13043
imp 13008 89
imp 13044 13045
imp 13046 89
imp 13047 89
imp 13008 13048
imp 13049 89
spec 12991 51 1912
+ 326 0
= 13052 12995
spec 12997 0 1912
= 13052 1
+ 51 51
= 1 12995
= 12995 1
= 1 13056
= 13056 1
+ 51 0
s 13061
= 13062 203
add0 51
law 13064
refl 13062
law 13066
subst 13063 13061 51 13065 13067
addS 51 0
law 13069
subst 13060 13062 326 13068 13070
refl 13056
law 13072
subst 13059 13056 326 13071 13073
= 12995 203
refl 12995
law 13076
subst 13075 10461 51 10476 13077
subst 13058 326 13056 13074 13078
subst 13057 12995 13056 13079 13077
+ 13056 0
add0 13056
law 13082
= 13052 10931
refl 13052
law 13085
subst 13084 326 13056 13074 13086
subst 13055 13081 13056 13083 13087
subst 13055 13056 12995 13080 13088
mp 13053 13054 13089
intro 13090
mp 12999 1912 13091
* 0 12995
+ 13093 51
= 51 13094
spec 13003 0 1912
= 1 13094
= 13094 1
+ 0 51
spec 3 51 1912
= 13094 491
= 13093 1
* 0 13056
spec 49 13056 1912
= 13093 48
refl 13093
law 13106
subst 13105 12995 13056 13079 13107
subst 13102 13103 0 13104 13108
refl 13094
law 13110
subst 13101 13093 0 13109 13111
subst 13098 13099 51 13100 13112
subst 13097 13094 51 13113 13111
mp 13095 13096 13114
intro 13115
mp 13005 13092 13116
intro 13117
mp 13008 1912 13118
mp 13044 1912 6651
mp 13008 13120 13118
intro 13121
mp 13047 13119 13122
intro 13123
mp 13050 13051 13124
intro 13125
mp 12993 12994 13126
intro 13127
gen 13128
mp 1019 12952 13129
intro 13130
spec 97 1 1912
mp 97 1912 13132
spec 92 1 1912
mp 92 1912 13134
intro 1912
intro 13136
gen 13137
mp 945 13135 13138
intro 13139
mp 948 13133 13140
intro 13141
gen 13142
mp 952 13131 13143
intro 13144
imp 858 926
all 13146
imp 13147 89
imp 858 13148
imp 13149 89
imp 13150 89
imp 854 13151
imp 13152 89
+ 229 8817
+ 122 8823
= 13154 13155
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
* 226 5
+ 228 13163
+ 137 11496
= 13164 13165
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 6770 862
imp 917 13173
all 13174
imp 13175 89
imp 917 13176
imp 13177 89
imp 13178 89
imp 858 13179
imp 13180 89
imp 854 13173
all 13182
imp 13183 89
imp 917 13184
imp 13185 89
imp 13186 89
imp 850 13187
imp 13188 89
imp 13181 13189
imp 13172 13190
+ 226 11507
+ 122 11529
= 13192 13193
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 10018 862
imp 6770 13201
all 13202
imp 13203 89
imp 6770 13204
imp 13205 89
imp 13206 89
imp 917 13207
imp 13208 89
imp 850 13201
all 13210
imp 13211 89
imp 6770 13212
imp 13213 89
imp 13214 89
imp 862 13215
imp 13216 89
imp 13209 13217
imp 13200 13218
all 13219
* 1400 5
+ 137 13221
* 1400 1
+ 122 13223
= 13222 13224
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
= 59 1400
imp 13232 89
all 13233
imp 13234 89
imp 13235 862
imp 854 13236
all 13237
imp 13238 89
imp 10018 13239
imp 13240 89
imp 13241 89
imp 850 13242
imp 13243 89
imp 850 13236
all 13245
imp 13246 89
imp 10018 13247
imp 13248 89
imp 13249 89
imp 862 13250
imp 13251 89
imp 13244 13252
imp 13231 13253
all 13254
all 13255
spec 884 137 1912
spec 13256 122 13257
spec 13220 5 13258
spec 13191 1 13259
* 229 0
+ 137 13261
= 13262 793
imp 13263 89
all 13264
imp 13265 89
spec 13160 0 1912
* 137 0
+ 122 13268
+ 5 156
= 13269 13270
spec 13264 17 1912
= 13262 1
+ 1719 17
= 13274 1
+ 5 5045
+ 17 1719
= 1 13277
= 13277 25
spec 8845 17 8846
refl 13270
law 13281
subst 13279 156 5045 13280 13282
subst 13278 13270 13276 13283 13282
+ 1 1474
= 11349 13285
spec 15 5045 1912
spec 13286 5 13287
= 13274 42
refl 912
law 13290
subst 13289 156 5045 13280 13291
subst 13275 10613 13276 13288 13292
subst 13275 13276 13270 13284 13293
= 1 13274
subst 13295 912 122 1912 13291
subst 4052 912 13270 13294 13296
= 13262 138
mul0 137
law 13299
refl 13269
law 13301
subst 13298 13268 0 13300 13302
subst 13273 3231 122 9333 13303
subst 13273 122 13270 13297 13304
mp 13271 13272 13305
intro 13306
mp 13266 13267 13307
intro 13308
mp 13162 13260 13309
imp 6770 926
all 13311
imp 13312 89
imp 858 13313
imp 13314 89
imp 13315 89
imp 917 13316
imp 13317 89
imp 13318 13181
imp 10018 886
all 13320
imp 13321 89
imp 862 13322
imp 13323 89
imp 13324 89
imp 6770 13325
imp 13326 89
imp 13327 13217
all 13328
spec 906 137 1912
spec 13329 122 13330
spec 13319 1 13331
mp 925 13332 1912
mp 13153 13310 13333
intro 13334
intro 13335
intro 13336
gen 13337
gen 13338
gen 13339
gen 13340
gen 13341
mp 942 13145 13342
intro 13343
mp 891 1912 1912
intro 13345
intro 13346
mp 893 1912 13347
intro 13348
dne 13349
mp 862 1912 1912
intro 13351
intro 13352
mp 890 13350 13353
intro 13354
dne 13355
mp 862 1912 13356
mp 850 1912 1912
intro 13358
intro 13359
mp 893 1912 13360
intro 13361
dne 13362
mp 850 1912 13363
imp 854 850
imp 858 13365
all 13366
imp 13367 89
imp 12661 13368
= 70 137
imp 13370 89
all 13371
imp 13372 89
imp 13369 89
imp 13374 89
imp 13373 13375
mp 13374 1912 1912
intro 13377
intro 13378
mp 13376 1912 13379
intro 13380
dne 13381
mp 13367 1912 1912
intro 13383
intro 13384
mp 13369 13382 13385
intro 13386
dne 13387
spec 13366 1 13388
mp 854 13389 1912
mp 850 13390 1912
intro 13391
intro 13392
gen 13393
mp 897 13364 13394
intro 13395
mp 900 13357 13396
intro 13397
intro 13398
gen 13399
gen 13400
gen 13401
mp 907 13344 13402
intro 13403
+ 122 69
+ 0 70
= 13405 13406
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
spec 533 1 1912
spec 532 5 13414
+ 137 69
= 13416 13406
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
+ 137 70
= 13405 13424
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
+ 137 158
+ 229 496
= 13432 13433
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
+ 229 158
+ 17 496
= 13441 13442
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
= 13432 13442
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
imp 13449 13456
imp 13440 13457
+ 229 471
= 13459 825
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
= 13459 816
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 823 13473
imp 13466 13474
all 13475
spec 812 1 1912
spec 811 5 13477
spec 13476 17 13478
spec 13458 0 13479
+ 122 70
= 13416 13481
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
= 519 13433
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13449 13495
spec 835 1 1912
spec 834 17 13497
spec 13496 5 13498
= 70 229
imp 13500 89
all 13501
imp 13502 89
+ 17 8823
= 13154 13504
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13511 13449
imp 13503 13512
= 496 228
imp 13514 89
all 13515
imp 13516 89
+ 122 13163
+ 17 11496
= 13518 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 13526 823
imp 13517 13527
all 13528
spec 845 1 1912
spec 844 122 13530
spec 13529 17 13531
spec 13513 5 13532
mp 868 1912 1912
intro 13534
intro 13535
mp 870 1912 13536
intro 13537
dne 13538
mp 854 1912 1912
intro 13540
intro 13541
mp 867 13539 13542
intro 13543
dne 13544
mp 854 13533 13545
mp 791 13546 1912
mp 13488 13499 13547
mp 13431 13480 13548
spec 536 1 1912
spec 535 17 13550
mp 870 1912 13360
intro 13552
dne 13553
mp 850 13551 13554
mp 13423 13549 13555
mp 13413 13415 13556
mp 862 1912 13557
mp 854 1912 13545
imp 917 850
imp 858 13560
all 13561
imp 13562 89
imp 13503 13563
imp 13564 89
imp 13565 89
imp 13373 13566
mp 13565 1912 1912
intro 13568
intro 13569
mp 13567 1912 13570
intro 13571
dne 13572
mp 13562 1912 1912
intro 13574
intro 13575
mp 13564 13573 13576
intro 13577
dne 13578
spec 13561 1 13579
+ 229 69
= 13581 13406
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
spec 532 122 13414
= 13581 13424
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
+ 228 158
= 13597 13433
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
= 13597 13442
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13449 13611
imp 13604 13612
+ 226 471
= 13614 825
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
= 13614 816
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 823 13628
imp 13621 13629
all 13630
spec 811 122 13477
spec 13631 17 13632
spec 13613 0 13633
+ 229 70
= 13416 13635
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
spec 13496 122 13498
+ 137 8817
+ 229 8823
= 13644 13645
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
= 70 228
imp 13653 89
all 13654
imp 13655 89
+ 229 13163
= 13657 13519
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 13449
imp 13656 13665
= 496 226
imp 13667 89
all 13668
imp 13669 89
+ 122 11507
+ 17 11529
= 13671 13672
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 13679 823
imp 13670 13680
all 13681
spec 844 137 13530
spec 13682 17 13683
spec 13666 122 13684
mp 858 13685 1912
+ 137 8823
= 13154 13687
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
= 13164 13519
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
+ 17 13163
+ 228 11496
= 13702 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
imp 13701 13710
+ 17 11507
= 13712 13193
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13679 13719
all 13720
spec 835 137 1912
spec 13721 122 13722
spec 13711 17 13723
mp 13694 13724 1912
mp 13652 13686 13725
mp 13642 13643 13726
mp 13596 13634 13727
mp 850 13551 1912
mp 13423 13728 13729
mp 13588 13589 13730
mp 854 13580 13731
mp 858 13732 1912
intro 13733
intro 13734
gen 13735
mp 873 13559 13736
intro 13737
mp 876 13558 13738
intro 13739
intro 13740
intro 13741
gen 13742
gen 13743
gen 13744
gen 13745
mp 885 13404 13746
intro 13747
= 13644 13155
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
= 13657 13165
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
+ 228 11507
+ 229 11529
= 13763 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
* 226 355
+ 229 13772
= 13773 13165
imp 13774 89
all 13775
imp 13776 89
spec 13769 69 1912
* 228 69
+ 137 13779
* 228 70
+ 122 13781
= 13780 13782
spec 13775 70 1912
= 13773 1
* 228 17
* 13786 5
+ 137 13787
* 2774 17
+ 229 13789
= 13790 1
+ 229 13786
= 13792 1
= 13644 1
* 13786 1
+ 122 13795
* 2774 5
+ 137 13797
= 13798 1
* 1 4053
+ 13800 122
* 226 158
+ 137 13802
= 1 13803
= 13803 1
+ 122 13800
spec 8740 13800 8741
= 13803 138
= 13802 1
* 228 4876
* 226 8964
= 13811 1
* 1 13786
* 5 2774
= 13814 59
spec 11497 17 11498
refl 13813
law 13817
subst 13815 13786 4053 13816 13818
* 3271 17
* 1435 1
* 5 11496
= 13821 13822
spec 85 228 3402
spec 13823 17 13824
* 8823 17
* 13163 122
= 13827 1639
spec 11497 1 11498
refl 13826
law 13830
subst 13828 8823 3271 13829 13831
= 1 13827
* 13163 1
* 226 59
= 13834 13835
spec 11511 1 11512
spec 13836 17 13837
subst 13833 13826 13810 13838 13831
subst 13812 13826 13820 13832 13839
subst 13812 13820 13813 13825 13840
subst 13812 13813 13800 13819 13841
= 13802 11496
refl 13781
law 13844
subst 13843 70 4876 10413 13845
subst 13809 13810 13800 13842 13846
refl 13782
law 13848
subst 13808 13781 13800 13847 13849
subst 13805 13806 13801 13807 13850
subst 13804 13782 13801 13851 13849
= 13798 138
= 13797 1
* 4053 1
* 4906 5
= 13856 1
* 17 3271
* 122 1435
= 13859 1
* 4876 228
spec 10405 228 10406
* 70 228
* 158 226
= 13864 3294
refl 13863
law 13866
subst 13865 70 4876 10413 13867
= 1 13864
spec 10388 228 10418
subst 13869 13863 13858 13870 13867
subst 13860 13863 13861 13868 13871
subst 13860 13861 13800 13862 13872
* 17 8823
* 122 13163
= 13875 496
refl 13874
law 13877
subst 13876 8823 3271 13829 13878
* 4906 1
* 122 11496
= 13880 13881
spec 9212 228 9213
spec 13882 1 13883
subst 13857 13874 13858 13879 13884
subst 13857 13858 13800 13873 13885
= 13797 64
refl 13795
law 13888
subst 13887 13786 4053 13816 13889
subst 13854 13855 13800 13886 13890
refl 13796
law 13892
subst 13853 13795 13800 13891 13893
subst 13799 13806 13801 13807 13894
subst 13799 13801 13782 13852 13895
+ 137 64
= 13644 13897
= 1 2774
refl 13786
law 13900
subst 13899 13786 229 1912 13901
refl 784
law 13903
subst 13898 229 13786 13902 13904
subst 13794 13796 13782 13896 13905
subst 13793 784 13782 13906 1912
+ 229 4876
= 13790 13908
refl 13788
law 13910
subst 13909 13786 229 1912 13911
subst 13791 782 13782 13907 13912
* 5 4053
+ 13914 137
= 1 13790
+ 137 13914
spec 3478 13914 3479
= 13790 750
= 13789 1
* 4053 5
* 4906 17
= 13922 1
* 17 1518
* 122 8263
= 13925 1
* 8988 228
spec 10427 228 10428
* 69 228
* 355 226
= 13930 3294
refl 13929
law 13932
subst 13931 69 8988 10562 13933
= 1 13930
spec 10704 228 10705
subst 13935 13929 13924 13936 13933
subst 13926 13929 13927 13934 13937
subst 13926 13927 13914 13928 13938
* 17 8817
* 226 17
* 122 13941
= 13942 496
spec 11497 5 11498
refl 13940
law 13945
subst 13943 8817 1518 13944 13946
spec 13882 5 13883
subst 13923 13940 13924 13947 13948
subst 13923 13924 13914 13939 13949
= 13789 4876
refl 13787
law 13952
subst 13951 13786 4053 13816 13953
subst 13920 13921 13914 13950 13954
subst 13919 13787 13914 13955 13911
subst 13791 13917 13915 13918 13956
subst 13916 13788 13915 13957 13911
= 13773 750
= 13772 1
* 228 8988
* 226 8966
= 13962 1
* 5 13786
* 17 2774
= 13965 70
refl 13964
law 13967
subst 13966 13786 4053 13816 13968
* 1518 17
* 8263 1
* 17 11496
= 13971 13972
spec 10389 228 10390
spec 13973 17 13974
* 8817 17
* 13941 122
= 13977 1639
refl 13976
law 13979
subst 13978 8817 1518 13944 13980
= 1 13977
* 13941 1
* 226 70
= 13983 13984
spec 11511 5 11512
spec 13985 17 13986
subst 13982 13976 13961 13987 13980
subst 13963 13976 13970 13981 13988
subst 13963 13970 13964 13975 13989
subst 13963 13964 13914 13969 13990
= 13772 11496
refl 13779
law 13993
subst 13992 69 8988 10562 13994
subst 13960 13961 13914 13991 13995
refl 13780
law 13997
subst 13959 13779 13914 13996 13998
subst 13785 13917 13915 13918 13999
subst 13785 13915 13788 13958 14000
subst 13785 13788 13782 13913 14001
mp 13783 13784 14002
intro 14003
mp 13777 13778 14004
intro 14005
mp 13771 1912 14006
intro 14007
gen 14008
mp 787 1912 14009
intro 14010
dne 14011
mp 13762 1912 14012
intro 14013
gen 14014
mp 790 1912 14015
intro 14016
dne 14017
mp 13755 1912 14018
intro 14019
gen 14020
mp 839 1912 14021
intro 14022
dne 14023
intro 14024
intro 14025
gen 14026
gen 14027
gen 14028
gen 14029
mp 846 13748 14030
intro 14031
+ 137 783
= 792 14033
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
spec 13650 1 1912
= 816 814
spec 14035 5 1912
+ 137 12812
= 1 14044
refl 814
law 14046
subst 14045 814 816 1912 14047
mp 14042 14043 14048
intro 14049
mp 14037 14041 14050
intro 14051
mp 13652 1912 14052
intro 14053
gen 14054
mp 819 1912 14055
intro 14056
dne 14057
mp 14040 1912 14058
intro 14059
gen 14060
mp 822 1912 14061
intro 14062
dne 14063
intro 14064
gen 14065
gen 14066
gen 14067
mp 836 14032 14068
intro 14069
= 13192 13764
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
+ 1367 13221
+ 228 13223
= 14078 14079
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
* 1367 143
+ 226 14087
= 14088 13764
imp 14089 89
all 14090
imp 14091 89
spec 14084 145 1912
* 226 145
+ 228 14094
* 226 25
+ 137 14096
= 14095 14097
spec 14090 25 1912
= 14088 1
+ 228 2774
+ 14101 13163
* 1367 137
+ 226 14103
* 1367 17
+ 14104 14105
= 14106 1
+ 229 13941
+ 14108 13163
+ 228 2829
+ 14110 14105
= 14111 1
+ 13657 13941
+ 228 14105
+ 14114 2829
= 14115 1
+ 13165 13941
+ 229 11507
+ 14118 2829
= 14119 1
+ 8263 137
+ 3294 14121
* 1367 145
+ 229 14123
= 1 14124
= 14124 1
+ 3294 8263
+ 137 14127
* 122 1367
+ 1593 14129
+ 229 14130
= 14131 1
+ 137 8263
+ 3294 14133
+ 229 14129
+ 1593 14135
+ 1593 1
= 14136 14137
spec 3478 8263 3479
refl 14134
law 14140
subst 14138 14133 14121 14139 14141
+ 229 14137
+ 1593 750
= 14143 14144
spec 3490 3294 3491
spec 14145 8263 14146
subst 14132 14134 14122 14142 14147
= 14124 750
= 14123 1
* 226 42
+ 5 122
* 1367 14152
= 14153 1
+ 11496 13941
+ 11507 2829
= 14156 1
+ 3294 13941
+ 1593 2829
= 14159 14137
= 11529 5276
spec 66 226 1912
spec 14161 17 14162
refl 14158
law 14164
subst 14160 13941 8263 14163 14165
+ 1 2829
= 14156 14167
spec 14161 1 14162
refl 14155
law 14170
subst 14168 11496 3294 14169 14171
subst 14157 14158 14127 14166 14172
* 1367 8
+ 11507 11529
= 14174 14175
* 1400 8
+ 13221 13223
= 14177 14178
all 14179
spec 74 226 1912
spec 14180 1 14181
spec 14176 17 14182
subst 14154 14155 14127 14173 14183
= 14123 11529
spec 3499 1 3500
refl 14096
law 14187
subst 14185 25 42 14186 14188
subst 14150 14151 14127 14184 14189
refl 14097
law 14191
subst 14149 14096 14127 14190 14192
subst 14126 14128 14122 14148 14193
subst 14125 14097 14122 14194 14192
+ 3294 137
+ 14196 8263
+ 1593 229
+ 14198 14129
= 14199 1
+ 14198 1
= 14201 14144
* 17 1400
+ 14203 5
+ 14204 1
+ 14203 8
= 14205 14206
all 14207
spec 23 3294 1912
spec 14208 137 14209
spec 14202 8263 14210
subst 14200 14134 14122 14142 14211
+ 14196 13941
+ 14198 2829
= 14214 14201
refl 14213
law 14216
subst 14215 13941 8263 14163 14217
= 14119 14167
= 14118 1
+ 137 3294
spec 3478 3294 3479
= 14118 750
refl 13165
law 14224
subst 14223 11496 3294 14169 14225
subst 14220 14221 14196 14222 14226
refl 14117
law 14228
subst 14219 13165 14196 14227 14229
subst 14120 14213 14197 14218 14230
subst 14120 14197 14122 14212 14231
subst 14120 14122 14097 14195 14232
= 14115 14167
refl 14113
law 14235
subst 14234 13657 13165 1912 14236
subst 14116 14117 14097 14233 14237
+ 8263 229
+ 1435 14239
= 1 14115
+ 1435 229
+ 14242 8263
* 17 1367
+ 14244 228
+ 14245 14129
= 14246 1
+ 229 8263
+ 1435 14248
+ 228 14129
+ 14244 14250
+ 14244 1
= 14251 14252
spec 8455 8263 8456
refl 14249
law 14255
subst 14253 14248 14239 14254 14256
+ 14245 1
+ 14244 2088
= 14258 14259
+ 3666 5
+ 14261 1
+ 3666 8
= 14262 14263
all 14264
spec 23 1435 1912
spec 14265 229 14266
spec 14260 8263 14267
subst 14247 14249 14240 14257 14268
+ 14242 13941
+ 14245 2829
= 14271 14258
refl 14270
law 14273
subst 14272 13941 8263 14163 14274
= 14114 1
+ 229 1435
spec 8455 1435 8456
= 14114 2088
spec 14161 5 14162
refl 13657
law 14281
subst 14279 13163 1435 14280 14282
subst 14276 14277 14242 14278 14283
subst 14234 13657 14242 14284 14236
subst 14116 14270 14243 14275 14285
subst 14116 14243 14240 14269 14286
subst 14241 14113 14240 14287 14236
+ 14239 1435
+ 14129 228
+ 14290 14244
= 14291 1
+ 8263 14242
+ 14129 14252
+ 14129 1
+ 14244 14295
= 14294 14296
* 137 1400
+ 14298 8
+ 14298 1
+ 5 14300
= 14299 14301
all 14302
spec 34 8263 1912
spec 14303 1435 14304
spec 14297 229 14305
+ 8263 14277
+ 228 14244
+ 14129 14308
= 14309 14295
refl 14307
law 14311
subst 14310 14277 14242 14278 14312
+ 14290 1
+ 14129 2088
= 14314 14315
+ 14298 5
+ 14317 1
= 14318 14299
all 14319
spec 23 8263 1912
spec 14320 229 14321
spec 14316 1435 14322
subst 14292 14307 14293 14313 14323
subst 14292 14293 14240 14306 14324
+ 14239 13163
+ 14290 14105
= 14327 14314
refl 14326
law 14329
subst 14328 13163 1435 14280 14330
+ 1 14105
= 14111 14332
= 14110 1
= 14110 2088
refl 14108
law 14336
subst 14335 13941 8263 14163 14337
subst 14334 14248 14239 14254 14338
refl 14109
law 14340
subst 14333 14108 14239 14339 14341
subst 14112 14326 14289 14331 14342
subst 14112 14289 14240 14325 14343
subst 14112 14240 14113 14288 14344
subst 14112 14113 14097 14238 14345
= 14106 14332
refl 14102
law 14348
subst 14347 14101 14108 1912 14349
subst 14107 14109 14097 14346 14350
+ 4906 228
+ 1435 14352
= 1 14106
+ 14352 1435
* 137 1367
+ 14356 226
+ 14357 14244
= 14358 1
+ 1435 228
+ 4906 14360
+ 14356 14252
+ 14356 1
+ 14244 14363
= 14362 14364
* 229 1400
+ 14366 8
+ 14366 1
+ 5 14368
= 14367 14369
all 14370
spec 34 4906 1912
spec 14371 1435 14372
spec 14365 228 14373
+ 228 1435
+ 4906 14375
+ 226 14244
+ 14356 14377
= 14378 14363
+ 1 226
= 2176 14380
spec 15 228 1912
spec 14381 1435 14382
refl 14376
law 14384
subst 14379 14375 14360 14383 14385
+ 14357 1
+ 14356 2176
= 14387 14388
+ 14366 5
+ 14390 1
= 14391 14367
all 14392
spec 23 4906 1912
spec 14393 228 14394
spec 14389 1435 14395
subst 14359 14376 14361 14386 14396
subst 14359 14361 14353 14374 14397
+ 14352 13163
+ 14357 14105
= 14400 14387
refl 14399
law 14402
subst 14401 13163 1435 14280 14403
= 14104 1
+ 228 4906
spec 14381 4906 14382
= 14104 2176
spec 14161 122 14162
refl 14101
law 14410
subst 14408 2774 4906 14409 14411
subst 14405 14406 14352 14407 14412
subst 14347 14101 14352 14413 14349
subst 14107 14399 14355 14404 14414
subst 14107 14355 14353 14398 14415
subst 14354 14102 14353 14416 14349
+ 1435 4906
+ 228 14418
+ 14244 14356
+ 226 14420
= 14421 1
+ 1435 14406
+ 226 14356
+ 14244 14424
= 14425 14252
refl 14423
law 14427
subst 14426 14406 14352 14407 14428
+ 226 14252
+ 14244 2176
= 14430 14431
+ 1367 8
+ 5 4369
= 14433 14434
all 14435
spec 34 228 1912
spec 14436 1435 14437
spec 14432 4906 14438
subst 14422 14423 14353 14429 14439
= 14088 2176
= 14087 1
* 226 14152
* 1367 3464
= 14444 1
+ 13163 2774
+ 14105 14103
= 14447 1
+ 1435 2774
+ 14244 14103
= 14450 14252
refl 14449
law 14452
subst 14451 2774 4906 14409 14453
+ 1 14103
= 14447 14455
refl 14446
law 14457
subst 14456 13163 1435 14280 14458
subst 14448 14449 14418 14454 14459
* 1367 25
+ 14105 11529
= 14461 14462
spec 14180 5 14181
spec 14463 122 14464
subst 14445 14446 14418 14460 14465
= 14087 11529
spec 8740 5 8741
refl 14094
law 14469
subst 14467 145 14152 14468 14470
subst 14442 14443 14418 14466 14471
refl 14095
law 14473
subst 14441 14094 14418 14472 14474
subst 14100 14419 14353 14440 14475
subst 14100 14353 14102 14417 14476
subst 14100 14102 14097 14351 14477
mp 14098 14099 14478
intro 14479
mp 14092 14093 14480
intro 14481
mp 14086 1912 14482
intro 14483
gen 14484
mp 13758 1912 14485
intro 14486
dne 14487
mp 14077 1912 14488
intro 14489
gen 14490
mp 13761 1912 14491
intro 14492
dne 14493
mp 13172 1912 14494
intro 14495
gen 14496
mp 787 1912 14497
intro 14498
dne 14499
mp 13162 1912 14500
intro 14501
gen 14502
mp 790 1912 14503
intro 14504
dne 14505
intro 14506
intro 14507
gen 14508
gen 14509
gen 14510
gen 14511
mp 813 14070 14512
intro 14513
* 764 326
s 14515
+ 14516 1
* 122 326
= 14517 14518
imp 14519 89
all 14520
imp 14521 89
s 13921
+ 14523 1
= 14524 471
imp 14525 89
all 14526
imp 14527 89
s 4053
+ 14529 1
= 14530 137
imp 14531 89
all 14532
imp 14533 89
imp 14528 14534
s 13856
+ 14536 1
= 14537 69
imp 14538 89
all 14539
imp 14540 89
= 4908 17
imp 14542 89
all 14543
imp 14544 89
imp 14541 14545
all 14546
spec 744 2435 1912
spec 14547 17 14548
spec 14535 326 14549
* 4053 326
s 14551
+ 14552 1
= 14553 5
imp 14554 89
all 14555
imp 14556 89
* 326 17
* 17 326
= 759 1
= 1 14518
= 14518 1
* 17 13056
* 122 13056
= 14564 1
+ 8349 8349
+ 9169 9169
= 14567 1
+ 17 8349
+ 122 9169
= 14570 123
refl 14569
law 14572
subst 14571 8349 17 9172 14573
+ 1 9169
= 14567 14575
refl 14566
law 14577
subst 14576 8349 17 9172 14578
subst 14568 14569 322 14574 14579
spec 9178 51 9184
subst 14565 14566 322 14580 14581
= 14518 496
refl 14559
law 14584
subst 14583 326 13056 13074 14585
subst 14562 14563 322 14582 14586
subst 14561 14559 322 14587 14585
* 13056 17
* 13056 122
= 14590 1
+ 4265 4265
+ 4668 4668
= 14593 1
+ 17 4265
+ 122 4668
= 14596 123
spec 56 17 1912
refl 14595
law 14599
subst 14597 4265 17 14598 14600
+ 1 4668
= 14593 14602
refl 14592
law 14604
subst 14603 4265 17 14598 14605
subst 14594 14595 322 14601 14606
* 13056 1
+ 55 55
= 14608 14609
spec 8514 51 8515
spec 14610 17 14611
subst 14591 14592 322 14607 14612
= 759 1639
refl 14558
law 14615
subst 14614 326 13056 13074 14616
subst 14560 14589 322 14613 14617
subst 14560 322 14559 14588 14618
= 7 327
imp 14620 89
all 14621
imp 14622 89
* 326 1
* 14624 137
* 2435 326
* 664 229
= 14627 1
+ 2435 2435
= 1 14515
= 14515 1
* 2435 13056
* 764 13056
= 14633 1
* 2435 51
+ 14635 14635
* 764 51
+ 14637 14637
= 14638 1
+ 2435 14635
+ 764 14637
+ 764 1
= 14641 14642
spec 53 2435 1912
refl 14640
law 14645
subst 14643 14635 2435 14644 14646
+ 1 14637
= 14638 14648
refl 14636
law 14650
subst 14649 14635 2435 14644 14651
subst 14639 14640 14629 14647 14652
* 764 384
+ 14637 8837
= 14654 14655
* 4053 8
+ 13921 13855
= 14657 14658
all 14659
spec 74 2435 1912
spec 14660 51 14661
spec 14656 51 14662
subst 14634 14636 14629 14653 14663
= 14515 8837
refl 14626
law 14666
subst 14665 326 13056 13074 14667
subst 14631 14632 14629 14664 14668
subst 14630 14626 14629 14669 14667
+ 1 1
* 14671 137
* 287 1
+ 59 59
= 14673 14674
spec 79 1 8425
spec 14675 137 14676
= 14627 2472
= 664 1
* 13056 5
= 14680 1
+ 953 953
= 14682 1
+ 1 55
+ 5 953
= 14685 8
refl 14684
law 14687
subst 14686 55 1 8896 14688
= 14682 12106
refl 14609
law 14691
subst 14690 55 1 8896 14692
subst 14683 14684 14671 14689 14693
spec 14610 1 14611
subst 14681 14609 14671 14694 14695
= 664 64
refl 14624
law 14698
subst 14697 326 13056 13074 14699
subst 14679 14608 14671 14696 14700
refl 14625
law 14702
subst 14678 14624 14671 14701 14703
subst 14628 14672 14629 14677 14704
subst 14628 14629 14626 14670 14705
= 9569 759
imp 14707 89
all 14708
imp 14709 89
s 14627
+ 14711 1
= 14712 8178
imp 14713 89
all 14714
imp 14715 89
* 14558 228
s 14717
+ 14718 1
= 14719 8195
imp 14720 89
all 14721
imp 14722 89
= 8356 5
imp 14724 89
all 14725
imp 14726 89
= 14719 5
imp 14728 89
all 14729
imp 14730 89
imp 14727 14731
imp 14723 14732
* 759 226
s 14734
+ 14735 1
= 14736 17
imp 14737 89
all 14738
imp 14739 89
= 14736 5
imp 14741 89
all 14742
imp 14743 89
imp 118 14744
imp 14740 14745
all 14746
s 14625
spec 135 14748 1912
spec 14747 8990 14749
spec 14733 14558 14750
= 750 229
imp 14752 89
all 14753
imp 14754 89
s 664
+ 14756 1
= 14757 137
imp 14758 89
all 14759
imp 14760 89
s 14558
+ 14762 1
= 14763 229
imp 14764 89
all 14765
imp 14766 89
= 14719 781
imp 14768 89
all 14769
imp 14770 89
imp 6139 14771
imp 6766 14772
imp 14767 14773
s 759
+ 14775 1
= 14776 228
imp 14777 89
all 14778
imp 14779 89
* 759 17
s 14781
+ 14782 1
= 14783 8817
imp 14784 89
all 14785
imp 14786 89
imp 118 14787
imp 584 14788
imp 14780 14789
all 14790
s 327
+ 14792 1
= 14793 122
imp 14794 89
all 14795
imp 14796 89
* 327 17
s 14798
+ 14799 1
= 14800 158
imp 14801 89
all 14802
imp 14803 89
imp 118 14804
imp 584 14805
imp 14797 14806
all 14807
all 14808
spec 695 14624 1912
spec 14809 122 14810
spec 14791 137 14811
spec 14774 137 14812
= 14763 5
imp 14814 89
all 14815
imp 14816 89
+ 2561 17
= 7 14818
imp 14819 89
all 14820
imp 14821 89
= 1 664
subst 14823 14624 14671 14701 14699
= 7 12812
imp 14825 89
all 14826
imp 14827 89
= 179 2561
imp 14829 89
all 14830
imp 14831 89
+ 336 1
+ 2561 5
= 14833 14834
imp 14835 89
all 14836
imp 14837 89
imp 118 14838
imp 14832 14839
= 313 2591
imp 14841 89
all 14842
imp 14843 89
+ 122 17
s 14845
+ 14846 1
+ 2591 5
= 14847 14848
imp 14849 89
all 14850
imp 14851 89
imp 118 14852
imp 14844 14853
all 14854
spec 628 1 1912
spec 627 471 14856
spec 14855 1 14857
spec 14840 1 14858
= 750 12812
imp 14860 89
all 14861
imp 14862 89
imp 6139 196
imp 1360 14864
spec 9937 137 9938
spec 14865 471 14866
mp 470 14867 1912
* 229 51
+ 14869 1
= 14870 12812
imp 14871 89
all 14872
imp 14873 89
= 750 14869
imp 14875 89
all 14876
imp 14877 89
* 228 51
= 2088 14879
imp 14880 89
all 14881
imp 14882 89
+ 14879 1
= 14884 5
imp 14885 89
all 14886
imp 14887 89
imp 14888 6139
imp 14883 14889
* 137 51
spec 6206 14891 6207
spec 14890 471 14892
= 137 14891
imp 12519 6139
spec 120 137 1912
spec 14895 14891 14896
= 1 14869
spec 53 137 1912
refl 14891
law 14900
subst 14898 14891 137 14899 14901
mp 14894 14897 14902
mp 14878 14893 14903
= 12813 12812
imp 14905 89
all 14906
imp 14907 89
= 14884 2561
imp 14909 89
all 14910
imp 14911 89
+ 2561 1
= 14913 5
imp 14914 89
all 14915
imp 14916 89
imp 14917 14888
imp 14912 14918
* 226 51
+ 14920 1
= 14921 17
imp 14922 89
all 14923
imp 14924 89
= 14921 5
imp 14926 89
all 14927
imp 14928 89
imp 118 14929
imp 14925 14930
all 14931
spec 135 14891 1912
spec 14932 471 14933
spec 14919 471 14934
= 2088 228
imp 14936 89
all 14937
imp 14938 89
= 14884 8817
imp 14940 89
all 14941
imp 14942 89
imp 388 14943
imp 14939 14944
= 2176 226
imp 14946 89
all 14947
imp 14948 89
+ 13941 1
= 14950 13163
imp 14951 89
all 14952
imp 14953 89
imp 118 14954
imp 14949 14955
all 14956
= 4369 122
imp 14958 89
all 14959
imp 14960 89
+ 14105 1
= 14962 158
imp 14963 89
all 14964
imp 14965 89
imp 118 14966
imp 14961 14967
all 14968
all 14969
spec 167 137 1912
spec 14970 137 14971
spec 14957 51 14972
spec 14945 5 14973
spec 102 137 1912
mp 14755 14974 14975
= 0 5
imp 14977 89
spec 4813 5 4814
mp 6608 14979 6643
spec 14865 1 14866
mp 470 14981 1912
+ 783 5
= 14983 5
subst 2486 5 0 1912 2494
+ 13261 5
= 14986 1
spec 3 1 1912
= 14986 13
+ 13268 1
refl 14990
law 14991
subst 14989 13268 0 13300 14992
subst 14987 2 1 14988 14993
subst 14984 0 5 14985 14994
+ 12812 5
= 1 14996
refl 472
law 14998
subst 14997 472 122 1912 14999
subst 4052 472 1 14995 15000
subst 6139 122 1 15001 1912
mp 4798 14982 15002
mp 190 9932 15003
intro 15004
subst 201 0 5 1912 4819
mp 731 15005 15006
intro 15007
mp 14978 14980 15008
mp 584 14976 15009
mp 14874 14935 15010
= 471 471
= 12812 1
imp 15013 14917
spec 120 471 1912
spec 15014 471 15015
refl 471
law 15017
mp 15012 15016 15018
mp 14908 15011 15019
mp 14874 14904 15020
mp 14863 14868 15021
mp 14828 14859 15022
mp 102 15023 9902
subst 14822 14671 14624 14824 15024
subst 14817 472 122 1912 15025
mp 14761 14813 15026
mp 749 15027 1912
mp 14755 15028 14975
mp 14716 14751 15029
= 8 327
imp 15031 89
all 15032
imp 15033 89
spec 8845 122 8846
+ 756 1
= 15036 757
imp 15037 89
all 15038
imp 15039 89
* 228 229
+ 15041 1
s 15041
= 15042 15043
imp 15044 89
all 15045
imp 15046 89
+ 15043 1
= 15048 5
imp 15049 89
all 15050
imp 15051 89
= 15042 5
imp 15053 89
all 15054
imp 15055 89
imp 15052 15056
imp 15047 15057
* 226 228
+ 15059 1
= 15060 17
imp 15061 89
all 15062
imp 15063 89
= 15060 5
imp 15065 89
all 15066
imp 15067 89
imp 118 15068
imp 15064 15069
all 15070
spec 135 461 1912
spec 15071 713 15072
spec 15058 14558 15073
spec 112 461 1912
mp 15040 15074 15075
mp 763 15076 1912
subst 15034 461 8990 15035 15077
mp 14710 15030 15078
subst 14623 14625 14626 14706 15079
subst 14557 14558 14559 14619 15080
mp 14522 14550 15081
intro 15082
intro 15083
intro 15084
intro 15085
intro 15086
gen 15087
gen 15088
gen 15089
gen 15090
gen 15091
mp 780 14514 15092
intro 15093
imp 265 89
imp 1045 294
spec 433 5 1912
spec 15096 17 15097
= 737 158
imp 15099 89
all 15100
imp 15101 89
spec 191 70 1912
= 414 158
imp 15104 89
all 15105
imp 15106 89
= 685 355
imp 15108 89
all 15109
imp 15110 89
+ 355 1
= 15112 5
imp 15113 89
all 15114
imp 15115 89
= 685 5
imp 15117 89
all 15118
imp 15119 89
imp 15116 15120
imp 15111 15121
= 1721 17
imp 15123 89
all 15124
imp 15125 89
= 1721 5
imp 15127 89
all 15128
imp 15129 89
imp 118 15130
imp 15126 15131
all 15132
spec 135 1125 1912
spec 15133 59 15134
spec 15122 70 15135
mp 741 15136 1912
= 15112 471
imp 15138 89
all 15139
imp 15140 89
imp 118 15141
imp 10871 15142
= 138 229
imp 15144 89
all 15145
imp 15146 89
= 157 781
imp 15148 89
all 15149
imp 15150 89
imp 118 15151
imp 15147 15152
all 15153
spec 12821 17 12822
spec 15154 1 15155
spec 15143 1 15156
mp 265 15157 1912
mp 102 15158 9902
mp 15107 15137 15159
mp 15102 15103 15160
intro 15161
mp 15095 15098 15162
intro 15163
gen 15164
gen 15165
gen 15166
mp 745 15094 15167
intro 15168
imp 731 89
= 726 69
imp 15171 89
all 15172
imp 15173 89
spec 191 59 1912
+ 10293 1
= 15176 51
imp 15177 89
all 15178
imp 15179 89
= 15176 5
imp 15181 89
all 15182
imp 15183 89
imp 388 15184
imp 15180 15185
= 714 17
imp 15187 89
all 15188
imp 15189 89
= 714 5
imp 15191 89
all 15192
imp 15193 89
imp 118 15194
imp 15190 15195
all 15196
spec 135 11671 1912
spec 15197 51 15198
spec 15186 59 15199
mp 730 15200 1912
= 384 158
imp 15202 89
all 15203
imp 15204 89
imp 388 15205
imp 1206 15206
spec 703 5 1912
spec 15207 1 15208
mp 731 1912 15006
intro 15210
mp 14978 14980 15211
mp 584 15209 15212
imp 131 388
imp 1206 15214
spec 12587 5 12588
spec 15215 1 15216
mp 584 15217 15212
mp 118 15218 1912
mp 388 15213 15219
mp 700 15201 15220
mp 15174 15175 15221
intro 15222
dne 15223
mp 731 1912 15224
intro 15225
mp 731 1912 1912
intro 15227
mp 15170 15226 15228
intro 15229
dne 15230
intro 15231
intro 15232
gen 15233
gen 15234
mp 735 15169 15235
intro 15236
= 17 0
imp 15238 89
= 2029 122
imp 15240 89
all 15241
imp 15242 89
= 758 158
imp 15244 89
all 15245
imp 15246 89
imp 1313 15247
imp 1095 15248
imp 15243 15249
= 2863 137
imp 15251 89
all 15252
imp 15253 89
s 13786
+ 15255 1
= 15256 471
imp 15257 89
all 15258
imp 15259 89
imp 118 15260
imp 584 15261
imp 15254 15262
all 15263
= 5589 122
imp 15265 89
all 15266
imp 15267 89
s 13941
+ 15269 1
= 15270 158
imp 15271 89
all 15272
imp 15273 89
imp 118 15274
imp 584 15275
imp 15268 15276
all 15277
all 15278
spec 695 122 1912
spec 15279 5 15280
spec 15264 17 15281
spec 15250 1 15282
mp 708 15283 1912
= 0 17
imp 15285 89
= 2 122
imp 15287 89
all 15288
imp 15289 89
spec 4813 17 4814
spec 107 17 1912
mp 15290 15291 15292
subst 201 0 17 1912 4819
mp 15238 1912 15294
intro 15295
mp 15286 15293 15296
mp 1206 15284 15297
= 123 312
imp 15299 89
all 15300
imp 15301 89
= 138 435
imp 15303 89
all 15304
imp 15305 89
imp 4379 1313
imp 15306 15307
spec 4801 178 4802
spec 15308 1 15309
spec 112 17 1912
mp 15302 15310 15311
mp 712 15312 1912
mp 131 15298 15313
mp 718 1912 15314
intro 15315
= 7 355
imp 15317 89
all 15318
imp 15319 89
= 0 815
subst 4055 17 0 1912 4063
= 1 13268
* 122 0
mul0 122
law 15325
refl 15324
law 15327
subst 15323 15324 0 15326 15328
subst 15321 0 17 15322 15329
= 2029 5
imp 15331 89
all 15332
imp 15333 89
imp 15334 388
imp 7877 15335
spec 12587 312 12588
spec 15336 5 15337
= 2 137
imp 15339 89
all 15340
imp 15341 89
imp 107 394
spec 185 0 1912
spec 15343 122 15344
spec 107 122 1912
mp 15342 15345 15346
mp 7867 15338 15347
mp 708 15348 1912
mp 584 15209 15349
imp 4379 388
imp 7867 15351
spec 12587 178 12588
spec 15352 1 15353
spec 15343 17 15344
mp 15290 15355 15292
mp 7863 15354 15356
mp 712 15357 1912
mp 388 15350 15358
subst 15320 0 355 15330 15359
mp 718 1912 15360
intro 15361
mp 15239 15316 15362
intro 15363
dne 15364
intro 15365
intro 15366
gen 15367
gen 15368
gen 15369
gen 15370
mp 724 15237 15371
intro 15372
+ 10461 1
= 15374 69
imp 15375 89
all 15376
imp 15377 89
= 384 10461
imp 15379 89
all 15380
imp 15381 89
= 15374 5
imp 15383 89
all 15384
imp 15385 89
imp 15386 388
imp 15382 15387
spec 12587 10461 12588
spec 15388 59 15389
= 51 10461
= 51 1
imp 15392 388
spec 120 51 1912
spec 15393 10461 15394
= 1 10461
refl 10461
law 15397
subst 15396 10461 51 10476 15398
mp 15391 15395 15399
mp 15382 15390 15400
= 15374 158
imp 15402 89
all 15403
imp 15404 89
imp 388 15405
imp 1206 15406
= 7878 471
imp 15408 89
all 15409
imp 15410 89
imp 118 15411
imp 1095 15412
all 15413
spec 7893 5 7894
spec 15414 51 15415
spec 15407 1 15416
mp 584 15417 1912
mp 388 15418 1912
mp 15378 15401 15419
intro 15420
intro 15421
gen 15422
gen 15423
mp 704 15373 15424
intro 15425
+ 11000 1
= 15427 158
imp 15428 89
all 15429
imp 15430 89
= 685 11000
imp 15432 89
all 15433
imp 15434 89
= 1721 6244
imp 15436 89
all 15437
imp 15438 89
+ 6244 1
= 15440 5
imp 15441 89
all 15442
imp 15443 89
imp 15444 15130
imp 15439 15445
= 3318 17
imp 15447 89
all 15448
imp 15449 89
= 3318 5
imp 15451 89
all 15452
imp 15453 89
imp 118 15454
imp 15450 15455
all 15456
spec 135 736 1912
spec 15457 2739 15458
spec 15446 70 15459
+ 156 51
+ 15461 1
= 15462 11000
imp 15463 89
all 15464
imp 15465 89
= 685 15461
imp 15467 89
all 15468
imp 15469 89
+ 1719 51
= 1721 15471
imp 15472 89
all 15473
imp 15474 89
+ 15471 1
= 15476 5
imp 15477 89
all 15478
imp 15479 89
imp 15480 15130
imp 15475 15481
+ 158 51
spec 15457 15483 15458
spec 15482 2739 15484
= 736 15483
= 684 1
imp 15487 15130
spec 120 736 1912
spec 15488 15483 15489
= 1 15461
= 15461 1
spec 11190 51 11191
= 15461 491
refl 15483
law 15495
subst 15494 158 8964 9697 15496
subst 15492 10508 10301 15493 15497
subst 15491 15483 10301 15498 15496
+ 5045 51
= 1 15500
= 15500 1
+ 5045 0
s 15503
= 15504 203
add0 8964
law 15506
refl 10514
law 15508
subst 15505 10513 8964 15507 15509
addS 8964 0
law 15511
subst 15502 10514 13024 15510 15512
refl 10508
law 15514
subst 15501 10508 13024 15513 15515
= 684 203
refl 736
law 15518
subst 15517 158 8964 9697 15519
subst 15487 13024 10508 15516 15520
subst 15487 10508 10301 15493 15521
subst 15487 10301 15483 15499 15522
mp 15486 15490 15523
mp 15470 15485 15524
+ 156 17
+ 15526 1
= 15527 11000
imp 15528 89
all 15529
imp 15530 89
= 15462 15526
imp 15532 89
all 15533
imp 15534 89
+ 1719 122
= 15476 15536
imp 15537 89
all 15538
imp 15539 89
+ 15536 1
= 15541 5
imp 15542 89
all 15543
imp 15544 89
imp 15545 15480
imp 15540 15546
+ 3316 51
+ 15548 1
= 15549 17
imp 15550 89
all 15551
imp 15552 89
= 15549 5
imp 15554 89
all 15555
imp 15556 89
imp 118 15557
imp 15553 15558
all 15559
+ 158 5
spec 135 15483 1912
spec 15560 15561 15562
spec 15547 2739 15563
= 157 156
imp 15565 89
all 15566
imp 15567 89
+ 1719 1
= 15569 1719
imp 15570 89
all 15571
imp 15572 89
+ 1719 5
= 15476 15574
imp 15575 89
all 15576
imp 15577 89
imp 388 15578
imp 15573 15579
+ 3316 1
= 15581 3316
imp 15582 89
all 15583
imp 15584 89
+ 3316 17
+ 15586 1
+ 3316 5
= 15587 15588
imp 15589 89
all 15590
imp 15591 89
imp 118 15592
imp 15585 15593
all 15594
* 226 229
+ 15596 1
= 15597 122
imp 15598 89
all 15599
imp 15600 89
+ 15596 17
+ 15602 1
= 15603 145
imp 15604 89
all 15605
imp 15606 89
imp 118 15607
imp 15601 15608
all 15609
all 15610
spec 154 158 1912
spec 15611 158 15612
spec 15595 51 15613
spec 15580 5 15614
spec 102 158 1912
mp 15568 15615 15616
mp 584 15617 1912
mp 15535 15564 15618
= 15561 2739
= 15526 1
imp 15621 15545
spec 120 15561 1912
spec 15622 2739 15623
= 1 11000
subst 15625 2739 11322 11472 11470
+ 8964 5
spec 11190 5 11191
= 15526 42
refl 15561
law 15630
subst 15629 158 8964 9697 15631
subst 15621 15627 11322 15628 15632
subst 15621 11322 2739 15626 15633
mp 15620 15624 15634
mp 15531 15619 15635
mp 15466 15525 15636
mp 15435 15460 15637
= 2029 137
imp 15639 89
all 15640
imp 15641 89
= 15440 471
imp 15643 89
all 15644
imp 15645 89
imp 131 15646
imp 15642 15647
= 2863 229
imp 15649 89
all 15650
imp 15651 89
* 1466 17
+ 15653 1
= 15654 781
imp 15655 89
all 15656
imp 15657 89
imp 118 15658
imp 15652 15659
all 15660
* 2030 17
+ 15662 1
= 15663 158
imp 15664 89
all 15665
imp 15666 89
imp 118 15667
imp 15268 15668
all 15669
all 15670
spec 167 312 1912
spec 15671 17 15672
spec 15661 5 15673
spec 15648 1 15674
mp 602 15675 1912
mp 118 15676 1912
mp 15431 15638 15677
intro 15678
intro 15679
intro 15680
gen 15681
gen 15682
gen 15683
gen 15684
mp 696 15426 15685
intro 15686
= 604 5
imp 15688 89
all 15689
imp 15690 89
+ 287 0
add0 287
law 15693
= 2 51
imp 15695 89
all 15696
imp 15697 89
+ 232 17
s 15699
+ 15700 1
+ 235 5
= 15701 15702
imp 15703 89
all 15704
imp 15705 89
imp 361 15706
imp 589 15707
imp 15642 15708
all 15709
= 2863 122
imp 15711 89
all 15712
imp 15713 89
s 243
+ 15715 1
= 15716 606
imp 15717 89
all 15718
imp 15719 89
imp 361 15720
imp 589 15721
imp 15714 15722
all 15723
all 15724
spec 616 17 1912
spec 15725 5 15726
spec 15710 1 15727
spec 613 0 15728
mp 317 15729 1912
mp 361 15730 1912
spec 107 51 1912
mp 15698 15731 15732
subst 15691 15692 287 15694 15733
intro 15734
intro 15735
gen 15736
gen 15737
gen 15738
mp 683 15687 15739
intro 15740
mp 663 1912 1912
+ 14558 5
= 15743 1
+ 1 287
= 1 366
= 366 1
+ 5 13
spec 32 5 8610
+ 5 8
+ 17 18
= 15751 25
refl 15750
law 15753
subst 15752 8 13 8552 15754
+ 322 1
+ 17 25
= 15756 15757
spec 8252 5 8253
spec 15758 1 15759
subst 15747 15750 15748 15755 15760
subst 15747 15748 15745 15749 15761
refl 363
law 15763
subst 15746 363 15745 15762 15764
= 15743 13
= 14558 1
= 14589 1
= 14592 1
= 14595 25
refl 14685
law 15771
subst 15770 953 5 9757 15772
+ 1 4265
= 14592 15774
refl 14682
law 15776
subst 15775 953 5 9757 15777
subst 15769 14685 287 15773 15778
spec 14610 5 14611
subst 15768 14682 287 15779 15780
= 14558 4876
refl 664
law 15783
subst 15782 326 13056 13074 15784
subst 15767 14680 287 15781 15785
refl 665
law 15787
subst 15766 664 287 15786 15788
subst 15744 363 15745 15762 15789
subst 15744 15745 363 15765 15790
mp 666 15742 15791
intro 15792
intro 15793
gen 15794
gen 15795
mp 672 15741 15796
intro 15797
imp 131 196
imp 1417 15799
spec 9937 5 9938
spec 15800 1 15801
mp 431 15802 1912
mp 118 15803 1912
mp 190 9932 15804
intro 15805
intro 15806
mp 653 1912 15807
spec 651 1 1912
spec 650 5 15809
mp 645 15810 1912
intro 15811
mp 654 15808 15812
intro 15813
gen 15814
gen 15815
mp 659 15798 15816
intro 15817
imp 214 89
spec 433 1 1912
spec 432 5 15820
mp 15819 15821 1912
mp 196 1912 15822
intro 15823
dne 15824
intro 15825
gen 15826
gen 15827
mp 652 15818 15828
intro 15829
imp 712 479
spec 199 5 1912
spec 15831 1 15832
mp 196 15833 1912
intro 15834
gen 15835
gen 15836
mp 200 15830 15837
intro 15838
spec 4382 1 4383
spec 9936 5 15840
mp 196 15841 1912
mp 214 15842 9954
mp 6632 6633 15843
intro 15844
intro 15845
gen 15846
gen 15847
mp 648 15839 15848
intro 15849
= 15756 366
imp 15851 89
all 15852
imp 15853 89
= 637 322
imp 15855 89
all 15856
imp 15857 89
= 637 605
imp 15859 89
all 15860
imp 15861 89
+ 605 1
= 15863 5
imp 15864 89
all 15865
imp 15866 89
= 637 5
imp 15868 89
all 15869
imp 15870 89
imp 15867 15871
imp 15862 15872
= 637 17
imp 15874 89
all 15875
imp 15876 89
imp 118 15871
imp 15877 15878
all 15879
spec 135 326 1912
spec 15880 287 15881
spec 15873 363 15882
+ 13056 1
= 15884 322
imp 15885 89
all 15886
imp 15887 89
= 637 13056
imp 15889 89
all 15890
imp 15891 89
= 15884 5
imp 15893 89
all 15894
imp 15895 89
imp 15896 15871
imp 15892 15897
spec 15880 13056 15881
spec 15898 287 15899
= 326 13056
= 326 1
imp 15902 15871
spec 120 326 1912
spec 15903 13056 15904
mp 15901 15905 13074
mp 15892 15900 15906
= 15756 322
imp 15908 89
all 15909
imp 15910 89
= 15884 605
imp 15912 89
all 15913
imp 15914 89
imp 15867 15896
imp 15915 15916
= 15884 17
imp 15918 89
all 15919
imp 15920 89
imp 118 15896
imp 15921 15922
all 15923
spec 135 13056 1912
spec 15924 287 15925
spec 15917 287 15926
= 15884 145
imp 15928 89
all 15929
imp 15930 89
imp 388 15931
imp 1206 15932
= 10892 3551
imp 15934 89
all 15935
imp 15936 89
imp 118 15937
imp 1095 15938
all 15939
= 10892 145
imp 15941 89
all 15942
imp 15943 89
imp 118 15944
imp 1206 15945
all 15946
all 15947
spec 154 51 1912
spec 15948 5 15949
spec 15940 51 15950
spec 15933 5 15951
mp 584 15952 1912
mp 584 15953 1912
mp 15888 15927 15954
= 287 287
= 322 1
imp 15957 15867
spec 120 287 1912
spec 15958 287 15959
refl 287
law 15961
mp 15956 15960 15962
mp 15911 15955 15963
mp 15888 15907 15964
mp 15858 15883 15965
= 363 363
spec 15852 1 1912
mp 15967 15968 15764
intro 15969
mp 15854 15966 15970
intro 15971
gen 15972
gen 15973
mp 644 15850 15974
intro 15975
s 233
+ 15977 1
+ 287 17
= 15978 15979
imp 15980 89
all 15981
imp 15982 89
= 7 15699
imp 15984 89
all 15985
imp 15986 89
+ 5 605
= 1 236
= 236 1
+ 122 14152
+ 137 25
+ 17 138
= 15992 15993
spec 8752 5 8753
spec 15994 122 15995
+ 122 145
+ 137 143
= 15998 138
refl 15997
law 16000
subst 15999 145 14152 14468 16001
+ 137 138
= 362 16003
+ 1188 1
= 16005 8749
all 16006
spec 23 122 1912
spec 16007 122 16008
spec 16004 5 16009
subst 15990 15997 15991 16002 16010
subst 15990 15991 15988 15996 16011
refl 606
law 16013
subst 15989 606 15988 16012 16014
+ 122 232
s 16016
+ 16017 1
= 16018 5
imp 16019 89
all 16020
imp 16021 89
+ 1 605
= 1 15702
= 15702 1
+ 122 3498
spec 3534 122 8760
+ 122 123
+ 137 3551
= 16029 138
spec 8740 1 8741
refl 16028
law 16032
subst 16030 123 3498 16031 16033
spec 16004 1 16009
subst 16025 16028 16026 16034 16035
subst 16025 16026 16023 16027 16036
refl 15863
law 16038
subst 16024 15863 16023 16037 16039
= 362 235
imp 16041 89
all 16042
imp 16043 89
+ 232 1
= 16045 5
imp 16046 89
all 16047
imp 16048 89
= 16018 18
imp 16050 89
all 16051
imp 16052 89
imp 16049 16053
imp 317 16054
s 6079
+ 16056 1
= 16057 145
imp 16058 89
all 16059
imp 16060 89
imp 118 16061
imp 15243 16062
all 16063
all 16064
spec 628 5 1912
spec 16065 1 16066
spec 626 605 16067
spec 16055 605 16068
mp 196 16069 1912
spec 102 605 1912
mp 16044 16070 16071
subst 16022 16023 15863 16040 16072
subst 15987 15988 606 16015 16073
subst 15983 122 17 1912 16074
intro 16075
intro 16076
gen 16077
gen 16078
gen 16079
gen 16080
mp 636 15976 16081
intro 16082
+ 435 17
+ 16084 1
= 16085 145
imp 16086 89
all 16087
imp 16088 89
= 619 16084
imp 16090 89
all 16091
imp 16092 89
+ 3462 1
+ 437 122
= 16094 16095
imp 16096 89
all 16097
imp 16098 89
+ 16095 1
= 16100 5
imp 16101 89
all 16102
imp 16103 89
= 16094 5
imp 16105 89
all 16106
imp 16107 89
imp 16104 16108
imp 16099 16109
+ 1723 1
= 16111 17
imp 16112 89
all 16113
imp 16114 89
= 16111 5
imp 16116 89
all 16117
imp 16118 89
imp 118 16119
imp 16115 16120
all 16121
+ 312 5
spec 135 306 1912
spec 16122 16123 16124
spec 16110 25 16125
= 306 16123
= 618 1
imp 16128 16108
spec 120 306 1912
spec 16129 16123 16130
= 1 16084
s 138
= 436 16133
spec 11 122 1912
spec 16134 5 16135
refl 16123
law 16137
subst 16132 16123 306 16136 16138
mp 16127 16131 16139
mp 16093 16126 16140
= 16100 3551
imp 16142 89
all 16143
imp 16144 89
imp 131 16145
imp 15642 16146
+ 1466 17
+ 16148 1
= 16149 1188
imp 16150 89
all 16151
imp 16152 89
imp 118 16153
imp 15652 16154
all 16155
+ 2030 17
+ 16157 1
= 16158 145
imp 16159 89
all 16160
imp 16161 89
imp 118 16162
imp 15268 16163
all 16164
all 16165
spec 154 312 1912
spec 16166 17 16167
spec 16156 5 16168
spec 16147 1 16169
mp 602 16170 1912
mp 118 16171 1912
mp 16089 16141 16172
intro 16173
intro 16174
gen 16175
gen 16176
gen 16177
gen 16178
mp 629 16083 16179
intro 16180
+ 435 435
+ 16182 1
= 16183 606
imp 16184 89
all 16185
imp 16186 89
= 604 16182
imp 16188 89
all 16189
imp 16190 89
+ 437 437
= 15978 16192
imp 16193 89
all 16194
imp 16195 89
+ 16192 1
= 16197 5
imp 16198 89
all 16199
imp 16200 89
= 15978 5
imp 16202 89
all 16203
imp 16204 89
imp 16201 16205
imp 16196 16206
+ 242 137
s 16208
+ 16209 1
= 16210 17
imp 16211 89
all 16212
imp 16213 89
= 16210 5
imp 16215 89
all 16216
imp 16217 89
imp 118 16218
imp 16214 16219
all 16220
+ 312 312
spec 135 673 1912
spec 16221 16222 16223
spec 16207 15756 16224
+ 235 178
+ 16226 1
= 16227 16182
imp 16228 89
all 16229
imp 16230 89
= 604 16226
imp 16232 89
all 16233
imp 16234 89
+ 232 312
= 15978 16236
imp 16237 89
all 16238
imp 16239 89
+ 16236 1
= 16241 5
imp 16242 89
all 16243
imp 16244 89
imp 16245 16205
imp 16240 16246
+ 605 6
spec 16221 16248 16223
spec 16247 16222 16249
= 673 16248
= 603 1
imp 16252 16205
spec 120 673 1912
spec 16253 16248 16254
+ 51 15988
= 1 16226
= 16226 1
+ 605 8510
+ 235 3469
= 16260 1
+ 51 14152
+ 122 16262
+ 137 3465
= 16264 1
+ 51 15991
+ 137 3464
+ 51 16267
= 16268 384
refl 16266
law 16270
subst 16269 15991 15988 15996 16271
+ 137 384
+ 51 138
= 16273 16274
spec 8752 51 8753
spec 16275 14152 16276
subst 16265 16266 16256 16272 16277
+ 122 8510
+ 122 16279
+ 137 3470
= 16281 138
= 3470 1
+ 51 145
= 3474 384
refl 16284
law 16286
subst 16285 145 14152 14468 16287
spec 16275 5 16276
subst 16283 16284 16262 16288 16289
refl 16280
law 16291
subst 16282 16279 16262 16290 16292
spec 16004 8510 16009
subst 16261 16280 16263 16293 16294
subst 16261 16263 16256 16278 16295
= 16226 362
refl 16248
law 16298
subst 16297 6 8510 10916 16299
subst 16258 16259 16256 16296 16300
subst 16257 16248 16256 16301 16299
+ 15988 51
+ 17 235
+ 16304 51
= 16305 1
+ 51 605
+ 5 16307
+ 17 384
= 16309 10893
spec 8594 51 8595
spec 16310 605 16311
+ 605 51
+ 5 16313
+ 235 51
+ 17 16315
= 16316 25
= 16315 1
+ 122 3471
spec 16275 122 16276
+ 122 3502
+ 137 3539
= 16322 138
refl 16321
law 16324
subst 16323 3502 3471 9328 16325
spec 16004 51 16009
subst 16318 16321 16319 16326 16327
subst 16318 16319 16307 16320 16328
refl 16314
law 16330
subst 16317 16313 16307 16329 16331
+ 16304 1
+ 17 362
= 16333 16334
spec 8252 605 8253
spec 16335 51 16336
subst 16306 16314 16308 16332 16337
subst 16306 16308 16256 16312 16338
s 15988
= 1 16305
+ 15988 0
s 16342
+ 16304 0
s 16344
= 16345 203
add0 15988
law 16347
refl 16343
law 16349
subst 16346 16342 15988 16348 16350
addS 15988 0
law 16352
subst 16306 16343 16340 16351 16353
refl 16303
law 16355
subst 16341 16303 16340 16354 16356
= 603 203
refl 673
law 16359
subst 16358 606 15988 16012 16360
subst 16252 16340 16303 16357 16361
subst 16252 16303 16256 16339 16362
subst 16252 16256 16248 16302 16363
mp 16251 16255 16364
mp 16235 16250 16365
+ 235 326
+ 16367 1
= 16368 16182
imp 16369 89
all 16370
imp 16371 89
= 16227 16367
imp 16373 89
all 16374
imp 16375 89
+ 232 326
= 16241 16377
imp 16378 89
all 16379
imp 16380 89
+ 16377 1
= 16382 5
imp 16383 89
all 16384
imp 16385 89
imp 16386 16245
imp 16381 16387
+ 242 435
+ 16389 1
= 16390 17
imp 16391 89
all 16392
imp 16393 89
= 16390 5
imp 16395 89
all 16396
imp 16397 89
imp 118 16398
imp 16394 16399
all 16400
+ 605 326
spec 135 16248 1912
spec 16401 16402 16403
spec 16388 16222 16404
= 179 326
imp 16406 89
all 16407
imp 16408 89
= 16045 232
imp 16410 89
all 16411
imp 16412 89
+ 232 5
= 16241 16414
imp 16415 89
all 16416
imp 16417 89
imp 712 16418
imp 16413 16419
+ 242 1
= 16421 242
imp 16422 89
all 16423
imp 16424 89
+ 243 1
+ 242 5
= 16426 16427
imp 16428 89
all 16429
imp 16430 89
imp 118 16431
imp 16425 16432
all 16433
+ 239 1
= 16435 122
imp 16436 89
all 16437
imp 16438 89
+ 239 17
+ 16440 1
= 16441 145
imp 16442 89
all 16443
imp 16444 89
imp 118 16445
imp 16439 16446
all 16447
all 16448
spec 154 605 1912
spec 16449 605 16450
spec 16434 6 16451
spec 16420 326 16452
mp 16044 16453 16071
spec 7786 51 7787
mp 589 16455 1912
mp 16409 16454 16456
mp 16376 16405 16457
= 16402 16222
= 16367 1
imp 16460 16386
spec 120 16402 1912
spec 16461 16222 16462
+ 51 16307
= 1 16182
= 16182 1
+ 3471 3471
+ 3527 3527
= 16468 1
+ 51 16319
+ 137 3527
+ 51 16471
= 16472 384
refl 16470
law 16474
subst 16473 16319 16307 16320 16475
+ 3527 1
= 16477 16274
spec 10336 122 10337
spec 16478 3471 16479
subst 16469 16470 16464 16476 16480
+ 3471 312
+ 3527 435
= 16483 16477
refl 16482
law 16485
subst 16484 312 3471 9343 16486
+ 1 435
= 16182 16488
refl 16222
law 16490
subst 16489 312 3471 9343 16491
subst 16466 16482 16467 16487 16492
subst 16466 16467 16464 16481 16493
subst 16465 16222 16464 16494 16491
+ 605 13056
+ 235 13056
= 16497 1
+ 51 3471
+ 122 16499
+ 51 3527
+ 137 16501
= 16502 1
spec 16275 3471 16276
subst 16503 16470 16464 16476 16504
+ 122 13056
+ 122 16506
+ 137 13056
+ 137 16508
= 16509 138
= 16508 1
+ 51 3502
+ 51 3539
= 16513 384
refl 16512
law 16515
subst 16514 3502 3471 9328 16516
spec 16275 51 16276
subst 16511 16512 16499 16517 16518
refl 16507
law 16520
subst 16510 16506 16499 16519 16521
spec 16004 13056 16009
subst 16498 16507 16500 16522 16523
subst 16498 16500 16464 16505 16524
= 16367 362
refl 16402
law 16527
subst 16526 326 13056 13074 16528
subst 16460 16496 16464 16525 16529
subst 16460 16464 16222 16495 16530
mp 16459 16463 16531
mp 16372 16458 16532
mp 16231 16366 16533
mp 16191 16225 16534
= 15863 606
imp 16536 89
all 16537
imp 16538 89
= 16183 605
imp 16540 89
all 16541
imp 16542 89
= 16197 235
imp 16544 89
all 16545
imp 16546 89
= 362 5
imp 16548 89
all 16549
imp 16550 89
imp 16551 16201
imp 16547 16552
+ 1466 1466
+ 16554 1
= 16555 17
imp 16556 89
all 16557
imp 16558 89
= 16555 5
imp 16560 89
all 16561
imp 16562 89
imp 118 16563
imp 16559 16564
all 16565
spec 135 16222 1912
spec 16566 322 16567
spec 16553 15756 16568
= 16197 3551
imp 16570 89
all 16571
imp 16572 89
imp 15334 16573
imp 15642 16574
spec 16156 312 16168
spec 16575 17 16576
mp 602 16577 1912
mp 602 16578 1912
mp 16543 16569 16579
= 15756 15756
spec 16537 1 1912
refl 15756
law 16583
mp 16581 16582 16584
intro 16585
mp 16539 16580 16586
mp 16187 16535 16587
intro 16588
intro 16589
intro 16590
gen 16591
gen 16592
gen 16593
gen 16594
mp 617 16181 16595
intro 16596
mp 585 1912 1912
intro 16598
intro 16599
mp 592 1912 16600
intro 16601
dne 16602
mp 584 16603 1912
subst 10930 384 5 16604 10928
intro 16605
intro 16606
gen 16607
gen 16608
mp 598 16597 16609
intro 16610
intro 2342
mp 567 1912 16612
= 2 0
imp 16614 89
all 16615
imp 16616 89
imp 107 388
imp 547 16618
spec 12587 0 12588
spec 16619 0 16620
mp 547 16621 1912
spec 102 0 1912
mp 16617 16622 16623
mp 547 12584 16624
intro 16625
dne 16626
intro 16627
mp 576 16613 16628
intro 16629
gen 16630
mp 580 16611 16631
intro 16632
mp 543 1912 13136
mp 561 16634 16628
intro 16635
gen 16636
mp 565 16633 16637
intro 16638
+ 0 815
= 824 16640
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
imp 16647 508
spec 533 5 1912
spec 16648 1 16649
mp 532 1912 16650
imp 508 16647
spec 536 5 1912
spec 16652 1 16653
mp 535 16651 16654
intro 16655
gen 16656
gen 16657
mp 542 16639 16658
intro 16659
= 814 16640
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
all 16665
imp 16666 89
+ 17 15324
= 16668 520
imp 16669 89
all 16670
imp 16671 89
spec 16665 0 1912
+ 5 4833
= 16674 13406
spec 16670 1 1912
= 16668 1
+ 0 158
= 1 16678
= 16678 1
+ 0 4876
spec 3 4876 1912
= 16678 2
refl 13406
law 16684
subst 16683 70 4876 10413 16685
subst 16680 16681 4876 16682 16686
subst 16679 13406 4876 16687 16685
subst 4826 4876 13406 16688 10413
subst 478 70 13406 16689 4842
= 16668 25
refl 16674
law 16692
subst 16691 4833 0 4835 16693
subst 16677 275 5 10906 16694
subst 16677 5 13406 16690 16695
mp 16675 16676 16696
intro 16697
mp 16672 16673 16698
intro 16699
mp 16667 1912 16700
intro 16701
gen 16702
mp 530 1912 16703
intro 16704
dne 16705
intro 16706
gen 16707
gen 16708
mp 537 16660 16709
intro 16710
+ 122 156
= 815 16712
imp 16713 89
all 16714
imp 16715 89
= 815 156
imp 16717 89
all 16718
imp 16719 89
= 783 3551
imp 16721 89
all 16722
imp 16723 89
= 783 137
imp 16725 89
all 16726
imp 16727 89
imp 16724 16728
imp 2549 16729
= 8823 5
imp 16731 89
all 16732
imp 16733 89
= 8823 18
imp 16735 89
all 16736
imp 16737 89
= 8823 17
imp 16739 89
all 16740
imp 16741 89
imp 16738 16742
imp 16734 16743
all 16744
spec 517 122 1912
spec 16745 17 16746
spec 16730 158 16747
= 158 158
spec 16718 5 1912
refl 158
law 16751
mp 16749 16750 16752
intro 16753
mp 16720 16748 16754
= 496 519
spec 16714 1 1912
= 1 16712
refl 519
law 16759
subst 16758 519 520 1912 16760
+ 0 471
= 1 16762
= 16762 1
+ 0 1639
spec 3 1639 1912
= 16762 2
refl 520
law 16768
subst 16767 496 1639 3408 16769
subst 16764 16765 1639 16766 16770
subst 16763 520 1639 16771 16769
subst 2642 1639 520 16772 3408
subst 2642 520 519 16761 16773
mp 16756 16757 16774
intro 16775
mp 16716 16755 16776
mp 840 1912 16777
intro 16778
gen 16779
mp 523 1912 16780
intro 16781
dne 16782
mp 500 1912 16783
intro 16784
gen 16785
mp 526 1912 16786
intro 16787
dne 16788
intro 16789
gen 16790
gen 16791
mp 534 16711 16792
intro 16793
= 496 8304
imp 16795 89
all 16796
imp 16797 89
= 815 17
imp 16799 89
all 16800
imp 16801 89
= 815 18
imp 16803 89
all 16804
imp 16805 89
= 815 5
imp 16807 89
all 16808
imp 16809 89
imp 16806 16810
imp 16802 16811
= 783 17
imp 16813 89
all 16814
imp 16815 89
= 783 18
imp 16817 89
all 16818
imp 16819 89
imp 16820 2549
imp 16816 16821
all 16822
spec 512 17 1912
spec 16823 1 16824
spec 16812 5 16825
mp 508 16826 1912
subst 16810 8 13 8552 1912
mp 16798 16827 16828
intro 16829
intro 16830
gen 16831
gen 16832
gen 16833
mp 518 16794 16834
intro 16835
= 815 14845
imp 16837 89
all 16838
= 783 122
imp 16840 89
all 16841
imp 16842 89
+ 137 122
+ 16844 1
= 16845 137
imp 16846 89
all 16847
imp 16848 89
spec 97 137 1912
subst 16734 0 17 15322 16850
intro 16851
= 123 0
imp 16853 89
all 16854
imp 16855 89
spec 260 17 1912
+ 122 137
+ 16858 1
+ 0 137
= 16859 16860
imp 16861 89
all 16862
imp 16863 89
+ 0 5
= 3552 16865
imp 16866 89
all 16867
imp 16868 89
= 138 0
imp 16870 89
all 16871
imp 16872 89
imp 16869 16873
= 16005 18
imp 16875 89
all 16876
imp 16877 89
imp 16878 4794
all 16879
spec 176 17 1912
spec 16880 0 16881
spec 16874 122 16882
= 16845 16860
imp 16884 89
all 16885
imp 16886 89
= 16859 16844
imp 16888 89
all 16889
imp 16890 89
+ 137 229
+ 16892 1
+ 229 137
= 16893 16894
imp 16895 89
all 16896
imp 16897 89
+ 16894 1
= 16899 5
imp 16900 89
all 16901
imp 16902 89
= 16893 5
imp 16904 89
all 16905
imp 16906 89
imp 16903 16907
imp 16898 16908
+ 0 122
+ 229 228
+ 16911 1
= 16912 17
imp 16913 89
all 16914
imp 16915 89
= 16912 5
imp 16917 89
all 16918
imp 16919 89
imp 118 16920
imp 16916 16921
all 16922
+ 17 122
spec 135 16924 1912
spec 16923 14845 16925
spec 16909 16910 16926
= 16924 14845
= 16858 1
imp 16929 16907
spec 120 16924 1912
spec 16930 14845 16931
= 1 16844
spec 8740 17 8741
refl 14845
law 16935
subst 16933 14845 16924 16934 16936
mp 16928 16932 16937
mp 16891 16927 16938
= 138 16860
imp 16940 89
all 16941
imp 16942 89
= 16899 229
imp 16944 89
all 16945
imp 16946 89
imp 4798 16903
imp 16947 16948
+ 230 1
= 16950 17
imp 16951 89
all 16952
imp 16953 89
= 16950 5
imp 16955 89
all 16956
imp 16957 89
imp 118 16958
imp 16954 16959
all 16960
spec 135 14845 1912
spec 16961 122 16962
spec 16949 16910 16963
mp 16849 16964 1912
= 122 16910
spec 7846 16910 7847
= 1 16860
spec 3 122 1912
refl 16910
law 16970
subst 16968 16910 122 16969 16971
mp 16966 16967 16972
mp 16943 16965 16973
mp 16887 16939 16974
mp 16864 16883 16975
mp 16856 16857 16976
mp 15238 16852 16977
intro 16978
+ 781 1
= 16980 137
imp 16981 89
all 16982
imp 16983 89
= 16845 781
imp 16985 89
all 16986
imp 16987 89
= 16899 13786
imp 16989 89
all 16990
imp 16991 89
+ 13786 1
= 16993 5
imp 16994 89
all 16995
imp 16996 89
imp 16997 16903
imp 16992 16998
spec 16961 815 16962
spec 16999 122 17000
= 14845 815
= 16844 1
imp 17003 16903
spec 120 14845 1912
spec 17004 815 17005
= 1 781
refl 815
law 17008
subst 17007 815 14845 1912 17009
mp 17002 17006 17010
mp 16988 17001 17011
= 12813 137
imp 17013 89
all 17014
imp 17015 89
= 16980 12812
imp 17017 89
all 17018
imp 17019 89
= 16993 2561
imp 17021 89
all 17022
imp 17023 89
imp 14917 16997
imp 17024 17025
+ 2774 1
= 17027 17
imp 17028 89
all 17029
imp 17030 89
= 17027 5
imp 17032 89
all 17033
imp 17034 89
imp 118 17035
imp 17031 17036
all 17037
spec 135 815 1912
spec 17038 471 17039
spec 17026 122 17040
= 16993 8817
imp 17042 89
all 17043
imp 17044 89
imp 118 17045
imp 14939 17046
spec 14957 1 14972
spec 17047 5 17048
mp 14755 17049 14975
imp 1045 1041
spec 216 5 1912
spec 17051 1 17052
mp 210 17053 1912
mp 214 17050 17054
mp 17020 17041 17055
= 471 122
spec 15014 122 15015
mp 17057 17058 1912
mp 17016 17056 17059
mp 16984 17012 17060
mp 16849 16979 17061
mp 16843 1912 17062
intro 17063
= 8823 137
imp 17065 89
all 17066
imp 17067 89
spec 17066 1 1912
= 14033 16844
= 8830 7460
= 8817 137
imp 17071 17072
+ 1 13941
= 17074 13
= 13941 5
imp 17075 17076
all 17077
spec 46 783 1912
spec 17078 122 17079
spec 17073 137 17080
= 13154 1
+ 12812 783
+ 2561 8817
= 17084 1
* 229 25
* 228 145
= 17087 1
= 17087 8823
refl 17086
law 17090
subst 17089 25 5 1912 17091
subst 17088 781 16844 1912 17092
= 1 17087
* 228 123
+ 2561 8823
= 17095 17096
* 226 8
+ 13163 11496
= 17098 17099
all 17100
spec 74 229 1912
spec 17101 17 17102
spec 17097 1 17103
subst 17094 17086 17083 17104 17091
subst 17085 17086 16844 17093 17105
= 13154 8830
= 1 2561
refl 12812
law 17109
subst 17108 12812 137 1912 17110
refl 14033
law 17112
subst 17107 137 12812 17111 17113
subst 17082 17083 16844 17106 17114
mp 17070 17081 17115
mp 16840 17069 17116
intro 17117
mp 17068 1912 17118
intro 17119
gen 17120
mp 117 1912 17121
intro 17122
dne 17123
mp 16843 1912 17124
intro 17125
mp 210 17064 17126
intro 17127
dne 17128
mp 16843 1912 17129
intro 17130
gen 17131
mp 16839 1912 17132
intro 17133
dne 17134
mp 16802 1912 17135
intro 17136
gen 17137
mp 499 1912 17138
intro 17139
dne 17140
intro 17141
intro 17142
gen 17143
gen 17144
gen 17145
mp 513 16836 17146
intro 17147
= 123 8
imp 17149 477
all 17150
spec 40 5 1912
spec 17151 1 17152
spec 38 51 17153
mp 492 17154 1912
intro 17155
gen 17156
gen 17157
mp 495 17148 17158
intro 17159
= 229 203
imp 17161 89
all 17162
spec 389 137 1912
spec 15352 137 15353
mp 7863 17165 15356
mp 460 1912 1912
intro 17167
intro 17168
mp 465 1912 17169
intro 17170
dne 17171
mp 460 17166 17172
mp 749 17164 17173
= 137 17
imp 477 89
imp 17175 17176
imp 17177 89
= 436 6
imp 17179 89
all 17180
imp 17181 89
* 203 137
+ 17183 122
= 17184 228
imp 17185 89
imp 17182 17186
imp 17187 89
* 203 17
+ 17189 5
= 17190 228
imp 17191 89
imp 183 17192
imp 17193 89
imp 6288 12519
imp 6139 17195
spec 224 137 1912
spec 17196 17 17197
+ 9920 17
= 17199 226
+ 58 137
= 17201 226
imp 17202 1099
imp 17200 17203
imp 12899 17204
= 436 312
imp 17206 89
all 17207
imp 17208 89
+ 11154 122
= 17210 1367
+ 11664 229
= 17212 1367
imp 17213 214
imp 17211 17214
imp 17209 17215
all 17216
= 2029 435
imp 17218 89
all 17219
imp 17220 89
+ 2739 137
= 17222 1400
= 1265 1400
imp 17224 214
imp 17223 17225
imp 17221 17226
all 17227
all 17228
= 443 2097
= 446 2097
imp 17231 214
imp 17230 17232
imp 441 17233
all 17234
all 17235
all 17236
all 17237
spec 455 228 1912
spec 17238 1 17239
spec 7546 5 17240
spec 17229 122 17241
spec 17217 17 17242
spec 17205 137 17243
mp 183 17244 1912
mp 17191 17245 1912
mp 17185 17246 1912
mp 12811 17198 17247
= 2029 178
imp 17249 89
all 17250
imp 17251 89
+ 7690 137
= 17253 226
+ 58 17
= 17255 226
imp 17256 6288
imp 17254 17257
imp 17252 17258
= 2863 312
imp 17260 89
all 17261
imp 17262 89
+ 11154 229
= 17264 1367
+ 11664 122
= 17266 1367
imp 17267 214
imp 17265 17268
imp 17263 17269
all 17270
= 5589 435
imp 17272 89
all 17273
imp 17274 89
+ 2739 228
= 17276 1400
imp 17277 17225
imp 17275 17278
all 17279
all 17280
spec 7546 122 17240
spec 17281 5 17282
spec 17271 137 17283
spec 17259 17 17284
mp 17182 17285 1912
mp 17185 17286 1912
mp 17191 17287 1912
mp 7800 17248 17288
mp 17175 1912 17289
+ 17183 5
= 17184 17291
= 7460 42
imp 17293 17175
spec 7467 5 7468
spec 17294 17183 17295
= 17253 1
= 17199 17255
subst 7427 137 17 17289 7429
refl 17190
law 17300
subst 17298 17 137 17299 17301
= 1 17199
subst 17303 17190 228 1912 17301
subst 5630 17190 17291 17302 17304
subst 17297 228 17291 17305 1912
mp 17292 17296 17306
mp 477 17290 17307
intro 17308
intro 17309
mp 17191 1912 1912
intro 17311
intro 17312
mp 17193 1912 17313
intro 17314
dne 17315
mp 17191 17310 17316
intro 17317
mp 183 1912 1912
intro 17319
intro 17320
mp 17193 1912 17321
intro 17322
dne 17323
mp 183 17318 17324
intro 17325
+ 1639 17
= 17327 226
imp 17328 89
imp 712 17329
imp 17330 89
subst 17331 229 203 1912 1912
mp 17194 17326 17332
intro 17333
mp 17185 1912 1912
intro 17335
intro 17336
mp 17187 1912 17337
intro 17338
dne 17339
mp 17185 17334 17340
intro 17341
mp 17182 1912 1912
intro 17343
intro 17344
mp 17187 1912 17345
intro 17346
dne 17347
mp 17182 17342 17348
intro 17349
+ 2472 137
= 17351 226
imp 17352 89
imp 15334 17353
imp 17354 89
subst 17355 229 203 1912 1912
mp 17188 17350 17356
mp 17178 1912 17357
intro 17358
gen 17359
mp 17163 17174 17360
intro 17361
dne 17362
intro 17363
intro 17364
gen 17365
gen 17366
gen 17367
gen 17368
gen 17369
gen 17370
mp 489 17160 17371
intro 17372
s 7471
+ 17374 1
= 17375 7471
imp 17376 89
all 17377
imp 17378 89
spec 191 443 1912
+ 7490 1
= 17381 7471
imp 17382 89
all 17383
imp 17384 89
= 17375 7490
imp 17386 89
all 17387
imp 17388 89
+ 4540 229
s 17390
+ 17391 1
+ 15653 137
= 17392 17393
imp 17394 89
all 17395
imp 17396 89
+ 17393 1
= 17398 5
imp 17399 89
all 17400
imp 17401 89
= 17392 5
imp 17403 89
all 17404
imp 17405 89
imp 17402 17406
imp 17397 17407
* 2030 137
+ 17409 228
s 17410
+ 17411 1
= 17412 17
imp 17413 89
all 17414
imp 17415 89
= 17412 5
imp 17417 89
all 17418
imp 17419 89
imp 118 17420
imp 17416 17421
all 17422
s 443
spec 135 17424 1912
spec 17423 446 17425
spec 17408 443 17426
+ 4179 437
+ 17428 1
= 17429 7490
imp 17430 89
all 17431
imp 17432 89
= 17375 17428
imp 17434 89
all 17435
imp 17436 89
+ 4540 1466
= 17392 17438
imp 17439 89
all 17440
imp 17441 89
+ 17438 1
= 17443 5
imp 17444 89
all 17445
imp 17446 89
imp 17447 17406
imp 17442 17448
+ 442 435
spec 17423 17450 17425
spec 17449 446 17451
+ 4179 435
+ 17453 1
= 17454 17428
imp 17455 89
all 17456
imp 17457 89
= 17375 17453
imp 17459 89
all 17460
imp 17461 89
+ 4540 437
= 17392 17463
imp 17464 89
all 17465
imp 17466 89
+ 17463 1
= 17468 5
imp 17469 89
all 17470
imp 17471 89
imp 17472 17406
imp 17467 17473
+ 442 312
spec 17423 17475 17425
spec 17474 17450 17476
= 17424 17475
= 17374 1
imp 17479 17406
spec 120 17424 1912
spec 17480 17475 17481
= 1 17453
addS 442 122
law 17484
refl 17475
law 17486
subst 17483 17475 17424 17485 17487
mp 17478 17482 17488
mp 17462 17477 17489
+ 4179 1
= 17491 4179
imp 17492 89
all 17493
imp 17494 89
+ 4540 1
= 17496 4540
imp 17497 89
all 17498
imp 17499 89
+ 4540 5
= 17468 17501
imp 17502 89
all 17503
imp 17504 89
imp 15334 17505
imp 17500 17506
+ 17409 1
= 17508 17409
imp 17509 89
all 17510
imp 17511 89
+ 17409 17
+ 17513 1
+ 17409 5
= 17514 17515
imp 17516 89
all 17517
imp 17518 89
imp 118 17519
imp 17512 17520
all 17521
+ 5703 1
= 17523 122
imp 17524 89
all 17525
imp 17526 89
+ 5703 17
+ 17528 1
= 17529 145
imp 17530 89
all 17531
imp 17532 89
imp 118 17533
imp 17527 17534
all 17535
all 17536
spec 154 442 1912
spec 17537 442 17538
spec 17522 312 17539
spec 17507 435 17540
spec 102 442 1912
mp 17495 17541 17542
mp 441 17543 1912
mp 17458 17490 17544
mp 17437 17452 17545
+ 1612 1
= 17547 7490
imp 17548 89
all 17549
imp 17550 89
= 17429 1612
imp 17552 89
all 17553
imp 17554 89
= 17443 15653
imp 17556 89
all 17557
imp 17558 89
= 15654 5
imp 17560 89
all 17561
imp 17562 89
imp 17563 17447
imp 17559 17564
+ 17409 2030
+ 17566 1
= 17567 17
imp 17568 89
all 17569
imp 17570 89
= 17567 5
imp 17572 89
all 17573
imp 17574 89
imp 118 17575
imp 17571 17576
all 17577
spec 135 17450 1912
spec 17578 445 17579
spec 17565 446 17580
* 437 178
+ 17582 1
= 17583 1612
imp 17584 89
all 17585
imp 17586 89
= 17429 17582
imp 17588 89
all 17589
imp 17590 89
* 1466 312
= 17443 17592
imp 17593 89
all 17594
imp 17595 89
+ 17592 1
= 17597 5
imp 17598 89
all 17599
imp 17600 89
imp 17601 17447
imp 17596 17602
* 435 6
spec 17578 17604 17579
spec 17603 445 17605
= 17450 17604
= 17428 1
imp 17608 17447
spec 120 17450 1912
spec 17609 17604 17610
= 1 17582
mulS 435 5
law 17613
refl 17604
law 17615
subst 17612 17604 17450 17614 17616
mp 17607 17611 17617
mp 17591 17606 17618
= 17597 1765
imp 17620 89
all 17621
imp 17622 89
imp 712 17623
imp 4539 17624
= 5589 2030
imp 17626 89
all 17627
imp 17628 89
= 15663 2031
imp 17630 89
all 17631
imp 17632 89
imp 118 17633
imp 17629 17634
all 17635
= 5602 122
imp 17637 89
all 17638
imp 17639 89
* 2117 17
+ 17641 1
= 17642 158
imp 17643 89
all 17644
imp 17645 89
imp 118 17646
imp 17640 17647
all 17648
all 17649
spec 167 435 1912
spec 17650 435 17651
spec 17636 6 17652
spec 17625 1 17653
mp 4535 17654 4573
mp 196 17655 1912
mp 17587 17619 17656
mp 17555 17581 17657
= 446 446
spec 17549 17 1912
mp 17659 17660 7604
intro 17661
mp 17551 17658 17662
mp 17433 17546 17663
mp 17389 17427 17664
= 446 443
= 7490 1
imp 17667 17402
spec 120 446 1912
spec 17668 443 17669
= 1 7471
refl 443
law 17672
subst 17671 443 229 1912 17673
subst 17667 229 443 17674 1912
mp 17666 17670 17675
mp 17385 17665 17676
mp 17379 17380 17677
intro 17678
mp 196 17679 15822
intro 17680
dne 17681
intro 17682
intro 17683
intro 17684
gen 17685
gen 17686
gen 17687
gen 17688
gen 17689
gen 17690
mp 456 17373 17691
intro 17692
imp 2340 89
spec 219 5 10168
mp 214 17695 17054
spec 12786 1 12787
subst 2340 1 5 1912 2342
mp 114 17697 17698
mp 118 1912 17699
intro 17700
mp 17694 17696 17701
intro 17702
gen 17703
gen 17704
mp 434 17693 17705
intro 17706
= 4772 137
imp 17708 89
imp 335 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
= 414 229
imp 17718 89
imp 294 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
= 7 178
imp 17728 89
all 17729
imp 17730 89
+ 11664 5
= 17732 137
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
imp 17731 17737
imp 17738 89
imp 17739 89
all 17740
spec 412 1 1912
spec 411 17 17742
+ 2739 1
= 17744 229
imp 17745 89
imp 9959 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
+ 442 1
= 17755 228
imp 17756 89
imp 10050 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
all 17763
imp 17764 89
spec 17763 1 1912
imp 1264 17734
imp 17767 89
spec 17749 5 1912
mp 17733 7648 1912
intro 17770
mp 17768 17769 17771
intro 17772
mp 17751 17766 17773
intro 17774
mp 17765 1912 17775
intro 17776
gen 17777
mp 17735 1912 17778
intro 17779
dne 17780
intro 17781
mp 17736 1912 1912
intro 17783
intro 17784
mp 17738 1912 17785
intro 17786
dne 17787
mp 17736 17782 17788
intro 17789
mp 17731 1912 1912
intro 17791
intro 17792
mp 17738 1912 17793
intro 17794
dne 17795
mp 17731 17790 17796
intro 17797
mp 17739 17798 1912
mp 17754 1912 17799
intro 17800
gen 17801
mp 17741 17743 17802
intro 17803
dne 17804
subst 17727 203 5 11681 17805
mp 17717 1912 17806
intro 17807
gen 17808
mp 206 11663 17809
intro 17810
dne 17811
intro 17812
gen 17813
gen 17814
mp 427 17707 17815
intro 17816
= 401 178
imp 17818 89
all 17819
imp 17820 89
imp 17821 89
imp 399 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
imp 411 17827
all 17828
= 17732 0
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
imp 17731 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
ind 411
+ 58 0
= 17841 0
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
imp 394 17846
imp 17847 89
spec 17837 0 1912
* 203 0
+ 17850 0
= 17851 0
spec 17843 0 1912
* 6 0
+ 17854 0
= 17855 1
mul0 203
law 17857
add0 17850
law 17859
subst 17856 17850 0 17858 17860
mp 17852 17853 17861
intro 17862
mp 17845 12583 17863
intro 17864
mp 17848 17849 17865
intro 17866
mp 17839 17840 17867
+ 445 5
= 17869 312
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
imp 9959 17874
imp 17875 89
imp 17876 89
all 17877
imp 17878 89
mp 405 1912 1912
intro 17880
intro 17881
mp 407 1912 17882
intro 17883
dne 17884
+ 7474 5
= 17886 435
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
imp 10050 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
= 6 312
imp 17897 89
= 5234 435
imp 17899 89
all 17900
imp 17901 89
+ 445 178
= 17903 312
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
imp 17902 17908
imp 17909 89
spec 17894 6 1912
imp 10899 89
= 5239 5
imp 17913 89
all 17914
imp 17915 89
imp 17912 17916
imp 712 17917
spec 220 6 1912
spec 17918 312 17919
mp 6595 17920 1912
mp 17898 17921 1912
mp 17902 1912 17922
+ 400 6
= 17924 178
spec 17905 1 1912
+ 442 178
= 17927 1
s 401
s 7458
= 17930 203
refl 17929
law 17932
subst 17931 401 17 1912 17933
addS 400 5
law 17935
subst 17928 17929 178 17934 17936
mp 17925 17926 17937
intro 17938
mp 17907 17923 17939
intro 17940
mp 17910 17911 17941
intro 17942
mp 17896 1912 17943
intro 17944
+ 445 0
= 17946 312
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 7867 17951
imp 17952 89
spec 17894 0 1912
spec 394 122 1912
mp 7867 1912 17955
* 312 203
+ 17957 0
= 17958 178
spec 17948 203 1912
+ 17604 0
= 17961 1
+ 400 312
= 17450 1
+ 64 1
+ 64 178
= 17965 17966
= 1 435
subst 12656 6 312 1912 12887
refl 312
law 17970
subst 17968 312 6 17969 17971
+ 58 6
refl 17973
law 17974
subst 17967 6 312 17972 17975
subst 17964 17924 178 17937 17976
mulS 312 1
law 17978
add0 17957
law 17980
subst 17962 17957 17963 17979 17981
subst 17962 17963 178 17977 17982
mp 17959 17960 17983
intro 17984
mp 17950 17956 17985
intro 17986
mp 17953 17954 17987
intro 17988
mp 17896 1912 17989
intro 17990
mp 17898 17945 17991
intro 17992
dne 17993
mp 17896 1912 17994
intro 17995
gen 17996
mp 404 17885 17997
intro 17998
dne 17999
intro 18000
mp 407 1912 7632
intro 18002
dne 18003
mp 399 18001 18004
mp 17879 1912 18005
intro 18006
gen 18007
mp 410 1912 18008
intro 18009
dne 18010
intro 18011
gen 18012
mp 17829 17868 18013
gen 18014
mp 413 17817 18015
intro 18016
spec 15343 1 15344
mp 107 18018 4816
gen 18019
mp 395 18017 18020
intro 18021
spec 208 1 1912
mp 388 2316 1912
mp 2312 18024 2343
intro 18025
mp 202 18023 18026
intro 18027
gen 18028
mp 390 18022 18029
intro 18030
= 16414 1
+ 356 356
+ 18033 1
+ 462 462
+ 18035 5
= 18036 1
+ 8966 8966
+ 5 18038
+ 5 18039
+ 1 18040
* 137 605
+ 366 18042
= 1 18043
= 18043 1
+ 15745 18038
+ 5 322
+ 8990 8990
+ 18047 18048
= 18049 1
+ 287 18038
+ 1 18051
+ 322 18048
+ 5 18053
= 18054 8
spec 15758 18038 15759
refl 18052
law 18057
subst 18055 18051 18040 18056 18058
+ 18047 1
+ 5 15756
= 18060 18061
spec 22 287 8295
spec 18062 18038 18063
subst 18050 18052 18041 18059 18064
+ 15745 323
+ 18047 18042
= 18067 18060
= 18042 1
+ 355 355
+ 461 461
= 18071 1
+ 8966 355
+ 8990 461
= 18074 9042
refl 18073
law 18076
subst 18075 355 8966 9369 18077
+ 1 461
= 18071 18079
refl 18070
law 18081
subst 18080 355 8966 9369 18082
subst 18072 18073 18038 18078 18083
* 137 123
+ 461 815
= 18085 18086
spec 11245 17 11246
spec 18087 17 18088
subst 18069 18070 18038 18084 18089
refl 18066
law 18091
subst 18068 323 18038 18090 18092
+ 1 18042
= 18043 18094
refl 364
law 18096
subst 18095 363 15745 15762 18097
subst 18045 18066 18046 18093 18098
subst 18045 18046 18041 18065 18099
subst 18044 364 18041 18100 18097
+ 18040 1
+ 17 18048
+ 17 18103
+ 18104 5
= 18105 1
+ 1 18039
+ 5 18107
spec 32 18039 8610
+ 18039 1
+ 5 18110
+ 18103 5
+ 17 18112
= 18113 25
= 18112 1
+ 1 18038
+ 5 18116
spec 32 18038 8610
+ 18038 1
+ 5 18119
+ 18048 5
+ 17 18121
= 18122 25
= 18121 1
+ 8966 10354
+ 8990 8
+ 5 9042
= 18126 18127
spec 9572 1 9573
spec 18128 8966 18129
+ 8966 10353
+ 8990 5
+ 8990 18132
= 18133 9042
spec 9044 1 9045
refl 18131
law 18136
subst 18134 10353 10354 18135 18137
+ 18048 1
+ 8990 9042
= 18139 18140
+ 8178 5
+ 18142 1
= 18143 9568
all 18144
spec 23 8966 1912
spec 18145 8966 18146
spec 18141 1 18147
subst 18124 18131 18125 18138 18148
subst 18124 18125 18116 18130 18149
refl 18120
law 18151
subst 18123 18119 18116 18150 18152
+ 18103 1
+ 17 18139
= 18154 18155
spec 8252 18038 8253
spec 18156 1 18157
subst 18115 18120 18117 18153 18158
subst 18115 18117 18107 18118 18159
refl 18111
law 18161
subst 18114 18110 18107 18160 18162
+ 18104 1
+ 17 18154
= 18164 18165
spec 8252 18039 8253
spec 18166 1 18167
subst 18106 18111 18108 18163 18168
subst 18106 18108 18041 18109 18169
= 18036 13
= 18035 1
+ 9030 9030
+ 9397 9397
= 18174 1
+ 8966 9030
+ 5 18176
+ 8990 9397
+ 17 18178
= 18179 25
+ 8990 25
= 18181 9599
spec 9572 5 9573
spec 18182 8966 18183
refl 18177
law 18185
subst 18180 18176 18039 18184 18186
spec 9600 9030 9601
subst 18175 18177 18040 18187 18188
+ 9030 356
+ 9397 462
= 18191 9598
refl 18190
law 18193
subst 18192 356 9030 9373 18194
+ 1 462
= 18035 18196
refl 18033
law 18198
subst 18197 356 9030 9373 18199
subst 18172 18190 18173 18195 18200
subst 18172 18173 18040 18189 18201
refl 18034
law 18203
subst 18171 18033 18040 18202 18204
subst 18037 18102 18041 18170 18205
subst 18037 18041 364 18101 18206
+ 14671 5
= 18208 18036
= 1 462
subst 18210 356 137 1912 9371
subst 7427 137 356 18211 7429
subst 18209 356 137 18212 18204
subst 18032 18034 364 18207 18213
mp 365 1912 18214
+ 178 178
+ 18216 1
= 18217 327
imp 18218 89
all 18219
imp 18220 89
= 368 18216
imp 18222 89
all 18223
imp 18224 89
+ 605 17
s 18226
+ 18227 1
= 18228 16222
imp 18229 89
all 18230
imp 18231 89
+ 16222 1
= 18233 5
imp 18234 89
all 18235
imp 18236 89
= 18228 5
imp 18238 89
all 18239
imp 18240 89
imp 18237 18241
imp 18232 18242
+ 235 122
s 18244
+ 18245 1
= 18246 17
imp 18247 89
all 18248
imp 18249 89
= 18246 5
imp 18251 89
all 18252
imp 18253 89
imp 118 18254
imp 18250 18255
all 18256
+ 6 6
s 363
spec 135 18259 1912
spec 18257 18258 18260
spec 18243 759 18261
+ 322 6
+ 18263 1
= 18264 18216
imp 18265 89
all 18266
imp 18267 89
= 368 18263
imp 18269 89
all 18270
imp 18271 89
+ 605 178
= 18228 18273
imp 18274 89
all 18275
imp 18276 89
+ 18273 1
= 18278 5
imp 18279 89
all 18280
imp 18281 89
imp 18282 18241
imp 18277 18283
+ 287 203
spec 18257 18285 18260
spec 18284 18258 18286
= 18259 18285
= 367 1
imp 18289 18241
spec 120 18259 1912
spec 18290 18285 18291
+ 51 15745
= 1 18263
= 18263 1
+ 287 384
+ 322 8510
= 18297 1
+ 5 10881
+ 51 8304
+ 17 18300
= 18301 1
+ 51 15748
+ 17 8304
+ 51 18304
= 18305 384
refl 18303
law 18307
subst 18306 15748 15745 15749 18308
spec 16310 13 16311
subst 18302 18303 18293 18309 18310
+ 5 9798
+ 17 8510
+ 17 18313
= 18314 25
= 18313 1
spec 16310 1 16311
subst 18316 9799 10881 10891 18317
refl 18312
law 18319
subst 18315 9798 10881 18318 18320
spec 15758 384 15759
subst 18298 18312 18299 18321 18322
subst 18298 18299 18293 18311 18323
= 18263 15756
refl 18285
law 18326
subst 18325 203 384 10945 18327
subst 18295 18296 18293 18324 18328
subst 18294 18285 18293 18329 18327
+ 15745 51
+ 18047 51
= 18332 1
+ 51 287
+ 1 18334
spec 9800 287 9802
+ 287 51
+ 1 18337
+ 322 51
+ 5 18339
= 18340 8
= 18339 1
+ 5 8510
spec 16310 5 16311
+ 5 490
+ 17 3497
= 18346 25
refl 18345
law 18348
subst 18347 490 8510 10900 18349
spec 15758 51 15759
subst 18342 18345 18343 18350 18351
subst 18342 18343 18334 18344 18352
refl 18338
law 18354
subst 18341 18337 18334 18353 18355
spec 18062 51 18063
subst 18333 18338 18335 18356 18357
subst 18333 18335 18293 18336 18358
s 15745
= 1 18332
+ 15745 0
s 18362
+ 18047 0
s 18364
= 18365 203
add0 15745
law 18367
refl 18363
law 18369
subst 18366 18362 15745 18368 18370
addS 15745 0
law 18372
subst 18333 18363 18360 18371 18373
refl 18331
law 18375
subst 18361 18331 18360 18374 18376
= 367 203
refl 18259
law 18379
subst 18378 363 15745 15762 18380
subst 18289 18360 18331 18377 18381
subst 18289 18331 18293 18359 18382
subst 18289 18293 18285 18330 18383
mp 18288 18292 18384
mp 18272 18287 18385
+ 322 326
+ 18387 1
= 18388 18216
imp 18389 89
all 18390
imp 18391 89
= 18264 18387
imp 18393 89
all 18394
imp 18395 89
= 18278 16402
imp 18397 89
all 18398
imp 18399 89
+ 16402 1
= 18401 5
imp 18402 89
all 18403
imp 18404 89
imp 18405 18282
imp 18400 18406
+ 235 312
+ 18408 1
= 18409 17
imp 18410 89
all 18411
imp 18412 89
= 18409 5
imp 18414 89
all 18415
imp 18416 89
imp 118 18417
imp 18413 18418
all 18419
+ 287 326
spec 135 18285 1912
spec 18420 18421 18422
spec 18407 18258 18423
= 15863 605
imp 18425 89
all 18426
imp 18427 89
= 18278 606
imp 18429 89
all 18430
imp 18431 89
imp 196 18432
imp 18428 18433
+ 236 1
= 18435 15702
imp 18436 89
all 18437
imp 18438 89
imp 118 18439
imp 16044 18440
all 18441
= 16045 122
imp 18443 89
all 18444
imp 18445 89
+ 15699 1
= 18447 145
imp 18448 89
all 18449
imp 18450 89
imp 118 18451
imp 18446 18452
all 18453
all 18454
spec 154 287 1912
spec 18455 287 18456
spec 18442 203 18457
spec 18434 326 18458
spec 102 287 1912
mp 15911 18459 18460
spec 185 1 1912
spec 184 51 18462
mp 361 18463 1912
mp 663 18461 18464
mp 18396 18424 18465
= 18421 18258
= 18387 1
imp 18468 18405
spec 120 18421 1912
spec 18469 18258 18470
+ 51 18334
= 1 18216
= 18216 1
+ 8510 8510
+ 3469 3469
= 18476 1
+ 51 18343
+ 17 3469
+ 51 18479
= 18480 384
refl 18478
law 18482
subst 18481 18343 18334 18344 18483
spec 10894 8510 10895
subst 18477 18478 18472 18484 18485
+ 8510 6
+ 3469 178
= 18488 10892
refl 18487
law 18490
subst 18489 6 8510 10916 18491
+ 1 178
= 18216 18493
refl 18258
law 18495
subst 18494 6 8510 10916 18496
subst 18474 18487 18475 18492 18497
subst 18474 18475 18472 18486 18498
subst 18473 18258 18472 18499 18496
+ 287 13056
+ 322 13056
= 18502 1
+ 5 12153
+ 51 3469
+ 17 18505
= 18506 1
spec 16310 8510 16311
subst 18507 18478 18472 18484 18508
+ 5 13056
+ 5 18510
+ 17 13056
+ 17 18512
= 18513 25
= 18512 1
+ 51 3497
= 18516 384
refl 12391
law 18518
subst 18517 490 8510 10900 18519
spec 16310 51 16311
subst 18515 12391 12153 18520 18521
refl 18511
law 18523
subst 18514 18510 12153 18522 18524
spec 15758 13056 15759
subst 18503 18511 18504 18525 18526
subst 18503 18504 18472 18509 18527
= 18387 15756
refl 18421
law 18530
subst 18529 326 13056 13074 18531
subst 18468 18501 18472 18528 18532
subst 18468 18472 18258 18500 18533
mp 18467 18471 18534
mp 18392 18466 18535
mp 18268 18386 18536
mp 18225 18262 18537
= 18217 18216
imp 18539 89
all 18540
imp 18541 89
= 18233 16222
imp 18543 89
all 18544
imp 18545 89
imp 18237 18237
imp 18546 18547
= 16183 17
imp 18549 89
all 18550
imp 18551 89
= 16183 5
imp 18553 89
all 18554
imp 18555 89
imp 118 18556
imp 18552 18557
all 18558
spec 135 18258 1912
spec 18559 18258 18560
spec 18548 759 18561
= 18258 18258
imp 18474 18237
spec 120 18258 1912
spec 18564 18258 18565
mp 18563 18566 18496
mp 18542 18562 18567
= 362 327
imp 18569 89
all 18570
imp 18571 89
= 18217 235
imp 18573 89
all 18574
imp 18575 89
= 18233 232
imp 18577 89
all 18578
imp 18579 89
imp 16049 18237
imp 18580 18581
spec 18559 605 18560
spec 18582 759 18583
= 18233 1188
imp 18585 89
all 18586
imp 18587 89
imp 712 18588
imp 460 18589
= 436 228
imp 18591 89
all 18592
imp 18593 89
+ 228 5
= 16085 18595
imp 18596 89
all 18597
imp 18598 89
imp 118 18599
imp 18594 18600
all 18601
+ 437 17
+ 18603 1
= 18604 145
imp 18605 89
all 18606
imp 18607 89
imp 118 18608
imp 15243 18609
all 18610
all 18611
spec 154 6 1912
spec 18612 122 18613
spec 18602 6 18614
spec 18590 122 18615
mp 354 18616 1912
mp 354 18617 1912
mp 18576 18584 18618
= 605 759
= 235 1
imp 18621 16049
spec 120 605 1912
spec 18622 759 18623
= 1 327
= 327 1
* 13056 137
= 18627 1
+ 5194 5194
= 18629 1
+ 137 5194
= 18631 138
refl 14596
law 18633
subst 18632 4668 122 7850 18634
+ 1 5194
= 18629 18636
refl 14593
law 18638
subst 18637 4668 122 7850 18639
subst 18630 14596 605 18635 18640
spec 14610 122 14611
subst 18628 14593 605 18641 18642
= 327 2435
refl 759
law 18645
subst 18644 326 13056 13074 18646
subst 18626 14590 605 18643 18647
subst 18625 759 605 18648 18646
mp 18620 18624 18649
mp 18572 18619 18650
mp 18221 18568 18651
mp 18221 18538 18652
mp 372 18215 18653
intro 18654
intro 18655
intro 18656
intro 18657
gen 18658
gen 18659
gen 18660
gen 18661
gen 18662
mp 383 18031 18663
intro 18664
+ 5 137
s 18666
+ 18667 1
= 18668 235
imp 18669 89
all 18670
imp 18671 89
s 18
+ 18673 1
= 18674 1188
imp 18675 89
all 18676
imp 18677 89
imp 18678 911
spec 320 1 1912
spec 319 122 18680
spec 18679 122 18681
= 7 232
imp 18683 89
all 18684
imp 18685 89
= 1 3551
refl 123
law 18688
subst 18687 123 5 1912 18689
subst 478 123 3498 16031 18690
subst 712 759 605 18648 1912
subst 18686 5 3498 18691 18692
mp 18672 18682 18693
mp 335 1912 18694
s 605
* 137 18696
+ 18697 5
= 18698 1
+ 123 323
+ 3551 18042
= 18701 1
+ 17 18042
= 18094 18703
refl 324
law 18705
subst 18704 5 123 18690 18706
subst 18702 324 137 1912 18707
+ 8966 122
+ 8966 18709
+ 1 18710
= 1 18701
+ 3498 18038
+ 18666 18048
= 18714 1
+ 122 18038
+ 1 18716
+ 137 18048
+ 5 18718
= 18719 8
= 18718 1
+ 122 8966
+ 8966 18722
+ 137 8990
+ 8990 18724
= 18725 9042
spec 8740 8966 8741
refl 18723
law 18728
subst 18726 18722 18709 18727 18729
+ 137 9042
+ 8990 138
= 18731 18732
spec 8752 8966 8753
spec 18733 8966 18734
subst 18721 18723 18710 18730 18735
refl 18717
law 18737
subst 18720 18716 18710 18736 18738
+ 18666 1
= 18740 3533
spec 22 122 8295
spec 18741 18038 18742
subst 18715 18717 18711 18739 18743
+ 3498 323
+ 18666 18042
= 18746 18740
refl 18745
law 18748
subst 18747 323 18038 18090 18749
= 18701 18094
refl 18700
law 18752
subst 18751 123 3498 16031 18753
subst 18702 18745 18713 18750 18754
subst 18702 18713 18711 18744 18755
subst 18712 18700 18711 18756 18753
+ 18710 1
+ 8990 137
+ 8990 18759
+ 18760 5
= 18761 1
+ 1 18709
+ 8966 18763
spec 18128 18709 18129
+ 18709 1
+ 8966 18766
+ 18759 5
+ 8990 18768
= 18769 9042
= 18768 1
+ 8966 3498
spec 18128 122 18129
+ 8966 123
+ 8990 3551
= 18775 9042
refl 18774
law 18777
subst 18776 123 3498 16031 18778
+ 18759 1
= 18780 18732
spec 18145 122 18146
spec 18781 1 18782
subst 18771 18774 18772 18779 18783
subst 18771 18772 18763 18773 18784
refl 18767
law 18786
subst 18770 18766 18763 18785 18787
+ 18760 1
+ 8990 18780
= 18789 18790
spec 18145 18709 18146
spec 18791 1 18792
subst 18762 18767 18764 18788 18793
subst 18762 18764 18711 18765 18794
= 18698 13
= 18697 1
+ 51 322
* 122 18798
* 137 16307
= 18800 1
+ 9169 323
+ 14891 18042
= 18803 1
+ 122 323
+ 137 18042
= 18806 138
refl 18805
law 18808
subst 18807 323 18038 18090 18809
= 18803 18094
spec 53 122 1912
refl 18802
law 18813
subst 18811 9169 122 18812 18814
subst 18804 18805 18716 18810 18815
* 137 384
+ 14891 815
= 18817 18818
spec 11245 51 11246
spec 18819 322 18820
subst 18801 18802 18716 18816 18821
subst 18801 18716 18710 18736 18822
= 18697 815
= 18696 1
= 16313 1
spec 3531 17 3537
= 16321 123
refl 18346
law 18829
subst 18828 3497 3469 3501 18830
= 15863 16028
spec 3554 17 3555
spec 18832 51 18833
subst 18826 18346 18479 18831 18834
subst 18826 18479 18798 18827 18835
= 1 16313
+ 322 0
s 18838
+ 605 0
s 18840
= 18841 203
add0 322
law 18843
refl 18839
law 18845
subst 18842 18838 322 18844 18846
addS 322 0
law 18848
subst 18826 18839 336 18847 18849
refl 18339
law 18851
subst 18837 18339 336 18850 18852
subst 18825 18339 18798 18836 18853
refl 337
law 18855
subst 18824 336 18798 18854 18856
subst 18797 18799 18710 18823 18857
refl 338
law 18859
subst 18796 337 18710 18858 18860
subst 18699 18758 18711 18795 18861
subst 18699 18711 18700 18757 18862
subst 18699 18700 137 18708 18863
mp 339 18695 18864
intro 18865
intro 18866
intro 18867
intro 18868
gen 18869
gen 18870
gen 18871
gen 18872
gen 18873
mp 350 18665 18874
intro 18875
+ 16123 1
= 18877 18
imp 18878 89
all 18879
imp 18880 89
+ 435 5
+ 18882 1
= 18883 145
imp 18884 89
all 18885
imp 18886 89
imp 18887 602
+ 11071 1
= 18889 18
imp 18890 89
all 18891
imp 18892 89
= 2029 17
imp 18894 89
all 18895
imp 18896 89
imp 18893 18897
all 18898
spec 176 178 1912
spec 18899 5 18900
spec 18888 1 18901
= 18877 306
imp 18903 89
all 18904
imp 18905 89
= 16085 618
imp 18907 89
all 18908
imp 18909 89
= 619 5
imp 18911 89
all 18912
imp 18913 89
= 16085 5
imp 18915 89
all 18916
imp 18917 89
imp 18914 18918
imp 18910 18919
= 16100 17
imp 18921 89
all 18922
imp 18923 89
imp 118 16104
imp 18924 18925
all 18926
s 25
spec 135 179 1912
spec 18927 18928 18929
spec 18920 8 18930
= 179 18928
= 16123 1
imp 18933 18918
spec 120 179 1912
spec 18934 18928 18935
s 123
= 313 18937
spec 11 17 1912
spec 18938 1 18939
mp 18932 18936 18940
mp 18906 18931 18941
mp 311 18942 1912
mp 18881 18902 18943
intro 18944
gen 18945
gen 18946
gen 18947
mp 321 18876 18948
intro 18949
mp 294 1912 1912
+ 323 5
= 18952 1
+ 8988 8988
+ 1 18954
= 1 324
= 324 8
= 323 1
+ 69 69
= 18070 1
+ 8988 69
= 18073 10353
refl 18961
law 18963
subst 18962 69 8988 10562 18964
= 18070 10686
refl 18959
law 18967
subst 18966 69 8988 10562 18968
subst 18960 18961 18954 18965 18969
spec 11408 5 11409
subst 18958 18959 18954 18970 18971
refl 289
law 18973
subst 18957 288 18954 18972 18974
subst 18956 289 18955 18975 18974
+ 18954 1
+ 18038 5
= 18978 1
+ 1 8988
+ 8988 18980
+ 5 10353
= 9114 18982
all 18128
spec 34 8988 1912
spec 18984 1 18985
spec 18983 8988 18986
+ 8988 9006
+ 8966 9037
= 18989 10353
spec 10355 1 10356
refl 18988
law 18992
subst 18990 9006 18980 18991 18993
= 18119 18131
+ 18132 1
= 18996 18126
all 18997
spec 23 8988 1912
spec 18998 8988 18999
spec 18995 1 19000
subst 18979 18988 18981 18994 19001
subst 18979 18981 18955 18987 19002
= 18952 13
refl 295
law 19005
subst 19004 288 18954 18972 19006
subst 18953 18977 18955 19003 19007
subst 18953 18955 289 18976 19008
subst 18953 289 122 1912 19009
mp 296 18951 19010
intro 19011
intro 19012
intro 19013
gen 19014
gen 19015
gen 19016
gen 19017
mp 305 18950 19018
intro 19019
= 3230 1
imp 1099 4665
imp 1313 19022
spec 224 17 1912
spec 19023 5 19024
spec 125 1 1912
mp 115 19026 1912
intro 19027
mp 127 19025 19028
mp 265 19029 1912
subst 4055 17 5 19030 4063
subst 19021 5 17 19031 10906
intro 19032
mp 277 1912 19033
intro 4819
mp 279 19034 19035
intro 19036
intro 19037
gen 19038
gen 19039
gen 19040
mp 286 19020 19041
intro 19042
mp 266 1912 13136
spec 260 1 1912
+ 8304 1
+ 0 17
= 19046 19047
imp 19048 89
all 19049
imp 19050 89
= 19 16865
imp 19052 89
all 19053
imp 19054 89
= 25 0
imp 19056 89
all 19057
imp 19058 89
imp 19055 19059
spec 176 1 1912
spec 175 0 19061
spec 19060 5 19062
= 123 19047
imp 19064 89
all 19065
imp 19066 89
= 19046 122
imp 19068 89
all 19069
imp 19070 89
+ 16924 1
= 19072 137
imp 19073 89
all 19074
imp 19075 89
= 19072 5
imp 19077 89
all 19078
imp 19079 89
imp 1313 19080
imp 19076 19081
= 16859 17
imp 19083 89
all 19084
imp 19085 89
= 16859 5
imp 19087 89
all 19088
imp 19089 89
imp 118 19090
imp 19086 19091
all 19092
spec 135 13 1912
spec 19093 17 19094
spec 19082 16865 19095
= 13 17
= 8304 1
imp 19098 19080
spec 120 13 1912
spec 19099 17 19100
= 1 18
refl 8
law 19103
subst 19102 8 13 8552 19104
subst 19098 8 17 1912 19105
mp 19097 19101 19106
mp 19071 19096 19107
= 25 19047
imp 19109 89
all 19110
imp 19111 89
imp 131 1313
imp 142 19113
spec 4801 5 4802
spec 19114 16865 19115
mp 127 19116 1912
= 5 16865
spec 12786 16865 12787
= 1 19047
spec 3 5 1912
refl 16865
law 19122
subst 19120 16865 5 19121 19123
mp 19118 19119 19124
mp 19112 19117 19125
mp 19067 19108 19126
mp 19051 19063 19127
mp 259 19045 19128
intro 19129
mp 267 19044 19130
intro 19131
intro 19132
gen 19133
gen 19134
gen 19135
mp 274 19043 19136
intro 19137
spec 224 1 1912
spec 223 0 19139
mp 259 19140 1912
mp 107 19141 4816
intro 19142
gen 19143
mp 261 19138 19144
intro 19145
+ 241 235
+ 244 235
= 19147 19148
+ 1367 1367
+ 19150 137
+ 19151 5
+ 19152 1
+ 240 17
+ 19154 1
= 19153 19155
= 19152 19154
imp 19156 19157
+ 1400 1400
+ 19159 229
+ 19160 17
+ 19161 1
= 19162 8
= 19161 5
imp 19163 19164
all 19165
spec 40 241 1912
spec 19166 244 19167
spec 19158 235 19168
+ 19152 232
= 19170 1
+ 227 227
+ 19172 122
+ 19173 1
+ 1367 229
+ 19175 19175
+ 19176 137
+ 19177 5
= 19178 1
+ 230 230
+ 19180 122
+ 19181 1
+ 226 228
+ 19183 19183
+ 19184 137
+ 19185 5
= 19186 1
+ 242 234
+ 16208 5
+ 239 19189
= 19190 1
+ 242 237
+ 233 17
+ 239 19193
= 19194 1
+ 137 242
+ 137 19196
+ 17 19197
+ 5 19198
+ 19154 232
= 1 19200
= 19200 1
+ 17 242
+ 5 19203
+ 19204 235
+ 122 239
+ 17 19206
+ 19207 232
= 19208 1
+ 19203 235
+ 5 19210
+ 19206 232
+ 17 19212
= 19213 25
= 19212 1
+ 242 235
+ 17 19216
+ 239 232
+ 122 19218
= 19219 123
= 19218 1
+ 137 228
+ 137 19222
+ 228 19223
+ 229 226
+ 229 19225
+ 226 19226
= 19227 1
+ 228 19222
+ 137 19229
+ 226 19225
+ 229 19231
= 19232 750
+ 226 750
+ 229 2176
= 19234 19235
spec 14436 137 14437
spec 19236 228 19237
refl 19230
law 19239
subst 19233 19229 19196 19238 19240
spec 19236 19222 19237
subst 19228 19230 19197 19241 19242
+ 228 235
+ 228 19244
+ 226 232
+ 226 19246
= 19247 2176
= 19246 1
+ 137 1722
+ 229 3593
= 19251 750
spec 14381 137 14382
refl 19250
law 19254
subst 19252 1722 19222 19253 19255
spec 19236 137 19237
subst 19249 19250 19223 19256 19257
refl 19245
law 19259
subst 19248 19244 19223 19258 19260
+ 226 2176
= 16435 19262
+ 7961 1
= 19264 14433
all 19265
spec 23 228 1912
spec 19266 228 19267
spec 19263 235 19268
subst 19221 19245 19224 19261 19269
subst 19221 19224 19197 19243 19270
refl 19217
law 19272
subst 19220 19216 19197 19271 19273
+ 19206 1
+ 122 16435
= 19275 19276
spec 3554 242 3555
spec 19277 235 19278
subst 19215 19217 19198 19274 19279
refl 19211
law 19281
subst 19214 19210 19198 19280 19282
+ 19207 1
+ 17 19275
= 19284 19285
spec 8252 19203 8253
spec 19286 235 19287
subst 19209 19211 19199 19283 19288
+ 1 232
= 19200 19290
= 19154 1
+ 19203 5
+ 19206 17
= 19294 1
+ 5 242
+ 17 19296
spec 9034 242 9035
+ 17 16427
+ 122 16440
= 19300 123
= 16440 1
+ 5 228
+ 228 19303
+ 226 25
+ 17 2176
= 19305 19306
spec 14436 5 14437
spec 19307 228 19308
+ 228 18595
+ 226 17
+ 226 19311
= 19312 2176
spec 14381 5 14382
refl 19310
law 19315
subst 19313 18595 19303 19314 19316
spec 19263 5 19268
subst 19302 19310 19304 19317 19318
subst 19302 19304 19296 19309 19319
refl 19299
law 19321
subst 19301 16427 19296 19320 19322
spec 19277 5 19278
subst 19295 19299 19297 19323 19324
subst 19295 19297 19204 19298 19325
= 19154 42
= 240 1
+ 17 228
+ 228 19329
+ 226 123
+ 122 2176
= 19331 19332
spec 14436 17 14437
spec 19333 228 19334
+ 228 8139
+ 226 8147
= 19337 2176
spec 14381 17 14382
refl 19336
law 19340
subst 19338 8139 19329 19339 19341
spec 19263 17 19268
subst 19328 19336 19330 19342 19343
subst 19328 19330 19203 19335 19344
refl 244
law 19346
subst 19327 243 19203 19345 19347
subst 19292 19293 19204 19326 19348
refl 19148
law 19350
subst 19291 244 19204 19349 19351
subst 19202 19205 19199 19289 19352
subst 19201 19148 19199 19353 19351
+ 5 16304
+ 242 19355
+ 17 16016
+ 239 19357
= 19358 1
+ 17 19223
+ 5 19360
+ 228 19361
+ 122 19226
+ 17 19363
+ 226 19364
= 19365 1
+ 228 19360
+ 5 19367
+ 226 19363
+ 17 19369
= 19370 25
= 19369 1
+ 17 19224
+ 122 19227
= 19374 123
refl 19373
law 19376
subst 19375 19224 19197 19243 19377
spec 19333 19223 19334
subst 19372 19373 19198 19378 19379
refl 19368
law 19381
subst 19371 19367 19198 19380 19382
spec 19307 19360 19308
subst 19366 19368 19199 19383 19384
+ 228 19355
+ 228 19386
+ 226 19357
+ 226 19388
= 19389 2176
= 19388 1
+ 228 16304
+ 5 19392
+ 226 16016
+ 17 19394
= 19395 25
= 19394 1
+ 17 19244
+ 122 19246
= 19399 123
refl 19398
law 19401
subst 19400 19244 19223 19258 19402
spec 19333 235 19334
subst 19397 19398 19360 19403 19404
refl 19393
law 19406
subst 19396 19392 19360 19405 19407
spec 19307 16304 19308
subst 19391 19393 19361 19408 19409
refl 19387
law 19411
subst 19390 19386 19361 19410 19412
spec 19263 19355 19268
subst 19359 19387 19362 19413 19414
subst 19359 19362 19199 19385 19415
= 19194 16435
= 19193 1
+ 16304 5
+ 16016 17
= 19420 1
+ 5 235
+ 17 19422
spec 9034 235 9035
+ 17 15702
+ 122 15699
= 19426 123
= 15699 1
+ 137 18666
+ 229 25
+ 17 750
= 19430 19431
spec 3490 5 3491
spec 19432 137 19433
+ 229 6079
= 19435 750
spec 3478 5 3479
refl 16029
law 19438
subst 19436 3551 18666 19437 19439
+ 229 750
= 16045 19441
+ 18595 1
= 19443 3487
all 19444
spec 23 137 1912
spec 19445 137 19446
spec 19442 5 19447
subst 19428 16029 19429 19440 19448
subst 19428 19429 19422 19434 19449
refl 19425
law 19451
subst 19427 15702 19422 19450 19452
+ 16016 1
+ 122 16045
= 19454 19455
spec 3554 235 3555
spec 19456 5 19457
subst 19421 19425 19423 19453 19458
subst 19421 19423 19355 19424 19459
= 19193 42
= 233 1
+ 229 123
= 19463 3549
spec 3490 17 3491
spec 19464 137 19465
+ 229 3461
= 19467 750
refl 15998
law 19469
subst 19468 143 3464 3480 19470
spec 19442 17 19447
subst 19462 15998 16267 19471 19472
subst 19462 16267 16304 19466 19473
refl 237
law 19475
subst 19461 236 16304 19474 19476
subst 19418 19419 19355 19460 19477
refl 19192
law 19479
subst 19417 237 19355 19478 19480
subst 19195 19356 19199 19416 19481
subst 19195 19199 19148 19354 19482
= 16435 19194
= 1 19189
refl 234
law 19486
subst 19485 234 237 1912 19487
subst 19484 237 234 19488 19480
subst 19191 19192 19148 19483 19489
+ 229 242
+ 229 19491
+ 122 19492
+ 1 19493
= 1 19190
+ 1 16016
+ 242 19496
+ 5 19196
+ 239 19498
= 19499 1
+ 229 16911
+ 122 19501
+ 1 19502
+ 228 19503
+ 228 226
+ 228 19505
+ 137 19506
+ 5 19507
+ 226 19508
= 19509 1
+ 228 19502
+ 1 19511
+ 226 19507
+ 5 19513
= 19514 8
= 19513 1
+ 228 19501
+ 122 19517
+ 226 19506
+ 137 19519
= 19520 138
= 19519 1
+ 228 16911
+ 229 19523
+ 226 19505
+ 228 19525
= 19526 2088
+ 226 2088
+ 228 2176
= 19528 19529
spec 14436 229 14437
spec 19530 228 19531
refl 19524
law 19533
subst 19527 19523 19491 19532 19534
spec 19530 16911 19531
subst 19522 19524 19492 19535 19536
refl 19518
law 19538
subst 19521 19517 19492 19537 19539
+ 226 138
+ 137 2176
= 19541 19542
spec 14436 122 14437
spec 19543 19501 19544
subst 19516 19518 19493 19540 19545
refl 19512
law 19547
subst 19515 19511 19493 19546 19548
+ 226 8
+ 5 2176
= 19550 19551
spec 14436 1 14437
spec 19552 19502 19553
subst 19510 19512 19494 19549 19554
+ 228 19496
+ 228 19556
+ 226 19498
+ 226 19558
= 19559 2176
= 19558 1
+ 228 16016
+ 1 19562
+ 226 19196
+ 5 19564
= 19565 8
= 19564 1
+ 228 232
+ 122 19568
+ 226 242
+ 137 19570
= 19571 138
= 19570 1
+ 229 230
+ 228 19183
= 19575 2088
spec 14381 229 14382
refl 19574
law 19578
subst 19576 230 16911 19577 19579
spec 19530 229 19531
subst 19573 19574 19501 19580 19581
refl 19569
law 19583
subst 19572 19568 19501 19582 19584
spec 19543 232 19544
subst 19567 19569 19502 19585 19586
refl 19563
law 19588
subst 19566 19562 19502 19587 19589
spec 19552 16016 19553
subst 19561 19563 19503 19590 19591
refl 19557
law 19593
subst 19560 19556 19503 19592 19594
spec 19263 19496 19268
subst 19500 19557 19504 19595 19596
subst 19500 19504 19494 19555 19597
= 19190 16435
= 19189 1
+ 19196 5
= 19601 1
+ 122 19290
spec 3534 232 8760
+ 137 16427
= 19605 138
= 16427 1
+ 229 3477
all 19552
spec 34 229 1912
spec 19609 1 19610
spec 3489 229 19611
= 19310 2088
spec 8455 1 8456
refl 19441
law 19615
subst 19613 750 3477 19614 19616
+ 228 2088
= 16421 19618
+ 226 5
+ 19620 1
= 19621 19550
all 19622
spec 23 229 1912
spec 19623 229 19624
spec 19619 1 19625
subst 19607 19441 19608 19617 19626
subst 19607 19608 19290 19612 19627
refl 19455
law 19629
subst 19606 16045 19290 19628 19630
+ 19196 1
+ 137 16421
= 19632 19633
spec 16007 232 16008
spec 19634 1 19635
subst 19602 19455 19603 19631 19636
subst 19602 19603 19496 19604 19637
= 19189 13
= 16208 1
+ 229 3524
+ 228 138
+ 137 2088
= 19642 19643
spec 19609 122 19610
spec 19644 229 19645
+ 228 1722
= 19647 2088
spec 8455 122 8456
refl 19467
law 19650
subst 19648 3461 3524 19649 19651
spec 19619 122 19625
subst 19640 19467 19641 19652 19653
subst 19640 19641 16016 19646 19654
subst 19639 233 16016 19655 19487
subst 19600 19454 19496 19638 19656
refl 19188
law 19658
subst 19599 234 19496 19657 19659
subst 19191 19497 19494 19598 19660
subst 19495 19188 19494 19661 19659
+ 19493 1
+ 228 239
+ 228 19664
+ 137 19665
+ 19666 5
= 19667 1
+ 1 19492
+ 122 19669
spec 3534 19492 8760
+ 19492 1
+ 122 19672
+ 19665 5
+ 137 19674
= 19675 138
= 19674 1
+ 1 19491
+ 229 19678
spec 3489 19491 19611
+ 19491 1
+ 229 19681
+ 19664 5
+ 228 19683
= 19684 2088
= 19683 1
+ 1 242
+ 229 19687
spec 3489 242 19611
+ 229 16421
+ 239 5
+ 228 19691
= 19692 2088
= 19691 1
+ 228 8454
spec 19552 228 19553
+ 226 19620
= 19697 2176
spec 14381 1 14382
refl 19618
law 19700
subst 19698 2088 8454 19699 19701
spec 19263 1 19268
subst 19694 19618 19695 19702 19703
subst 19694 19695 19687 19696 19704
refl 19690
law 19706
subst 19693 16421 19687 19705 19707
+ 19664 1
+ 228 16435
= 19709 19710
spec 19623 242 19624
spec 19711 1 19712
subst 19686 19690 19688 19708 19713
subst 19686 19688 19678 19689 19714
refl 19682
law 19716
subst 19685 19681 19678 19715 19717
+ 19665 1
+ 228 19709
= 19719 19720
spec 19623 19491 19624
spec 19721 1 19722
subst 19677 19682 19679 19718 19723
subst 19677 19679 19669 19680 19724
refl 19673
law 19726
subst 19676 19672 19669 19725 19727
+ 19666 1
+ 137 19719
= 19729 19730
spec 16007 19492 16008
spec 19731 1 19732
subst 19668 19673 19670 19728 19733
subst 19668 19670 19494 19671 19734
= 19186 13
= 19185 1
+ 19492 122
+ 19665 137
= 19739 1
+ 122 19491
+ 229 19741
spec 19644 19491 19645
+ 19491 122
+ 229 19744
+ 19664 137
+ 228 19746
= 19747 2088
= 19746 1
+ 122 242
+ 229 19750
spec 19644 242 19645
+ 242 122
+ 229 19753
+ 239 137
+ 228 19755
= 19756 2088
= 19755 1
+ 122 228
+ 228 19759
spec 19543 228 19544
+ 228 6093
+ 226 227
= 19763 2176
spec 14381 122 14382
refl 19762
law 19766
subst 19764 6093 19759 19765 19767
spec 19263 122 19268
subst 19758 19762 19760 19768 19769
subst 19758 19760 19750 19761 19770
refl 19754
law 19772
subst 19757 19753 19750 19771 19773
spec 19711 122 19712
subst 19749 19754 19751 19774 19775
subst 19749 19751 19741 19752 19776
refl 19745
law 19778
subst 19748 19744 19741 19777 19779
spec 19721 122 19722
subst 19740 19745 19742 19780 19781
subst 19740 19742 19493 19743 19782
= 19185 7460
= 19184 1
+ 16911 16911
+ 19505 19505
= 19787 1
+ 19505 1
= 19789 19529
spec 19623 228 19624
spec 19790 16911 19791
subst 19788 19524 19492 19535 19792
+ 16911 230
+ 19505 19183
= 19795 19789
refl 19794
law 19797
subst 19796 230 16911 19577 19798
+ 1 19183
= 19184 19800
refl 19180
law 19802
subst 19801 230 16911 19577 19803
subst 19785 19794 19786 19799 19804
subst 19785 19786 19492 19793 19805
refl 19181
law 19807
subst 19784 19180 19492 19806 19808
subst 19737 19738 19493 19783 19809
refl 19182
law 19811
subst 19736 19181 19493 19810 19812
subst 19187 19663 19494 19735 19813
subst 19187 19494 19188 19662 19814
subst 19187 19188 19148 19490 19815
+ 14671 137
+ 19817 5
= 19818 19186
= 1 19175
refl 227
law 19821
subst 19820 227 230 1912 19822
subst 19819 230 227 19823 19812
subst 19179 19182 19148 19816 19824
+ 137 239
+ 137 19826
+ 122 19827
+ 1 19828
= 1 19178
+ 19828 1
+ 229 19150
+ 229 19832
+ 137 19833
+ 19834 5
= 19835 1
+ 1 19827
+ 122 19837
spec 3534 19827 8760
+ 19827 1
+ 122 19840
+ 19833 5
+ 137 19842
= 19843 138
= 19842 1
+ 1 19826
+ 137 19846
spec 3490 1 3491
spec 8751 19826 19848
+ 19826 1
+ 137 19850
+ 19832 5
+ 229 19852
= 19853 750
= 19852 1
+ 1 239
+ 137 19856
spec 8751 239 19848
+ 137 16435
+ 19150 5
+ 229 19860
= 19861 750
= 19860 1
+ 226 14380
+ 1400 8
+ 1400 1
+ 5 19866
= 19865 19867
all 19868
spec 34 226 1912
spec 19869 1 19870
spec 14435 226 19871
+ 1367 7961
= 19873 4369
+ 1 1367
= 4369 19875
spec 15 226 1912
spec 19876 1 19877
refl 19262
law 19879
subst 19874 2176 14380 19878 19880
+ 19150 1
+ 1367 4369
= 19882 19883
+ 7990 1
= 19885 19865
all 19886
spec 23 226 1912
spec 19887 226 19888
spec 19884 1 19889
subst 19863 19262 19864 19881 19890
subst 19863 19864 19856 19872 19891
refl 19859
law 19893
subst 19862 16435 19856 19892 19894
+ 19832 1
+ 229 19882
= 19896 19897
spec 19445 239 19446
spec 19898 1 19899
subst 19855 19859 19857 19895 19900
subst 19855 19857 19846 19858 19901
refl 19851
law 19903
subst 19854 19850 19846 19902 19904
+ 19833 1
+ 229 19896
= 19906 19907
spec 19445 19826 19446
spec 19908 1 19909
subst 19845 19851 19847 19905 19910
subst 19845 19847 19837 19849 19911
refl 19841
law 19913
subst 19844 19840 19837 19912 19914
+ 19834 1
+ 137 19906
= 19916 19917
spec 16007 19827 16008
spec 19918 1 19919
subst 19836 19841 19838 19915 19920
subst 19836 19838 19829 19839 19921
= 19178 13
= 19177 1
+ 19827 122
+ 19833 137
= 19926 1
+ 122 19826
+ 137 19928
+ 229 138
+ 137 750
= 19930 19931
spec 3490 122 3491
spec 19932 19826 19933
+ 19826 122
+ 137 19935
+ 19832 137
+ 229 19937
= 19938 750
= 19937 1
+ 137 19206
spec 19932 239 19933
+ 137 240
+ 229 19151
= 19944 750
= 19151 1
+ 122 226
+ 226 19947
+ 1367 138
+ 137 4369
= 19949 19950
spec 19869 122 19870
spec 19951 226 19952
+ 1367 137
+ 1367 19954
= 19955 4369
spec 19876 122 19877
refl 19337
law 19958
subst 19956 8147 19947 19957 19959
spec 19884 122 19889
subst 19946 19337 19948 19960 19961
subst 19946 19948 19206 19953 19962
refl 19943
law 19964
subst 19945 240 19206 19963 19965
spec 19898 122 19899
subst 19940 19943 19941 19966 19967
subst 19940 19941 19928 19942 19968
refl 19936
law 19970
subst 19939 19935 19928 19969 19971
spec 19908 122 19909
subst 19927 19936 19929 19972 19973
subst 19927 19929 19828 19934 19974
= 19177 7460
= 19176 1
+ 137 226
+ 19978 19978
+ 229 1367
+ 19980 19980
= 19981 1
+ 226 19978
+ 137 19983
+ 1367 19980
+ 229 19985
= 19986 750
+ 1367 750
+ 229 4369
= 19988 19989
spec 19869 137 19870
spec 19990 226 19991
refl 19984
law 19993
subst 19987 19983 19826 19992 19994
+ 19980 1
= 19996 19989
spec 19445 226 19446
spec 19997 19978 19998
subst 19982 19984 19827 19995 19999
+ 19978 227
+ 19980 19175
= 20002 19996
spec 19876 137 19877
refl 20001
law 20005
subst 20003 227 19978 20004 20006
+ 1 19175
= 19176 20008
refl 19172
law 20010
subst 20009 227 19978 20004 20011
subst 19977 20001 19979 20007 20012
subst 19977 19979 19827 20000 20013
refl 19173
law 20015
subst 19976 19172 19827 20014 20016
subst 19924 19925 19828 19975 20017
refl 19174
law 20019
subst 19923 19173 19828 20018 20020
subst 19179 19831 19829 19922 20021
subst 19830 19174 19829 20022 20020
+ 1 19206
+ 20024 235
+ 137 19150
+ 5 20026
+ 20027 232
= 20028 1
+ 19206 235
+ 1 20030
+ 20026 232
+ 5 20032
= 20033 8
= 20032 1
+ 239 235
+ 122 20036
+ 19150 232
+ 137 20038
= 20039 138
= 20038 1
+ 137 19978
+ 226 20042
+ 229 19980
+ 1367 20044
= 20045 1
spec 19990 19978 19991
subst 20046 19984 19827 19995 20047
+ 226 235
+ 226 20049
+ 1367 232
+ 1367 20051
= 20052 4369
= 20051 1
+ 137 227
+ 229 19175
= 20056 750
refl 20055
law 20058
subst 20057 227 19978 20004 20059
spec 19990 137 19991
subst 20054 20055 20042 20060 20061
refl 20050
law 20063
subst 20053 20049 20042 20062 20064
spec 19884 235 19889
subst 20041 20050 20043 20065 20066
subst 20041 20043 19827 20048 20067
refl 20037
law 20069
subst 20040 20036 19827 20068 20070
+ 20026 1
+ 137 19882
= 20072 20073
spec 16007 239 16008
spec 20074 235 20075
subst 20035 20037 19828 20071 20076
refl 20031
law 20078
subst 20034 20030 19828 20077 20079
+ 20027 1
+ 5 20072
= 20081 20082
spec 22 19206 8295
spec 20083 235 20084
subst 20029 20031 19829 20080 20085
= 19170 19290
= 19152 1
+ 20026 5
= 20089 1
+ 122 19856
spec 3534 239 8760
+ 137 19860
= 20093 138
refl 19276
law 20095
subst 20094 16435 19856 19892 20096
spec 20074 1 20075
subst 20090 19276 20091 20097 20098
subst 20090 20091 20024 20092 20099
= 19152 13
refl 241
law 20102
subst 20101 240 19206 19963 20103
subst 20088 19275 20024 20100 20104
refl 19147
law 20106
subst 20087 241 20024 20105 20107
subst 19171 20025 19829 20086 20108
subst 19171 19829 19174 20023 20109
subst 19171 19174 19148 19825 20110
mp 19149 19169 20111
intro 20112
intro 20113
gen 20114
gen 20115
gen 20116
gen 20117
gen 20118
gen 20119
gen 20120
gen 20121
mp 255 19146 20122
intro 20123
spec 5522 1 5523
mp 118 20125 1912
mp 197 20126 1912
mp 196 15841 20127
mp 214 20128 1912
mp 6632 6633 20129
intro 20130
dne 20131
intro 20132
intro 20133
gen 20134
gen 20135
mp 225 20124 20136
intro 20137
mp 202 18023 1912
spec 600 1 1912
= 18882 1
= 1 143
refl 145
law 20143
subst 20142 145 17 1912 20144
subst 4055 17 145 20145 4063
= 18882 138
+ 51 3498
+ 122 203
+ 137 6
= 1 20150
= 20150 1
+ 137 8510
= 20153 1
+ 51 3551
= 20155 384
refl 3530
law 20157
subst 20156 123 3498 16031 20158
spec 16275 1 16276
subst 20154 3530 20148 20159 20160
= 20150 138
refl 20149
law 20163
subst 20162 203 384 10945 20164
subst 20152 3529 20148 20161 20165
subst 20151 20149 20148 20166 20164
+ 3471 1
+ 3527 5
= 20169 1
spec 16478 1 16479
subst 20170 3530 20148 20159 20171
= 18882 13
refl 313
law 20174
subst 20173 312 3471 9343 20175
subst 20141 20168 20148 20172 20176
subst 20141 20148 20149 20167 20177
subst 20147 203 5 11681 20178
subst 20141 145 17 20146 20179
mp 314 20140 20180
intro 20181
mp 602 1912 20182
intro 20183
gen 20184
mp 206 20139 20185
intro 20186
dne 20187
mp 317 1912 20188
intro 20189
= 122 123
subst 20191 0 1 2343 3237
subst 4665 25 5 1912 20192
mp 37 1912 20193
intro 20194
dne 20195
mp 317 1912 20196
intro 20197
mp 202 20190 20198
intro 20199
dne 20200
mp 317 1912 20201
intro 20202
gen 20203
mp 117 1912 20204
intro 20205
dne 20206
intro 20207
intro 20208
gen 20209
gen 20210
mp 221 20138 20211
intro 20212
= 8 178
imp 20214 89
all 20215
imp 20216 89
imp 649 20217
all 20218
imp 216 20219
all 20220
imp 107 89
imp 20222 259
all 20223
ind 216
mp 107 1912 4816
intro 20226
dne 20227
intro 20228
gen 20229
mp 20224 20225 20230
= 25 312
imp 20232 89
all 20233
imp 20234 89
spec 184 17 18462
imp 12614 1099
spec 20237 1 1912
imp 1313 17182
spec 185 17 1912
spec 20239 1 20240
mp 131 20241 1912
subst 4379 203 5 11681 20242
mp 317 1912 20243
intro 20244
mp 1045 20238 20245
mp 1041 20236 20246
subst 12610 203 5 11681 20247
mp 20235 1912 20248
intro 20249
gen 20250
mp 206 20139 20251
intro 20252
dne 20253
mp 20217 1912 20254
intro 20255
spec 107 6 1912
subst 12543 0 1 2343 20257
mp 20217 1912 20258
intro 20259
mp 202 20256 20260
intro 20261
dne 20262
intro 20263
gen 20264
intro 20265
gen 20266
mp 20221 20231 20267
mp 217 20213 20268
intro 20269
= 203 0
imp 20271 89
= 6 203
imp 20273 89
all 20274
imp 20275 89
imp 20272 20276
imp 208 20277
all 20278
imp 278 89
= 0 203
imp 20281 89
all 20282
imp 20283 89
imp 20280 20284
ind 208
mp 278 1912 4819
intro 20287
dne 20288
intro 20289
mp 20285 20286 20290
= 203 203
spec 20274 1 1912
refl 203
law 20294
mp 20292 20293 20295
intro 20296
intro 20297
intro 20298
gen 20299
mp 20279 20291 20300
mp 209 20270 20301
intro 20302
spec 120 1 1912
spec 119 5 20304
subst 2486 5 1 1912 2494
mp 2340 20305 20306
mp 214 15842 20307
mp 6632 6633 20308
intro 20309
intro 20310
gen 20311
gen 20312
mp 200 20303 20313
intro 20314
nz 1
law 20316
+ 5 203
= 20318 275
+ 1 6
= 20320 10931
= 6 0
imp 20321 20322
= 18493 13
= 178 5
imp 20324 20325
all 20326
spec 46 203 1912
spec 20327 0 20328
spec 20323 5 20329
+ 17 6
= 20331 1
= 1 3230
refl 275
law 20334
subst 20333 275 5 10906 20335
subst 10884 5 275 20336 1912
= 20331 25
refl 20318
law 20339
subst 20338 203 384 10945 20340
subst 20332 9798 10881 18318 20341
subst 20332 10881 7 10921 20342
subst 20332 7 275 20337 20343
mp 20319 20330 20344
mp 20271 20317 20345
mp 89 1912 20346
intro 20347
gen 20348
mp 189 1912 20349
intro 20350
dne 20351
intro 20352
gen 20353
mp 192 20315 20354
intro 20355
spec 12897 1 1912
= 16123 203
= 1 145
refl 25
law 20360
subst 20359 25 5 1912 20361
subst 2486 5 25 20362 2494
+ 51 42
= 1 306
= 306 1
+ 42 51
+ 14152 51
= 20368 1
+ 1 3469
spec 9800 17 9802
+ 1 3497
+ 5 3502
= 20373 8
refl 20372
law 20375
subst 20374 3497 3469 3501 20376
+ 14152 1
= 20378 8592
spec 22 17 8295
spec 20379 51 20380
subst 20369 20372 20370 20377 20381
subst 20369 20370 20364 20371 20382
s 42
= 1 20368
+ 42 0
s 20386
+ 14152 0
s 20388
= 20389 203
add0 42
law 20391
refl 20387
law 20393
subst 20390 20386 42 20392 20394
addS 42 0
law 20396
subst 20369 20387 20384 20395 20397
refl 20367
law 20399
subst 20385 20367 20384 20398 20400
= 306 203
refl 18928
law 20403
subst 20402 25 42 14186 20404
subst 20366 20384 20367 20401 20405
subst 20366 20367 20364 20383 20406
subst 20365 18928 20364 20407 20404
+ 3471 5
= 20409 1
= 16284 384
refl 10893
law 20412
subst 20411 25 42 14186 20413
= 20168 3530
spec 10336 17 10337
spec 20415 1 20416
subst 20410 10893 20364 20414 20417
= 16123 13
refl 179
law 20420
subst 20419 178 3469 3517 20421
subst 18933 10892 20364 20418 20422
subst 18933 20364 18928 20408 20423
subst 20358 25 5 20363 20424
mp 180 20357 20425
intro 20426
mp 12899 1912 20427
intro 20428
gen 20429
mp 117 1912 20430
intro 20431
dne 20432
intro 20433
gen 20434
gen 20435
mp 186 20356 20436
intro 20437
spec 140 1 1912
+ 123 5
= 20440 18
= 3552 123
= 3551 122
imp 20442 20443
= 6080 8
= 6079 5
imp 20445 20446
all 20447
spec 40 123 1912
spec 20448 17 20449
spec 20444 5 20450
+ 3551 17
= 20452 1
+ 1 14152
+ 143 5
= 1 20455
= 20455 1
+ 3464 5
= 20458 1
+ 5 3498
spec 32 122 8610
+ 17 3551
= 20462 25
refl 8592
law 20464
subst 20463 123 3498 16031 20465
+ 3464 1
= 20467 15993
spec 8252 122 8253
spec 20468 1 20469
subst 20459 8592 20460 20466 20470
subst 20459 20460 20454 20461 20471
= 20455 13
refl 169
law 20474
subst 20473 145 14152 14468 20475
subst 20457 20378 20454 20472 20476
subst 20456 169 20454 20477 20475
+ 3498 5
+ 18666 17
= 20480 1
+ 1 145
+ 5 143
= 20483 8
refl 20482
law 20485
subst 20484 145 14152 14468 20486
spec 18741 5 18742
subst 20481 20482 20454 20487 20488
= 20452 42
refl 20440
law 20491
subst 20490 123 3498 16031 20492
subst 20453 20479 20454 20489 20493
subst 20453 20454 169 20478 20494
subst 20453 169 18 1912 20495
mp 20441 20451 20496
mp 124 20439 20497
intro 20498
mp 142 1912 20499
intro 20500
gen 20501
mp 172 1912 20502
intro 20503
dne 20504
intro 20505
gen 20506
gen 20507
gen 20508
mp 177 20438 20509
intro 20510
= 15569 156
imp 20512 89
all 20513
imp 20514 89
= 15581 1719
imp 20516 89
all 20517
imp 20518 89
+ 8964 815
+ 1719 20520
= 20521 156
spec 20517 20520 1912
+ 5045 64
+ 3316 20524
= 20525 1639
= 1 8139
refl 1188
law 20528
subst 20527 1188 137 1912 20529
subst 7427 137 1188 20530 7429
* 8139 5
+ 5045 20532
+ 3316 20533
* 8139 1
= 20534 20535
subst 18687 123 17 1912 18689
subst 4055 17 123 20537 4063
= 20534 1
+ 8964 1474
+ 2472 20540
+ 64 20541
* 1188 123
* 8139 3551
= 1 20544
= 20544 1
+ 5 229
* 20547 3498
* 19329 18666
= 20549 1
+ 64 8964
+ 2472 1474
+ 20551 20552
+ 8988 5045
+ 1518 4953
+ 20554 20555
= 20556 1
+ 8964 20552
+ 64 20558
+ 5045 20555
+ 8988 20560
= 20561 9006
+ 5045 8222
+ 1518 10321
= 20563 20564
spec 11352 2472 11353
spec 20565 1474 20566
refl 20559
law 20568
subst 20562 20558 20541 20567 20569
+ 20554 1
+ 8988 10321
= 20571 20572
spec 9116 8964 9117
spec 20573 20552 20574
subst 20557 20559 20542 20570 20575
* 5 3498
* 229 3498
+ 20577 20578
* 17 18666
* 228 18666
+ 20580 20581
= 20582 1
+ 20551 20578
+ 20554 20581
= 20585 20571
= 20581 1
+ 783 1719
+ 8817 3316
= 20589 1
+ 2472 1719
+ 1518 3316
= 20592 8222
spec 8824 122 8825
refl 20591
law 20595
subst 20593 1719 1474 20594 20596
+ 1 3316
= 20589 20598
refl 20588
law 20600
subst 20599 783 2472 8826 20601
subst 20590 20591 20552 20597 20602
* 228 8
+ 8817 8823
= 20604 20605
spec 17101 1 17102
spec 20606 122 20607
subst 20587 20588 20552 20603 20608
refl 20584
law 20610
subst 20586 20578 20552 20609 20611
+ 1 20581
= 20582 20613
= 20580 1
+ 59 8964
+ 69 5045
= 20617 11189
refl 20616
law 20619
subst 20618 59 64 10381 20620
spec 8363 1 8364
spec 72 122 20622
subst 20615 20616 20551 20621 20623
refl 20579
law 20625
subst 20614 20577 20551 20624 20626
subst 20583 20584 20553 20612 20627
* 19329 1
+ 70 8823
= 20629 20630
* 145 1
+ 496 59
= 20632 20633
all 20634
spec 80 5 1912
spec 20635 229 20636
spec 20631 3498 20637
subst 20550 20579 20553 20628 20638
subst 20550 20553 20542 20576 20639
* 20547 123
* 19329 3551
= 20642 20629
refl 20641
law 20644
subst 20643 123 3498 16031 20645
* 1 3551
= 20544 20647
spec 8455 5 8456
refl 20543
law 20650
subst 20648 1188 20547 20649 20651
subst 20546 20641 20548 20646 20652
subst 20546 20548 20542 20640 20653
subst 20545 20543 20542 20654 20651
+ 2472 8964
+ 64 20656
+ 1474 20657
+ 1518 5045
+ 8988 20659
+ 4953 20660
= 20661 1
+ 1474 20656
+ 64 20663
+ 4953 20659
+ 8988 20665
= 20666 9006
= 20665 1
+ 1474 8964
+ 2472 20669
+ 4953 5045
+ 1518 20671
= 20672 8222
+ 4953 1
+ 1 4953
= 20674 20675
spec 15 1474 1912
spec 20676 8964 20677
refl 20670
law 20679
subst 20673 20669 20540 20678 20680
+ 4953 8222
+ 1518 20674
= 20682 20683
+ 4980 8
+ 4980 1
+ 5 20686
= 20685 20687
all 20688
spec 34 1474 1912
spec 20689 2472 20690
spec 20684 8964 20691
subst 20668 20670 20541 20681 20692
refl 20664
law 20694
subst 20667 20663 20541 20693 20695
+ 4953 9006
+ 8988 20674
= 20697 20698
spec 20689 64 20690
spec 20699 20656 20700
subst 20662 20664 20542 20696 20701
* 1188 1
+ 8964 20703
+ 1474 20704
+ 4953 20533
= 20706 20674
= 20533 1
+ 64 2472
+ 8964 20709
+ 8988 1518
+ 5045 20711
= 20712 1
+ 8964 2472
+ 64 20714
+ 5045 1518
+ 8988 20716
= 20717 9006
spec 11190 2472 11191
refl 20715
law 20720
subst 20718 20714 20656 20719 20721
+ 5045 9006
= 20723 20572
spec 11352 64 11353
spec 20724 2472 20725
subst 20713 20715 20657 20722 20726
= 20533 10321
= 20532 1
* 20547 1
* 19329 5
= 20731 1
+ 59 783
+ 69 8817
= 20734 1
+ 64 783
+ 8988 8817
= 20737 9006
refl 20736
law 20739
subst 20738 783 2472 8826 20740
= 20734 8830
refl 20733
law 20743
subst 20742 59 64 10381 20744
subst 20735 20736 20709 20741 20745
spec 20631 1 20637
subst 20732 20733 20709 20746 20747
= 20532 64
refl 20703
law 20750
subst 20749 1188 20547 20649 20751
subst 20729 20730 20709 20748 20752
refl 20704
law 20754
subst 20728 20703 20709 20753 20755
subst 20708 20710 20657 20727 20756
refl 20705
law 20758
subst 20707 20704 20657 20757 20759
+ 1 20533
= 20534 20761
+ 1719 20704
refl 20763
law 20764
subst 20762 1719 1474 20594 20765
subst 20539 20705 20658 20760 20766
subst 20539 20658 20542 20702 20767
subst 20539 20542 20543 20655 20768
subst 20536 123 17 20538 20769
subst 20526 1188 137 20531 20770
mp 20522 20523 20771
intro 20772
mp 20519 1912 20773
intro 20774
gen 20775
mp 126 1912 20776
intro 20777
dne 20778
mp 20515 1912 20779
intro 20780
gen 20781
mp 141 1912 20782
intro 20783
dne 20784
intro 20785
intro 20786
gen 20787
gen 20788
gen 20789
gen 20790
mp 168 20511 20791
intro 20792
+ 3461 1
= 20794 143
imp 20795 89
all 20796
imp 20797 89
+ 1722 1
= 20799 3461
imp 20800 89
all 20801
imp 20802 89
+ 3461 8
= 20804 143
spec 20801 8 1912
+ 1722 18
= 20807 3498
+ 8139 1
= 20807 20809
= 20807 1
+ 5 3524
+ 1 20812
+ 1188 123
+ 8139 3551
= 1 20815
= 20815 1
+ 20547 3498
+ 19329 18666
= 20819 1
+ 1 3524
+ 5 20821
spec 32 3524 8610
+ 229 3498
+ 5 20824
+ 228 18666
+ 17 20826
= 20827 25
= 20826 1
+ 1 3461
+ 5 1722
= 20831 8
refl 20830
law 20833
subst 20832 3461 3524 19649 20834
spec 3489 122 19611
subst 20829 20830 20821 20835 20836
refl 20825
law 20838
subst 20828 20824 20821 20837 20839
+ 19329 1
+ 17 2088
= 20841 20842
spec 8252 229 8253
spec 20843 3498 20844
subst 20820 20825 20822 20840 20845
subst 20820 20822 20813 20823 20846
+ 20547 123
+ 19329 3551
= 20849 20841
refl 20848
law 20851
subst 20850 123 3498 16031 20852
+ 1 3551
= 20815 20854
refl 20814
law 20856
subst 20855 1188 20547 20649 20857
subst 20817 20848 20818 20853 20858
subst 20817 20818 20813 20847 20859
subst 20816 20814 20813 20860 20857
+ 3524 13
+ 19222 8304
= 20863 1
+ 1 20547
+ 122 20865
+ 5 19329
+ 137 20867
= 20868 1
+ 122 20547
+ 1 20870
+ 137 19329
+ 5 20872
= 20873 8
spec 15994 229 15995
refl 20871
law 20876
subst 20874 20870 20812 20875 20877
spec 3534 20547 8760
subst 20869 20871 20813 20878 20879
+ 229 13
+ 122 20881
+ 228 8304
+ 137 20883
= 20884 138
= 20883 1
+ 1 1188
+ 5 8139
= 20888 8
refl 20887
law 20890
subst 20889 1188 20547 20649 20891
spec 3489 5 19611
subst 20886 20887 20865 20892 20893
refl 20882
law 20895
subst 20885 20881 20865 20894 20896
+ 19222 1
= 20898 19643
spec 16007 229 16008
spec 20899 13 20900
subst 20864 20882 20866 20897 20901
subst 20864 20866 20813 20880 20902
+ 3524 8
+ 19222 18
= 20905 20898
refl 20904
law 20907
subst 20906 8 13 8552 20908
+ 1 18
= 20807 20910
refl 20804
law 20912
subst 20911 3461 3524 19649 20913
subst 20811 20904 20862 20909 20914
subst 20811 20862 20813 20903 20915
subst 20811 20813 20814 20861 20916
subst 20810 123 17 20538 20917
subst 20808 1188 137 20531 20918
mp 20805 20806 20919
intro 20920
mp 20803 1912 20921
intro 20922
gen 20923
mp 126 1912 20924
intro 20925
dne 20926
mp 20798 1912 20927
intro 20928
gen 20929
mp 141 1912 20930
intro 20931
dne 20932
intro 20933
intro 20934
gen 20935
gen 20936
gen 20937
gen 20938
mp 155 20793 20939
intro 20940
= 3532 17
spec 12809 8 1912
+ 229 18
= 20944 1
= 20944 13
= 1 6079
subst 20947 3551 122 1912 6213
refl 122
law 20949
subst 10128 122 3551 20948 20950
+ 1 18666
+ 6079 5
= 1 20953
= 20953 1
+ 6392 5
= 20956 1
+ 5 7460
spec 32 137 8610
+ 17 1188
= 20960 25
spec 3478 1 3479
refl 3533
law 20963
subst 20961 138 7460 20962 20964
+ 6392 1
= 20966 19431
spec 8252 137 8253
spec 20967 1 20968
subst 20957 3533 20958 20965 20969
subst 20957 20958 20952 20959 20970
= 20953 13
refl 3552
law 20973
subst 20972 3551 18666 19437 20974
subst 20955 18740 20952 20971 20975
subst 20954 3552 20952 20976 20974
+ 137 13
+ 229 8304
= 20979 1
+ 5 6079
= 20981 8
refl 20854
law 20983
subst 20982 3551 18666 19437 20984
spec 8751 5 19848
subst 20980 20854 20952 20985 20986
= 20944 750
refl 3532
law 20989
subst 20988 8 13 8552 20990
subst 20945 20978 20952 20987 20991
subst 20945 20952 3552 20977 20992
subst 20946 3551 122 20951 20993
subst 20945 123 17 20538 20994
mp 20942 20943 20995
intro 20996
mp 12811 1912 20997
intro 20998
gen 20999
mp 126 1912 21000
intro 21001
dne 21002
mp 7806 1912 21003
intro 21004
gen 21005
mp 126 1912 21006
intro 21007
dne 21008
intro 21009
intro 21010
gen 21011
gen 21012
gen 21013
mp 136 20941 21014
intro 21015
= 275 1
spec 116 0 1912
subst 19021 5 1 1912 10906
mp 21017 21018 21019
intro 21020
intro 21021
gen 21022
gen 21023
mp 121 21016 21024
intro 21025
= 491 203
spec 110 51 1912
= 1 6
subst 21029 203 384 10945 20295
subst 10930 384 203 21030 10928
mp 21027 21028 21031
intro 21032
gen 21033
mp 113 21026 21034
intro 21035
spec 105 1 1912
mp 3 21037 14988
intro 21038
gen 21039
mp 108 21036 21040
intro 21041
= 10931 1
spec 100 0 1912
mp 21043 21044 10935
intro 21045
gen 21046
mp 103 21042 21047
intro 21048
* 1 0
= 21050 0
spec 95 0 1912
mul0 1
law 21053
mp 21051 21052 21054
intro 21055
gen 21056
mp 98 21049 21057
intro 21058
spec 90 51 1912
mp 53 21060 8407
intro 21061
gen 21062
mp 93 21059 21063
intro 21064
* 69 203
* 5 203
* 17 21067
= 21066 21068
imp 84 21069
all 21070
* 59 0
* 5 21050
= 21072 21073
ind 84
* 69 0
= 21076 1
* 5 0
= 4833 70
= 1 21078
refl 21050
law 21081
subst 21080 21050 0 21054 21082
refl 21078
law 21084
subst 21079 0 21050 21083 21085
= 1 4833
mul0 5
law 21088
subst 21087 21078 0 21089 21085
subst 2312 21078 21073 21086 21090
mul0 59
law 21092
subst 21077 0 21073 21091 21093
mp 21074 21075 21094
* 355 6
= 21096 1
+ 82 69
* 355 5
+ 21099 355
= 21100 1
+ 83 69
+ 11603 355
= 21103 1
+ 59 5
* 17 21105
+ 69 17
* 122 21107
= 21108 496
* 17 6
= 1 21110
mulS 5 1
law 21112
refl 21067
law 21114
subst 21111 21067 21105 21113 21115
refl 21106
law 21117
subst 21109 21105 21067 21116 21118
= 1 21108
* 122 414
+ 11603 496
= 21121 21122
spec 9182 59 9183
spec 21123 5 21124
subst 21120 21106 21102 21125 21118
subst 21104 21106 21068 21119 21126
= 21100 10686
refl 21098
law 21129
subst 21128 82 83 1912 21130
subst 21101 21102 21068 21127 21131
mulS 69 1
law 21133
subst 21097 21098 21068 21132 21134
intro 21135
gen 21136
mp 21071 21095 21137
gen 21138
gen 21139
mp 87 21065 21140
intro 21141
* 14845 5
= 21143 1
* 1 18
* 5 14845
= 21146 1
+ 4876 64
+ 8964 8988
= 21149 1
+ 70 64
+ 158 8988
= 21152 4772
spec 66 1 1912
spec 65 5 21154
refl 21151
law 21156
subst 21153 64 59 21155 21157
= 21149 18980
spec 65 17 21154
refl 21148
law 21161
subst 21159 4876 70 21160 21162
subst 21150 21151 77 21158 21163
* 5 123
+ 8964 59
= 21165 21166
spec 73 17 8399
spec 21167 5 21168
subst 21147 21148 77 21164 21169
* 14845 1
* 1 14845
= 21171 21172
spec 66 18 1912
spec 21173 1 21174
subst 21144 21145 77 21170 21175
gen 21176
gen 21177
gen 21178
mp 81 21142 21179
intro 21180
* 17 20318
* 17 203
+ 69 21183
= 21182 21184
imp 72 21185
all 21186
* 5 10931
+ 59 21078
= 21188 21189
ind 72
* 17 275
= 21192 1
= 69 1
+ 59 0
+ 69 0
= 21196 414
refl 21195
law 21198
subst 21197 0 21078 21090 21199
= 1 21196
add0 59
law 21202
subst 21201 21195 59 21203 21199
subst 21194 21195 21189 21200 21204
= 21192 70
refl 21188
law 21207
subst 21206 10931 1 10935 21208
subst 21193 59 21189 21205 21209
mp 21190 21191 21210
* 122 20331
= 21212 1
* 17 9
* 122 18673
= 21215 1
+ 68 17
* 122 18
+ 21218 122
= 21219 1
+ 71 17
+ 355 158
+ 21222 122
= 21223 1
+ 70 17
+ 69 21225
+ 158 122
+ 355 21227
= 21228 15112
* 122 6
= 1 21230
mulS 17 1
law 21232
refl 21183
law 21234
subst 21231 21183 21225 21233 21235
refl 21226
law 21237
subst 21229 21225 21183 21236 21238
+ 21222 1
+ 355 4772
= 21240 21241
+ 461 5
+ 21243 1
+ 461 8
= 21244 21245
all 21246
spec 23 69 1912
spec 21247 70 21248
spec 21242 17 21249
subst 21224 21226 21184 21239 21250
= 21219 3498
refl 21217
law 21253
subst 21252 68 71 1912 21254
subst 21220 21221 21184 21251 21255
mulS 17 8
law 21257
subst 21216 21217 21184 21256 21258
= 21212 496
addS 5 1
law 21261
refl 21182
law 21263
subst 21260 20318 9 21262 21264
subst 21213 21214 21184 21259 21265
intro 21266
gen 21267
mp 21187 21211 21268
gen 21269
gen 21270
mp 75 21181 21271
intro 21272
= 21067 12454
imp 65 21274
all 21275
= 21050 48
ind 65
= 21078 1
* 0 5
= 1 21280
spec 49 1 1912
refl 48
law 21283
subst 21281 48 0 21282 21284
subst 21279 0 48 21285 21054
mp 21277 21278 21286
= 21110 1
= 21107 1
+ 64 5
* 6 17
= 1 21291
spec 62 1 1912
spec 61 5 21293
refl 12454
law 21295
subst 21292 12454 21290 21294 21296
= 21107 42
refl 21105
law 21299
subst 21298 59 64 1912 21300
subst 21289 21290 12454 21297 21301
subst 21288 21105 12454 21302 21113
intro 21303
gen 21304
mp 21276 21287 21305
gen 21306
mp 67 21273 21307
intro 21308
* 6 203
+ 21067 203
= 21310 21311
imp 61 21312
all 21313
+ 21050 0
= 17850 21315
ind 61
= 17854 1
+ 21078 0
= 1 21319
add0 21050
law 21321
refl 21315
law 21323
subst 21320 21315 21050 21322 21324
subst 2312 21050 21315 21325 21083
subst 21318 0 21315 21326 17858
mp 21316 21317 21327
* 178 6
= 21329 1
+ 11154 178
= 21331 1
+ 60 6
+ 69 5
+ 21334 178
= 21335 1
+ 60 5
s 21337
+ 21334 17
s 21339
= 21340 1
+ 21105 1
s 21342
+ 21107 5
s 21344
= 21345 1
+ 21105 203
+ 21107 6
= 21348 20320
refl 21347
law 21350
subst 21349 21105 21067 21116 21351
= 1 21348
addS 21105 1
law 21354
subst 21353 21347 21343 21355 21351
subst 21346 21347 21311 21352 21356
= 21340 203
+ 21334 1
+ 414 5
= 21359 21360
+ 356 1
+ 15112 5
= 21362 21363
all 21364
spec 29 59 1912
spec 21365 1 21366
spec 21361 5 21367
refl 21338
law 21369
subst 21358 21337 21342 21368 21370
subst 21341 21343 21311 21357 21371
addS 60 5
law 21373
subst 21336 21338 21311 21372 21374
= 21331 18493
subst 21376 58 60 1912 17975
subst 21332 21333 21311 21375 21377
mulS 6 1
law 21379
subst 21330 17973 21311 21378 21380
intro 21381
gen 21382
mp 21314 21328 21383
gen 21384
mp 63 21309 21385
intro 21386
* 51 203
= 21388 203
imp 56 21389
all 21390
* 51 0
= 21392 0
ind 56
mul0 51
law 21395
mp 21393 21394 21396
* 51 6
= 21398 1
+ 55 51
+ 953 51
= 21401 1
+ 55 0
s 21403
+ 953 0
s 21405
= 21406 1
s 55
= 954 203
refl 21408
law 21410
subst 21409 55 1 1912 21411
= 21406 203
add0 55
law 21414
refl 21404
law 21416
subst 21413 21403 55 21415 21417
subst 21407 21408 203 21412 21418
addS 55 0
law 21420
subst 21402 21404 203 21419 21421
mulS 51 1
law 21423
subst 21399 21400 203 21422 21424
intro 21425
gen 21426
mp 21391 21397 21427
mp 57 21387 21428
intro 21429
= 8346 1
+ 21050 1
+ 21078 5
= 21433 1
= 21433 13
refl 21432
law 21436
subst 21435 21050 0 21054 21437
subst 21434 2 1 14988 21438
mulS 1 0
law 21440
subst 21431 21432 1 21439 21441
gen 21442
mp 54 21430 21443
intro 21444
* 0 203
= 21446 0
imp 49 21447
all 21448
= 552 0
ind 49
mul0 0
law 21452
mp 21450 21451 21453
* 0 6
= 21455 1
+ 48 0
+ 21280 0
= 21458 1
add0 48
law 21460
subst 21459 48 0 1912 21461
mulS 0 1
law 21463
subst 21456 21457 0 21462 21464
intro 21465
gen 21466
mp 21449 21454 21467
mp 50 21445 21468
intro 21469
= 123 25
imp 21471 630
= 138 8
= 137 5
imp 21473 21474
all 21475
spec 40 17 1912
spec 21476 5 21477
spec 21472 1 21478
= 145 1
= 14152 1
spec 14 5 10927
subst 21481 13 8 21482 1912
subst 21480 42 8 21483 14186
mp 36 21479 21484
intro 21485
gen 21486
gen 21487
gen 21488
mp 47 21470 21489
intro 21490
+ 17 203
= 21492 20318
imp 21493 37
imp 38 21494
all 21495
= 275 10931
imp 21497 114
ind 38
subst 19021 10931 1 10935 1912
subst 478 275 1 21500 20336
intro 21501
mp 21498 21499 21502
= 18928 9
inj 25 8
law 21505
+ 122 6
= 21507 1
subst 21508 20318 9 21262 1912
= 1 21507
addS 17 1
law 21511
refl 21492
law 21513
subst 21510 21492 18928 21512 21514
subst 20366 21492 9 21509 21515
mp 21504 21506 21516
mp 36 1912 21517
intro 21518
intro 21519
gen 21520
mp 21496 21503 21521
gen 21522
gen 21523
mp 41 21491 21524
intro 21525
+ 122 18
= 21527 1
+ 14845 5
= 21529 1
= 19072 9033
spec 8252 17 8253
spec 21531 1 21532
= 21529 13
spec 3499 5 3500
refl 19
law 21536
subst 21534 18 8304 21535 21537
subst 21530 19046 31 21533 21538
= 1 21529
+ 14845 1
= 21541 9032
spec 3554 5 3555
spec 21542 1 21543
subst 21540 19 20 21544 21537
subst 21528 19 31 21539 21545
gen 21546
gen 21547
gen 21548
mp 35 21526 21549
intro 21550
+ 17 13
+ 145 17
= 1 21553
spec 3554 1 3555
spec 8251 5 21555
refl 26
law 21557
subst 21554 26 21552 21556 21558
= 21527 123
refl 20
law 21561
subst 21560 8 13 8552 21562
subst 21528 21552 26 21559 21563
subst 21530 20 26 21564 21544
gen 21565
gen 21566
gen 21567
mp 30 21551 21568
intro 21569
+ 18 203
+ 17 20318
= 21571 21572
imp 21 21573
all 21574
+ 8 0
+ 5 10931
= 21576 21577
ind 21
+ 18 0
= 21580 1
= 18 25
= 1 275
refl 10931
law 21584
subst 21583 10931 1 10935 21585
subst 21582 1 10931 21586 19104
add0 8
law 21588
subst 21581 8 21577 21587 21589
mp 21578 21579 21590
+ 14845 6
= 21592 1
s 19
s 21529
= 21595 1
s 20
s 21527
= 21598 1
+ 17 9
+ 122 18673
= 21601 123
= 1 20331
subst 21603 20318 9 21262 20340
refl 21600
law 21605
subst 21602 9 20318 21604 21606
= 1 21601
addS 17 8
law 21609
subst 21608 21600 21597 21610 21606
subst 21599 21600 21572 21607 21611
= 21595 203
refl 21594
law 21614
subst 21613 19 20 1912 21615
subst 21596 21597 21572 21612 21616
addS 18 1
law 21618
subst 21593 21594 21572 21617 21619
intro 21620
gen 21621
mp 21575 21591 21622
gen 21623
gen 21624
mp 24 21570 21625
intro 21626
= 20318 10876
imp 14 21628
all 21629
= 10931 2
ind 14
= 1 16865
refl 2
law 21634
subst 21633 2 1 14988 21635
subst 21017 1 2 21636 10935
mp 21631 21632 21637
= 18673 1
s 13
= 1 10879
spec 11 1 1912
spec 10 5 21642
subst 21641 10876 21640 21643 10947
= 18673 203
refl 9
law 21646
subst 21645 8 13 1912 21647
subst 21639 21640 10876 21644 21648
subst 20332 9 10876 21649 21262
intro 21650
gen 21651
mp 21630 21638 21652
gen 21653
mp 16 21627 21654
intro 21655
+ 6 203
s 20318
= 21657 21658
imp 10 21659
all 21660
+ 203 0
= 21662 10932
ind 10
+ 6 0
= 21665 1
subst 20273 1 10931 21586 20295
add0 203
law 21668
subst 21666 203 10932 21667 21669
mp 21663 21664 21670
+ 178 6
= 21672 1
s 7
s 10882
= 21675 1
s 9
s 18673
= 21678 203
refl 21677
law 21680
subst 21679 9 20318 21604 21681
= 21675 203
refl 21674
law 21684
subst 21683 7 9 1912 21685
subst 21676 21677 21658 21682 21686
addS 6 1
law 21688
subst 21673 21674 21658 21687 21689
intro 21690
gen 21691
mp 21661 21671 21692
gen 21693
mp 12 21656 21694
intro 21695
+ 0 203
= 21697 203
imp 3 21698
all 21699
+ 0 0
= 21701 0
ind 3
add0 0
law 21704
mp 21702 21703 21705
+ 0 6
= 21707 1
s 2
s 16865
= 21710 203
refl 21709
law 21712
subst 21711 2 1 1912 21713
addS 0 1
law 21715
subst 21708 21709 203 21714 21716
intro 21717
gen 21718
mp 21700 21706 21719
mp 4 21696 21720"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + n3) = (n1 + n2)) → (((((n2 + n2) + n4) + n7) = (((n3 + n3) + n5) + n6)) → ((((n0 + n0) + n4) + n7) = (((n1 + n1) + n5) + n6)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + 0) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (0 = 0)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * (n2 + n2)) + n3) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((n1 + n4) = n3) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * (Nat.succ (n2 + n2))) + n4) = n0) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → (((∀ n5 : Nat, (((n4 + n5) = (Nat.succ 0)) → False)) → False) → (((((n0 + n0) + n4) = (((n3 + n3) + n4) + (n1 * (n2 + n2)))) → (((∀ n5 : Nat, ((((Nat.succ ((n3 + n3) + n4)) + n5) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n4) + n5) = n0) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + (Nat.succ 0)) = (n1 + (Nat.succ 0))) → (n0 = n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, ((((0 = 0) → (0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = 0) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = 0) → False)) → False) → ((((0 * 0) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n0 : Nat, ((((0 = 0) → (n0 = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = 0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = 0) → False)) → False) → (((∀ n1 : Nat, ((((0 * n1) + n0) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((n1 + (Nat.succ 0)) = n0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = (Nat.succ 0)) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = (Nat.succ 0)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3)) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n1) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = ((n0 + n0) + n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((n0 = n1) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n0) + n1) = ((n0 + n0) + n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = (Nat.succ 0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ ((n0 + n0) + n2)) + n3) = (n1 + n1)) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 * n1)) + n4) = (n2 * n3)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (n0 * n1)) + n2) = (Nat.succ 0)) → False)) → False) → (n0 = 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((n0 * n3) + n4) = n1) → (((∀ n5 : Nat, ((((Nat.succ (n0 * n1)) + n5) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (n4 * n0)) + n5) = n2) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)))) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 + n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n2 * n4)) + n7) = (Nat.succ ((Nat.succ (n1 + n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n3)) * n6))) + (n2 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + n3) = (n1 + n2)) → (((((n2 + n2) + n4) + n7) = (((n3 + n3) + n5) + n6)) → ((((n0 + n0) + n4) + n7) = (((n1 + n1) + n5) + n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → (((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + 0) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (0 = 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * (n2 + n2)) + n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n1))) → (((n1 + n4) = n3) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * (Nat.succ (n2 + n2))) + n4) = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n1)) → ((((n1 * n2) + n3) = n0) → ((∃ n5 : Nat, ((n4 + n5) = (Nat.succ 0))) → ((((n0 + n0) + n4) = (((n3 + n3) + n4) + (n1 * (n2 + n2)))) ∧ (∃ n5 : Nat, (((Nat.succ ((n3 + n3) + n4)) + n5) = ((Nat.succ (Nat.succ 0)) * n1)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = n1)) ∧ (((n1 * n2) + n3) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n4) + n5) = n0)) → ((n2 = n4) ∧ (n3 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + (Nat.succ 0)) = (n1 + (Nat.succ 0))) → (n0 = n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))) → (∃ n2 : Nat, ((n0 * n2) = n1))) ∧ ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))))))) ∧ ((∀ n0 : Nat, (((0 = 0) → (0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = 0)) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = 0)) ∧ (((0 * 0) + n1) = n0)))))) ∧ ((∀ n0 : Nat, (((0 = 0) → (n0 = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = 0)) → ((∃ n1 : Nat, (((Nat.succ n0) + n1) = 0)) ∧ (∃ n1 : Nat, (((0 * n1) + n0) = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((n1 + (Nat.succ 0)) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((∃ n4 : Nat, ((n2 + n4) = (Nat.succ 0))) → ((∃ n4 : Nat, ((n3 + n4) = (Nat.succ 0))) → (∃ n4 : Nat, (((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n1) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = ((n0 + n0) + n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((n0 = n1) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False)) ∧ (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + n1) = ((n0 + n0) + n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, ((n2 + n3) = (Nat.succ 0))) → (∃ n3 : Nat, (((Nat.succ ((n0 + n0) + n2)) + n3) = (n1 + n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n0 * n1)) + n4) = (n2 * n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ (n0 * n1)) + n2) = (Nat.succ 0))) → (n0 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, ((n0 + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) → ((((n0 * n3) + n4) = n1) → ((∃ n5 : Nat, (((Nat.succ (n0 * n1)) + n5) = ((Nat.succ (Nat.succ 0)) * n2))) → (∃ n5 : Nat, (((Nat.succ (n4 * n0)) + n5) = n2)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) → ((((n0 * n2) + n3) = n1) → (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → ((∃ n5 : Nat, ((n4 * n5) = n3)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n0)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = 0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = 0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∃ n2 : Nat, ((n1 * n2) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 + n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n2 * n4)) + n7) = (Nat.succ ((Nat.succ (n1 + n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + n3)) * n6))) + (n2 * n4))))))))))))))))))))))))))))))))))))))))))))) :=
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
