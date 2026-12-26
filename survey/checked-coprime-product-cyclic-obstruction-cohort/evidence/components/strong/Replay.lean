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
s 1
s 2
v n0
+ 3 4
v n2
= 5 6
bot
imp 7 8
all 9
imp 10 8
v n1
= 5 12
imp 13 8
all 14
imp 15 8
* 12 4
v n3
= 17 18
imp 19 8
all 20
imp 21 8
= 17 6
imp 23 8
all 24
imp 25 8
= 4 1
imp 26 27
imp 22 28
all 29
s 18
+ 31 4
v n5
v n4
* 33 34
= 32 35
imp 36 8
all 37
imp 38 8
* 34 34
v n6
* 41 33
* 42 12
+ 40 43
* 42 4
+ 1 45
= 44 46
imp 47 8
all 48
imp 49 8
imp 50 8
all 51
imp 52 8
imp 53 8
imp 39 54
imp 55 8
imp 56 8
imp 39 57
imp 58 8
+ 34 43
= 60 46
imp 61 8
all 62
imp 63 8
imp 64 8
all 65
imp 66 8
imp 67 8
imp 68 8
imp 59 69
imp 70 8
s 6
+ 72 4
= 73 35
imp 74 8
all 75
imp 76 8
* 18 18
+ 78 43
= 79 46
imp 80 8
all 81
imp 82 8
imp 83 8
all 84
imp 85 8
imp 86 8
imp 77 87
imp 88 8
imp 89 8
imp 77 90
imp 91 8
+ 18 43
= 93 46
imp 94 8
all 95
imp 96 8
imp 97 8
all 98
imp 99 8
imp 100 8
imp 101 8
imp 92 102
imp 103 8
s 12
+ 105 4
= 106 35
imp 107 8
all 108
imp 109 8
* 6 6
+ 111 43
= 112 46
imp 113 8
all 114
imp 115 8
imp 116 8
all 117
imp 118 8
imp 119 8
imp 110 120
imp 121 8
imp 122 8
imp 110 123
imp 124 8
+ 6 43
= 126 46
imp 127 8
all 128
imp 129 8
imp 130 8
all 131
imp 132 8
imp 133 8
imp 134 8
imp 125 135
imp 136 8
+ 18 45
= 60 138
imp 139 8
all 140
imp 141 8
imp 142 8
all 143
imp 144 8
imp 145 8
+ 6 45
= 60 147
imp 148 8
all 149
imp 150 8
imp 151 8
all 152
imp 153 8
imp 154 8
= 93 147
imp 156 8
all 157
imp 158 8
imp 159 8
all 160
imp 161 8
imp 162 8
imp 163 8
imp 155 164
imp 165 8
imp 166 8
imp 146 167
imp 168 8
imp 169 8
imp 137 170
imp 171 8
imp 172 8
imp 104 173
imp 174 8
imp 175 8
imp 71 176
imp 177 8
imp 178 8
all 179
imp 180 8
imp 181 8
all 182
imp 183 8
imp 184 8
all 185
imp 186 8
imp 30 187
imp 16 188
imp 11 189
all 190
all 191
+ 1 4
= 193 18
imp 194 8
all 195
imp 196 8
+ 2 4
* 1 12
s 199
= 198 200
imp 201 8
all 202
imp 203 8
* 4 200
+ 205 1
= 6 206
imp 207 8
all 208
imp 209 8
imp 210 8
imp 204 211
imp 212 8
= 73 41
imp 214 8
all 215
imp 216 8
* 72 18
s 218
= 106 219
imp 220 8
all 221
imp 222 8
* 4 219
+ 224 12
= 34 225
imp 226 8
all 227
imp 228 8
imp 229 8
imp 223 230
imp 231 8
v n10
* 12 233
s 234
+ 235 4
s 72
* 237 18
s 238
= 236 239
imp 240 8
all 241
imp 242 8
* 4 239
+ 244 234
= 34 245
imp 246 8
all 247
imp 248 8
imp 249 8
imp 243 250
imp 251 8
imp 232 252
imp 217 253
all 254
all 255
s 34
* 257 12
s 258
= 32 259
imp 260 8
all 261
imp 262 8
* 4 259
+ 264 18
= 6 265
imp 266 8
all 267
imp 268 8
imp 269 8
imp 263 270
imp 271 8
imp 272 8
imp 256 273
imp 274 8
imp 275 8
imp 213 276
imp 277 8
imp 278 8
all 279
imp 280 8
imp 281 8
all 282
imp 283 8
v n9
v n8
* 285 286
* 287 12
+ 6 288
* 287 4
+ 1 290
= 289 291
imp 292 8
all 293
imp 294 8
imp 295 8
all 296
imp 297 8
imp 298 8
imp 284 299
imp 300 8
imp 301 8
all 302
imp 303 8
* 34 4
= 305 12
imp 306 8
all 307
imp 308 8
imp 304 309
imp 309 304
imp 311 8
imp 310 312
imp 313 8
all 314
imp 315 8
imp 197 316
imp 317 8
= 73 42
imp 319 8
all 320
imp 321 8
v n7
* 323 41
* 324 12
+ 78 325
* 324 4
+ 1 327
= 326 328
imp 329 8
all 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 335 8
imp 322 336
imp 337 8
imp 338 8
imp 322 339
imp 340 8
+ 18 325
= 342 328
imp 343 8
all 344
imp 345 8
imp 346 8
all 347
imp 348 8
imp 349 8
imp 350 8
imp 341 351
imp 352 8
= 106 42
imp 354 8
all 355
imp 356 8
+ 111 325
= 358 328
imp 359 8
all 360
imp 361 8
imp 362 8
all 363
imp 364 8
imp 365 8
imp 357 366
imp 367 8
imp 368 8
imp 357 369
imp 370 8
+ 6 325
= 372 328
imp 373 8
all 374
imp 375 8
imp 376 8
all 377
imp 378 8
imp 379 8
imp 380 8
imp 371 381
imp 382 8
+ 33 290
= 289 384
imp 385 8
all 386
imp 387 8
imp 388 8
all 389
imp 390 8
imp 391 8
imp 284 392
imp 393 8
imp 394 8
all 395
imp 396 8
imp 397 8
all 398
imp 399 8
+ 34 290
= 289 401
imp 402 8
all 403
imp 404 8
imp 405 8
all 406
imp 407 8
imp 408 8
imp 284 409
imp 410 8
imp 411 8
all 412
imp 413 8
imp 414 8
all 415
imp 416 8
+ 6 327
= 342 418
imp 419 8
all 420
imp 421 8
imp 422 8
all 423
imp 424 8
imp 417 425
imp 400 426
imp 383 427
imp 353 428
imp 318 429
all 430
all 431
all 432
all 433
all 434
all 435
= 73 18
imp 437 8
all 438
imp 439 8
= 106 18
imp 441 8
all 442
imp 443 8
* 18 6
* 34 12
+ 445 446
+ 1 305
= 447 448
imp 449 8
all 450
imp 451 8
imp 452 8
all 453
imp 454 8
imp 455 8
imp 444 456
imp 457 8
imp 458 8
imp 440 459
imp 460 8
= 193 12
imp 462 8
all 463
imp 464 8
* 12 285
s 466
+ 467 4
= 468 239
imp 469 8
all 470
imp 471 8
+ 244 466
= 34 473
imp 474 8
all 475
imp 476 8
imp 477 8
imp 472 478
imp 479 8
imp 232 480
imp 217 481
all 482
all 483
imp 484 273
imp 485 8
imp 486 8
imp 213 487
imp 488 8
imp 489 8
all 490
imp 491 8
imp 492 8
all 493
imp 494 8
* 323 12
+ 6 496
* 323 4
+ 1 498
= 497 499
imp 500 8
all 501
imp 502 8
imp 503 8
all 504
imp 505 8
imp 506 8
imp 495 507
imp 508 8
imp 509 8
all 510
imp 511 8
* 6 4
= 513 12
imp 514 8
all 515
imp 516 8
imp 512 517
imp 517 512
imp 519 8
imp 518 520
imp 521 8
all 522
imp 523 8
imp 465 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 461 529
imp 197 530
all 531
all 532
all 533
* 34 18
= 73 535
imp 536 8
all 537
imp 538 8
= 106 535
imp 540 8
all 541
imp 542 8
* 35 12
+ 445 544
* 35 4
+ 1 546
= 545 547
imp 548 8
all 549
imp 550 8
imp 551 8
all 552
imp 553 8
imp 554 8
imp 543 555
imp 556 8
imp 557 8
imp 539 558
imp 559 8
* 286 323
* 561 12
+ 6 562
* 561 4
+ 34 564
= 563 565
imp 566 8
all 567
imp 568 8
imp 569 8
all 570
imp 571 8
imp 572 8
imp 495 573
* 12 286
s 575
+ 576 4
= 577 239
imp 578 8
all 579
imp 580 8
+ 244 575
= 34 582
imp 583 8
all 584
imp 585 8
imp 586 8
imp 581 587
imp 588 8
imp 232 589
imp 217 590
all 591
all 592
imp 593 273
imp 594 8
imp 595 8
imp 213 596
imp 597 8
imp 598 8
all 599
imp 600 8
imp 601 8
all 602
imp 603 8
imp 604 573
imp 605 8
imp 574 606
imp 607 8
all 608
all 609
imp 610 8
imp 125 611
imp 612 8
imp 613 8
all 614
imp 615 8
imp 560 616
all 617
all 618
imp 30 619
imp 16 620
imp 11 621
all 622
all 623
imp 534 624
imp 436 625
imp 192 626"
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
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
= 8 6
bot
imp 67 68
all 69
imp 70 68
all 71
= 5 1
= 25 5
imp 74 68
all 75
imp 76 68
imp 73 77
all 78
all 79
v n3
+ 81 1
= 82 17
imp 83 68
all 84
imp 85 68
= 82 5
imp 87 68
all 88
imp 89 68
imp 77 90
imp 86 91
all 92
all 93
all 94
v n4
+ 96 1
= 97 81
imp 98 68
all 99
imp 100 68
* 96 17
+ 102 1
* 81 5
= 103 104
imp 105 68
all 106
imp 107 68
imp 77 108
imp 101 109
all 110
all 111
all 112
all 113
s 39
s 115
+ 116 1
= 117 17
imp 118 68
all 119
imp 120 68
= 117 5
imp 122 68
all 123
imp 124 68
= 44 81
imp 126 68
all 127
imp 128 68
= 44 17
imp 130 68
all 131
imp 132 68
= 1 39
imp 133 134
imp 129 135
all 136
s 81
+ 138 1
v n5
* 140 96
= 139 141
imp 142 68
all 143
imp 144 68
* 96 96
v n6
* 147 140
* 148 5
+ 146 149
* 148 1
+ 39 151
= 150 152
imp 153 68
all 154
imp 155 68
imp 156 68
all 157
imp 158 68
imp 159 68
imp 145 160
imp 161 68
imp 162 68
imp 145 163
imp 164 68
+ 96 149
= 166 152
imp 167 68
all 168
imp 169 68
imp 170 68
all 171
imp 172 68
imp 173 68
imp 174 68
imp 165 175
imp 176 68
s 17
+ 178 1
= 179 141
imp 180 68
all 181
imp 182 68
* 81 81
+ 184 149
= 185 152
imp 186 68
all 187
imp 188 68
imp 189 68
all 190
imp 191 68
imp 192 68
imp 183 193
imp 194 68
imp 195 68
imp 183 196
imp 197 68
+ 81 149
= 199 152
imp 200 68
all 201
imp 202 68
imp 203 68
all 204
imp 205 68
imp 206 68
imp 207 68
imp 198 208
imp 209 68
= 7 141
imp 211 68
all 212
imp 213 68
* 17 17
+ 215 149
= 216 152
imp 217 68
all 218
imp 219 68
imp 220 68
all 221
imp 222 68
imp 223 68
imp 214 224
imp 225 68
imp 226 68
imp 214 227
imp 228 68
+ 17 149
= 230 152
imp 231 68
all 232
imp 233 68
imp 234 68
all 235
imp 236 68
imp 237 68
imp 238 68
imp 229 239
imp 240 68
+ 81 151
= 166 242
imp 243 68
all 244
imp 245 68
imp 246 68
all 247
imp 248 68
imp 249 68
+ 17 151
= 166 251
imp 252 68
all 253
imp 254 68
imp 255 68
all 256
imp 257 68
imp 258 68
= 199 251
imp 260 68
all 261
imp 262 68
imp 263 68
all 264
imp 265 68
imp 266 68
imp 267 68
imp 259 268
imp 269 68
imp 270 68
imp 250 271
imp 272 68
imp 273 68
imp 241 274
imp 275 68
imp 276 68
imp 210 277
imp 278 68
imp 279 68
imp 177 280
imp 281 68
imp 282 68
all 283
imp 284 68
imp 285 68
all 286
imp 287 68
imp 288 68
all 289
imp 290 68
imp 137 291
imp 125 292
imp 121 293
all 294
all 295
+ 39 1
= 297 81
imp 298 68
all 299
imp 300 68
+ 115 1
* 39 5
s 303
= 302 304
imp 305 68
all 306
imp 307 68
* 1 304
+ 309 39
= 17 310
imp 311 68
all 312
imp 313 68
imp 314 68
imp 308 315
imp 316 68
= 179 147
imp 318 68
all 319
imp 320 68
* 178 81
s 322
= 7 323
imp 324 68
all 325
imp 326 68
* 1 323
+ 328 5
= 96 329
imp 330 68
all 331
imp 332 68
imp 333 68
imp 327 334
imp 335 68
v n10
* 5 337
s 338
+ 339 1
s 178
* 341 81
s 342
= 340 343
imp 344 68
all 345
imp 346 68
* 1 343
+ 348 338
= 96 349
imp 350 68
all 351
imp 352 68
imp 353 68
imp 347 354
imp 355 68
imp 336 356
imp 321 357
all 358
all 359
s 96
* 361 5
s 362
= 139 363
imp 364 68
all 365
imp 366 68
* 1 363
+ 368 81
= 17 369
imp 370 68
all 371
imp 372 68
imp 373 68
imp 367 374
imp 375 68
imp 376 68
imp 360 377
imp 378 68
imp 379 68
imp 317 380
imp 381 68
imp 382 68
all 383
imp 384 68
imp 385 68
all 386
imp 387 68
v n9
v n8
* 389 390
* 391 5
+ 17 392
* 391 1
+ 39 394
= 393 395
imp 396 68
all 397
imp 398 68
imp 399 68
all 400
imp 401 68
imp 402 68
imp 388 403
imp 404 68
imp 405 68
all 406
imp 407 68
* 96 1
= 409 5
imp 410 68
all 411
imp 412 68
imp 408 413
imp 413 408
imp 415 68
imp 414 416
imp 417 68
all 418
imp 419 68
imp 301 420
imp 421 68
= 179 148
imp 423 68
all 424
imp 425 68
v n7
* 427 147
* 428 5
+ 184 429
* 428 1
+ 39 431
= 430 432
imp 433 68
all 434
imp 435 68
imp 436 68
all 437
imp 438 68
imp 439 68
imp 426 440
imp 441 68
imp 442 68
imp 426 443
imp 444 68
+ 81 429
= 446 432
imp 447 68
all 448
imp 449 68
imp 450 68
all 451
imp 452 68
imp 453 68
imp 454 68
imp 445 455
imp 456 68
= 7 148
imp 458 68
all 459
imp 460 68
+ 215 429
= 462 432
imp 463 68
all 464
imp 465 68
imp 466 68
all 467
imp 468 68
imp 469 68
imp 461 470
imp 471 68
imp 472 68
imp 461 473
imp 474 68
+ 17 429
= 476 432
imp 477 68
all 478
imp 479 68
imp 480 68
all 481
imp 482 68
imp 483 68
imp 484 68
imp 475 485
imp 486 68
+ 140 394
= 393 488
imp 489 68
all 490
imp 491 68
imp 492 68
all 493
imp 494 68
imp 495 68
imp 388 496
imp 497 68
imp 498 68
all 499
imp 500 68
imp 501 68
all 502
imp 503 68
+ 96 394
= 393 505
imp 506 68
all 507
imp 508 68
imp 509 68
all 510
imp 511 68
imp 512 68
imp 388 513
imp 514 68
imp 515 68
all 516
imp 517 68
imp 518 68
all 519
imp 520 68
+ 17 431
= 446 522
imp 523 68
all 524
imp 525 68
imp 526 68
all 527
imp 528 68
imp 521 529
imp 504 530
imp 487 531
imp 457 532
imp 422 533
all 534
all 535
all 536
all 537
all 538
all 539
= 179 81
imp 541 68
all 542
imp 543 68
= 7 81
imp 545 68
all 546
imp 547 68
* 81 17
* 96 5
+ 549 550
+ 39 409
= 551 552
imp 553 68
all 554
imp 555 68
imp 556 68
all 557
imp 558 68
imp 559 68
imp 548 560
imp 561 68
imp 562 68
imp 544 563
imp 564 68
= 297 5
imp 566 68
all 567
imp 568 68
* 5 389
s 570
+ 571 1
= 572 343
imp 573 68
all 574
imp 575 68
+ 348 570
= 96 577
imp 578 68
all 579
imp 580 68
imp 581 68
imp 576 582
imp 583 68
imp 336 584
imp 321 585
all 586
all 587
imp 588 377
imp 589 68
imp 590 68
imp 317 591
imp 592 68
imp 593 68
all 594
imp 595 68
imp 596 68
all 597
imp 598 68
* 427 5
+ 17 600
* 427 1
+ 39 602
= 601 603
imp 604 68
all 605
imp 606 68
imp 607 68
all 608
imp 609 68
imp 610 68
imp 599 611
imp 612 68
imp 613 68
all 614
imp 615 68
= 55 5
imp 617 68
all 618
imp 619 68
imp 616 620
imp 620 616
imp 622 68
imp 621 623
imp 624 68
all 625
imp 626 68
imp 569 627
imp 628 68
imp 629 68
all 630
imp 631 68
imp 565 632
imp 301 633
all 634
all 635
all 636
imp 637 634
imp 540 638
imp 296 639
all 640
all 641
all 642
= 297 17
imp 644 68
all 645
imp 646 68
= 297 54
imp 648 68
all 649
imp 650 68
imp 569 651
imp 647 652
all 653
all 654
imp 637 294
imp 540 656
imp 296 657
all 658
all 659
imp 637 534
imp 540 661
imp 296 662
all 663
all 664
all 665
all 666
all 667
all 668
= 117 96
imp 670 68
all 671
imp 672 68
= 117 81
imp 674 68
all 675
imp 676 68
= 44 140
imp 678 68
all 679
imp 680 68
= 44 96
imp 682 68
all 683
imp 684 68
imp 685 134
imp 681 686
all 687
* 96 81
= 179 689
imp 690 68
all 691
imp 692 68
= 7 689
imp 694 68
all 695
imp 696 68
* 141 5
+ 549 698
* 141 1
+ 39 700
= 699 701
imp 702 68
all 703
imp 704 68
imp 705 68
all 706
imp 707 68
imp 708 68
imp 697 709
imp 710 68
imp 711 68
imp 693 712
imp 713 68
* 390 427
* 715 5
+ 17 716
* 715 1
+ 96 718
= 717 719
imp 720 68
all 721
imp 722 68
imp 723 68
all 724
imp 725 68
imp 726 68
imp 599 727
* 5 390
s 729
+ 730 1
= 731 343
imp 732 68
all 733
imp 734 68
+ 348 729
= 96 736
imp 737 68
all 738
imp 739 68
imp 740 68
imp 735 741
imp 742 68
imp 336 743
imp 321 744
all 745
all 746
imp 747 377
imp 748 68
imp 749 68
imp 317 750
imp 751 68
imp 752 68
all 753
imp 754 68
imp 755 68
all 756
imp 757 68
imp 758 727
imp 759 68
imp 728 760
imp 761 68
all 762
all 763
imp 764 68
imp 229 765
imp 766 68
imp 767 68
all 768
imp 769 68
imp 714 770
imp 688 771
imp 677 772
imp 673 773
imp 637 774
imp 540 775
imp 296 776
all 777
all 778
all 779
all 780
all 771
all 782
imp 137 783
imp 125 784
imp 121 785
imp 637 786
imp 540 787
imp 296 788
all 789
all 790
imp 685 135
all 792
* 140 81
= 179 794
imp 795 68
all 796
imp 797 68
= 7 794
imp 799 68
all 800
imp 801 68
* 147 96
* 803 5
+ 549 804
* 803 1
+ 39 806
= 805 807
imp 808 68
all 809
imp 810 68
imp 811 68
all 812
imp 813 68
imp 814 68
imp 802 815
imp 816 68
imp 817 68
imp 798 818
imp 819 68
= 7 803
imp 821 68
all 822
imp 823 68
* 427 140
* 825 5
+ 215 826
* 825 1
+ 39 828
= 827 829
imp 830 68
all 831
imp 832 68
imp 833 68
all 834
imp 835 68
imp 836 68
imp 824 837
imp 838 68
imp 839 68
imp 824 840
imp 841 68
* 389 427
* 843 5
+ 17 844
* 843 1
+ 96 846
= 845 847
imp 848 68
all 849
imp 850 68
imp 851 68
all 852
imp 853 68
imp 854 68
imp 599 855
imp 758 855
imp 857 68
imp 856 858
imp 859 68
all 860
all 861
imp 862 68
imp 842 863
imp 864 68
imp 865 68
all 866
imp 867 68
imp 820 868
all 869
all 870
imp 793 871
imp 125 872
imp 677 873
imp 637 874
imp 540 875
imp 296 876
hyp
spec 790 5 878
spec 877 1 879
mp 296 880 878
mp 540 881 878
mp 637 882 878
gen 883
gen 884
intro 885
intro 886
intro 887
intro 888
= 117 140
imp 890 68
all 891
imp 892 68
= 44 147
imp 894 68
all 895
imp 896 68
imp 681 134
imp 897 898
all 899
+ 102 149
= 901 152
imp 902 68
all 903
imp 904 68
imp 905 68
all 906
imp 907 68
imp 908 68
imp 214 909
imp 910 68
imp 911 68
imp 145 912
imp 913 68
imp 758 513
imp 915 68
imp 514 916
imp 917 68
all 918
all 919
imp 920 68
imp 475 921
imp 922 68
imp 923 68
all 924
imp 925 68
imp 914 926
imp 900 927
imp 673 928
imp 893 929
imp 637 930
imp 540 931
imp 296 932
= 117 147
imp 934 68
all 935
imp 936 68
= 44 427
imp 938 68
all 939
imp 940 68
imp 897 134
imp 941 942
all 943
+ 549 429
= 945 432
imp 946 68
all 947
imp 948 68
imp 949 68
all 950
imp 951 68
imp 952 68
imp 461 953
imp 954 68
imp 955 68
imp 426 956
imp 957 68
= 7 428
imp 959 68
all 960
imp 961 68
+ 215 716
+ 39 718
= 963 964
imp 965 68
all 966
imp 967 68
imp 968 68
all 969
imp 970 68
imp 971 68
imp 962 972
imp 973 68
imp 974 68
imp 962 975
imp 976 68
* 337 389
* 978 5
+ 17 979
* 978 1
+ 96 981
= 980 982
imp 983 68
all 984
imp 985 68
imp 986 68
all 987
imp 988 68
imp 989 68
imp 599 990
imp 758 990
imp 992 68
imp 991 993
imp 994 68
all 995
all 996
imp 997 68
imp 977 998
imp 999 68
imp 1000 68
all 1001
imp 1002 68
imp 958 1003
imp 944 1004
imp 893 1005
imp 937 1006
imp 637 1007
imp 540 1008
imp 296 1009
all 1010
= 117 427
imp 1012 68
all 1013
imp 1014 68
= 44 390
imp 1016 68
all 1017
imp 1018 68
imp 1019 686
all 1020
* 427 81
= 179 1022
imp 1023 68
all 1024
imp 1025 68
= 7 1022
imp 1027 68
all 1028
imp 1029 68
* 390 96
* 1031 5
+ 549 1032
* 1031 1
+ 39 1034
= 1033 1035
imp 1036 68
all 1037
imp 1038 68
imp 1039 68
all 1040
imp 1041 68
imp 1042 68
imp 1030 1043
imp 1044 68
imp 1045 68
imp 1026 1046
imp 1047 68
= 7 1031
imp 1049 68
all 1050
imp 1051 68
* 389 140
* 1053 5
+ 215 1054
* 1053 1
+ 39 1056
= 1055 1057
imp 1058 68
all 1059
imp 1060 68
imp 1061 68
all 1062
imp 1063 68
imp 1064 68
imp 1052 1065
imp 1066 68
imp 1067 68
imp 1052 1068
imp 1069 68
v n11
* 1071 427
* 1072 5
+ 17 1073
* 1072 1
+ 96 1075
= 1074 1076
imp 1077 68
all 1078
imp 1079 68
imp 1080 68
all 1081
imp 1082 68
imp 1083 68
imp 599 1084
imp 758 1084
imp 1086 68
imp 1085 1087
imp 1088 68
all 1089
all 1090
imp 1091 68
imp 1070 1092
imp 1093 68
imp 1094 68
all 1095
imp 1096 68
imp 1048 1097
imp 1021 1098
imp 677 1099
imp 1015 1100
imp 637 1101
imp 540 1102
imp 296 1103
all 1104
all 1105
spec 780 81 878
spec 1106 17 1107
spec 1011 5 1108
spec 933 1 1109
mp 296 1110 878
mp 540 1111 878
mp 637 1112 878
mp 673 1113 878
mp 677 1114 878
mp 688 1115 878
mp 714 1116 878
intro 1117
gen 1118
gen 1119
intro 1120
intro 1121
intro 1122
intro 1123
intro 1124
intro 1125
gen 1126
gen 1127
mp 791 889 1128
intro 1129
= 717 964
imp 1131 68
all 1132
imp 1133 68
imp 1134 68
all 1135
imp 1136 68
imp 1137 68
imp 599 1138
imp 1139 68
imp 1140 68
all 1141
imp 1142 68
imp 1143 620
imp 620 1143
imp 1145 68
imp 1144 1146
imp 1147 68
all 1148
imp 1149 68
imp 569 1150
imp 1151 68
imp 1152 68
all 1153
= 297 689
imp 1155 68
all 1156
imp 1157 68
= 297 141
imp 1159 68
all 1160
imp 1161 68
imp 408 620
imp 620 408
imp 1164 68
imp 1163 1165
imp 1166 68
all 1167
imp 1168 68
imp 569 1169
imp 1170 68
imp 1171 68
all 1172
imp 1173 68
imp 914 1174
imp 1162 1175
imp 637 1176
imp 540 1177
imp 296 1178
= 297 148
imp 1180 68
all 1181
imp 1182 68
+ 39 981
= 980 1184
imp 1185 68
all 1186
imp 1187 68
imp 1188 68
all 1189
imp 1190 68
imp 1191 68
imp 599 1192
imp 1193 68
imp 1194 68
all 1195
imp 1196 68
imp 1197 620
imp 620 1197
imp 1199 68
imp 1198 1200
imp 1201 68
all 1202
imp 1203 68
imp 569 1204
imp 1205 68
imp 1206 68
all 1207
imp 1208 68
imp 958 1209
imp 1183 1210
imp 637 1211
imp 540 1212
imp 296 1213
all 1214
spec 642 549 878
spec 1215 5 1216
spec 1179 1 1217
mp 296 1218 878
mp 540 1219 878
mp 637 1220 878
= 297 96
imp 1222 68
all 1223
imp 1224 68
= 297 140
imp 1226 68
all 1227
imp 1228 68
* 140 5
= 297 1230
imp 1231 68
all 1232
imp 1233 68
imp 569 1234
imp 1229 1235
spec 654 81 878
spec 1236 17 1237
= 302 96
imp 1239 68
all 1240
imp 1241 68
= 297 115
imp 1243 68
all 1244
imp 1245 68
= 302 5
imp 1247 68
all 1248
imp 1249 68
imp 1250 569
imp 1246 1251
imp 77 569
imp 647 1253
all 1254
spec 94 39 878
spec 1255 115 1256
spec 1252 81 1257
+ 39 39
= 1259 115
spec 1244 39 878
= 1 115
= 1 1259
= 1259 1
+ 39 0
s 1265
s 1
= 1266 1267
add0 39
law 1269
refl 1266
law 1271
subst 1268 1265 39 1270 1272
addS 39 0
law 1274
subst 1264 1266 115 1273 1275
refl 1259
law 1277
subst 1263 1259 115 1276 1278
refl 115
law 1280
subst 1262 115 1259 1279 1281
mp 1260 1261 1282
intro 1283
mp 1246 1258 1284
= 302 116
imp 1286 68
all 1287
imp 1288 68
imp 125 1250
imp 1289 1290
= 302 17
imp 1292 68
all 1293
imp 1294 68
imp 77 1250
imp 1295 1296
all 1297
spec 94 115 878
spec 1298 116 1299
spec 1291 81 1300
spec 71 115 878
mp 1289 1301 1302
mp 673 1303 878
mp 1242 1285 1304
mp 1225 1238 1305
= 302 81
imp 1307 68
all 1308
imp 1309 68
spec 1252 17 1257
mp 1246 1311 1284
spec 1291 17 1300
mp 1289 1313 1302
mp 677 1314 878
mp 1310 1312 1315
mp 301 1306 1316
mp 1158 1221 1317
mp 714 1318 878
imp 599 513
imp 1320 68
imp 514 1321
imp 1322 68
all 1323
all 1324
imp 1325 68
imp 475 1326
imp 1327 68
imp 1328 68
all 1329
imp 1330 68
imp 599 403
imp 1332 68
imp 1333 68
all 1334
imp 1335 68
imp 1336 620
imp 620 1336
imp 1338 68
imp 1337 1339
imp 1340 68
all 1341
imp 1342 68
imp 569 1343
imp 1344 68
imp 1345 68
all 1346
* 81 96
+ 1348 149
= 1349 152
imp 1350 68
all 1351
imp 1352 68
imp 1353 68
all 1354
imp 1355 68
imp 1356 68
imp 145 1357
imp 1358 68
imp 1359 68
imp 183 1360
imp 1361 68
= 139 148
imp 1363 68
all 1364
imp 1365 68
+ 102 429
= 1367 432
imp 1368 68
all 1369
imp 1370 68
imp 1371 68
all 1372
imp 1373 68
imp 1374 68
imp 461 1375
imp 1376 68
imp 1377 68
imp 1366 1378
imp 1379 68
imp 388 1192
imp 1381 68
imp 1382 68
all 1383
imp 1384 68
imp 1385 620
imp 620 1385
imp 1387 68
imp 1386 1388
imp 1389 68
all 1390
imp 1391 68
imp 569 1392
imp 1393 68
imp 1394 68
all 1395
imp 1396 68
imp 1380 1397
imp 1183 1398
imp 637 1399
imp 540 1400
imp 296 1401
= 297 428
imp 1403 68
all 1404
imp 1405 68
= 179 428
imp 1407 68
all 1408
imp 1409 68
+ 549 716
= 1411 964
imp 1412 68
all 1413
imp 1414 68
imp 1415 68
all 1416
imp 1417 68
imp 1418 68
imp 962 1419
imp 1420 68
imp 1421 68
imp 1410 1422
imp 1423 68
* 1071 337
* 1425 5
+ 17 1426
* 1425 1
+ 39 1428
= 1427 1429
imp 1430 68
all 1431
imp 1432 68
imp 1433 68
all 1434
imp 1435 68
imp 1436 68
imp 599 1437
imp 1438 68
imp 1439 68
all 1440
imp 1441 68
imp 1442 620
imp 620 1442
imp 1444 68
imp 1443 1445
imp 1446 68
all 1447
imp 1448 68
imp 569 1449
imp 1450 68
imp 1451 68
all 1452
imp 1453 68
imp 1424 1454
imp 1406 1455
imp 637 1456
imp 540 1457
imp 296 1458
all 1459
spec 642 689 878
spec 1460 5 1461
spec 1402 17 1462
mp 296 1463 878
mp 540 1464 878
mp 637 1465 878
= 297 147
imp 1467 68
all 1468
imp 1469 68
* 147 5
= 297 1471
imp 1472 68
all 1473
imp 1474 68
imp 569 1475
imp 1470 1476
spec 654 96 878
spec 1477 81 1478
= 302 140
imp 1480 68
all 1481
imp 1482 68
spec 1252 96 1257
mp 1246 1484 1284
spec 1291 96 1300
mp 1289 1486 1302
mp 893 1487 878
mp 1483 1485 1488
mp 1229 1479 1489
mp 1225 1490 1305
mp 1162 1466 1491
+ 689 149
= 1493 152
imp 1494 68
all 1495
imp 1496 68
imp 1497 68
all 1498
imp 1499 68
imp 1500 68
imp 183 1501
imp 1502 68
imp 1503 68
imp 145 1504
mp 1503 878 878
intro 1506
intro 1507
mp 1505 878 1508
intro 1509
dne 1510
mp 183 878 878
intro 1512
intro 1513
mp 1502 1511 1514
intro 1515
dne 1516
mp 183 878 1517
mp 145 878 878
intro 1519
intro 1520
mp 1505 878 1521
intro 1522
dne 1523
mp 145 878 1524
* 5 17
* 81 1
* 1 81
= 1527 1528
spec 51 17 878
spec 1529 5 1530
mp 1500 878 878
intro 1532
intro 1533
mp 1502 1511 1534
intro 1535
dne 1536
subst 483 54 1526 1531 1537
mp 1356 1525 1538
intro 1539
mp 1359 1518 1540
intro 1541
mp 1362 1492 1542
* 5 1071
s 1544
+ 1545 1
= 1546 343
imp 1547 68
all 1548
imp 1549 68
+ 348 1544
= 96 1551
imp 1552 68
all 1553
imp 1554 68
imp 1555 68
imp 1550 1556
imp 1557 68
imp 336 1558
imp 321 1559
all 1560
all 1561
imp 1562 377
imp 1563 68
imp 1564 68
imp 317 1565
imp 1566 68
imp 1567 68
all 1568
imp 1569 68
imp 1570 68
all 1571
imp 1572 68
imp 1573 990
imp 388 990
imp 1575 68
imp 1574 1576
imp 1577 68
all 1578
all 1579
imp 1580 68
imp 977 1581
imp 1582 68
imp 1583 68
all 1584
imp 1585 68
= 139 391
imp 1587 68
all 1588
imp 1589 68
+ 146 979
= 1591 1184
imp 1592 68
all 1593
imp 1594 68
imp 1595 68
all 1596
imp 1597 68
imp 1598 68
imp 1590 1599
imp 1600 68
imp 1601 68
imp 1590 1602
imp 1603 68
+ 96 979
= 1605 1184
imp 1606 68
all 1607
imp 1608 68
imp 1609 68
all 1610
imp 1611 68
imp 1612 68
imp 1613 68
imp 1604 1614
imp 1615 68
= 179 391
imp 1617 68
all 1618
imp 1619 68
+ 184 979
= 1621 1184
imp 1622 68
all 1623
imp 1624 68
imp 1625 68
all 1626
imp 1627 68
imp 1628 68
imp 1620 1629
imp 1630 68
imp 1631 68
imp 1620 1632
imp 1633 68
+ 81 979
= 1635 1184
imp 1636 68
all 1637
imp 1638 68
imp 1639 68
all 1640
imp 1641 68
imp 1642 68
imp 1643 68
imp 1634 1644
imp 1645 68
= 7 391
imp 1647 68
all 1648
imp 1649 68
+ 215 979
= 1651 1184
imp 1652 68
all 1653
imp 1654 68
imp 1655 68
all 1656
imp 1657 68
imp 1658 68
imp 1650 1659
imp 1660 68
imp 1661 68
imp 1650 1662
imp 1663 68
imp 1192 68
imp 1664 1665
imp 1666 68
+ 81 981
= 1605 1668
imp 1669 68
all 1670
imp 1671 68
imp 1672 68
all 1673
imp 1674 68
imp 1675 68
+ 17 981
= 1605 1677
imp 1678 68
all 1679
imp 1680 68
imp 1681 68
all 1682
imp 1683 68
imp 1684 68
= 1635 1677
imp 1686 68
all 1687
imp 1688 68
imp 1689 68
all 1690
imp 1691 68
imp 1692 68
imp 1693 68
imp 1685 1694
imp 1695 68
imp 1696 68
imp 1676 1697
imp 1698 68
imp 1699 68
imp 1667 1700
imp 1701 68
imp 1702 68
imp 1646 1703
imp 1704 68
imp 1705 68
imp 1616 1706
imp 1707 68
imp 1708 68
all 1709
imp 1710 68
imp 1711 68
all 1712
imp 1713 68
imp 1714 68
all 1715
imp 1019 135
all 1717
* 337 96
= 139 1719
imp 1720 68
all 1721
imp 1722 68
* 1071 140
* 1724 5
+ 146 1725
* 1724 1
+ 39 1727
= 1726 1728
imp 1729 68
all 1730
imp 1731 68
imp 1732 68
all 1733
imp 1734 68
imp 1735 68
imp 1723 1736
imp 1737 68
imp 1738 68
imp 1723 1739
imp 1740 68
+ 96 1725
= 1742 1728
imp 1743 68
all 1744
imp 1745 68
imp 1746 68
all 1747
imp 1748 68
imp 1749 68
imp 1750 68
imp 1741 1751
imp 1752 68
= 179 1719
imp 1754 68
all 1755
imp 1756 68
+ 184 1725
= 1758 1728
imp 1759 68
all 1760
imp 1761 68
imp 1762 68
all 1763
imp 1764 68
imp 1765 68
imp 1757 1766
imp 1767 68
imp 1768 68
imp 1757 1769
imp 1770 68
+ 81 1725
= 1772 1728
imp 1773 68
all 1774
imp 1775 68
imp 1776 68
all 1777
imp 1778 68
imp 1779 68
imp 1780 68
imp 1771 1781
imp 1782 68
= 7 1719
imp 1784 68
all 1785
imp 1786 68
+ 215 1725
= 1788 1728
imp 1789 68
all 1790
imp 1791 68
imp 1792 68
all 1793
imp 1794 68
imp 1795 68
imp 1787 1796
imp 1797 68
imp 1798 68
imp 1787 1799
imp 1800 68
+ 17 1725
= 1802 1728
imp 1803 68
all 1804
imp 1805 68
imp 1806 68
all 1807
imp 1808 68
imp 1809 68
imp 1810 68
imp 1801 1811
imp 1812 68
+ 81 1727
= 1742 1814
imp 1815 68
all 1816
imp 1817 68
imp 1818 68
all 1819
imp 1820 68
imp 1821 68
+ 17 1727
= 1742 1823
imp 1824 68
all 1825
imp 1826 68
imp 1827 68
all 1828
imp 1829 68
imp 1830 68
= 1772 1823
imp 1832 68
all 1833
imp 1834 68
imp 1835 68
all 1836
imp 1837 68
imp 1838 68
imp 1839 68
imp 1831 1840
imp 1841 68
imp 1842 68
imp 1822 1843
imp 1844 68
imp 1845 68
imp 1813 1846
imp 1847 68
imp 1848 68
imp 1783 1849
imp 1850 68
imp 1851 68
imp 1753 1852
imp 1853 68
imp 1854 68
all 1855
imp 1856 68
imp 1857 68
all 1858
imp 1859 68
imp 1860 68
all 1861
imp 1862 68
imp 1718 1863
imp 125 1864
imp 1015 1865
imp 637 1866
imp 540 1867
imp 296 1868
spec 659 140 878
spec 1869 96 1870
mp 296 1871 878
mp 540 1872 878
mp 637 1873 878
mp 937 1874 878
mp 893 1875 878
mp 944 1876 878
= 7 715
imp 1878 68
all 1879
imp 1880 68
+ 215 392
= 1882 395
imp 1883 68
all 1884
imp 1885 68
imp 1886 68
all 1887
imp 1888 68
imp 1889 68
imp 1881 1890
imp 1891 68
imp 1892 68
imp 1881 1893
imp 1894 68
v n12
* 5 1896
s 1897
+ 1898 1
= 1899 343
imp 1900 68
all 1901
imp 1902 68
+ 348 1897
= 96 1904
imp 1905 68
all 1906
imp 1907 68
imp 1908 68
imp 1903 1909
imp 1910 68
imp 336 1911
imp 321 1912
all 1913
all 1914
imp 1915 377
imp 1916 68
imp 1917 68
imp 317 1918
imp 1919 68
imp 1920 68
all 1921
imp 1922 68
imp 1923 68
all 1924
imp 1925 68
+ 96 1428
= 1427 1927
imp 1928 68
all 1929
imp 1930 68
imp 1931 68
all 1932
imp 1933 68
imp 1934 68
imp 1926 1935
imp 1573 1935
imp 1937 68
imp 1936 1938
imp 1939 68
all 1940
all 1941
imp 1942 68
imp 1895 1943
imp 1944 68
imp 1945 68
all 1946
imp 1947 68
v n13
* 5 1949
s 1950
+ 1951 1
= 1952 343
imp 1953 68
all 1954
imp 1955 68
+ 348 1950
= 96 1957
imp 1958 68
all 1959
imp 1960 68
imp 1961 68
imp 1956 1962
imp 1963 68
imp 336 1964
imp 321 1965
all 1966
all 1967
imp 1968 377
imp 1969 68
imp 1970 68
imp 317 1971
imp 1972 68
imp 1973 68
all 1974
imp 1975 68
imp 1976 68
all 1977
imp 1978 68
* 1896 1071
* 1980 5
+ 17 1981
* 1980 1
+ 96 1983
= 1982 1984
imp 1985 68
all 1986
imp 1987 68
imp 1988 68
all 1989
imp 1990 68
imp 1991 68
imp 1979 1992
imp 1926 1992
imp 1994 68
imp 1993 1995
imp 1996 68
all 1997
all 1998
imp 1999 68
imp 1664 2000
imp 2001 68
imp 2002 68
all 2003
imp 2004 68
= 7 978
imp 2006 68
all 2007
imp 2008 68
+ 215 1426
= 2010 1429
imp 2011 68
all 2012
imp 2013 68
imp 2014 68
all 2015
imp 2016 68
imp 2017 68
imp 2009 2018
imp 2019 68
imp 2020 68
imp 2009 2021
imp 2022 68
v n14
* 5 2024
s 2025
+ 2026 1
= 2027 343
imp 2028 68
all 2029
imp 2030 68
+ 348 2025
= 96 2032
imp 2033 68
all 2034
imp 2035 68
imp 2036 68
imp 2031 2037
imp 2038 68
imp 336 2039
imp 321 2040
all 2041
all 2042
imp 2043 377
imp 2044 68
imp 2045 68
imp 317 2046
imp 2047 68
imp 2048 68
all 2049
imp 2050 68
imp 2051 68
all 2052
imp 2053 68
* 1949 1896
* 2055 5
+ 17 2056
* 2055 1
+ 96 2058
= 2057 2059
imp 2060 68
all 2061
imp 2062 68
imp 2063 68
all 2064
imp 2065 68
imp 2066 68
imp 2054 2067
imp 1979 2067
imp 2069 68
imp 2068 2070
imp 2071 68
all 2072
all 2073
imp 2074 68
imp 2023 2075
imp 2076 68
imp 2077 68
all 2078
imp 2079 68
+ 147 1983
= 1982 2081
imp 2082 68
all 2083
imp 2084 68
imp 2085 68
all 2086
imp 2087 68
imp 2088 68
imp 1979 2089
imp 2090 68
imp 2091 68
all 2092
imp 2093 68
imp 2094 68
all 2095
imp 2096 68
imp 2097 68
imp 1926 2089
imp 2099 68
imp 2100 68
all 2101
imp 2102 68
imp 2103 68
all 2104
imp 2105 68
imp 2106 68
imp 2090 2100
imp 2108 68
all 2109
all 2110
imp 2111 68
imp 1604 2112
imp 2113 68
spec 2078 17 878
mp 1604 878 878
intro 2116
intro 2117
mp 1615 878 2118
intro 2119
dne 2120
mp 1604 878 2121
v n15
* 5 2123
s 2124
+ 2125 1
= 2126 343
imp 2127 68
all 2128
imp 2129 68
+ 348 2124
= 96 2131
imp 2132 68
all 2133
imp 2134 68
imp 2135 68
imp 2130 2136
imp 2137 68
imp 336 2138
imp 321 2139
all 2140
all 2141
imp 2142 377
imp 2143 68
imp 2144 68
imp 317 2145
imp 2146 68
imp 2147 68
all 2148
imp 2149 68
imp 2150 68
all 2151
imp 2152 68
* 2024 1949
* 2154 5
+ 17 2155
* 2154 1
+ 390 2157
= 2156 2158
imp 2159 68
all 2160
imp 2161 68
imp 2162 68
all 2163
imp 2164 68
imp 2165 68
imp 2153 2166
imp 2167 68
imp 2168 68
all 2169
imp 2170 68
imp 2171 68
all 2172
imp 2173 68
= 179 427
imp 2175 68
all 2176
imp 2177 68
imp 2178 2040
all 2179
all 2180
s 140
* 2182 5
s 2183
= 139 2184
imp 2185 68
all 2186
imp 2187 68
* 1 2184
+ 2189 81
= 17 2190
imp 2191 68
all 2192
imp 2193 68
imp 2194 68
imp 2188 2195
imp 2196 68
imp 2197 68
imp 2181 2198
imp 2199 68
imp 2200 68
imp 317 2201
imp 2202 68
imp 2203 68
all 2204
imp 2205 68
imp 2206 68
all 2207
imp 2208 68
+ 427 2058
= 2057 2210
imp 2211 68
all 2212
imp 2213 68
imp 2214 68
all 2215
imp 2216 68
imp 2217 68
imp 2209 2218
imp 2219 68
imp 2220 68
all 2221
imp 2222 68
spec 2172 5 878
spec 2221 1 878
mp 1979 878 878
mp 2088 2226 878
intro 2227
mp 2091 2225 2228
intro 2229
mp 2223 2224 2230
intro 2231
mp 2174 878 2232
intro 2233
intro 2234
mp 2090 878 2235
imp 2054 2166
imp 2237 68
imp 2238 68
all 2239
imp 2240 68
imp 2241 68
all 2242
imp 2243 68
imp 2178 1965
all 2245
all 2246
imp 2247 2198
imp 2248 68
imp 2249 68
imp 317 2250
imp 2251 68
imp 2252 68
all 2253
imp 2254 68
imp 2255 68
all 2256
imp 2257 68
imp 2258 2218
imp 2259 68
imp 2260 68
all 2261
imp 2262 68
spec 2242 5 878
spec 2261 1 878
mp 1926 878 878
mp 2088 2266 878
intro 2267
mp 2100 2265 2268
intro 2269
mp 2263 2264 2270
intro 2271
mp 2244 878 2272
intro 2273
intro 2274
mp 2099 2236 2275
intro 2276
gen 2277
gen 2278
mp 2111 2122 2279
intro 2280
mp 2114 2115 2281
intro 2282
mp 2080 878 2283
intro 2284
+ 140 1983
= 1982 2286
imp 2287 68
all 2288
imp 2289 68
imp 2290 68
all 2291
imp 2292 68
imp 2293 68
imp 1926 2294
imp 2295 68
imp 2296 68
all 2297
imp 2298 68
imp 2299 68
all 2300
imp 2301 68
imp 2302 68
imp 1995 68
all 2304
imp 2305 68
imp 2306 68
all 2307
imp 2308 68
imp 2309 68
imp 1979 2294
imp 2311 68
imp 2312 68
all 2313
imp 2314 68
imp 2315 68
all 2316
imp 2317 68
imp 2318 68
imp 2311 2296
imp 2320 68
all 2321
all 2322
imp 2323 68
imp 1634 2324
imp 2325 68
spec 2078 5 878
mp 1634 878 878
intro 2328
intro 2329
mp 1645 878 2330
intro 2331
dne 2332
mp 1634 878 2333
+ 427 2157
= 2156 2335
imp 2336 68
all 2337
imp 2338 68
imp 2339 68
all 2340
imp 2341 68
imp 2342 68
imp 2153 2343
imp 2344 68
imp 2345 68
all 2346
imp 2347 68
imp 2348 68
all 2349
imp 2350 68
+ 147 2058
= 2057 2352
imp 2353 68
all 2354
imp 2355 68
imp 2356 68
all 2357
imp 2358 68
imp 2359 68
imp 2209 2360
imp 2361 68
imp 2362 68
all 2363
imp 2364 68
spec 2349 5 878
spec 2363 1 878
mp 2293 2226 878
intro 2368
mp 2312 2367 2369
intro 2370
mp 2365 2366 2371
intro 2372
mp 2351 878 2373
intro 2374
intro 2375
mp 2311 878 2376
imp 2054 2343
imp 2378 68
imp 2379 68
all 2380
imp 2381 68
imp 2382 68
all 2383
imp 2384 68
imp 2258 2360
imp 2386 68
imp 2387 68
all 2388
imp 2389 68
spec 2383 5 878
spec 2388 1 878
mp 2293 2266 878
intro 2393
mp 2296 2392 2394
intro 2395
mp 2390 2391 2396
intro 2397
mp 2385 878 2398
intro 2399
intro 2400
mp 2295 2377 2401
intro 2402
gen 2403
gen 2404
mp 2323 2334 2405
intro 2406
mp 2326 2327 2407
intro 2408
mp 2080 878 2409
intro 2410
imp 1993 68
imp 2412 68
all 2413
imp 2414 68
imp 2415 68
all 2416
imp 2417 68
imp 2418 68
spec 2078 1 878
mp 1664 878 878
intro 2421
intro 2422
mp 1666 878 2423
intro 2424
dne 2425
mp 1664 878 2426
+ 147 2157
= 2156 2428
imp 2429 68
all 2430
imp 2431 68
imp 2432 68
all 2433
imp 2434 68
imp 2435 68
imp 2153 2436
imp 2437 68
imp 2438 68
all 2439
imp 2440 68
imp 2441 68
all 2442
imp 2443 68
+ 140 2058
= 2057 2445
imp 2446 68
all 2447
imp 2448 68
imp 2449 68
all 2450
imp 2451 68
imp 2452 68
imp 2209 2453
imp 2454 68
imp 2455 68
all 2456
imp 2457 68
spec 2442 5 878
spec 2456 1 878
mp 1991 2226 878
intro 2461
mp 2412 2460 2462
intro 2463
mp 2458 2459 2464
intro 2465
mp 2444 878 2466
intro 2467
intro 2468
mp 1993 878 2469
imp 2054 2436
imp 2471 68
imp 2472 68
all 2473
imp 2474 68
imp 2475 68
all 2476
imp 2477 68
imp 2258 2453
imp 2479 68
imp 2480 68
all 2481
imp 2482 68
spec 2476 5 878
spec 2481 1 878
mp 1991 2266 878
intro 2486
mp 1995 2485 2487
intro 2488
mp 2483 2484 2489
intro 2490
mp 2478 878 2491
intro 2492
intro 2493
mp 1994 2470 2494
intro 2495
gen 2496
gen 2497
mp 1999 2427 2498
intro 2499
mp 2002 2420 2500
intro 2501
intro 2502
+ 39 1983
= 1982 2504
imp 2505 68
all 2506
imp 2507 68
imp 2508 68
all 2509
imp 2510 68
imp 2511 68
imp 1979 2512
imp 2513 68
imp 2514 68
all 2515
imp 2516 68
* 147 1
= 2518 5
imp 2519 68
all 2520
imp 2521 68
imp 2517 2522
imp 2522 2517
imp 2524 68
imp 2523 2525
imp 2526 68
all 2527
imp 2528 68
imp 1229 2529
imp 2530 68
+ 39 2058
= 2057 2532
imp 2533 68
all 2534
imp 2535 68
imp 2536 68
all 2537
imp 2538 68
imp 2539 68
imp 2054 2540
imp 2541 68
imp 2542 68
all 2543
imp 2544 68
= 602 5
imp 2546 68
all 2547
imp 2548 68
imp 2545 2549
imp 2549 2545
imp 2551 68
imp 2550 2552
imp 2553 68
all 2554
imp 2555 68
imp 1470 2556
imp 2557 68
= 139 978
imp 2559 68
all 2560
imp 2561 68
+ 146 1426
= 2563 1429
imp 2564 68
all 2565
imp 2566 68
imp 2567 68
all 2568
imp 2569 68
imp 2570 68
imp 2562 2571
imp 2572 68
imp 2573 68
imp 2562 2574
imp 2575 68
+ 96 1426
= 2577 1429
imp 2578 68
all 2579
imp 2580 68
imp 2581 68
all 2582
imp 2583 68
imp 2584 68
imp 2585 68
imp 2576 2586
imp 2587 68
imp 1437 68
imp 2023 2589
imp 2590 68
imp 2054 2360
imp 2592 68
imp 2593 68
all 2594
imp 2595 68
imp 2596 68
all 2597
imp 2598 68
imp 2068 68
imp 2600 68
all 2601
imp 2602 68
imp 2603 68
all 2604
imp 2605 68
+ 17 1428
= 2577 2607
imp 2608 68
all 2609
imp 2610 68
imp 2611 68
all 2612
imp 2613 68
imp 2606 2614
imp 2599 2615
imp 2591 2616
imp 2588 2617
imp 2558 2618
imp 637 2619
imp 540 2620
imp 296 2621
= 297 427
imp 2623 68
all 2624
imp 2625 68
+ 39 2157
= 2156 2627
imp 2628 68
all 2629
imp 2630 68
imp 2631 68
all 2632
imp 2633 68
imp 2634 68
imp 2153 2635
imp 2636 68
imp 2637 68
all 2638
imp 2639 68
* 390 1
= 2641 5
imp 2642 68
all 2643
imp 2644 68
imp 2640 2645
imp 2645 2640
imp 2647 68
imp 2646 2648
imp 2649 68
all 2650
imp 2651 68
imp 2626 2652
imp 2653 68
= 179 1425
imp 2655 68
all 2656
imp 2657 68
+ 184 1981
= 2659 2504
imp 2660 68
all 2661
imp 2662 68
imp 2663 68
all 2664
imp 2665 68
imp 2666 68
imp 2658 2667
imp 2668 68
imp 2669 68
imp 2658 2670
imp 2671 68
+ 81 1981
= 2673 2504
imp 2674 68
all 2675
imp 2676 68
imp 2677 68
all 2678
imp 2679 68
imp 2680 68
imp 2681 68
imp 2672 2682
imp 2683 68
= 7 1425
imp 2685 68
all 2686
imp 2687 68
+ 215 1981
= 2689 2504
imp 2690 68
all 2691
imp 2692 68
imp 2693 68
all 2694
imp 2695 68
imp 2696 68
imp 2688 2697
imp 2698 68
imp 2699 68
imp 2688 2700
imp 2701 68
imp 2512 68
imp 2702 2703
imp 2704 68
+ 140 2157
= 2156 2706
imp 2707 68
all 2708
imp 2709 68
imp 2710 68
all 2711
imp 2712 68
imp 2713 68
imp 2153 2714
imp 2715 68
imp 2716 68
all 2717
imp 2718 68
imp 2719 68
all 2720
imp 2721 68
+ 96 2157
= 2156 2723
imp 2724 68
all 2725
imp 2726 68
imp 2727 68
all 2728
imp 2729 68
imp 2730 68
imp 2153 2731
imp 2732 68
imp 2733 68
all 2734
imp 2735 68
imp 2736 68
all 2737
imp 2738 68
+ 17 1983
= 2673 2740
imp 2741 68
all 2742
imp 2743 68
imp 2744 68
all 2745
imp 2746 68
imp 2739 2747
imp 2722 2748
imp 2705 2749
imp 2684 2750
imp 2654 2751
imp 637 2752
imp 540 2753
imp 296 2754
all 2755
v n16
* 5 2757
s 2758
+ 2759 1
= 2760 343
imp 2761 68
all 2762
imp 2763 68
+ 348 2758
= 96 2765
imp 2766 68
all 2767
imp 2768 68
imp 2769 68
imp 2764 2770
imp 2771 68
imp 336 2772
imp 321 2773
all 2774
all 2775
imp 2776 377
imp 2777 68
imp 2778 68
imp 317 2779
imp 2780 68
imp 2781 68
all 2782
imp 2783 68
imp 2784 68
all 2785
imp 2786 68
* 2123 2024
* 2788 5
+ 17 2789
* 2788 1
+ 39 2791
= 2790 2792
imp 2793 68
all 2794
imp 2795 68
imp 2796 68
all 2797
imp 2798 68
imp 2799 68
imp 2787 2800
imp 2801 68
imp 2802 68
all 2803
imp 2804 68
imp 2805 413
imp 413 2805
imp 2807 68
imp 2806 2808
imp 2809 68
all 2810
imp 2811 68
imp 301 2812
imp 2813 68
= 179 1980
imp 2815 68
all 2816
imp 2817 68
+ 184 2056
= 2819 2532
imp 2820 68
all 2821
imp 2822 68
imp 2823 68
all 2824
imp 2825 68
imp 2826 68
imp 2818 2827
imp 2828 68
imp 2829 68
imp 2818 2830
imp 2831 68
+ 81 2056
= 2833 2532
imp 2834 68
all 2835
imp 2836 68
imp 2837 68
all 2838
imp 2839 68
imp 2840 68
imp 2841 68
imp 2832 2842
imp 2843 68
= 7 1980
imp 2845 68
all 2846
imp 2847 68
+ 215 2056
= 2849 2532
imp 2850 68
all 2851
imp 2852 68
imp 2853 68
all 2854
imp 2855 68
imp 2856 68
imp 2848 2857
imp 2858 68
imp 2859 68
imp 2848 2860
imp 2861 68
imp 2540 68
imp 2862 2863
imp 2864 68
+ 140 2791
= 2790 2866
imp 2867 68
all 2868
imp 2869 68
imp 2870 68
all 2871
imp 2872 68
imp 2873 68
imp 2787 2874
imp 2875 68
imp 2876 68
all 2877
imp 2878 68
imp 2879 68
all 2880
imp 2881 68
+ 96 2791
= 2790 2883
imp 2884 68
all 2885
imp 2886 68
imp 2887 68
all 2888
imp 2889 68
imp 2890 68
imp 2787 2891
imp 2892 68
imp 2893 68
all 2894
imp 2895 68
imp 2896 68
all 2897
imp 2898 68
+ 17 2058
= 2833 2900
imp 2901 68
all 2902
imp 2903 68
imp 2904 68
all 2905
imp 2906 68
imp 2899 2907
imp 2882 2908
imp 2865 2909
imp 2844 2910
imp 2814 2911
imp 637 2912
imp 540 2913
imp 296 2914
all 2915
all 2916
* 2757 2123
* 2918 5
+ 17 2919
* 2918 1
+ 39 2921
= 2920 2922
imp 2923 68
all 2924
imp 2925 68
imp 2926 68
all 2927
imp 2928 68
imp 2929 68
imp 388 2930
imp 2931 68
imp 2932 68
all 2933
imp 2934 68
imp 2935 413
imp 413 2935
imp 2937 68
imp 2936 2938
imp 2939 68
all 2940
imp 2941 68
imp 301 2942
imp 2943 68
= 179 2055
imp 2945 68
all 2946
imp 2947 68
+ 184 2155
= 2949 2627
imp 2950 68
all 2951
imp 2952 68
imp 2953 68
all 2954
imp 2955 68
imp 2956 68
imp 2948 2957
imp 2958 68
imp 2959 68
imp 2948 2960
imp 2961 68
+ 81 2155
= 2963 2627
imp 2964 68
all 2965
imp 2966 68
imp 2967 68
all 2968
imp 2969 68
imp 2970 68
imp 2971 68
imp 2962 2972
imp 2973 68
= 7 2055
imp 2975 68
all 2976
imp 2977 68
+ 215 2155
= 2979 2627
imp 2980 68
all 2981
imp 2982 68
imp 2983 68
all 2984
imp 2985 68
imp 2986 68
imp 2978 2987
imp 2988 68
imp 2989 68
imp 2978 2990
imp 2991 68
imp 2635 68
imp 2992 2993
imp 2994 68
+ 140 2921
= 2920 2996
imp 2997 68
all 2998
imp 2999 68
imp 3000 68
all 3001
imp 3002 68
imp 3003 68
imp 388 3004
imp 3005 68
imp 3006 68
all 3007
imp 3008 68
imp 3009 68
all 3010
imp 3011 68
+ 96 2921
= 2920 3013
imp 3014 68
all 3015
imp 3016 68
imp 3017 68
all 3018
imp 3019 68
imp 3020 68
imp 388 3021
imp 3022 68
imp 3023 68
all 3024
imp 3025 68
imp 3026 68
all 3027
imp 3028 68
+ 17 2157
= 2963 3030
imp 3031 68
all 3032
imp 3033 68
imp 3034 68
all 3035
imp 3036 68
imp 3029 3037
imp 3012 3038
imp 2995 3039
imp 2974 3040
imp 2944 3041
imp 637 3042
imp 540 3043
imp 296 3044
all 3045
all 3046
all 3047
v n17
* 3049 390
* 3050 5
+ 17 3051
* 3050 1
+ 39 3053
= 3052 3054
imp 3055 68
all 3056
imp 3057 68
imp 3058 68
all 3059
imp 3060 68
imp 3061 68
imp 388 3062
imp 3063 68
imp 3064 68
all 3065
imp 3066 68
imp 3067 413
imp 413 3067
imp 3069 68
imp 3068 3070
imp 3071 68
all 3072
imp 3073 68
imp 301 3074
imp 3075 68
* 2024 140
= 179 3077
imp 3078 68
all 3079
imp 3080 68
* 2123 147
* 3082 5
+ 184 3083
* 3082 1
+ 39 3085
= 3084 3086
imp 3087 68
all 3088
imp 3089 68
imp 3090 68
all 3091
imp 3092 68
imp 3093 68
imp 3081 3094
imp 3095 68
imp 3096 68
imp 3081 3097
imp 3098 68
+ 81 3083
= 3100 3086
imp 3101 68
all 3102
imp 3103 68
imp 3104 68
all 3105
imp 3106 68
imp 3107 68
imp 3108 68
imp 3099 3109
imp 3110 68
= 7 3077
imp 3112 68
all 3113
imp 3114 68
+ 215 3083
= 3116 3086
imp 3117 68
all 3118
imp 3119 68
imp 3120 68
all 3121
imp 3122 68
imp 3123 68
imp 3115 3124
imp 3125 68
imp 3126 68
imp 3115 3127
imp 3128 68
+ 17 3083
= 3130 3086
imp 3131 68
all 3132
imp 3133 68
imp 3134 68
all 3135
imp 3136 68
imp 3137 68
imp 3138 68
imp 3129 3139
imp 3140 68
+ 140 3053
= 3052 3142
imp 3143 68
all 3144
imp 3145 68
imp 3146 68
all 3147
imp 3148 68
imp 3149 68
imp 388 3150
imp 3151 68
imp 3152 68
all 3153
imp 3154 68
imp 3155 68
all 3156
imp 3157 68
+ 96 3053
= 3052 3159
imp 3160 68
all 3161
imp 3162 68
imp 3163 68
all 3164
imp 3165 68
imp 3166 68
imp 388 3167
imp 3168 68
imp 3169 68
all 3170
imp 3171 68
imp 3172 68
all 3173
imp 3174 68
+ 17 3085
= 3100 3176
imp 3177 68
all 3178
imp 3179 68
imp 3180 68
all 3181
imp 3182 68
imp 3175 3183
imp 3158 3184
imp 3141 3185
imp 3111 3186
imp 3076 3187
imp 637 3188
imp 540 3189
imp 296 3190
all 3191
all 3192
all 3193
all 3194
spec 668 390 878
spec 3195 427 3196
spec 3048 147 3197
spec 2917 96 3198
spec 2756 5 3199
spec 2622 1 3200
mp 296 3201 878
mp 540 3202 878
mp 637 3203 878
mp 2531 3204 878
mp 1646 3205 878
mp 1667 3206 878
mp 2318 3207 878
mp 2418 3208 878
mp 1692 878 3209
intro 3210
mp 2419 2503 3211
mp 2080 878 3212
intro 3213
mp 2319 2411 3214
intro 3215
dne 3216
intro 3217
imp 1926 2512
imp 3219 68
imp 3220 68
all 3221
imp 3222 68
* 140 1
= 3224 5
imp 3225 68
all 3226
imp 3227 68
imp 3223 3228
imp 3228 3223
imp 3230 68
imp 3229 3231
imp 3232 68
all 3233
imp 3234 68
imp 1225 3235
imp 3236 68
imp 1979 2540
imp 3238 68
imp 3239 68
all 3240
imp 3241 68
imp 3242 2522
imp 2522 3242
imp 3244 68
imp 3243 3245
imp 3246 68
all 3247
imp 3248 68
imp 1229 3249
imp 3250 68
+ 361 1
= 3252 978
imp 3253 68
all 3254
imp 3255 68
* 140 140
+ 3257 1426
= 3258 1429
imp 3259 68
all 3260
imp 3261 68
imp 3262 68
all 3263
imp 3264 68
imp 3265 68
imp 3256 3266
imp 3267 68
imp 3268 68
imp 3256 3269
imp 3270 68
+ 140 1426
= 3272 1429
imp 3273 68
all 3274
imp 3275 68
imp 3276 68
all 3277
imp 3278 68
imp 3279 68
imp 3280 68
imp 3271 3281
imp 3282 68
imp 1979 2218
imp 3284 68
imp 3285 68
all 3286
imp 3287 68
imp 3288 68
all 3289
imp 3290 68
imp 2070 68
all 3292
imp 3293 68
imp 3294 68
all 3295
imp 3296 68
= 3272 2607
imp 3298 68
all 3299
imp 3300 68
imp 3301 68
all 3302
imp 3303 68
imp 3297 3304
imp 3291 3305
imp 2591 3306
imp 3283 3307
imp 3251 3308
imp 637 3309
imp 540 3310
imp 296 3311
imp 2054 2635
imp 3313 68
imp 3314 68
all 3315
imp 3316 68
imp 3317 2549
imp 2549 3317
imp 3319 68
imp 3318 3320
imp 3321 68
all 3322
imp 3323 68
imp 1470 3324
imp 3325 68
imp 2054 2714
imp 3327 68
imp 3328 68
all 3329
imp 3330 68
imp 3331 68
all 3332
imp 3333 68
imp 2054 2731
imp 3335 68
imp 3336 68
all 3337
imp 3338 68
imp 3339 68
all 3340
imp 3341 68
imp 3342 2747
imp 3334 3343
imp 2705 3344
imp 2684 3345
imp 3326 3346
imp 637 3347
imp 540 3348
imp 296 3349
all 3350
imp 2153 2800
imp 3352 68
imp 3353 68
all 3354
imp 3355 68
imp 3356 413
imp 413 3356
imp 3358 68
imp 3357 3359
imp 3360 68
all 3361
imp 3362 68
imp 301 3363
imp 3364 68
imp 2153 2874
imp 3366 68
imp 3367 68
all 3368
imp 3369 68
imp 3370 68
all 3371
imp 3372 68
imp 2153 2891
imp 3374 68
imp 3375 68
all 3376
imp 3377 68
imp 3378 68
all 3379
imp 3380 68
imp 3381 2907
imp 3373 3382
imp 2865 3383
imp 2844 3384
imp 3365 3385
imp 637 3386
imp 540 3387
imp 296 3388
all 3389
all 3390
spec 3048 140 3197
spec 3391 81 3392
spec 3351 17 3393
spec 3312 1 3394
mp 296 3395 878
mp 540 3396 878
mp 637 3397 878
mp 3237 3398 878
mp 1616 3399 878
mp 1667 3400 878
mp 2106 3401 878
mp 2309 3402 878
mp 1684 878 3403
intro 3404
mp 2310 3218 3405
intro 3406
spec 3312 5 3394
mp 296 3408 878
mp 540 3409 878
mp 637 3410 878
mp 3237 3411 878
mp 1616 3412 878
mp 1646 3413 878
mp 2106 3414 878
mp 2302 3415 878
mp 1675 878 3416
intro 3417
mp 2303 3407 3418
mp 2080 878 3419
intro 3420
mp 2107 2285 3421
intro 3422
dne 3423
mp 2080 878 3424
intro 3425
imp 1979 2360
imp 3427 68
imp 3428 68
all 3429
imp 3430 68
imp 3431 68
all 3432
imp 3433 68
imp 3297 2614
imp 3434 3435
imp 2591 3436
imp 2588 3437
imp 3251 3438
imp 637 3439
imp 540 3440
imp 296 3441
spec 3351 5 3393
spec 3442 1 3443
mp 296 3444 878
mp 540 3445 878
mp 637 3446 878
mp 3237 3447 878
mp 1646 3448 878
mp 1667 3449 878
mp 2302 3450 878
mp 2309 3451 878
mp 1692 878 3452
intro 3453
mp 2310 2503 3454
mp 2080 878 3455
intro 3456
mp 2303 2411 3457
intro 3458
dne 3459
intro 3460
imp 2054 2218
imp 3462 68
imp 3463 68
all 3464
imp 3465 68
imp 3466 68
all 3467
imp 3468 68
imp 2606 3304
imp 3469 3470
imp 2591 3471
imp 3283 3472
imp 2558 3473
imp 637 3474
imp 540 3475
imp 296 3476
spec 2756 17 3199
spec 3477 1 3478
mp 296 3479 878
mp 540 3480 878
mp 637 3481 878
mp 2531 3482 878
mp 1616 3483 878
mp 1667 3484 878
mp 2097 3485 878
mp 2418 3486 878
mp 1684 878 3487
intro 3488
mp 2419 3461 3489
intro 3490
spec 3477 5 3478
mp 296 3492 878
mp 540 3493 878
mp 637 3494 878
mp 2531 3495 878
mp 1616 3496 878
mp 1646 3497 878
mp 2097 3498 878
mp 2318 3499 878
mp 1675 878 3500
intro 3501
mp 2319 3491 3502
mp 2080 878 3503
intro 3504
mp 2098 3426 3505
intro 3506
dne 3507
intro 3508
mp 1693 878 878
intro 3510
intro 3511
mp 1695 878 3512
intro 3513
dne 3514
mp 1693 3509 3515
intro 3516
mp 1685 878 878
intro 3518
intro 3519
mp 1695 878 3520
intro 3521
dne 3522
mp 1685 3517 3523
intro 3524
mp 1696 878 878
intro 3526
intro 3527
mp 1698 878 3528
intro 3529
dne 3530
mp 1696 3525 3531
intro 3532
mp 1676 878 878
intro 3534
intro 3535
mp 1698 878 3536
intro 3537
dne 3538
mp 1676 3533 3539
intro 3540
mp 1699 878 878
intro 3542
intro 3543
mp 1701 878 3544
intro 3545
dne 3546
mp 1699 3541 3547
intro 3548
mp 1667 878 878
intro 3550
intro 3551
mp 1701 878 3552
intro 3553
dne 3554
mp 1667 3549 3555
intro 3556
mp 1702 878 878
intro 3558
intro 3559
mp 1704 878 3560
intro 3561
dne 3562
mp 1702 3557 3563
intro 3564
mp 1646 878 878
intro 3566
intro 3567
mp 1704 878 3568
intro 3569
dne 3570
mp 1646 3565 3571
intro 3572
mp 1705 878 878
intro 3574
intro 3575
mp 1707 878 3576
intro 3577
dne 3578
mp 1705 3573 3579
intro 3580
mp 1616 878 878
intro 3582
intro 3583
mp 1707 878 3584
intro 3585
dne 3586
mp 1616 3581 3587
intro 3588
mp 1708 3589 878
mp 2080 878 3590
intro 3591
gen 3592
mp 1710 878 3593
intro 3594
dne 3595
mp 2005 878 3596
intro 3597
gen 3598
mp 1713 878 3599
intro 3600
dne 3601
mp 1948 878 3602
intro 3603
gen 3604
mp 1716 1877 3605
intro 3606
dne 3607
mp 1586 878 3608
intro 3609
gen 3610
mp 1347 1543 3611
intro 3612
dne 3613
mp 1331 878 3614
intro 3615
gen 3616
mp 1154 1319 3617
intro 3618
dne 3619
intro 3620
intro 3621
intro 3622
intro 3623
intro 3624
intro 3625
intro 3626
gen 3627
gen 3628
gen 3629
gen 3630
mp 781 1130 3631
intro 3632
imp 1573 1192
imp 3634 68
imp 3635 68
all 3636
imp 3637 68
imp 3638 3228
imp 3228 3638
imp 3640 68
imp 3639 3641
imp 3642 68
all 3643
imp 3644 68
imp 1225 3645
imp 3646 68
= 139 428
imp 3648 68
all 3649
imp 3650 68
+ 146 716
= 3652 964
imp 3653 68
all 3654
imp 3655 68
imp 3656 68
all 3657
imp 3658 68
imp 3659 68
imp 3651 3660
imp 3661 68
imp 3662 68
imp 3651 3663
imp 3664 68
+ 96 716
= 3666 964
imp 3667 68
all 3668
imp 3669 68
imp 3670 68
all 3671
imp 3672 68
imp 3673 68
imp 3674 68
imp 3665 3675
imp 3676 68
imp 1138 68
imp 977 3678
imp 3679 68
+ 147 981
= 980 3681
imp 3682 68
all 3683
imp 3684 68
imp 3685 68
all 3686
imp 3687 68
imp 3688 68
imp 1573 3689
imp 3690 68
imp 3691 68
all 3692
imp 3693 68
imp 3694 68
all 3695
imp 3696 68
imp 1574 68
imp 3698 68
all 3699
imp 3700 68
imp 3701 68
all 3702
imp 3703 68
+ 17 718
= 3666 3705
imp 3706 68
all 3707
imp 3708 68
imp 3709 68
all 3710
imp 3711 68
imp 3704 3712
imp 3697 3713
imp 3680 3714
imp 3677 3715
imp 3647 3716
imp 1926 1437
imp 3718 68
imp 3719 68
all 3720
imp 3721 68
imp 3722 2522
imp 2522 3722
imp 3724 68
imp 3723 3725
imp 3726 68
all 3727
imp 3728 68
imp 1229 3729
imp 3730 68
= 179 715
imp 3732 68
all 3733
imp 3734 68
+ 184 392
= 3736 395
imp 3737 68
all 3738
imp 3739 68
imp 3740 68
all 3741
imp 3742 68
imp 3743 68
imp 3735 3744
imp 3745 68
imp 3746 68
imp 3735 3747
imp 3748 68
+ 81 392
= 3750 395
imp 3751 68
all 3752
imp 3753 68
imp 3754 68
all 3755
imp 3756 68
imp 3757 68
imp 3758 68
imp 3749 3759
imp 3760 68
imp 403 68
imp 1895 3762
imp 3763 68
+ 140 1428
= 1427 3765
imp 3766 68
all 3767
imp 3768 68
imp 3769 68
all 3770
imp 3771 68
imp 3772 68
imp 1926 3773
imp 3774 68
imp 3775 68
all 3776
imp 3777 68
imp 3778 68
all 3779
imp 3780 68
imp 1936 68
imp 3782 68
all 3783
imp 3784 68
imp 3785 68
all 3786
imp 3787 68
+ 17 394
= 3750 3789
imp 3790 68
all 3791
imp 3792 68
imp 3793 68
all 3794
imp 3795 68
imp 3788 3796
imp 3781 3797
imp 3764 3798
imp 3761 3799
imp 3731 3800
all 3801
imp 2517 413
imp 413 2517
imp 3804 68
imp 3803 3805
imp 3806 68
all 3807
imp 3808 68
imp 301 3809
imp 3810 68
imp 2418 1692
imp 2318 3812
imp 1667 3813
imp 1646 3814
imp 3811 3815
all 3816
all 3817
imp 388 2540
imp 3819 68
imp 3820 68
all 3821
imp 3822 68
imp 3823 413
imp 413 3823
imp 3825 68
imp 3824 3826
imp 3827 68
all 3828
imp 3829 68
imp 301 3830
imp 3831 68
= 179 978
imp 3833 68
all 3834
imp 3835 68
+ 184 1426
= 3837 1429
imp 3838 68
all 3839
imp 3840 68
imp 3841 68
all 3842
imp 3843 68
imp 3844 68
imp 3836 3845
imp 3846 68
imp 3847 68
imp 3836 3848
imp 3849 68
+ 81 1426
= 3851 1429
imp 3852 68
all 3853
imp 3854 68
imp 3855 68
all 3856
imp 3857 68
imp 3858 68
imp 3859 68
imp 3850 3860
imp 3861 68
imp 388 2453
imp 3863 68
imp 3864 68
all 3865
imp 3866 68
imp 3867 68
all 3868
imp 3869 68
imp 388 2067
imp 3871 68
imp 3872 68
all 3873
imp 3874 68
imp 3875 68
all 3876
imp 3877 68
= 3851 2607
imp 3879 68
all 3880
imp 3881 68
imp 3882 68
all 3883
imp 3884 68
imp 3878 3885
imp 3870 3886
imp 2591 3887
imp 3862 3888
imp 3832 3889
all 3890
all 3891
all 3892
* 2024 390
* 3894 5
+ 17 3895
* 3894 1
+ 39 3897
= 3896 3898
imp 3899 68
all 3900
imp 3901 68
imp 3902 68
all 3903
imp 3904 68
imp 3905 68
imp 388 3906
imp 3907 68
imp 3908 68
all 3909
imp 3910 68
imp 3911 413
imp 413 3911
imp 3913 68
imp 3912 3914
imp 3915 68
all 3916
imp 3917 68
imp 301 3918
imp 3919 68
= 179 1724
imp 3921 68
all 3922
imp 3923 68
* 1896 147
* 3925 5
+ 184 3926
* 3925 1
+ 39 3928
= 3927 3929
imp 3930 68
all 3931
imp 3932 68
imp 3933 68
all 3934
imp 3935 68
imp 3936 68
imp 3924 3937
imp 3938 68
imp 3939 68
imp 3924 3940
imp 3941 68
+ 81 3926
= 3943 3929
imp 3944 68
all 3945
imp 3946 68
imp 3947 68
all 3948
imp 3949 68
imp 3950 68
imp 3951 68
imp 3942 3952
imp 3953 68
= 7 1724
imp 3955 68
all 3956
imp 3957 68
+ 215 3926
= 3959 3929
imp 3960 68
all 3961
imp 3962 68
imp 3963 68
all 3964
imp 3965 68
imp 3966 68
imp 3958 3967
imp 3968 68
imp 3969 68
imp 3958 3970
imp 3971 68
+ 17 3926
= 3973 3929
imp 3974 68
all 3975
imp 3976 68
imp 3977 68
all 3978
imp 3979 68
imp 3980 68
imp 3981 68
imp 3972 3982
imp 3983 68
+ 140 3897
= 3896 3985
imp 3986 68
all 3987
imp 3988 68
imp 3989 68
all 3990
imp 3991 68
imp 3992 68
imp 388 3993
imp 3994 68
imp 3995 68
all 3996
imp 3997 68
imp 3998 68
all 3999
imp 4000 68
+ 96 3897
= 3896 4002
imp 4003 68
all 4004
imp 4005 68
imp 4006 68
all 4007
imp 4008 68
imp 4009 68
imp 388 4010
imp 4011 68
imp 4012 68
all 4013
imp 4014 68
imp 4015 68
all 4016
imp 4017 68
+ 17 3928
= 3943 4019
imp 4020 68
all 4021
imp 4022 68
imp 4023 68
all 4024
imp 4025 68
imp 4018 4026
imp 4001 4027
imp 3984 4028
imp 3954 4029
imp 3920 4030
all 4031
all 4032
all 4033
all 4034
spec 539 140 878
spec 4035 96 4036
spec 3893 81 4037
spec 3818 17 4038
spec 3802 5 4039
spec 3717 1 4040
intro 4041
intro 4042
intro 4043
gen 4044
gen 4045
gen 4046
gen 4047
gen 4048
gen 4049
mp 669 3633 4050
intro 4051
= 139 803
imp 4053 68
all 4054
imp 4055 68
+ 146 826
= 4057 829
imp 4058 68
all 4059
imp 4060 68
imp 4061 68
all 4062
imp 4063 68
imp 4064 68
imp 4056 4065
imp 4066 68
imp 4067 68
imp 4056 4068
imp 4069 68
+ 96 826
= 4071 829
imp 4072 68
all 4073
imp 4074 68
imp 4075 68
all 4076
imp 4077 68
imp 4078 68
imp 4079 68
imp 4070 4080
imp 4081 68
= 179 803
imp 4083 68
all 4084
imp 4085 68
+ 184 826
= 4087 829
imp 4088 68
all 4089
imp 4090 68
imp 4091 68
all 4092
imp 4093 68
imp 4094 68
imp 4086 4095
imp 4096 68
imp 4097 68
imp 4086 4098
imp 4099 68
+ 81 826
= 4101 829
imp 4102 68
all 4103
imp 4104 68
imp 4105 68
all 4106
imp 4107 68
imp 4108 68
imp 4109 68
imp 4100 4110
imp 4111 68
+ 17 826
= 4113 829
imp 4114 68
all 4115
imp 4116 68
imp 4117 68
all 4118
imp 4119 68
imp 4120 68
imp 4121 68
imp 842 4122
imp 4123 68
+ 81 828
= 4071 4125
imp 4126 68
all 4127
imp 4128 68
imp 4129 68
all 4130
imp 4131 68
imp 4132 68
+ 17 828
= 4071 4134
imp 4135 68
all 4136
imp 4137 68
imp 4138 68
all 4139
imp 4140 68
imp 4141 68
= 4101 4134
imp 4143 68
all 4144
imp 4145 68
imp 4146 68
all 4147
imp 4148 68
imp 4149 68
imp 4150 68
imp 4142 4151
imp 4152 68
imp 4153 68
imp 4133 4154
imp 4155 68
imp 4156 68
imp 4124 4157
imp 4158 68
imp 4159 68
imp 4112 4160
imp 4161 68
imp 4162 68
imp 4082 4163
imp 4164 68
imp 4165 68
all 4166
imp 4167 68
imp 4168 68
all 4169
imp 4170 68
imp 4171 68
all 4172
imp 4173 68
imp 793 4174
imp 125 4175
imp 677 4176
spec 295 5 878
spec 4177 1 4178
intro 4179
intro 4180
intro 4181
gen 4182
gen 4183
mp 660 4052 4184
intro 4185
* 39 39
+ 4187 1
= 4188 54
imp 4189 68
all 4190
imp 4191 68
= 297 4187
imp 4193 68
all 4194
imp 4195 68
= 4188 5
imp 4197 68
all 4198
imp 4199 68
imp 4200 569
imp 4196 4201
spec 1255 4187 1256
spec 4202 44 4203
= 39 4187
= 39 1
imp 4206 569
spec 79 39 878
spec 4207 4187 4208
= 1 4187
spec 41 39 878
refl 4187
law 4212
subst 4210 4187 39 4211 4213
mp 4205 4209 4214
mp 4196 4204 4215
= 4188 104
imp 4217 68
all 4218
imp 4219 68
imp 569 4220
imp 301 4221
* 39 17
+ 4223 1
= 4224 550
imp 4225 68
all 4226
imp 4227 68
imp 77 4228
imp 1225 4229
all 4230
= 4224 104
imp 4232 68
all 4233
imp 4234 68
imp 77 4235
imp 301 4236
all 4237
all 4238
spec 113 39 878
spec 4239 5 4240
spec 4231 39 4241
spec 4222 1 4242
mp 647 4243 878
mp 569 4244 878
mp 4192 4216 4245
intro 4246
intro 4247
gen 4248
gen 4249
mp 655 4186 4250
intro 4251
= 139 96
imp 4253 68
all 4254
imp 4255 68
= 7 96
imp 4257 68
all 4258
imp 4259 68
+ 102 1230
+ 39 3224
= 4261 4262
imp 4263 68
all 4264
imp 4265 68
imp 4266 68
all 4267
imp 4268 68
imp 4269 68
imp 4260 4270
imp 4271 68
imp 4272 68
imp 4256 4273
imp 4274 68
* 390 5
+ 17 4276
+ 39 2641
= 4277 4278
imp 4279 68
all 4280
imp 4281 68
imp 4282 68
all 4283
imp 4284 68
imp 4285 68
imp 388 4286
imp 4287 68
imp 4288 68
all 4289
imp 4290 68
imp 4291 620
imp 620 4291
imp 4293 68
imp 4292 4294
imp 4295 68
all 4296
imp 4297 68
imp 569 4298
imp 4299 68
imp 4300 68
all 4301
imp 4302 68
imp 4275 4303
imp 1225 4304
= 179 140
imp 4306 68
all 4307
imp 4308 68
= 7 140
imp 4310 68
all 4311
imp 4312 68
+ 549 1471
+ 39 2518
= 4314 4315
imp 4316 68
all 4317
imp 4318 68
imp 4319 68
all 4320
imp 4321 68
imp 4322 68
imp 4313 4323
imp 4324 68
imp 4325 68
imp 4309 4326
imp 4327 68
* 389 5
+ 17 4329
* 389 1
+ 39 4331
= 4330 4332
imp 4333 68
all 4334
imp 4335 68
imp 4336 68
all 4337
imp 4338 68
imp 4339 68
imp 599 4340
imp 4341 68
imp 4342 68
all 4343
imp 4344 68
imp 4345 620
imp 620 4345
imp 4347 68
imp 4346 4348
imp 4349 68
all 4350
imp 4351 68
imp 569 4352
imp 4353 68
imp 4354 68
all 4355
imp 4356 68
imp 4328 4357
imp 1229 4358
all 4359
spec 636 17 878
spec 4360 5 4361
spec 4305 1 4362
intro 4363
intro 4364
intro 4365
gen 4366
gen 4367
gen 4368
mp 643 4252 4369
intro 4370
+ 794 1
= 4372 102
imp 4373 68
all 4374
imp 4375 68
+ 803 1
= 4377 794
imp 4378 68
all 4379
imp 4380 68
* 5 81
+ 4382 409
+ 794 4383
= 4384 102
spec 4379 4383 878
* 17 96
+ 4387 49
+ 803 4388
= 4389 1528
+ 140 5
= 1 140
+ 147 17
= 1 4393
refl 4391
law 4395
subst 4394 4391 96 878 4396
refl 96
law 4398
subst 4392 96 4391 4397 4399
* 4393 5
+ 4387 4401
+ 803 4402
* 4393 1
= 4403 4404
= 1 81
+ 96 5
= 1 4407
refl 82
law 4409
subst 4408 82 17 878 4410
refl 17
law 4412
subst 4406 17 82 4411 4413
= 4403 1
* 1 140
* 81 140
+ 4382 4417
+ 4416 4418
+ 49 4419
* 4391 82
* 4393 4407
= 1 4422
= 4422 1
+ 5 140
+ 1 81
* 4425 4426
+ 17 147
+ 5 96
* 4428 4429
= 4430 1
+ 49 4382
+ 4416 4417
+ 4432 4433
+ 1526 4387
* 5 147
* 96 147
+ 4436 4437
+ 4435 4438
= 4439 1
+ 4382 4433
+ 49 4441
+ 4387 4438
+ 1526 4443
+ 1526 1
= 4444 4445
+ 4436 1
+ 4387 4447
+ 4387 1
+ 4436 4449
= 4448 4450
+ 4417 8
+ 4417 1
+ 5 4453
= 4452 4454
all 4455
spec 34 4382 878
spec 4456 4416 4457
spec 4451 4417 4458
refl 4442
law 4460
subst 4446 4441 4419 4459 4461
+ 4435 1
+ 1526 4449
= 4463 4464
* 17 81
+ 4466 5
+ 4467 1
+ 4466 8
= 4468 4469
all 4470
spec 23 49 878
spec 4471 4382 4472
spec 4465 4433 4473
subst 4440 4442 4420 4462 4474
* 5 4426
* 140 4426
+ 4476 4477
* 17 4429
* 147 4429
+ 4479 4480
= 4481 1
+ 4432 4477
+ 4435 4480
= 4484 4463
= 4480 1
+ 3224 794
+ 1471 803
= 4488 1
+ 4416 794
+ 4436 803
= 4491 4447
* 1 147
= 2518 4493
spec 51 140 878
spec 4494 81 4495
refl 4490
law 4497
subst 4492 794 4417 4496 4498
+ 1 803
= 4488 4500
spec 4494 1 4495
refl 4487
law 4503
subst 4501 3224 4416 4502 4504
subst 4489 4490 4433 4499 4505
* 147 8
+ 1471 2518
= 4507 4508
* 427 8
+ 600 602
= 4510 4511
all 4512
spec 59 140 878
spec 4513 1 4514
spec 4509 81 4515
subst 4486 4487 4433 4506 4516
refl 4483
law 4518
subst 4485 4477 4433 4517 4519
+ 1 4480
= 4481 4521
= 4479 1
+ 44 4382
+ 54 4387
+ 1 4387
= 4525 4526
* 1 17
= 55 4528
spec 51 5 878
spec 4529 1 4530
refl 4524
law 4532
subst 4527 44 49 4531 4533
* 81 8
+ 104 1527
= 4535 4536
all 4537
spec 59 5 878
spec 4538 1 4539
spec 57 81 4540
subst 4523 4524 4432 4534 4541
refl 4478
law 4543
subst 4522 4476 4432 4542 4544
subst 4482 4483 4434 4520 4545
* 4428 1
+ 55 2518
= 4547 4548
+ 81 5
* 4550 1
+ 1527 44
= 4551 4552
all 4553
spec 65 5 878
spec 4554 140 4555
spec 4549 4426 4556
subst 4431 4478 4434 4546 4557
subst 4431 4434 4420 4475 4558
* 4425 82
* 4428 4407
= 4561 4547
+ 1 96
= 97 4563
spec 15 81 878
spec 4564 1 4565
refl 4560
law 4567
subst 4562 82 4426 4566 4568
* 1 4407
= 4422 4570
+ 147 1
+ 1 147
= 4572 4573
spec 15 140 878
spec 4574 5 4575
refl 4421
law 4577
subst 4571 4391 4425 4576 4578
subst 4424 4560 4427 4569 4579
subst 4424 4427 4420 4559 4580
subst 4423 4421 4420 4581 4578
+ 4416 4382
+ 49 4583
+ 4417 4584
+ 4436 4387
+ 1526 4586
+ 4437 4587
= 4588 1
+ 4417 4583
+ 49 4590
+ 4437 4586
+ 1526 4592
= 4593 4445
= 4592 1
+ 4417 4382
+ 4416 4596
+ 4437 4387
+ 4436 4598
= 4599 4447
+ 4437 1
+ 1 4437
= 4601 4602
spec 15 4417 878
spec 4603 4382 4604
refl 4597
law 4606
subst 4600 4596 4418 4605 4607
+ 4437 4447
+ 4436 4601
= 4609 4610
* 140 427
+ 4612 8
+ 4612 1
+ 5 4614
= 4613 4615
all 4616
spec 34 4417 878
spec 4617 4416 4618
spec 4611 4382 4619
subst 4595 4597 4419 4608 4620
refl 4591
law 4622
subst 4594 4590 4419 4621 4623
+ 4437 4445
+ 1526 4601
= 4625 4626
spec 4617 49 4618
spec 4627 4583 4628
subst 4589 4591 4420 4624 4629
* 4391 1
+ 4382 4631
+ 4417 4632
+ 4437 4402
= 4634 4601
= 4402 1
+ 49 4416
+ 4382 4637
+ 1526 4436
+ 4387 4639
= 4640 1
+ 4382 4416
+ 49 4642
+ 4387 4436
+ 1526 4644
= 4645 4445
= 4449 4526
spec 15 4382 878
spec 4647 4416 4648
refl 4643
law 4650
subst 4646 4642 4583 4649 4651
+ 4387 4445
= 4653 4464
spec 4456 49 4457
spec 4654 4416 4655
subst 4641 4643 4584 4652 4656
= 4402 4449
= 4401 1
* 4425 1
* 4428 5
= 4661 1
+ 44 3224
+ 54 1471
= 4664 1
+ 49 3224
+ 1526 1471
= 4667 4445
refl 4666
law 4669
subst 4668 3224 4416 4502 4670
+ 1 1471
= 4664 4672
refl 4663
law 4674
subst 4673 44 49 4531 4675
subst 4665 4666 4637 4671 4676
spec 4549 1 4556
subst 4662 4663 4637 4677 4678
= 4401 49
refl 4631
law 4681
subst 4680 4391 4425 4576 4682
subst 4659 4660 4637 4679 4683
refl 4632
law 4685
subst 4658 4631 4637 4684 4686
subst 4636 4638 4584 4657 4687
refl 4633
law 4689
subst 4635 4632 4584 4688 4690
+ 1 4402
= 4403 4692
+ 794 4632
refl 4694
law 4695
subst 4693 794 4417 4496 4696
subst 4415 4633 4585 4691 4697
subst 4415 4585 4420 4630 4698
subst 4415 4420 4421 4582 4699
subst 4405 82 17 4414 4700
subst 4390 4391 96 4400 4701
mp 4385 4386 4702
intro 4703
mp 4381 878 4704
intro 4705
gen 4706
mp 85 878 4707
intro 4708
dne 4709
mp 4376 878 4710
intro 4711
gen 4712
mp 100 878 4713
intro 4714
dne 4715
intro 4716
intro 4717
gen 4718
gen 4719
gen 4720
gen 4721
mp 114 4371 4722
intro 4723
= 97 17
imp 4725 68
all 4726
imp 4727 68
+ 140 1
= 4729 81
imp 4730 68
all 4731
imp 4732 68
+ 96 8
= 4734 17
spec 4731 8 878
+ 140 18
= 4737 1
= 4737 13
= 1 96
+ 140 17
= 1 4741
refl 4407
law 4743
subst 4742 4407 81 878 4744
refl 81
law 4746
subst 4740 81 4407 4745 4747
+ 1 4429
+ 4407 1
+ 4741 5
= 1 4751
= 4751 1
+ 4429 1
+ 17 140
+ 4755 5
= 4756 1
+ 5 4563
+ 81 8
+ 5 82
= 4759 4760
all 4761
spec 34 5 878
spec 4762 1 4763
spec 32 96 4764
+ 5 97
+ 17 4391
= 4767 25
+ 1 140
= 4729 4769
spec 15 96 878
spec 4770 1 4771
refl 4766
law 4773
subst 4768 97 4563 4772 4774
+ 4755 1
+ 17 4729
= 4776 4777
+ 4550 1
= 4779 4759
all 4780
spec 23 5 878
spec 4781 96 4782
spec 4778 1 4783
subst 4757 4766 4758 4775 4784
subst 4757 4758 4749 4765 4785
= 4751 13
spec 4770 5 4771
refl 4750
law 4789
subst 4787 4407 4429 4788 4790
subst 4753 4754 4749 4786 4791
subst 4752 4750 4749 4792 4790
+ 96 13
+ 5 17
+ 140 4795
= 4796 1
+ 1 4407
+ 5 4741
= 4799 8
refl 4798
law 4801
subst 4800 4407 4429 4788 4802
+ 140 8
+ 5 4729
= 4804 4805
+ 147 8
+ 5 4572
= 4807 4808
all 4809
spec 34 96 878
spec 4810 1 4811
spec 4806 5 4812
subst 4797 4798 4749 4803 4813
= 4737 4729
+ 1 17
= 25 4816
spec 15 5 878
spec 4817 1 4818
refl 4734
law 4820
subst 4815 8 13 4819 4821
subst 4738 4794 4749 4814 4822
subst 4738 4749 4750 4793 4823
subst 4739 4407 81 4748 4824
subst 4738 82 17 4414 4825
mp 4735 4736 4826
intro 4827
mp 4733 878 4828
intro 4829
gen 4830
mp 85 878 4831
intro 4832
dne 4833
mp 4728 878 4834
intro 4835
gen 4836
mp 85 878 4837
intro 4838
dne 4839
intro 4840
intro 4841
gen 4842
gen 4843
gen 4844
mp 95 4724 4845
intro 4846
+ 5 0
= 4848 1
spec 75 0 878
+ 17 0
= 4851 1
add0 5
law 4853
subst 4852 5 1 878 4854
mp 4849 4850 4855
intro 4856
intro 4857
gen 4858
gen 4859
mp 80 4847 4860
intro 4861
+ 1 39
= 4863 1267
spec 69 39 878
+ 5 39
= 4866 1
= 1 6
= 6 1
spec 15 1 878
spec 14 39 4870
= 1 4866
+ 1 0
s 4873
s 4848
= 4875 1267
add0 1
law 4877
refl 4874
law 4879
subst 4876 4873 1 4878 4880
addS 1 0
law 4882
subst 4867 4874 1267 4881 4883
refl 4863
law 4885
subst 4872 4863 1267 4884 4886
subst 4869 4863 297 4871 4887
refl 1267
law 4889
subst 4868 1267 297 4888 4890
subst 4867 297 1267 4891 4871
mp 4864 4865 4892
intro 4893
gen 4894
mp 72 4862 4895
intro 4896
+ 81 17
* 4898 5
= 4899 1
* 1 18
* 5 4898
= 4902 1
+ 4528 49
+ 4382 1526
= 4905 1
+ 55 49
+ 104 1526
+ 104 1
= 4908 4909
spec 51 1 878
spec 50 5 4911
refl 4907
law 4913
subst 4910 49 44 4912 4914
+ 1 1526
= 4905 4916
spec 50 17 4911
refl 4904
law 4919
subst 4917 4528 55 4918 4920
subst 4906 4907 62 4915 4921
* 5 82
+ 4382 44
= 4923 4924
spec 59 1 878
spec 58 17 4926
spec 4925 5 4927
subst 4903 4904 62 4922 4928
* 4898 1
* 1 4898
= 4930 4931
spec 51 18 878
spec 4932 1 4933
subst 4900 4901 62 4929 4934
gen 4935
gen 4936
gen 4937
mp 66 4897 4938
intro 4939
+ 5 1267
* 17 4941
* 17 1267
+ 54 4943
= 4942 4944
imp 57 4945
all 4946
* 5 4873
* 5 0
+ 44 4949
= 4948 4950
ind 57
* 17 4848
= 4953 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 4957 4958
* 17 0
= 1 4960
mul0 5
law 4962
refl 4949
law 4964
subst 4961 4949 0 4963 4965
refl 4956
law 4967
subst 4959 0 4949 4966 4968
= 1 4957
add0 44
law 4971
subst 4970 4956 44 4972 4968
subst 4955 4956 4950 4969 4973
= 4953 55
refl 4948
law 4976
subst 4975 4873 1 4878 4977
subst 4954 44 4950 4974 4978
mp 4951 4952 4979
+ 17 6
* 81 4981
= 4982 1
* 17 9
s 18
* 81 4985
= 4986 1
+ 53 17
* 81 18
+ 4989 81
= 4990 1
+ 56 17
+ 549 104
+ 4993 81
= 4994 1
+ 55 17
+ 54 4996
+ 104 81
+ 549 4998
+ 549 1
= 4999 5000
* 81 6
= 1 5002
mulS 17 1
law 5004
refl 4943
law 5006
subst 5003 4943 4996 5005 5007
refl 4997
law 5009
subst 5001 4996 4943 5008 5010
+ 4993 1
+ 549 4909
= 5012 5013
+ 689 5
+ 5015 1
+ 689 8
= 5016 5017
all 5018
spec 23 54 878
spec 5019 55 5020
spec 5014 17 5021
subst 4995 4997 4944 5011 5022
= 4990 4426
refl 4988
law 5025
subst 5024 53 56 878 5026
subst 4991 4992 4944 5023 5027
mulS 17 8
law 5029
subst 4987 4988 4944 5028 5030
= 4982 1527
addS 5 1
law 5033
refl 4942
law 5035
subst 5032 4941 9 5034 5036
subst 4983 4984 4944 5031 5037
intro 5038
gen 5039
mp 4947 4980 5040
gen 5041
gen 5042
mp 60 4940 5043
intro 5044
* 5 1267
* 1267 5
= 5046 5047
imp 50 5048
all 5049
* 1 0
= 5051 36
ind 50
= 4949 1
* 0 5
= 1 5055
spec 37 1 878
refl 36
law 5058
subst 5056 36 0 5057 5059
mul0 1
law 5061
subst 5054 0 36 5060 5062
mp 5052 5053 5063
* 17 6
= 5065 1
+ 44 5
+ 54 17
= 5068 1
+ 49 5
* 6 17
= 1 5071
spec 47 1 878
spec 46 5 5073
refl 5047
law 5075
subst 5072 5047 5070 5074 5076
= 5068 4816
refl 5067
law 5079
subst 5078 44 49 878 5080
subst 5069 5070 5047 5077 5081
mulS 5 1
law 5083
subst 5066 5067 5047 5082 5084
intro 5085
gen 5086
mp 5050 5064 5087
gen 5088
mp 52 5045 5089
intro 5090
* 6 1267
+ 5046 1267
= 5092 5093
imp 46 5094
all 5095
* 1267 0
+ 5051 0
= 5097 5098
ind 46
* 6 0
= 5101 1
= 0 1
+ 4949 0
= 1 5104
add0 5051
law 5106
refl 5098
law 5108
subst 5105 5098 5051 5107 5109
= 1 4949
refl 5051
law 5112
subst 5111 5051 0 5062 5113
subst 5103 5051 5098 5110 5114
mul0 1267
law 5116
subst 5102 0 5098 5115 5117
mp 5099 5100 5118
* 178 6
= 5120 1
+ 43 6
* 178 5
+ 5123 178
= 5124 1
+ 45 6
+ 54 5
+ 5127 178
= 5128 1
+ 45 5
s 5130
+ 5127 17
s 5132
= 5133 1
+ 5067 1
s 5135
+ 5068 5
s 5137
= 5138 1
+ 5067 1267
+ 5068 6
+ 1 6
= 5141 5142
= 1 5065
refl 5046
law 5145
subst 5144 5046 5067 5084 5146
refl 5140
law 5148
subst 5143 5067 5046 5147 5149
= 1 5141
addS 5067 1
law 5152
subst 5151 5140 5136 5153 5149
subst 5139 5140 5093 5150 5154
= 5133 1267
+ 5127 1
+ 4958 5
= 5157 5158
+ 549 5
+ 5160 1
+ 5000 5
= 5161 5162
all 5163
spec 29 44 878
spec 5164 1 5165
spec 5159 5 5166
refl 5131
law 5168
subst 5156 5130 5135 5167 5169
subst 5134 5136 5093 5155 5170
addS 45 5
law 5172
subst 5129 5131 5093 5171 5173
+ 1 178
= 5124 5175
refl 5122
law 5177
subst 5176 43 45 878 5178
subst 5125 5126 5093 5174 5179
mulS 6 1
law 5181
subst 5121 5122 5093 5180 5182
intro 5183
gen 5184
mp 5096 5119 5185
gen 5186
mp 48 5091 5187
intro 5188
* 39 1267
= 5190 1267
imp 41 5191
all 5192
* 39 0
= 5194 0
ind 41
mul0 39
law 5197
mp 5195 5196 5198
* 39 6
= 5200 1
+ 40 39
+ 303 39
= 5203 1
+ 40 0
s 5205
+ 303 0
s 5207
= 5208 1
s 40
= 304 1267
refl 5210
law 5212
subst 5211 40 1 878 5213
= 5208 1267
add0 40
law 5216
refl 5206
law 5218
subst 5215 5205 40 5217 5219
subst 5209 5210 1267 5214 5220
addS 40 0
law 5222
subst 5204 5206 1267 5221 5223
mulS 39 1
law 5225
subst 5201 5202 1267 5224 5226
intro 5227
gen 5228
mp 5193 5199 5229
mp 42 5189 5230
intro 5231
* 0 1267
= 5233 0
imp 37 5234
all 5235
* 0 0
= 5237 0
ind 37
mul0 0
law 5240
mp 5238 5239 5241
* 0 6
= 5243 1
+ 36 0
+ 5055 0
= 5246 1
add0 36
law 5248
subst 5247 36 0 878 5249
mulS 0 1
law 5251
subst 5244 5245 0 5250 5252
intro 5253
gen 5254
mp 5236 5242 5255
mp 38 5232 5256
intro 5257
+ 81 18
= 5259 1
+ 4898 5
= 5261 1
+ 4795 1
+ 17 81
+ 5264 1
+ 17 82
= 5265 5266
spec 4781 17 4782
spec 5267 1 5268
= 5261 13
= 82 4426
spec 15 17 878
spec 5271 5 5272
refl 19
law 5274
subst 5270 18 4795 5273 5275
subst 5262 5263 31 5269 5276
= 1 5261
+ 4898 1
+ 81 25
= 5279 5280
= 4750 4734
all 5282
spec 23 17 878
spec 5283 5 5284
spec 5281 1 5285
subst 5278 19 20 5286 5275
subst 5260 19 31 5277 5287
gen 5288
gen 5289
gen 5290
mp 35 5258 5291
intro 5292
+ 17 13
+ 4550 17
= 1 5295
spec 5283 1 5284
spec 4780 5 5297
refl 26
law 5299
subst 5296 26 5294 5298 5300
= 5259 82
refl 20
law 5303
subst 5302 8 13 4819 5304
subst 5260 5294 26 5301 5305
subst 5262 20 26 5306 5286
gen 5307
gen 5308
gen 5309
mp 30 5293 5310
intro 5311
+ 18 1267
+ 17 4941
= 5313 5314
imp 21 5315
all 5316
+ 8 0
+ 5 4873
= 5318 5319
ind 21
+ 18 0
= 5322 1
= 18 25
= 1 4848
refl 4873
law 5326
subst 5325 4873 1 4878 5327
refl 8
law 5329
subst 5324 1 4873 5328 5330
add0 8
law 5332
subst 5323 8 5319 5331 5333
mp 5320 5321 5334
+ 4898 6
= 5336 1
s 19
s 5261
= 5339 1
s 20
s 5259
= 5342 1
+ 17 9
+ 81 4985
= 5345 82
= 1 4981
refl 4941
law 5348
subst 5347 4941 9 5034 5349
refl 5344
law 5351
subst 5346 9 4941 5350 5352
= 1 5345
addS 17 8
law 5355
subst 5354 5344 5341 5356 5352
subst 5343 5344 5314 5353 5357
= 5339 1267
refl 5338
law 5360
subst 5359 19 20 878 5361
subst 5340 5341 5314 5358 5362
addS 18 1
law 5364
subst 5337 5338 5314 5363 5365
intro 5366
gen 5367
mp 5317 5335 5368
gen 5369
gen 5370
mp 24 5312 5371
intro 5372
+ 1267 5
= 4941 5374
imp 14 5375
all 5376
= 4873 2
ind 14
+ 0 5
= 1 5380
spec 3 1 878
refl 2
law 5383
subst 5381 2 1 5382 5384
subst 4849 1 2 5385 4878
mp 5378 5379 5386
= 4981 1
= 4985 1
s 13
+ 6 17
= 1 5391
spec 11 1 878
spec 10 5 5393
refl 5374
law 5395
subst 5392 5374 5390 5394 5396
= 4985 1267
refl 9
law 5399
subst 5398 8 13 878 5400
subst 5389 5390 5374 5397 5401
subst 5388 9 5374 5402 5034
intro 5403
gen 5404
mp 5377 5387 5405
gen 5406
mp 16 5373 5407
intro 5408
+ 6 1267
s 4941
= 5410 5411
imp 10 5412
all 5413
+ 1267 0
= 5415 4874
ind 10
+ 6 0
= 5418 1
= 6 1267
subst 5420 1 4873 5328 4890
add0 1267
law 5422
subst 5419 1267 4874 5421 5423
mp 5416 5417 5424
+ 178 6
= 5426 1
s 7
+ 178 5
s 5429
= 5430 1
s 9
s 4985
= 5433 1267
refl 5432
law 5435
subst 5434 9 4941 5350 5436
= 5430 1267
refl 5428
law 5439
subst 5438 7 9 878 5440
subst 5431 5432 5411 5437 5441
addS 6 1
law 5443
subst 5427 5428 5411 5442 5444
intro 5445
gen 5446
mp 5414 5425 5447
gen 5448
mp 12 5409 5449
intro 5450
+ 0 1267
= 5452 1267
imp 3 5453
all 5454
+ 0 0
= 5456 0
ind 3
add0 0
law 5459
mp 5457 5458 5460
+ 0 6
= 5462 1
s 2
s 5380
= 5465 1267
refl 5464
law 5467
subst 5466 2 1 878 5468
addS 0 1
law 5470
subst 5463 5464 1267 5469 5471
intro 5472
gen 5473
mp 5455 5461 5474
mp 4 5451 5475"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n2 * n2) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n3) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → False)) → False) → ((((((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + ((n0 * n1) * n5)) = (n3 + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + ((n0 * n1) * n5)) = (n4 + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + ((n0 * n1) * n5)) = (n4 + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n3 * n7) = n6) → False)) → False)) → ((((∀ n7 : Nat, (((n3 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (n0 * n1)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (n0 * n1)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n4 * n4) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n0 * n1)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n0 * n1)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n5 * n5) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = (n4 + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = (n5 + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((n0 * n1) * n6)) = (n5 + ((n0 * n1) * n7))) → False)) → False) → False)) → False)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False)))))) → (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 * n1)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n2 * n2) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n2 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))) → False)) ∧ ((((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n3) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))) → False)) ∧ ((((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))) → False)) ∧ (((∃ n5 : Nat, (∃ n6 : Nat, ((n2 + ((n0 * n1) * n5)) = (n3 + ((n0 * n1) * n6))))) → False) ∧ (((∃ n5 : Nat, (∃ n6 : Nat, ((n2 + ((n0 * n1) * n5)) = (n4 + ((n0 * n1) * n6))))) → False) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + ((n0 * n1) * n5)) = (n4 + ((n0 * n1) * n6))))) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ (∀ n6 : Nat, (((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))))))) → (∃ n7 : Nat, ((n3 * n7) = n6))) ∧ ((∃ n7 : Nat, ((n3 * n7) = n6)) → (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))))))))))) → ((((∃ n6 : Nat, (((Nat.succ n4) + n6) = (n0 * n1))) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (n0 * n1))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((n4 * n4) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))) → False)) → ((((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n0 * n1))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n0 * n1))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((n5 * n5) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))) → False)) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = (n4 + ((n0 * n1) * n9)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = (n5 + ((n0 * n1) * n9)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((n0 * n1) * n6)) = (n5 + ((n0 * n1) * n7)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((n3 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 * n1))) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 * n1))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n3) + ((n0 * n1) * n4)) = ((Nat.succ 0) + ((n0 * n1) * n5))))))) → (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))) → False)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n3)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n3))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + ((n0 * n1) * n7)) = (n4 + ((n0 * n1) * n8))))))) → False)))))))))))))))) :=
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
