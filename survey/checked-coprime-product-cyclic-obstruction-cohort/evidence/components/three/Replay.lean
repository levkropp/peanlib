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
all 191"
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
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
imp 188 123
all 253
all 254
= 25 69
imp 256 89
all 257
imp 258 89
imp 250 259
all 260
all 261
= 70 5
imp 263 89
all 264
imp 265 89
imp 207 123
imp 266 267
all 268
all 269
imp 231 89
all 271
imp 272 89
imp 273 206
all 274
* 127 1
= 276 17
imp 277 89
all 278
imp 279 89
= 276 18
imp 281 89
all 282
imp 283 89
= 276 5
imp 285 89
all 286
imp 287 89
imp 284 288
imp 280 289
all 290
all 291
all 292
imp 284 280
imp 288 294
all 295
all 296
all 297
+ 17 163
+ 0 276
= 299 300
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 266
all 308
all 309
+ 17 142
v n5
* 312 5
+ 311 313
+ 17 127
* 312 1
+ 315 316
= 314 317
imp 318 89
all 319
imp 320 89
imp 321 89
all 322
imp 323 89
+ 142 313
+ 127 316
= 325 326
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 324 333
all 334
all 335
all 336
all 337
* 142 5
+ 127 339
* 142 1
+ 17 341
= 340 342
imp 343 89
all 344
imp 345 89
imp 346 89
all 347
imp 348 89
+ 17 339
+ 127 341
= 350 351
imp 352 89
all 353
imp 354 89
imp 355 89
all 356
imp 357 89
imp 349 358
all 359
all 360
all 361
imp 333 324
all 363
all 364
all 365
all 366
imp 266 307
all 368
all 369
+ 127 17
+ 371 341
= 340 372
imp 373 89
all 374
imp 375 89
imp 376 89
all 377
imp 378 89
imp 379 288
imp 288 379
imp 381 89
imp 380 382
imp 383 89
all 384
all 385
all 386
+ 315 1
= 388 5
imp 389 89
all 390
imp 391 89
imp 201 392
imp 349 393
all 394
all 395
all 396
= 7 17
imp 398 89
all 399
imp 400 89
imp 215 401
all 402
all 403
+ 5 127
= 184 405
imp 406 89
all 407
imp 408 89
imp 409 123
imp 349 410
all 411
all 412
all 413
= 184 127
imp 415 89
all 416
imp 417 89
= 7 127
imp 419 89
all 420
imp 421 89
imp 422 119
imp 418 423
imp 349 424
all 425
all 426
all 427
= 59 127
imp 429 89
all 430
imp 431 89
= 59 17
imp 433 89
all 434
imp 435 89
= 1 51
imp 436 437
imp 432 438
all 439
imp 432 437
imp 436 441
all 442
imp 440 443
all 444
all 445
= 48 5
imp 447 89
all 448
imp 449 89
imp 450 206
all 451
imp 436 119
imp 266 453
all 454
all 455
= 70 142
imp 457 89
all 458
imp 459 89
= 70 127
imp 461 89
all 462
imp 463 89
= 59 312
imp 465 89
all 466
imp 467 89
= 59 142
imp 469 89
all 470
imp 471 89
imp 472 432
imp 468 473
all 474
imp 475 89
imp 464 476
imp 477 89
imp 478 89
imp 460 479
imp 480 89
imp 472 436
imp 468 482
all 483
imp 484 89
imp 432 485
imp 486 89
imp 487 89
imp 472 488
imp 489 89
imp 490 119
imp 481 491
all 492
all 493
all 494
all 495
imp 436 436
imp 102 497
all 498
imp 499 89
imp 92 500
imp 501 89
imp 502 89
imp 102 503
imp 504 89
all 505
= 246 6
imp 507 89
all 508
imp 509 89
all 510
s 127
= 7 512
imp 513 89
all 514
imp 515 89
* 512 1
+ 517 5
= 518 17
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
imp 525 89
all 526
imp 527 89
all 528
all 529
+ 69 1
= 531 127
imp 532 89
imp 422 533
imp 534 89
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 250 541
all 542
all 543
= 17 0
= 1 127
imp 545 546
= 246 127
imp 548 89
all 549
imp 550 89
+ 276 5
= 552 142
imp 553 89
all 554
imp 555 89
imp 556 89
imp 422 557
imp 558 89
imp 551 559
imp 560 89
imp 547 561
imp 562 89
imp 535 563
all 564
all 565
all 566
all 567
= 5 0
= 1 17
imp 569 570
= 246 17
imp 572 89
all 573
imp 574 89
+ 70 5
= 576 127
imp 577 89
all 578
imp 579 89
imp 580 89
imp 401 581
imp 582 89
imp 575 583
imp 584 89
imp 571 585
imp 586 89
imp 587 89
all 588
imp 589 89
all 590
all 591
+ 127 313
+ 17 316
= 593 594
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
= 325 594
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 601 608
imp 333 609
all 610
all 611
all 612
all 613
= 341 127
imp 615 89
all 616
imp 617 89
imp 349 601
imp 618 619
all 620
all 621
all 622
all 623
imp 468 436
imp 472 625
all 626
imp 627 89
imp 472 628
imp 629 89
imp 630 89
imp 432 631
imp 632 89
imp 432 625
all 634
imp 635 89
imp 472 636
imp 637 89
imp 638 89
imp 436 639
imp 640 89
imp 633 641
imp 333 642
all 643
all 644
all 645
all 646
imp 545 569
= 7 142
imp 649 89
all 650
imp 651 89
* 127 17
+ 653 1
= 654 142
imp 655 89
imp 652 656
imp 657 89
imp 658 89
all 659
imp 660 89
imp 551 661
imp 662 89
imp 648 663
imp 664 89
imp 535 665
all 666
all 667
all 668
all 669
imp 569 206
imp 575 538
imp 672 89
imp 671 673
imp 674 89
imp 675 89
all 676
imp 677 89
all 678
all 679
s 142
+ 681 1
s 312
= 682 683
imp 684 89
all 685
imp 686 89
* 681 5
+ 688 127
= 689 312
* 681 1
+ 691 17
= 692 312
imp 693 219
imp 690 694
imp 687 695
all 696
all 697
all 698
all 699
all 700
all 701
+ 512 1
= 703 312
imp 704 89
all 705
imp 706 89
* 142 127
+ 708 17
= 709 312
imp 710 89
imp 707 711
imp 712 89
= 7 312
imp 714 89
all 715
imp 716 89
+ 339 1
= 718 312
imp 719 89
imp 717 720
imp 721 89
= 127 5
= 17 1
imp 724 89
imp 723 725
imp 726 89
imp 722 727
imp 713 728
all 729
all 730
all 731
all 732
all 733
all 734
imp 563 535
imp 665 736
imp 551 737
all 738
all 739
all 740
all 741
imp 563 532
imp 665 743
all 744
all 745
all 746
all 747
+ 142 276
= 299 749
imp 750 89
all 751
imp 752 89
imp 753 89
all 754
imp 755 89
imp 587 756
all 757
all 758
all 759
imp 432 436
imp 472 761
all 762
imp 763 89
imp 436 764
imp 765 89
imp 766 89
imp 432 767
imp 768 89
imp 432 482
all 770
imp 771 89
imp 432 772
imp 773 89
imp 774 89
imp 436 775
imp 776 89
imp 769 777
all 778
all 779
all 780
v n8
* 782 312
+ 783 142
v n7
= 784 785
* 782 17
+ 708 787
* 782 1
+ 339 789
v n6
+ 790 791
= 788 792
+ 17 313
* 782 794
* 785 127
+ 795 796
* 312 127
+ 1 798
* 782 799
* 785 5
+ 800 801
+ 802 791
= 797 803
imp 793 804
imp 786 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
all 814
= 128 142
imp 816 89
all 817
imp 818 89
* 791 127
* 312 17
+ 820 821
* 791 5
+ 823 316
+ 824 142
= 822 825
imp 826 89
all 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 832 89
all 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 769 838
imp 819 839
all 840
all 841
all 842
all 843
all 839
all 845
all 846
+ 821 339
= 848 351
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 575 858
imp 769 859
all 860
all 861
all 862
* 17 142
+ 864 313
* 17 127
+ 866 316
= 865 867
imp 868 89
all 869
imp 870 89
imp 871 89
all 872
imp 873 89
imp 333 874
all 875
all 876
all 877
all 878
+ 161 313
+ 653 316
= 880 881
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 333 888
all 889
all 890
all 891
all 892
* 791 17
+ 894 313
= 895 326
imp 896 89
all 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 902 89
imp 652 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 551 908
imp 266 909
imp 481 910
all 911
all 912
all 913
all 914
imp 119 266
all 916
all 917
= 55 17
imp 919 89
all 920
imp 921 89
= 59 51
imp 923 89
all 924
imp 925 89
imp 436 926
imp 432 927
all 928
imp 929 89
imp 97 930
imp 931 89
imp 932 89
imp 922 933
imp 934 89
imp 440 935
all 936
all 937
= 246 69
imp 939 89
all 940
imp 941 89
imp 250 942
imp 575 943
all 944
all 945
+ 148 313
+ 371 316
= 947 948
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 333 955
all 956
all 957
all 958
all 959
+ 312 823
* 791 1
+ 142 962
= 961 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
+ 127 823
+ 17 962
= 971 972
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
+ 312 127
+ 980 823
+ 148 962
= 981 982
imp 983 89
all 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 979 989
imp 970 990
all 991
all 992
all 993
all 994
all 995
= 246 142
imp 997 89
all 998
imp 999 89
imp 472 437
imp 468 1001
all 1002
* 312 142
= 7 1004
imp 1005 89
all 1006
imp 1007 89
+ 17 823
= 1009 963
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
= 794 326
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1016 1024
imp 1025 89
imp 1026 89
imp 1008 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1003 1032
imp 551 1033
imp 1000 1034
all 1035
all 1036
all 1037
all 1038
= 341 5
imp 1040 89
all 1041
imp 1042 89
imp 333 1043
imp 1043 333
imp 1045 89
imp 1044 1046
imp 1047 89
imp 120 1048
all 1049
all 1050
all 1051
all 1052
= 127 0
= 5 17
imp 1054 1055
= 184 142
imp 1057 89
all 1058
imp 1059 89
+ 341 17
= 1061 127
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1000 1068
imp 1069 89
imp 1056 1070
imp 1071 89
imp 641 490
imp 1072 1073
all 1074
all 1075
all 1076
all 1077
= 25 127
imp 1079 89
all 1080
imp 1081 89
imp 769 89
all 1083
imp 1084 89
imp 1082 1085
all 1086
all 1087
all 1088
all 1085
all 1090
imp 266 288
imp 280 1092
all 1093
all 1094
all 1095
* 653 1
= 1097 163
imp 1098 89
all 1099
imp 1100 89
imp 266 1101
all 1102
all 1103
all 1104
imp 545 89
imp 1101 266
imp 1106 1107
all 1108
all 1109
all 1110
= 276 312
imp 1112 89
all 1113
imp 1114 89
= 276 142
imp 1116 89
all 1117
imp 1118 89
= 59 791
imp 1120 89
all 1121
imp 1122 89
imp 468 472
imp 1123 1124
all 1125
imp 1126 89
imp 1119 1127
imp 1128 89
imp 1129 89
imp 1115 1130
imp 1131 89
* 17 312
= 59 1133
imp 1134 89
all 1135
imp 1136 89
= 59 864
imp 1138 89
all 1139
imp 1140 89
= 59 866
imp 1142 89
all 1143
imp 1144 89
imp 1141 1145
imp 1137 1146
imp 1132 1147
all 1148
all 1149
all 1150
all 1151
all 1152
= 276 69
imp 1154 89
all 1155
imp 1156 89
imp 280 1157
all 1158
all 1159
all 1160
= 59 653
imp 1162 89
all 1163
imp 1164 89
imp 1165 432
imp 432 1165
imp 1167 89
imp 1166 1168
imp 1169 89
imp 443 1170
all 1171
all 1172
all 1173
imp 472 441
all 1175
= 1097 5
imp 1177 89
all 1178
imp 1179 89
imp 266 1180
imp 288 1181
imp 1176 1182
all 1183
all 1184
all 1185
* 1004 5
+ 127 1187
* 1004 1
+ 17 1189
= 1188 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 349 1197
imp 601 1198
imp 1003 1199
all 1200
all 1201
all 1202
all 1203
+ 798 823
+ 161 962
= 1205 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 979 1213
imp 970 1214
all 1215
all 1216
all 1217
all 1218
all 1219
* 17 17
* 183 5
+ 1221 1222
* 183 1
+ 51 1224
= 1223 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 250 1232
all 1233
+ 17 276
= 299 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
all 1242
all 1243
+ 127 801
* 785 1
+ 312 1246
= 1245 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
+ 17 801
+ 142 1246
= 1255 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
+ 312 801
= 1264 1256
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
* 785 791
* 1273 5
+ 127 1274
* 1273 1
+ 17 1276
= 1275 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1272 1285
imp 1263 1286
imp 1254 1287
all 1288
all 1289
all 1290
all 1291
all 1292
all 1293
+ 312 962
= 971 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 970 89
imp 1303 1285
imp 1016 1304
imp 1302 1305
all 1306
all 1307
all 1308
all 1309
all 1310
all 1311
s 51
s 1313
+ 1314 1
= 1315 17
imp 1316 89
all 1317
imp 1318 89
= 1315 5
imp 1320 89
all 1321
imp 1322 89
= 703 1004
imp 1324 89
all 1325
imp 1326 89
* 142 142
* 791 312
* 1329 5
+ 1328 1330
* 1329 1
+ 51 1332
= 1331 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1327 1341
imp 1342 89
imp 1343 89
imp 1327 1344
imp 1345 89
+ 142 1330
= 1347 1333
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1355 89
imp 1346 1356
imp 1357 89
= 184 1004
imp 1359 89
all 1360
imp 1361 89
* 127 127
+ 1363 1330
= 1364 1333
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1362 1372
imp 1373 89
imp 1374 89
imp 1362 1375
imp 1376 89
+ 127 1330
= 1378 1333
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1386 89
imp 1377 1387
imp 1388 89
+ 1221 1330
= 1390 1333
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1008 1398
imp 1399 89
imp 1400 89
imp 1008 1401
imp 1402 89
+ 17 1330
= 1404 1333
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1412 89
imp 1403 1413
imp 1414 89
+ 127 1332
= 1347 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
+ 17 1332
= 1347 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
= 1378 1425
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1441 89
imp 1433 1442
imp 1443 89
imp 1444 89
imp 1424 1445
imp 1446 89
imp 1447 89
imp 1415 1448
imp 1449 89
imp 1450 89
imp 1389 1451
imp 1452 89
imp 1453 89
imp 1358 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 440 1465
imp 1323 1466
imp 1319 1467
all 1468
all 1469
hyp
intro 1471
= 17 208
imp 1473 89
all 1474
spec 251 5 1471
+ 1313 1
= 1477 17
imp 1478 89
all 1479
imp 1480 89
= 246 1313
imp 1482 89
all 1483
imp 1484 89
= 1477 5
imp 1486 89
all 1487
imp 1488 89
imp 1489 250
imp 1485 1490
imp 123 250
imp 575 1492
all 1493
spec 140 51 1471
spec 1494 1313 1495
spec 1491 5 1496
+ 51 51
= 1498 1313
spec 1483 51 1471
= 1 1313
= 1 1498
= 1498 1
+ 51 0
s 1504
= 1505 208
add0 51
law 1507
refl 1505
law 1509
subst 1506 1504 51 1508 1510
addS 51 0
law 1512
subst 1503 1505 1313 1511 1513
refl 1498
law 1515
subst 1502 1498 1313 1514 1516
refl 1313
law 1518
subst 1501 1313 1498 1517 1519
mp 1499 1500 1520
intro 1521
mp 1485 1497 1522
= 1477 1314
imp 1524 89
all 1525
imp 1526 89
imp 1323 1489
imp 1527 1528
imp 123 1489
imp 1481 1530
all 1531
spec 140 1313 1471
spec 1532 1314 1533
spec 1529 5 1534
spec 117 1313 1471
mp 1527 1535 1536
mp 1319 1537 1471
mp 1481 1523 1538
mp 575 1476 1539
= 703 1329
imp 1541 89
all 1542
imp 1543 89
+ 1328 1274
+ 51 1276
= 1545 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1544 1554
imp 1555 89
imp 1556 89
imp 1544 1557
imp 1558 89
+ 142 1274
= 1560 1546
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1568 89
imp 1559 1569
imp 1570 89
= 184 1329
imp 1572 89
all 1573
imp 1574 89
+ 1363 1274
= 1576 1546
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1575 1584
imp 1585 89
imp 1586 89
imp 1575 1587
imp 1588 89
= 1275 1546
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1597 89
imp 1589 1598
imp 1599 89
= 7 1329
imp 1601 89
all 1602
imp 1603 89
+ 1221 1274
= 1605 1546
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1604 1613
imp 1614 89
imp 1615 89
imp 1604 1616
imp 1617 89
+ 17 1274
= 1619 1546
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1627 89
imp 1618 1628
imp 1629 89
+ 127 1276
= 1560 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
= 1560 1277
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1285 89
imp 1647 1648
imp 1649 89
imp 1650 89
imp 1639 1651
imp 1652 89
imp 1653 89
imp 1630 1654
imp 1655 89
imp 1656 89
imp 1600 1657
imp 1658 89
imp 1659 89
imp 1571 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
= 703 1273
imp 1672 89
all 1673
imp 1674 89
* 782 785
* 1676 5
+ 1328 1677
* 1676 1
+ 51 1679
= 1678 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1675 1688
imp 1689 89
imp 1690 89
imp 1675 1691
imp 1692 89
+ 142 1677
= 1694 1680
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1702 89
imp 1693 1703
imp 1704 89
= 184 1273
imp 1706 89
all 1707
imp 1708 89
+ 1363 1677
= 1710 1680
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1709 1718
imp 1719 89
imp 1720 89
imp 1709 1721
imp 1722 89
+ 127 1677
= 1724 1680
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1732 89
imp 1723 1733
imp 1734 89
= 7 1273
imp 1736 89
all 1737
imp 1738 89
+ 1221 1677
= 1740 1680
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1739 1748
imp 1749 89
imp 1750 89
imp 1739 1751
imp 1752 89
+ 17 1677
= 1754 1680
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1762 89
imp 1753 1763
imp 1764 89
+ 127 1679
= 1694 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
+ 17 1679
= 1694 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
= 1724 1775
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1791 89
imp 1783 1792
imp 1793 89
imp 1794 89
imp 1774 1795
imp 1796 89
imp 1797 89
imp 1765 1798
imp 1799 89
imp 1800 89
imp 1735 1801
imp 1802 89
imp 1803 89
imp 1705 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
+ 51 316
= 593 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
+ 51 313
= 1825 326
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
+ 51 341
= 350 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
+ 51 339
= 1843 342
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
= 794 1816
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1016 1859
imp 1860 89
imp 1861 89
imp 1008 1862
imp 1863 89
imp 1864 89
all 1865
= 246 312
imp 1867 89
all 1868
imp 1869 89
imp 468 437
imp 1123 1871
all 1872
= 1255 1247
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
+ 127 962
= 1009 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1880 1889
imp 1890 89
imp 1891 89
imp 1604 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1873 1897
imp 1000 1898
imp 1870 1899
= 246 791
imp 1901 89
all 1902
imp 1903 89
= 59 785
imp 1905 89
all 1906
imp 1907 89
imp 1123 437
imp 1908 1909
all 1910
* 782 5
+ 17 1912
+ 142 789
= 1913 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
+ 127 1246
= 1255 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1921 1930
imp 1931 89
imp 1932 89
imp 1739 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1911 1938
imp 1870 1939
imp 1904 1940
all 1941
= 246 785
imp 1943 89
all 1944
imp 1945 89
= 59 782
imp 1947 89
all 1948
imp 1949 89
imp 1950 1001
all 1951
* 782 142
= 7 1953
imp 1954 89
all 1955
imp 1956 89
v n9
* 1958 5
+ 17 1959
* 1958 1
+ 142 1961
= 1960 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 1024
imp 1970 89
imp 1971 89
imp 1957 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1952 1977
imp 551 1978
imp 1946 1979
all 1980
all 1981
spec 1038 127 1471
spec 1982 17 1983
spec 1942 5 1984
spec 1900 51 1985
= 1477 142
imp 1987 89
all 1988
imp 1989 89
spec 1491 127 1496
mp 1485 1991 1522
= 1315 142
imp 1993 89
all 1994
imp 1995 89
spec 1529 127 1534
mp 1527 1997 1536
mp 1996 1998 1471
mp 1990 1992 1999
mp 1000 1986 2000
= 1477 127
imp 2002 89
all 2003
imp 2004 89
spec 1491 17 1496
mp 1485 2006 1522
= 1315 127
imp 2008 89
all 2009
imp 2010 89
spec 1529 17 1534
mp 1527 2012 1536
mp 2011 2013 1471
mp 2005 2007 2014
mp 551 2001 2015
mp 1003 2016 1471
= 703 1676
imp 2018 89
all 2019
imp 2020 89
* 1958 782
* 2022 5
+ 1328 2023
* 2022 1
+ 51 2025
= 2024 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2021 2034
imp 2035 89
imp 2036 89
imp 2021 2037
imp 2038 89
+ 142 2023
= 2040 2026
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2048 89
imp 2039 2049
imp 2050 89
= 184 1676
imp 2052 89
all 2053
imp 2054 89
+ 1363 2023
= 2056 2026
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2055 2064
imp 2065 89
imp 2066 89
imp 2055 2067
imp 2068 89
+ 127 2023
= 2070 2026
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2078 89
imp 2069 2079
imp 2080 89
= 7 1676
imp 2082 89
all 2083
imp 2084 89
+ 1221 2023
= 2086 2026
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2085 2094
imp 2095 89
imp 2096 89
imp 2085 2097
imp 2098 89
+ 17 2023
= 2100 2026
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2108 89
imp 2099 2109
imp 2110 89
+ 127 2025
= 2040 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
+ 17 2025
= 2040 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
= 2070 2121
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2137 89
imp 2129 2138
imp 2139 89
imp 2140 89
imp 2120 2141
imp 2142 89
imp 2143 89
imp 2111 2144
imp 2145 89
imp 2146 89
imp 2081 2147
imp 2148 89
imp 2149 89
imp 2051 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
+ 51 1246
= 1255 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 1016 89
imp 2169 2170
imp 2171 89
imp 2172 89
imp 1604 2173
imp 2174 89
imp 2175 89
all 2176
+ 51 789
= 1913 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 1930
imp 2186 89
imp 2187 89
imp 1739 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 1911 2193
imp 1870 2194
imp 1904 2195
imp 1908 437
imp 1950 2197
all 2198
+ 127 789
= 1913 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 1969 2208
imp 2209 89
imp 2210 89
imp 2085 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2199 2216
imp 1904 2217
imp 1946 2218
all 2219
= 246 782
imp 2221 89
all 2222
imp 2223 89
= 59 1958
imp 2225 89
all 2226
imp 2227 89
imp 2228 1001
all 2229
* 1958 142
= 7 2231
imp 2232 89
all 2233
imp 2234 89
v n10
* 2236 5
+ 17 2237
* 2236 1
+ 142 2239
= 2238 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 1024
imp 2248 89
imp 2249 89
imp 2235 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2230 2255
imp 551 2256
imp 2224 2257
all 2258
all 2259
spec 1038 142 1471
spec 2260 127 2261
spec 2220 51 2262
spec 2196 5 2263
= 1477 312
imp 2265 89
all 2266
imp 2267 89
spec 1491 142 1496
mp 1485 2269 1522
= 1315 312
imp 2271 89
all 2272
imp 2273 89
spec 1529 142 1534
mp 1527 2275 1536
mp 2274 2276 1471
mp 2268 2270 2277
mp 1870 2264 2278
mp 1000 2279 2000
mp 1873 2280 1471
= 703 2022
imp 2282 89
all 2283
imp 2284 89
* 2236 1958
* 2286 5
+ 1328 2287
* 2286 1
+ 51 2289
= 2288 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2285 2298
imp 2299 89
imp 2300 89
imp 2285 2301
imp 2302 89
+ 142 2287
= 2304 2290
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2312 89
imp 2303 2313
imp 2314 89
= 184 2022
imp 2316 89
all 2317
imp 2318 89
+ 1363 2287
= 2320 2290
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2319 2328
imp 2329 89
imp 2330 89
imp 2319 2331
imp 2332 89
+ 127 2287
= 2334 2290
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2342 89
imp 2333 2343
imp 2344 89
= 7 2022
imp 2346 89
all 2347
imp 2348 89
+ 1221 2287
= 2350 2290
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2349 2358
imp 2359 89
imp 2360 89
imp 2349 2361
imp 2362 89
+ 17 2287
= 2364 2290
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2372 89
imp 2363 2373
imp 2374 89
+ 127 2289
= 2304 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
+ 17 2289
= 2304 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
= 2334 2385
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2401 89
imp 2393 2402
imp 2403 89
imp 2404 89
imp 2384 2405
imp 2406 89
imp 2407 89
imp 2375 2408
imp 2409 89
imp 2410 89
imp 2345 2411
imp 2412 89
imp 2413 89
imp 2315 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
+ 791 789
= 1913 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 1880 89
imp 2433 2434
imp 2435 89
imp 2436 89
imp 1739 2437
imp 2438 89
imp 2439 89
all 2440
+ 785 1961
= 1960 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 2208
imp 2450 89
imp 2451 89
imp 2085 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2199 2457
imp 1904 2458
imp 1946 2459
imp 1950 437
imp 2228 2461
all 2462
+ 127 1961
= 1960 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2247 2472
imp 2473 89
imp 2474 89
imp 2349 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2463 2480
imp 1946 2481
imp 2224 2482
all 2483
= 246 1958
imp 2485 89
all 2486
imp 2487 89
= 59 2236
imp 2489 89
all 2490
imp 2491 89
imp 2492 1001
all 2493
* 2236 142
= 7 2495
imp 2496 89
all 2497
imp 2498 89
v n11
* 2500 5
+ 17 2501
* 2500 1
+ 142 2503
= 2502 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 1024
imp 2512 89
imp 2513 89
imp 2499 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2494 2519
imp 551 2520
imp 2488 2521
all 2522
all 2523
spec 1038 312 1471
spec 2524 142 2525
spec 2484 127 2526
spec 2460 17 2527
= 1477 791
imp 2529 89
all 2530
imp 2531 89
spec 1491 312 1496
mp 1485 2533 1522
= 1315 791
imp 2535 89
all 2536
imp 2537 89
spec 1529 312 1534
mp 1527 2539 1536
mp 2538 2540 1471
mp 2532 2534 2541
mp 1904 2528 2542
mp 1870 2543 2278
mp 1911 2544 1471
= 703 2286
imp 2546 89
all 2547
imp 2548 89
* 2500 2236
* 2550 5
+ 1328 2551
* 2550 1
+ 51 2553
= 2552 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2549 2562
imp 2563 89
imp 2564 89
imp 2549 2565
imp 2566 89
+ 142 2551
= 2568 2554
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2576 89
imp 2567 2577
imp 2578 89
= 184 2286
imp 2580 89
all 2581
imp 2582 89
+ 1363 2551
= 2584 2554
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2583 2592
imp 2593 89
imp 2594 89
imp 2583 2595
imp 2596 89
+ 127 2551
= 2598 2554
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2606 89
imp 2597 2607
imp 2608 89
= 7 2286
imp 2610 89
all 2611
imp 2612 89
+ 1221 2551
= 2614 2554
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2613 2622
imp 2623 89
imp 2624 89
imp 2613 2625
imp 2626 89
+ 17 2551
= 2628 2554
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2636 89
imp 2627 2637
imp 2638 89
+ 127 2553
= 2568 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
+ 17 2553
= 2568 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
= 2598 2649
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2665 89
imp 2657 2666
imp 2667 89
imp 2668 89
imp 2648 2669
imp 2670 89
imp 2671 89
imp 2639 2672
imp 2673 89
imp 2674 89
imp 2609 2675
imp 2676 89
imp 2677 89
imp 2579 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
+ 683 1
= 2690 2022
imp 2691 89
all 2692
imp 2693 89
* 791 791
+ 2695 2287
= 2696 2290
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2694 2704
imp 2705 89
imp 2706 89
imp 2694 2707
imp 2708 89
+ 791 2287
= 2710 2290
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2718 89
imp 2709 2719
imp 2720 89
= 2710 2376
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
= 2710 2385
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2737 2402
imp 2738 89
imp 2739 89
imp 2729 2740
imp 2741 89
imp 2742 89
imp 2375 2743
imp 2744 89
imp 2745 89
imp 2345 2746
imp 2747 89
imp 2748 89
imp 2721 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
spec 2687 17 1471
= 682 1676
imp 2759 89
all 2760
imp 2761 89
* 312 312
+ 2763 2023
= 2764 2026
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2762 2772
imp 2773 89
imp 2774 89
imp 2762 2775
imp 2776 89
+ 312 2023
= 2778 2026
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2786 89
imp 2777 2787
imp 2788 89
+ 142 2025
= 2778 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
= 2778 2121
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2129 89
imp 2806 2807
imp 2808 89
imp 2809 89
imp 2798 2810
imp 2811 89
imp 2812 89
imp 2111 2813
imp 2814 89
imp 2815 89
imp 2051 2816
imp 2817 89
imp 2818 89
imp 2789 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
spec 2755 5 1471
spec 2822 1 1471
mp 1675 1471 1471
+ 1328 801
= 2828 2162
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
+ 1328 1912
= 2836 2178
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
+ 2763 1959
+ 17 1961
= 2844 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
+ 2763 1912
+ 17 789
= 2853 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
= 2764 2121
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2861 2868
imp 2852 2869
imp 2463 2870
imp 2228 437
imp 2492 2872
all 2873
+ 127 2237
+ 17 2239
= 2875 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
+ 127 1959
= 2884 2845
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 2400
imp 2883 2892
imp 2874 2893
all 2894
= 59 2500
imp 2896 89
all 2897
imp 2898 89
imp 2899 1001
all 2900
+ 127 2501
+ 17 2503
= 2902 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
* 2500 142
* 2911 5
+ 127 2912
* 2911 1
+ 17 2914
= 2913 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 349 2922
imp 2910 2923
imp 2901 2924
all 2925
all 2926
spec 1203 791 1471
spec 2927 312 2928
spec 2895 1221 2929
spec 2871 51 2930
mp 2199 2931 1471
+ 2695 1912
= 2933 2178
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
+ 2695 789
= 2836 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
* 785 785
+ 2949 1961
= 2844 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
+ 2949 1959
= 2958 2845
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 2852
imp 2957 2966
+ 2695 2237
+ 127 2239
= 2968 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
= 2968 2876
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2883 2983
imp 2976 2984
all 2985
+ 142 2501
+ 127 2503
= 2987 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
= 2987 2903
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 2910 3002
imp 2995 3003
all 3004
all 3005
spec 613 791 1471
spec 3006 1221 3007
spec 2986 1328 3008
spec 2967 51 3009
+ 142 1912
= 3011 2426
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
+ 312 1959
= 3019 2442
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
= 3019 2845
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
* 785 17
+ 3034 1961
= 2844 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3033 3042
imp 3026 3043
+ 791 2237
+ 782 2239
= 3045 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
+ 820 2237
+ 787 2239
= 3054 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 2883 3062
imp 3053 3063
all 3064
+ 785 2501
= 3066 2504
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
+ 796 2501
+ 161 2503
= 3074 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 2910 3082
imp 3073 3083
all 3084
all 3085
v n12
* 3087 5
+ 312 3088
* 3087 1
+ 142 3090
= 3089 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
+ 127 3088
+ 17 3090
= 3099 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
+ 798 3088
+ 161 3090
= 3108 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3107 3116
imp 3098 3117
all 3118
all 3119
all 3120
spec 1219 791 1471
spec 3121 17 3122
spec 3086 142 3123
spec 3065 17 3124
spec 3044 142 3125
mp 3018 3126 1471
mp 3018 3127 1471
mp 2948 3010 3128
+ 2949 69
+ 51 70
= 3130 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
= 1 785
refl 791
law 3140
subst 3139 791 681 1471 3141
spec 1233 142 1471
= 246 51
imp 3144 89
all 3145
imp 3146 89
imp 250 250
imp 3147 3148
spec 1494 51 1495
spec 3149 142 3150
spec 510 0 1471
mp 3147 3151 3152
spec 117 51 1471
mp 1485 2269 3154
mp 2268 3155 1471
mp 1870 3153 3156
mp 1870 3143 3157
subst 3138 681 791 3142 3158
mp 2940 3129 3159
mp 2843 2932 3160
* 51 51
+ 3162 801
= 3163 2162
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
+ 3162 1246
= 2828 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
+ 3162 789
= 2853 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
+ 3162 1912
= 3187 2854
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 2861
imp 3186 3195
+ 2695 1959
= 3197 2464
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
= 3197 2845
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 2891 3211
imp 3204 3212
all 3213
+ 142 2237
= 3215 2969
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
= 3215 2876
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 2883 3229
imp 3222 3230
all 3231
all 3232
spec 613 312 1471
spec 3233 1221 3234
spec 3214 3162 3235
spec 3196 51 3236
+ 142 801
= 3238 2162
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
+ 312 1912
= 3246 2178
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
= 3246 2854
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
* 51 17
+ 3261 789
= 2853 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3260 3269
imp 3253 3270
+ 791 1959
+ 51 1961
= 3272 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
+ 820 1959
+ 3261 1961
= 3281 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 2891 3289
imp 3280 3290
all 3291
+ 785 2237
= 3293 2240
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
+ 796 2237
+ 161 2239
= 3301 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 2883 3309
imp 3300 3310
all 3311
all 3312
+ 312 2501
= 3314 2504
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
+ 798 2501
= 3322 3075
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 2910 3329
imp 3321 3330
all 3331
all 3332
all 3333
spec 1219 312 1471
spec 3334 17 3335
spec 3313 51 3336
spec 3292 17 3337
spec 3271 51 3338
mp 3245 3339 1471
mp 3245 3340 1471
mp 3178 3237 3341
refl 51
law 3343
= 1 3162
spec 56 51 1471
refl 3162
law 3347
subst 3345 3162 51 3346 3348
= 1913 2854
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
spec 1243 312 1471
spec 3356 51 3357
subst 2185 51 3162 3349 3358
subst 3194 51 51 3344 3359
mp 3170 3342 3360
mp 2835 3161 3361
mp 1687 2827 3362
intro 3363
mp 1690 2827 3364
intro 3365
mp 1693 1471 3366
+ 791 1912
= 3368 2178
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
+ 51 1912
= 3377 2178
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
= 1960 3273
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
+ 785 1959
= 3392 3273
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3400 2806
imp 3391 3401
imp 3026 3402
= 2875 3046
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
+ 51 2239
= 2238 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
+ 782 2237
= 3419 3411
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3427 2401
imp 3418 3428
imp 3410 3429
all 3430
+ 1958 2503
= 2902 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
+ 1958 2501
= 3440 2504
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3448 2665
imp 2511 3449
imp 3439 3450
all 3451
all 3452
+ 312 3090
= 3099 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
+ 17 3088
= 3462 3091
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3098 89
* 3087 2500
* 3471 5
+ 127 3472
* 3471 1
+ 17 3474
= 3473 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3470 3483
imp 3469 3484
imp 3461 3485
all 3486
all 3487
all 3488
v n13
* 3490 5
+ 127 3491
* 3490 1
+ 312 3493
= 3492 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
+ 17 3491
+ 142 3493
= 3502 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
+ 312 3491
= 3511 3503
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
* 3490 791
* 3520 5
+ 127 3521
* 3520 1
+ 17 3523
= 3522 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3519 3532
imp 3510 3533
imp 3501 3534
all 3535
all 3536
all 3537
all 3538
spec 1293 791 1471
spec 3539 312 3540
spec 3489 142 3541
spec 3453 51 3542
spec 3431 17 3543
spec 3403 51 3544
mp 3018 3545 1471
= 1960 2845
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
spec 1243 791 1471
spec 3553 51 3554
mp 3384 3546 3555
mp 3376 3556 1471
mp 1702 3367 3557
intro 3558
mp 1705 1471 3559
mp 1709 1471 1471
+ 1363 801
= 3562 2162
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
+ 1363 1912
= 3570 2178
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
+ 1328 1959
= 3578 2845
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
= 2836 2854
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
= 2024 2121
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3592 3599
imp 3585 3600
imp 2463 3601
* 5 5
spec 2895 3603 2929
spec 3602 51 3604
mp 2199 3605 1471
= 3187 2178
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
= 3570 3179
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
+ 3162 1961
= 3578 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
+ 3162 1959
= 3629 2845
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 3585
imp 3628 3637
+ 2763 2237
= 3639 2969
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
= 3639 2876
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 2883 3653
imp 3646 3654
all 3655
spec 3006 3603 3007
spec 3656 3162 3657
spec 3638 51 3658
+ 127 1912
= 3660 2178
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
+ 142 1959
= 3668 3273
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
= 3668 2845
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
= 3578 3282
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3682 3689
imp 3675 3690
+ 312 2237
= 3692 3411
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
+ 798 2237
+ 3261 2239
= 3700 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 2883 3708
imp 3699 3709
all 3710
+ 791 2501
= 3712 2504
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
+ 820 2501
= 3720 3075
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 2910 3727
imp 3719 3728
all 3729
all 3730
spec 3121 5 3122
spec 3731 51 3732
spec 3711 5 3733
spec 3691 51 3734
mp 3667 3735 1471
mp 3667 3736 1471
mp 3620 3659 3737
subst 3391 51 3162 3349 3555
subst 3636 51 51 3344 3739
mp 3613 3738 3740
mp 3577 3606 3741
+ 2763 801
= 3743 2162
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
+ 2763 1246
= 3562 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
= 2933 2854
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 3592
imp 2948 3766
= 2844 2464
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 2891 2852
imp 3774 3775
all 3776
spec 3233 3603 3234
spec 3777 1363 3778
spec 3767 51 3779
= 3011 2854
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
+ 894 789
= 2836 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3787 3795
imp 3018 3796
+ 798 1959
= 3798 3035
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 2891 3805
imp 3026 3806
all 3807
= 3045 2240
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
= 3054 3302
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 2883 3822
imp 3815 3823
all 3824
all 3825
spec 3334 5 3335
spec 3826 127 3827
spec 3808 5 3828
spec 3797 127 3829
mp 1254 3830 1471
mp 1254 3831 1471
mp 3758 3780 3832
+ 2695 69
= 3834 3131
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
= 1 791
refl 312
law 3843
subst 3842 312 512 1471 3844
spec 1233 127 1471
spec 3149 127 3150
mp 3147 3847 3152
mp 1485 1991 3154
mp 1990 3849 1471
mp 1000 3848 3850
mp 1000 3846 3851
subst 3841 512 312 3845 3852
mp 3750 3833 3853
mp 3569 3742 3854
mp 1717 3561 3855
intro 3856
mp 1720 3561 3857
intro 3858
mp 1723 1471 3859
= 1264 2162
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
+ 51 801
= 3869 2162
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3376 2129
imp 2185 3877
imp 3018 3878
= 2884 2442
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3400 2401
imp 3391 3887
imp 3886 3888
all 3889
= 3419 2240
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 3898 2665
imp 2247 3899
imp 3410 3900
all 3901
all 3902
+ 312 2503
= 2902 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3321 89
imp 3912 3483
imp 2511 3913
imp 3911 3914
all 3915
all 3916
all 3917
imp 1303 3532
imp 1016 3919
imp 1302 3920
all 3921
all 3922
all 3923
all 3924
spec 1311 791 1471
spec 3925 312 3926
spec 3918 127 3927
spec 3903 51 3928
spec 3890 5 3929
spec 3879 51 3930
mp 1254 3931 1471
mp 3876 3932 3358
mp 3868 3933 1471
mp 1732 3860 3934
intro 3935
mp 1735 1471 3936
mp 1739 1471 1471
+ 1221 801
= 3939 2162
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
+ 1221 1912
= 3947 2178
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
+ 1363 1959
= 3955 2845
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
= 3570 2854
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
= 2056 2121
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3969 3976
imp 3962 3977
imp 2463 3978
* 1 1
spec 2895 3980 2929
spec 3979 51 3981
mp 2199 3982 1471
= 3947 2941
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
= 3955 2950
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 2965 3962
imp 3997 3998
+ 1328 2237
= 4000 2969
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
= 4000 2876
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 2883 4014
imp 4007 4015
all 4016
spec 3006 3980 3007
spec 4017 1328 4018
spec 3999 51 4019
= 3955 3035
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 2891 4027
imp 3886 4028
= 3215 3046
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
+ 708 2237
= 4037 3055
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 2883 4044
imp 4036 4045
all 4046
spec 3121 1 3122
spec 3333 142 4048
spec 4047 1 4049
spec 4029 142 4050
mp 2433 4051 1471
mp 2433 4052 1471
mp 3990 4020 4053
mp 2940 4054 3159
mp 3954 3983 4055
= 3939 3751
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
= 3570 2941
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 3765 3969
imp 4070 4071
= 3578 2464
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 2891 3585
imp 4079 4080
all 4081
spec 3233 3980 3234
spec 4082 1363 4083
spec 4072 51 4084
= 3660 2426
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
= 3660 2854
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
= 3570 3788
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4099 4106
imp 4092 4107
= 3668 2442
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
+ 708 1959
= 4116 3035
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 2891 4123
imp 4115 4124
all 4125
= 3692 2240
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
= 3700 3302
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 2883 4140
imp 4133 4141
all 4142
all 4143
spec 3334 1 3335
spec 4144 127 4145
spec 4126 1 4146
spec 4108 127 4147
mp 1880 4148 1471
mp 1880 4149 1471
mp 4063 4085 4150
mp 3750 4151 3853
mp 3946 4056 4152
mp 1747 3938 4153
intro 4154
mp 1750 3938 4155
intro 4156
mp 1753 1471 4157
imp 3400 2137
imp 3391 4159
imp 3886 4160
spec 3431 1 3543
spec 4161 51 4162
mp 2433 4163 1471
mp 3384 4164 3555
mp 3376 4165 1471
mp 1762 4158 4166
intro 4167
mp 1765 1471 4168
spec 3403 5 3544
mp 3018 4170 1471
mp 3667 4171 1471
mp 3376 4172 1471
mp 1774 1471 4173
= 3869 1247
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
= 3377 2426
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4190 2806
imp 2433 4191
imp 3253 4192
= 2884 3273
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
+ 51 1959
= 4201 2442
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4209 2401
imp 2449 4210
imp 4200 4211
all 4212
= 2875 3411
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
+ 51 2237
= 4221 2240
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4229 2665
imp 2247 4230
imp 4220 4231
all 4232
all 4233
spec 3918 51 3927
spec 4234 127 4235
spec 4213 17 4236
spec 4193 1 4237
mp 3245 4238 1471
mp 1880 4239 1471
mp 4182 4240 1471
mp 1783 1471 4241
imp 4209 2129
imp 2449 4243
imp 3675 4244
= 2238 3046
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
= 4221 3046
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4260 2401
imp 4252 4261
imp 4220 4262
all 4263
+ 51 2503
= 2902 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
+ 51 2501
= 4273 2504
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4281 2665
imp 2511 4282
imp 4272 4283
all 4284
all 4285
spec 3489 51 3541
spec 4286 142 4287
spec 4264 5 4288
spec 4245 1 4289
mp 3667 4290 1471
mp 2433 4291 1471
mp 4190 4292 1471
mp 1791 4242 4293
intro 4294
mp 1794 4174 4295
intro 4296
mp 1797 4169 4297
intro 4298
mp 1800 3937 4299
intro 4300
mp 1803 3560 4301
intro 4302
mp 1806 2826 4303
intro 4304
mp 2824 2825 4305
intro 4306
mp 2757 2758 4307
intro 4308
intro 4309
mp 1880 1471 1471
intro 4311
intro 4312
mp 2435 1471 4313
intro 4314
dne 4315
mp 1880 4310 4316
intro 4317
mp 2433 1471 1471
intro 4319
intro 4320
mp 2435 1471 4321
intro 4322
dne 4323
mp 2433 4318 4324
intro 4325
mp 2436 1471 1471
intro 4327
intro 4328
mp 2438 1471 4329
intro 4330
dne 4331
mp 2436 4326 4332
intro 4333
intro 3938
intro 4335
mp 2438 1471 4336
intro 4337
dne 4338
mp 1739 4334 4339
intro 4340
mp 2439 4341 1471
mp 2689 1471 4342
intro 4343
gen 4344
mp 2441 2545 4345
intro 4346
dne 4347
intro 4348
mp 1016 1471 1471
intro 4350
intro 4351
mp 2171 1471 4352
intro 4353
dne 4354
mp 1016 4349 4355
intro 4356
mp 2169 1471 1471
intro 4358
intro 4359
mp 2171 1471 4360
intro 4361
dne 4362
mp 2169 4357 4363
intro 4364
mp 2172 1471 1471
intro 4366
intro 4367
mp 2174 1471 4368
intro 4369
dne 4370
mp 2172 4365 4371
intro 4372
mp 1604 1471 1471
intro 4374
intro 4375
mp 2174 1471 4376
intro 4377
dne 4378
mp 1604 4373 4379
intro 4380
mp 2175 4381 1471
mp 2425 1471 4382
intro 4383
gen 4384
mp 2177 2281 4385
intro 4386
dne 4387
intro 4388
mp 1858 1471 1471
intro 4390
intro 4391
mp 1860 1471 4392
intro 4393
dne 4394
mp 1858 4389 4395
intro 4396
mp 1860 1471 4352
intro 4398
dne 4399
mp 1016 4397 4400
intro 4401
mp 1861 1471 1471
intro 4403
intro 4404
mp 1863 1471 4405
intro 4406
dne 4407
mp 1861 4402 4408
intro 4409
mp 1008 1471 1471
intro 4411
intro 4412
mp 1863 1471 4413
intro 4414
dne 4415
mp 1008 4410 4416
intro 4417
mp 1864 4418 1471
mp 2161 1471 4419
intro 4420
gen 4421
mp 1866 2017 4422
intro 4423
dne 4424
intro 4425
= 1825 594
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 1858
imp 979 1888
all 4435
spec 361 17 1471
spec 4436 51 4437
spec 4434 1 4438
mp 1850 4439 1471
mp 1841 1471 4440
intro 4441
mp 1851 4426 4442
intro 4443
= 51 1
imp 4445 89
imp 1489 4446
spec 204 51 1471
spec 4447 1 4448
mp 1489 4449 1471
= 1 5
imp 652 119
imp 1060 4452
imp 601 4453
= 184 312
imp 4455 89
all 4456
imp 4457 89
imp 717 119
imp 4458 4459
imp 979 4460
all 4461
spec 427 17 1471
spec 4462 1 4463
spec 4454 51 4464
mp 1841 4465 1471
refl 17
law 4467
subst 546 17 208 1471 4468
spec 107 208 1471
subst 201 208 17 4469 4470
mp 422 4466 4471
= 1477 1313
imp 4473 89
all 4474
imp 4475 89
imp 1489 1489
imp 4476 4477
spec 1532 1313 1533
spec 4478 17 4479
spec 107 1313 1471
mp 4476 4480 4481
mp 2005 4482 2014
mp 2005 4472 4483
refl 1
law 4485
subst 4451 1 51 4484 4486
mp 4445 4450 4487
intro 4488
mp 1842 4444 4489
intro 4490
+ 51 823
= 4492 972
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
+ 51 962
= 1009 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4499 4507
+ 17 1246
= 1245 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 1929
all 4517
spec 361 127 1471
spec 4518 51 4519
spec 4508 5 4520
mp 1832 4521 1471
mp 1823 1471 4522
intro 4523
mp 1833 4491 4524
intro 4525
= 51 5
spec 4447 5 4448
mp 1481 4528 1471
+ 142 823
= 4530 972
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 717 724
imp 707 4538
imp 4537 4539
= 184 791
imp 4541 89
all 4542
imp 4543 89
= 7 791
imp 4545 89
all 4546
imp 4547 89
imp 4548 119
imp 4544 4549
imp 4516 4550
all 4551
spec 427 127 1471
spec 4552 5 4553
spec 4540 51 4554
mp 1823 4555 1471
= 703 5
imp 4557 89
all 4558
imp 4559 89
= 1 142
refl 127
law 4562
subst 4561 127 6 1471 4563
spec 107 6 1471
subst 4560 6 127 4564 4565
mp 1060 4556 4566
spec 4478 127 4479
mp 4476 4568 4481
mp 1990 4569 1999
mp 1990 4567 4570
refl 5
law 4572
subst 570 5 51 4571 4573
mp 4527 4529 4574
intro 4575
mp 1824 4526 4576
intro 4577
= 1315 6
imp 4579 89
all 4580
imp 4581 89
imp 4582 1489
spec 254 1313 1471
spec 4583 1 4584
subst 1323 17 208 1471 1471
mp 4582 4585 4586
mp 1489 4578 4587
intro 4588
= 1315 183
imp 4590 89
all 4591
imp 4592 89
spec 4583 5 4584
subst 1323 127 6 1471 1471
mp 4593 4594 4595
mp 1481 4589 4596
mp 1815 1471 4597
intro 4598
gen 4599
mp 1475 1540 4600
intro 4601
dne 4602
mp 1671 1471 4603
intro 4604
gen 4605
mp 1475 1540 4606
intro 4607
dne 4608
intro 4609
intro 4610
intro 4611
gen 4612
gen 4613
mp 1470 1472 4614
intro 4615
= 971 963
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
= 961 1881
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
+ 791 801
= 4631 1256
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
= 3238 4509
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
= 4631 4509
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4645 4652
imp 4638 4653
+ 785 1912
= 4655 2200
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
= 4655 2854
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4099 4669
imp 4662 4670
all 4671
= 3668 2464
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 2891 3682
imp 4679 4680
all 4681
all 4682
spec 613 142 1471
spec 4683 127 4684
spec 4672 5 4685
spec 4654 17 4686
imp 4645 1263
imp 4099 2207
all 4689
spec 361 142 1471
spec 4690 5 4691
spec 4688 127 4692
mp 1302 4693 1471
mp 4630 4687 4694
= 3238 1922
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4516 4645
imp 4702 4703
= 3246 2200
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4099 3260
imp 4711 4712
all 4713
spec 4683 5 4684
spec 4714 1 4715
spec 4704 17 4716
= 316 1329
imp 4718 89
all 4719
imp 4720 89
= 962 1273
imp 4722 89
all 4723
imp 4724 89
imp 1782 4645
imp 4725 4726
= 1246 1676
imp 4728 89
all 4729
imp 4730 89
imp 2136 4099
imp 4731 4732
all 4733
= 789 127
imp 4735 89
all 4736
imp 4737 89
imp 349 2891
imp 4738 4739
all 4740
all 4741
spec 623 142 1471
spec 4742 1004 4743
spec 4734 5 4744
spec 4727 1 4745
* 142 312
= 4747 1004
spec 4719 312 1471
= 1 1329
* 1 791
= 962 4751
spec 66 312 1471
spec 4752 142 4753
refl 1004
law 4755
subst 4750 1004 4747 4754 4756
mp 4748 4749 4757
intro 4758
mp 4721 4746 4759
mp 1284 4760 1471
mp 979 4717 4761
mp 1016 4762 1471
mp 4623 4695 4763
mp 970 1471 4764
intro 4765
intro 4766
intro 4767
intro 4768
gen 4769
gen 4770
gen 4771
gen 4772
gen 4773
gen 4774
mp 1312 4616 4775
intro 4776
= 1245 1256
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
= 1264 1922
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
= 3368 1914
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
= 3368 2854
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 3787 4805
imp 4798 4806
= 3392 2464
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
= 3392 2845
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 2891 4821
imp 4814 4822
all 4823
spec 3233 127 3234
spec 4824 5 4825
spec 4807 17 4826
imp 3787 1921
imp 2891 2471
all 4829
spec 361 312 1471
spec 4830 5 4831
spec 4828 127 4832
mp 1254 4833 1471
mp 4791 4827 4834
= 3011 2200
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4099 3787
imp 4842 4843
= 3019 2464
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 2891 3033
imp 4851 4852
all 4853
spec 3233 5 3234
spec 4854 1 4855
spec 4844 17 4856
= 962 1329
imp 4858 89
all 4859
imp 4860 89
= 1246 1273
imp 4862 89
all 4863
imp 4864 89
imp 1782 3787
imp 4865 4866
= 789 1676
imp 4868 89
all 4869
imp 4870 89
imp 2136 2891
imp 4871 4872
all 4873
= 1961 127
imp 4875 89
all 4876
imp 4877 89
imp 349 2883
imp 4878 4879
all 4880
all 4881
spec 623 312 1471
spec 4882 1004 4883
spec 4874 5 4884
spec 4867 1 4885
= 1004 1004
spec 4859 142 1471
mp 4887 4888 4756
intro 4889
mp 4861 4886 4890
mp 1284 4891 1471
mp 4516 4857 4892
mp 1263 4893 1471
mp 4784 4835 4894
mp 1271 1471 4895
intro 4896
intro 4897
intro 4898
intro 4899
gen 4900
gen 4901
gen 4902
gen 4903
gen 4904
gen 4905
mp 1294 4777 4906
intro 4907
* 17 0
+ 5 4909
+ 5 70
= 4910 4911
imp 4912 89
all 4913
imp 4914 89
spec 1240 0 1471
* 5 0
+ 1 4917
= 4918 4918
spec 4913 0 1471
refl 4918
law 4921
mp 4919 4920 4922
intro 4923
mp 4915 4916 4924
intro 4925
gen 4926
gen 4927
mp 1244 4908 4928
intro 4929
spec 251 1 1471
mp 250 4931 1471
* 512 5
+ 1363 4933
+ 51 517
= 4934 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
* 183 0
+ 1221 4943
= 4944 1225
imp 4945 89
all 4946
imp 4947 89
spec 4940 0 1471
* 6 0
+ 3603 4950
+ 51 58
= 4951 4952
spec 4946 1 1471
= 4944 1
= 1221 1
* 208 208
* 6 6
= 4958 1
s 208
* 4960 1
+ 51 4961
s 6
* 4963 5
+ 51 4964
* 208 5
+ 51 4966
= 4965 4967
subst 570 5 208 1471 4573
refl 4962
law 4970
subst 4968 208 5 4969 4971
+ 1 3980
+ 1 4973
+ 51 4974
= 1 4965
= 4965 246
= 4964 1
+ 51 246
* 4979 1
+ 51 5
+ 51 4981
* 4982 5
= 4983 1
* 246 1
+ 55 4985
* 51 5
* 4981 5
+ 4987 4988
= 4989 1
+ 1 4985
+ 5 4988
= 4992 8
= 4988 1
+ 55 3980
+ 4987 3603
+ 1 3603
= 4996 4997
spec 56 1 1471
refl 4995
law 5000
subst 4998 55 1 4999 5001
* 4981 1
+ 55 59
= 5003 5004
all 5005
spec 80 51 1471
spec 5006 1 5007
spec 5005 1 5008
subst 4994 4995 4973 5002 5009
refl 4991
law 5011
subst 4993 4985 4973 5010 5012
+ 1 4988
= 4989 5014
refl 4986
law 5016
subst 5015 55 1 4999 5017
subst 4990 4991 4974 5013 5018
* 4982 1
+ 55 5003
= 5020 5021
spec 5006 246 5007
spec 5022 1 5023
subst 4984 4986 4974 5019 5024
= 4964 64
= 4963 1
+ 246 51
+ 4981 51
= 5029 1
+ 1 51
+ 51 5031
+ 5 51
+ 51 5033
= 5034 246
spec 15 1 1471
spec 14 51 5036
refl 5032
law 5038
subst 5035 5031 246 5037 5039
+ 4981 1
+ 51 8
= 5041 5042
all 5043
spec 23 51 1471
spec 5044 1 5045
spec 5043 51 5046
subst 5030 5032 4979 5040 5047
s 246
= 1 5029
+ 246 0
s 5051
+ 4981 0
s 5053
= 5054 208
add0 246
law 5056
refl 5052
law 5058
subst 5055 5051 246 5057 5059
addS 246 0
law 5061
subst 5030 5052 5049 5060 5062
refl 5028
law 5064
subst 5050 5028 5049 5063 5065
= 4963 208
= 6 1
= 1 5033
= 5033 1
+ 1 0
s 5071
+ 5 0
s 5073
= 5074 208
add0 1
law 5076
refl 5072
law 5078
subst 5075 5071 1 5077 5079
addS 1 0
law 5081
subst 5070 5072 208 5080 5082
refl 5031
law 5084
subst 5069 5031 208 5083 5085
subst 5068 5031 246 5037 5086
refl 4960
law 5088
subst 5067 208 246 5087 5089
subst 5027 5049 5028 5066 5090
subst 5027 5028 4979 5048 5091
refl 4961
law 5093
subst 5026 4960 4979 5092 5094
subst 4978 4980 4974 5025 5095
subst 4977 4961 4974 5096 4971
subst 4976 4962 4975 5097 4971
* 246 246
* 4981 4981
= 5100 1
+ 246 4973
spec 5043 4973 5046
* 51 246
* 1 246
+ 5104 5105
* 51 4981
* 5 4981
+ 5107 5108
= 5109 1
+ 246 5105
+ 4981 5108
= 5112 5041
= 5108 1
+ 52 3980
* 5 51
+ 5116 3603
= 5117 4997
spec 53 1 1471
refl 5115
law 5120
subst 5118 52 1 5119 5121
* 5 246
+ 5116 59
= 5123 5124
spec 74 1 1471
spec 73 51 5126
spec 5125 1 5127
subst 5114 5115 4973 5122 5128
refl 5111
law 5130
subst 5113 5105 4973 5129 5131
+ 1 5108
= 5109 5133
= 5107 1
+ 3162 55
+ 3162 4987
= 5137 1
+ 51 55
+ 51 4987
= 5140 246
refl 5139
law 5142
subst 5141 55 1 4999 5143
+ 1 4987
= 5137 5145
refl 5136
law 5147
subst 5146 3162 51 3346 5148
subst 5138 5139 246 5144 5149
= 5104 5136
* 51 8
+ 4987 55
= 5152 5153
all 5154
spec 74 51 1471
spec 5155 51 5156
spec 5151 1 5157
subst 5135 5136 246 5150 5158
refl 5106
law 5160
subst 5134 5104 246 5159 5161
subst 5110 5111 5102 5132 5162
spec 5005 246 5008
subst 5101 5106 5102 5163 5164
subst 5101 5102 4975 5103 5165
* 246 208
* 4981 6
= 5168 5003
refl 5167
law 5170
subst 5169 208 246 5087 5171
* 1 6
= 4958 5173
refl 4957
law 5175
subst 5174 208 246 5087 5176
subst 4959 5167 5099 5172 5177
subst 4959 5099 4975 5166 5178
subst 4959 4975 4962 5098 5179
subst 4959 4962 4952 4972 5180
= 1221 3980
refl 3603
law 5183
subst 5182 5 208 1471 5184
subst 4956 4957 4952 5181 5185
+ 3603 0
add0 3603
law 5188
+ 1221 1
= 4944 5190
= 4943 1
* 4981 0
mul0 4981
law 5194
* 1 0
= 4943 5196
= 183 1
= 25 42
spec 15 5 1471
spec 5199 51 5200
+ 17 51
= 1 5202
= 5202 1
+ 17 0
s 5205
= 5206 208
add0 5
law 5208
refl 5074
law 5210
subst 5207 5073 5 5209 5211
addS 5 0
law 5213
subst 5204 5074 6 5212 5214
refl 5033
law 5216
subst 5203 5033 6 5215 5217
subst 5198 5033 4981 5201 5218
refl 4950
law 5220
subst 5197 6 4981 5219 5221
subst 5192 5193 0 5195 5222
refl 4951
law 5224
subst 5191 4950 0 5223 5225
subst 4955 5187 3603 5189 5226
subst 4955 3603 4952 5186 5227
mp 4953 4954 5228
intro 5229
mp 4948 4949 5230
intro 5231
mp 4942 1471 5232
intro 5233
gen 5234
mp 211 4932 5235
intro 5236
dne 5237
intro 5238
gen 5239
mp 1234 4930 5240
intro 5241
+ 708 823
= 5243 1206
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
+ 708 962
= 1205 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
* 791 142
+ 5259 801
+ 1004 1246
= 5260 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
+ 1004 801
= 5269 4509
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
= 5260 4509
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5276 5283
imp 5268 5284
* 785 312
+ 5286 1912
= 5287 2200
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
= 5287 2854
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 4099 5301
imp 5294 5302
all 5303
spec 4683 163 4684
spec 5304 69 5305
spec 5285 70 5306
= 4631 1247
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
+ 894 801
+ 821 1246
= 5315 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5314 5323
+ 3034 1912
+ 653 789
= 5325 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 4662 5333
all 5334
+ 161 1959
+ 653 1961
= 5336 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 4679 5344
all 5345
all 5346
spec 892 142 1471
spec 5347 127 5348
spec 5335 17 5349
spec 5324 5 5350
mp 970 5351 1471
mp 5258 5307 5352
+ 864 801
+ 866 1246
= 5354 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 4702 5362
+ 1133 1912
+ 866 789
= 5364 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 4711 5372
all 5373
+ 864 1959
+ 866 1961
= 5375 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 4679 5383
all 5384
all 5385
spec 878 142 1471
spec 5386 5 5387
spec 5374 1 5388
spec 5363 17 5389
mp 979 5390 1471
mp 5250 5353 5391
intro 5392
intro 5393
gen 5394
gen 5395
gen 5396
gen 5397
gen 5398
mp 1220 5242 5399
intro 5400
+ 17 1187
+ 127 1189
= 5402 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
= 1404 1416
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 1440 5417
= 1619 1631
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 1284 5425
all 5426
spec 361 653 1471
spec 5427 1 5428
spec 5418 5 5429
+ 142 1332
= 1378 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
= 1189 5
imp 5439 89
all 5440
imp 5441 89
imp 5438 5442
imp 5442 5438
imp 5444 89
imp 5443 5445
+ 312 1276
= 1560 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
= 1332 5
imp 5455 89
all 5456
imp 5457 89
imp 5454 5458
imp 5458 5454
imp 5460 89
imp 5459 5461
imp 5462 89
imp 1079 5463
+ 312 1677
= 5465 1766
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
= 1276 5
imp 5473 89
all 5474
imp 5475 89
imp 5472 5476
imp 5476 5472
imp 5478 89
imp 5477 5479
imp 5480 89
imp 133 5481
all 5482
= 1679 5
imp 5484 89
all 5485
imp 5486 89
imp 2119 5487
imp 5487 2119
imp 5489 89
imp 5488 5490
imp 5491 89
imp 120 5492
all 5493
all 5494
spec 1052 708 1471
spec 5495 5 5496
spec 5483 17 5497
spec 5464 1 5498
mp 216 5499 1471
mp 5444 1471 1471
intro 5501
intro 5502
mp 5446 5500 5503
intro 5504
dne 5505
= 316 5
imp 5507 89
all 5508
imp 5509 89
= 962 5
imp 5511 89
all 5512
imp 5513 89
imp 5510 5458
imp 5514 5515
imp 1911 5516
imp 1950 441
all 5518
= 1246 5
imp 5520 89
all 5521
imp 5522 89
* 3034 1
= 5524 5
imp 5525 89
all 5526
imp 5527 89
imp 266 5528
imp 5523 5529
imp 5519 5530
all 5531
spec 1185 142 1471
spec 5532 127 5533
spec 5517 1 5534
mp 1873 5535 1471
imp 4623 5510
imp 5510 4623
imp 5538 89
imp 5537 5539
= 3238 1247
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 5514
imp 5514 5547
imp 5549 89
imp 5548 5550
imp 5551 89
imp 1079 5552
imp 4711 5523
imp 5523 4711
imp 5555 89
imp 5554 5556
imp 5557 89
imp 133 5558
all 5559
= 789 5
imp 5561 89
all 5562
imp 5563 89
imp 4679 5564
imp 5564 4679
imp 5566 89
imp 5565 5567
imp 5568 89
imp 120 5569
all 5570
all 5571
spec 1052 142 1471
spec 5572 5 5573
spec 5560 17 5574
spec 5553 1 5575
mp 216 5576 1471
mp 5537 1471 1471
intro 5578
intro 5579
mp 5540 5577 5580
intro 5581
dne 5582
mp 4623 5583 1471
mp 5510 5536 5584
+ 142 316
= 593 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 1043
imp 1043 5593
imp 5595 89
imp 5594 5596
= 4530 1295
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 5510
imp 5510 5604
imp 5606 89
imp 5605 5607
imp 5608 89
imp 1079 5609
imp 4791 5514
imp 5514 4791
imp 5612 89
imp 5611 5613
imp 5614 89
imp 133 5615
all 5616
imp 4842 5523
imp 5523 4842
imp 5619 89
imp 5618 5620
imp 5621 89
imp 120 5622
all 5623
all 5624
spec 1052 127 1471
spec 5625 5 5626
spec 5617 17 5627
spec 5610 1 5628
mp 216 5629 1471
mp 5594 1471 1471
intro 5631
intro 5632
mp 5597 5630 5633
intro 5634
dne 5635
mp 5593 5636 1471
mp 1043 5585 5637
mp 5442 5506 5638
mp 5438 1471 5639
intro 5640
gen 5641
mp 218 1471 5642
intro 5643
dne 5644
mp 5410 5430 5645
intro 5646
= 794 5586
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 608 5654
spec 4436 5 4437
spec 5655 1 5656
mp 349 5657 1471
mp 358 5647 5658
intro 5659
imp 4537 1016
spec 4518 5 4519
spec 5661 1 5662
mp 601 5663 1471
mp 1023 5660 5664
intro 5665
imp 136 89
= 8 127
imp 5668 89
all 5669
imp 5670 89
imp 5667 5671
spec 221 5 1471
spec 5672 1 5673
mp 215 5674 1471
mp 219 5666 5675
mp 1197 1471 5676
intro 5677
imp 1423 5442
imp 5442 1423
imp 5680 89
imp 5679 5681
+ 312 1274
+ 142 1276
= 5683 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 5458
imp 5458 5691
imp 5693 89
imp 5692 5694
imp 5695 89
imp 129 5696
= 143 5
+ 791 1677
= 5699 1766
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 5476
imp 5476 5706
imp 5708 89
imp 5707 5709
imp 5710 89
imp 5698 5711
all 5712
spec 5495 17 5496
spec 5713 5 5714
spec 5697 1 5715
mp 120 5716 1471
mp 5680 1471 1471
intro 5718
intro 5719
mp 5682 5717 5720
intro 5721
dne 5722
= 4530 1881
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 5510
imp 5510 5730
imp 5732 89
imp 5731 5733
imp 1271 5514
imp 5514 1271
imp 5736 89
imp 5735 5737
imp 5738 89
imp 129 5739
= 3368 2200
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 5523
imp 5523 5747
imp 5749 89
imp 5748 5750
imp 5751 89
imp 5698 5752
all 5753
spec 5572 17 5573
spec 5754 5 5755
spec 5740 1 5756
mp 120 5757 1471
mp 5731 1471 1471
intro 5759
intro 5760
mp 5734 5758 5761
intro 5762
dne 5763
mp 5730 5764 1471
mp 5510 5536 5765
imp 970 5510
imp 5510 970
imp 5768 89
imp 5767 5769
imp 5770 89
imp 129 5771
= 4631 1922
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 5514
imp 5514 5779
imp 5781 89
imp 5780 5782
imp 5783 89
imp 5698 5784
all 5785
spec 5625 17 5626
spec 5786 5 5787
spec 5772 1 5788
mp 120 5789 1471
mp 1044 1471 1471
intro 5791
intro 5792
mp 1047 5790 5793
intro 5794
dne 5795
mp 333 5796 1471
mp 1043 5766 5797
mp 5442 5723 5798
mp 1423 1471 5799
intro 5800
gen 5801
mp 122 1471 5802
intro 5803
dne 5804
mp 1197 1471 5805
intro 5806
mp 215 5678 5807
intro 5808
dne 5809
intro 5810
intro 5811
intro 5812
gen 5813
gen 5814
gen 5815
gen 5816
mp 1204 5401 5817
intro 5818
* 708 1
= 5820 17
imp 5821 89
all 5822
imp 5823 89
* 5 142
= 276 5825
imp 5826 89
all 5827
imp 5828 89
imp 472 1871
all 5830
= 1189 127
imp 5832 89
all 5833
imp 5834 89
spec 5833 1 1471
= 1187 1
* 142 276
* 312 339
= 5839 1
= 5839 316
refl 5838
law 5842
subst 5841 276 5 1471 5843
subst 5840 339 17 1471 5844
* 127 142
* 1 5846
= 1 5839
* 1 127
* 142 5849
* 312 5825
= 5851 1
* 1 708
* 5 1004
= 5854 59
* 1 312
= 316 5856
spec 66 142 1471
spec 5857 127 5858
refl 5853
law 5860
subst 5855 708 5846 5859 5861
* 1 142
* 5863 127
* 5 312
* 5865 1
* 5 316
= 5866 5867
spec 86 1 1471
spec 85 142 5869
spec 5868 127 5870
* 341 127
* 313 142
= 5873 5863
spec 5857 1 5858
refl 5872
law 5876
subst 5874 341 5863 5875 5877
= 1 5873
* 313 1
* 312 59
= 5880 5881
* 823 1
* 791 59
= 5883 5884
all 5885
spec 86 142 1471
spec 5886 1 5887
spec 5882 127 5888
subst 5879 5872 5850 5889 5877
subst 5852 5872 5864 5878 5890
subst 5852 5864 5853 5871 5891
subst 5852 5853 5847 5862 5892
= 341 5863
spec 66 127 1471
spec 5894 1 5895
subst 5841 276 5849 5896 5843
subst 5840 5850 5847 5893 5897
subst 5848 5838 5847 5898 5843
* 5846 1
* 4747 5
= 5901 1
* 127 5863
* 142 5865
= 5904 1
* 5849 142
* 5825 1
* 5 341
= 5907 5908
spec 85 127 5869
spec 5909 142 5910
* 276 142
* 339 312
= 5913 5856
refl 5912
law 5915
subst 5914 276 5849 5896 5916
= 1 5913
* 339 1
* 142 59
= 5919 5920
all 5882
spec 86 127 1471
spec 5922 1 5923
spec 5921 142 5924
subst 5918 5912 5903 5925 5916
subst 5905 5912 5906 5917 5926
subst 5905 5906 5847 5911 5927
* 127 341
* 142 313
= 5930 341
refl 5929
law 5932
subst 5931 341 5863 5875 5933
* 4747 1
* 142 316
= 5935 5936
spec 5922 142 5923
spec 5937 1 5938
subst 5902 5929 5903 5934 5939
subst 5902 5903 5847 5928 5940
= 1187 64
refl 5820
law 5943
subst 5942 708 5846 5859 5944
subst 5837 5900 5847 5941 5945
subst 5837 5847 5838 5899 5946
subst 5837 5838 17 5845 5947
mp 5821 5836 5948
intro 5949
mp 5835 1471 5950
intro 5951
gen 5952
mp 287 1471 5953
intro 5954
dne 5955
intro 5956
imp 5829 288
imp 288 5829
imp 5959 89
imp 5958 5960
imp 436 1909
all 5962
imp 1137 436
imp 436 1137
imp 5965 89
imp 5964 5966
imp 5967 89
imp 5963 5968
spec 1173 1 1471
spec 1172 127 5970
spec 5969 17 5971
mp 5831 5972 1471
mp 5958 1471 1471
intro 5974
intro 5975
mp 5961 5973 5976
intro 5977
dne 5978
mp 5829 5979 1471
mp 288 5957 5980
intro 5981
imp 1123 438
all 5983
imp 5984 5963
spec 445 127 1471
spec 5985 17 5986
mp 1003 5987 1471
mp 5831 5982 5988
intro 5989
= 1 339
refl 276
law 5992
subst 5991 276 5 1471 5993
subst 724 276 5849 5896 5994
subst 1043 5 5849 5995 1471
mp 5829 5990 5996
mp 5824 1471 5997
intro 5998
gen 5999
mp 287 1471 6000
intro 6001
dne 6002
intro 6003
intro 6004
intro 6005
gen 6006
gen 6007
gen 6008
mp 1186 5819 6009
intro 6010
* 17 51
spec 53 17 1471
= 59 163
imp 6014 89
all 6015
imp 6016 89
imp 432 926
imp 436 6018
all 6019
imp 6020 89
imp 922 6021
imp 6022 89
imp 6023 89
imp 97 6024
imp 6025 89
= 55 127
imp 6027 89
all 6028
imp 6029 89
imp 472 926
imp 432 6031
all 6032
imp 6033 89
imp 6030 6034
imp 6035 89
imp 6036 89
imp 922 6037
imp 6038 89
= 59 161
imp 6040 89
all 6041
imp 6042 89
= 59 708
imp 6044 89
all 6045
imp 6046 89
* 142 51
= 59 6048
imp 6049 89
all 6050
imp 6051 89
imp 6047 6052
imp 6043 6053
imp 6039 6054
= 55 142
imp 6056 89
all 6057
imp 6058 89
imp 468 926
imp 472 6060
all 6061
imp 6062 89
imp 6059 6063
imp 6064 89
imp 6065 89
imp 6030 6066
imp 6067 89
= 59 6012
imp 6069 89
all 6070
imp 6071 89
imp 1141 6072
imp 1145 6073
imp 6068 6074
all 6075
imp 1123 472
imp 468 6077
all 6078
imp 6079 89
imp 1115 6080
imp 6081 89
imp 6082 89
imp 1119 6083
imp 6084 89
imp 1137 1145
imp 1141 6086
imp 6085 6087
all 6088
all 6089
spec 1152 1 1471
spec 1151 5 6091
spec 6090 51 6092
spec 6076 17 6093
spec 6055 1 6094
spec 937 1 1471
spec 936 5 6096
mp 443 6097 1471
mp 6026 6095 6098
* 1 17
= 6100 70
spec 6015 17 1471
= 1 163
= 276 5849
spec 66 17 1471
spec 6104 1 6105
refl 70
law 6107
subst 6103 70 6100 6106 6108
mp 6101 6102 6109
intro 6110
mp 6017 6099 6111
mp 1165 6112 1471
subst 266 6012 17 6013 6113
intro 6114
mp 1166 1471 6115
= 70 339
imp 6117 89
all 6118
imp 6119 89
imp 460 6120
spec 1160 1 1471
spec 1159 17 6122
spec 6121 5 6123
mp 432 6124 1471
intro 6125
mp 1167 6116 6126
intro 6127
intro 6128
gen 6129
gen 6130
gen 6131
mp 1174 6011 6132
intro 6133
= 341 653
imp 6135 89
all 6136
imp 6137 89
* 127 64
= 6139 69
spec 6136 64 1471
* 5 17
* 142 6142
= 6143 1
* 276 5
* 339 17
= 6146 6100
refl 6145
law 6148
subst 6147 276 17 1471 6149
= 1 6146
spec 5921 5 5924
subst 6151 6145 6139 6152 6149
subst 6144 6145 69 6150 6153
mp 6140 6141 6154
intro 6155
mp 6138 1471 6156
intro 6157
gen 6158
mp 279 1471 6159
intro 6160
dne 6161
intro 6162
gen 6163
gen 6164
gen 6165
mp 1161 6134 6166
intro 6167
imp 569 89
* 127 791
= 59 6170
imp 6171 89
all 6172
imp 6173 89
* 127 312
= 59 6175
imp 6176 89
all 6177
imp 6178 89
* 142 785
= 59 6180
imp 6181 89
all 6182
imp 6183 89
* 142 791
= 59 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 436
imp 6184 6190
all 6191
imp 6192 89
imp 6179 6193
imp 6194 89
imp 6195 89
imp 6174 6196
imp 6197 89
imp 6198 89
all 6199
* 312 782
= 59 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 761
all 6206
imp 6207 89
imp 436 6208
imp 6209 89
imp 6210 89
imp 6184 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
* 5 127
spec 1090 5825 1471
spec 6216 6217 6218
= 70 5846
imp 6220 89
all 6221
imp 6222 89
= 276 6175
imp 6224 89
all 6225
imp 6226 89
= 276 6170
imp 6228 89
all 6229
imp 6230 89
mp 6195 1471 1471
intro 6232
intro 6233
mp 6197 1471 6234
intro 6235
dne 6236
mp 6192 1471 1471
intro 6238
intro 6239
mp 6194 6237 6240
intro 6241
dne 6242
spec 6191 17 6243
= 1133 1133
spec 6229 312 1471
refl 1133
law 6247
mp 6245 6246 6248
intro 6249
mp 6231 6244 6250
= 864 864
spec 6225 142 1471
refl 864
law 6254
mp 6252 6253 6255
intro 6256
mp 6227 6251 6257
= 276 4747
imp 6259 89
all 6260
imp 6261 89
= 70 4747
imp 6263 89
all 6264
imp 6265 89
imp 288 1043
imp 618 6267
= 316 17
imp 6269 89
all 6270
imp 6271 89
imp 266 5510
imp 6272 6273
all 6274
spec 1095 17 1471
spec 6275 5 6276
spec 6268 5846 6277
= 276 6185
imp 6279 89
all 6280
imp 6281 89
= 276 6180
imp 6283 89
all 6284
imp 6285 89
* 312 785
= 59 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 432
imp 6205 6292
= 70 6185
imp 6294 89
all 6295
imp 6296 89
all 6293
imp 6298 89
imp 6297 6299
= 70 6180
imp 6301 89
all 6302
imp 6303 89
imp 6300 89
imp 6305 89
imp 6304 6306
mp 6305 1471 1471
intro 6308
intro 6309
mp 6307 1471 6310
intro 6311
dne 6312
mp 6298 1471 1471
intro 6314
intro 6315
mp 6300 6313 6316
intro 6317
dne 6318
spec 6293 17 6319
mp 6286 6320 1471
mp 6282 6321 1471
mp 280 6278 6322
* 312 791
= 59 6324
imp 6325 89
all 6326
imp 6327 89
* 821 1
= 6329 313
imp 6330 89
all 6331
imp 6332 89
imp 266 6333
* 894 1
= 6335 823
imp 6336 89
all 6337
imp 6338 89
imp 266 6339
all 6340
spec 1104 127 1471
spec 6341 1 6342
spec 6334 142 6343
imp 1908 1123
imp 1950 6345
= 316 791
imp 6347 89
all 6348
imp 6349 89
all 6346
imp 6351 89
imp 6350 6352
= 316 785
imp 6354 89
all 6355
imp 6356 89
imp 6353 89
imp 6358 89
imp 6357 6359
mp 6358 1471 1471
intro 6361
intro 6362
mp 6360 1471 6363
intro 6364
dne 6365
mp 6351 1471 1471
intro 6367
intro 6368
mp 6353 6366 6369
intro 6370
dne 6371
spec 6346 1 6372
= 5919 6180
imp 6374 89
all 6375
imp 6376 89
imp 1054 89
= 142 0
imp 6379 89
imp 6333 266
imp 6380 6381
= 312 0
imp 6383 89
imp 6339 266
imp 6384 6385
all 6386
spec 1110 127 1471
spec 6387 1 6388
spec 6382 791 6389
mp 6378 6390 1471
mp 6304 1471 1471
intro 6392
intro 6393
mp 6307 1471 6394
intro 6395
dne 6396
subst 6205 5 276 5994 6397
mp 6377 6391 6398
mp 1908 6373 6399
= 5919 6185
imp 6401 89
all 6402
imp 6403 89
spec 6382 312 6389
mp 6378 6405 1471
mp 6297 1471 1471
intro 6407
intro 6408
mp 6300 6313 6409
intro 6410
dne 6411
subst 6291 5 276 5994 6412
mp 6404 6406 6413
mp 1123 6400 6414
mp 468 6344 6415
subst 6328 276 5 1471 6416
mp 6266 6323 6417
mp 6262 1471 6418
intro 6419
gen 6420
mp 287 6258 6421
intro 6422
dne 6423
mp 6223 1471 6424
intro 6425
gen 6426
mp 6200 6219 6427
intro 6428
dne 6429
mp 1145 1471 6430
intro 6431
= 1 866
= 5849 0
subst 570 5 0 1471 4573
spec 49 17 1471
subst 6434 0 5 6435 6436
refl 6142
law 6438
subst 6433 6142 0 6437 6439
spec 102 1 1471
subst 266 0 6142 6440 6441
mp 1145 1471 6442
intro 6443
mp 6169 6432 6444
intro 6445
dne 6446
intro 6447
intro 6448
intro 6449
gen 6450
gen 6451
gen 6452
gen 6453
gen 6454
mp 1153 6168 6455
intro 6456
spec 278 1 1471
= 142 208
imp 6459 89
all 6460
spec 213 127 1471
mp 6378 6462 1471
= 163 17
* 163 208
= 6465 235
* 161 208
* 127 208
= 6467 6468
= 161 127
imp 6469 6470
* 798 208
= 6472 236
= 798 5
imp 6473 6474
all 6475
spec 244 163 1471
spec 6476 17 6477
spec 6471 1 6478
* 161 1
= 6480 276
* 161 312
= 6482 1
* 708 5
* 1004 17
= 6485 1
spec 5857 17 5858
subst 6486 161 864 6487 1471
* 5 5846
= 1 6485
* 5846 5
* 4747 17
= 6492 1
* 127 5825
* 142 1133
= 6495 1
* 6217 142
* 864 1
* 17 341
= 6498 6499
* 163 1
* 127 59
= 6501 6502
all 6503
spec 86 5 1471
spec 6504 127 6505
spec 6500 142 6506
* 163 142
= 6482 5856
spec 5894 5 5895
refl 6508
law 6511
subst 6509 163 6217 6510 6512
= 1 6482
* 142 70
= 6480 6515
spec 5922 5 5923
spec 6516 142 6517
subst 6514 6508 6494 6518 6512
subst 6496 6508 6497 6513 6519
subst 6496 6497 6489 6507 6520
* 127 339
* 142 821
= 6523 341
spec 5857 5 5858
refl 6522
law 6526
subst 6524 339 5825 6525 6527
spec 5937 5 5938
subst 6493 6522 6494 6528 6529
subst 6493 6494 6489 6521 6530
= 6485 6100
refl 6484
law 6533
subst 6532 708 5846 5859 6534
subst 6486 6491 6489 6531 6535
subst 6490 6484 6489 6536 6534
subst 6483 6497 6489 6507 6513
subst 6483 6489 6484 6537 6538
subst 6483 6484 864 6488 6539
subst 6481 142 208 1471 6540
mp 6466 6479 6541
mp 6464 1471 6542
intro 6543
gen 6544
mp 6461 6463 6545
intro 6546
dne 6547
mp 263 6458 6548
intro 6549
mp 280 1471 6550
intro 6551
gen 6552
mp 1100 1471 6553
intro 6554
dne 6555
intro 6556
intro 6557
gen 6558
gen 6559
gen 6560
mp 1111 6457 6561
intro 6562
= 5820 161
imp 6564 89
all 6565
imp 6566 89
spec 6565 1 1471
= 6484 1
* 127 70
* 142 163
= 6571 341
refl 6570
law 6573
subst 6572 70 5 1471 6574
* 1 866
= 1 6571
= 6571 1
* 127 6100
* 142 6217
= 6580 1
* 1 653
* 5 708
= 6583 59
spec 5894 17 5895
refl 6582
law 6586
subst 6584 653 866 6585 6587
* 5849 17
spec 5909 17 5910
* 276 17
* 339 127
= 6592 5849
refl 6591
law 6594
subst 6593 276 5849 5896 6595
= 1 6592
spec 5921 17 5924
subst 6597 6591 6579 6598 6595
subst 6581 6591 6589 6596 6599
subst 6581 6589 6582 6590 6600
subst 6581 6582 6576 6588 6601
subst 6572 70 6100 6106 6574
subst 6578 6579 6576 6602 6603
subst 6577 6570 6576 6604 6574
* 866 1
= 6491 1
* 17 5849
= 6494 1
* 6100 127
* 6217 1
* 5 276
= 6611 6612
spec 85 17 5869
spec 6613 127 6614
* 70 127
= 6508 5863
refl 6616
law 6618
subst 6617 70 6100 6106 6619
= 1 6508
all 5921
spec 86 17 1471
spec 6622 1 6623
spec 6503 127 6624
subst 6621 6616 6608 6625 6619
subst 6609 6616 6610 6620 6626
subst 6609 6610 6576 6615 6627
* 17 276
= 6522 276
refl 6629
law 6631
subst 6630 276 5849 5896 6632
= 5900 5929
spec 6622 127 6623
spec 6634 1 6635
subst 6607 6629 6608 6633 6636
subst 6607 6608 6576 6628 6637
= 6484 64
refl 1097
law 6640
subst 6639 653 866 6585 6641
subst 6569 6606 6576 6638 6642
subst 6569 6576 6570 6605 6643
subst 6569 6570 163 6575 6644
mp 1098 6568 6645
intro 6646
mp 6567 1471 6647
intro 6648
gen 6649
mp 265 1471 6650
intro 6651
dne 6652
intro 6653
gen 6654
gen 6655
gen 6656
mp 1105 6563 6657
intro 6658
= 341 17
imp 6660 89
all 6661
imp 6662 89
= 316 127
imp 6664 89
all 6665
imp 6666 89
= 5920 17
spec 6665 59 1471
* 312 69
= 6670 1
* 821 5
= 6672 1
= 6672 64
refl 5919
law 6675
subst 6674 339 127 1471 6676
subst 6673 276 17 1471 6677
= 1 6672
* 312 70
= 6329 6680
spec 5886 5 5887
spec 6681 1 6682
subst 6679 5919 5920 6683 6676
subst 6671 5919 17 6678 6684
mp 6668 6669 6685
intro 6686
mp 6667 1471 6687
intro 6688
gen 6689
mp 279 1471 6690
intro 6691
dne 6692
mp 6663 1471 6693
intro 6694
gen 6695
mp 279 1471 6696
intro 6697
dne 6698
intro 6699
intro 6700
gen 6701
gen 6702
gen 6703
mp 1096 6659 6704
intro 6705
= 25 17
imp 6707 89
all 6708
imp 6709 89
= 128 127
imp 6711 89
all 6712
imp 6713 89
imp 468 761
all 6715
imp 6716 89
imp 436 6717
imp 6718 89
imp 6719 89
imp 472 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6714 6725
= 25 142
imp 6727 89
all 6728
imp 6729 89
imp 6730 1085
all 6731
spec 1088 5 1471
spec 6732 5 6733
spec 6726 1 6734
spec 107 5 1471
mp 6710 6735 6736
gen 6737
gen 6738
mp 1091 6706 6739
intro 6740
= 25 512
imp 6742 89
all 6743
imp 6744 89
imp 6745 1085
all 6746
all 6747
imp 1088 6748
all 6749
= 25 0
imp 6751 89
all 6752
imp 6753 89
imp 6754 1085
all 6755
all 6756
ind 1088
imp 432 497
all 6759
imp 6760 89
imp 92 6761
imp 6762 89
imp 6763 89
imp 436 6764
imp 6765 89
spec 1083 1 1471
= 70 17
imp 6768 89
all 6769
imp 6770 89
imp 432 432
imp 436 6772
all 6773
imp 6774 89
imp 6771 6775
imp 6776 89
imp 6777 89
imp 266 6778
imp 6779 89
spec 274 5 1471
mp 6754 6781 1471
subst 570 5 0 6782 4573
spec 505 1 1471
subst 6780 0 5 6783 6784
mp 6766 6767 6785
intro 6786
intro 6787
gen 6788
gen 6789
mp 6757 6758 6790
imp 545 4451
= 552 17
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 422 6797
imp 6798 89
imp 551 6799
imp 6800 89
imp 6792 6801
imp 6802 89
imp 6803 89
all 6804
spec 591 1 1471
spec 590 5 6806
imp 490 89
all 6808
imp 6809 89
imp 641 89
all 6811
= 8 142
imp 6813 89
all 6814
imp 6815 89
= 25 312
imp 6817 89
all 6818
imp 6819 89
imp 6820 1085
= 25 791
imp 6822 89
all 6823
imp 6824 89
imp 6825 1085
all 6826
spec 6827 1 1471
spec 6821 17 6828
= 7 681
imp 6830 89
all 6831
imp 6832 89
spec 254 1 1471
spec 253 127 6834
= 128 681
imp 6836 89
all 6837
imp 6838 89
imp 5698 89
all 6840
imp 6841 89
imp 6842 201
imp 1060 6843
= 703 17
imp 6845 89
all 6846
imp 6847 89
imp 123 4560
imp 6848 6849
all 6850
spec 140 208 1471
spec 6851 17 6852
spec 6844 512 6853
mp 6800 1471 1471
intro 6855
intro 6856
mp 6802 1471 6857
intro 6858
dne 6859
= 0 17
imp 6861 89
= 2 127
imp 6863 89
all 6864
imp 6865 89
= 0 1
imp 6867 89
imp 6868 250
imp 112 6869
spec 225 0 1471
spec 6870 17 6871
spec 112 17 1471
mp 6866 6872 6873
refl 0
law 6875
subst 206 0 17 1471 6876
mp 545 1471 6877
intro 6878
mp 6862 6874 6879
mp 551 6860 6880
mp 422 1471 1471
intro 6882
intro 6883
mp 6798 6881 6884
intro 6885
dne 6886
mp 422 6854 6887
mp 6839 6888 1471
mp 6833 6835 6889
mp 6816 6829 6890
imp 1123 625
all 6892
imp 6893 89
imp 472 6894
imp 6895 89
imp 6896 89
imp 468 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
spec 6900 1 1471
= 17 127
imp 6379 6904
+ 316 127
= 6906 142
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 707 6911
imp 6912 89
imp 1870 6913
imp 6914 89
imp 6905 6915
imp 6916 89
imp 1123 436
imp 472 6918
all 6919
imp 6920 89
imp 468 6921
imp 6922 89
imp 6923 89
imp 432 6924
imp 6925 89
imp 6926 6899
imp 6917 6927
= 5 142
imp 6383 6929
+ 962 17
= 6931 312
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 4544 6936
imp 6937 89
imp 1904 6938
imp 6939 89
imp 6930 6940
imp 6941 89
imp 1908 436
imp 432 6943
all 6944
imp 6945 89
imp 1123 6946
imp 6947 89
imp 6948 89
imp 436 6949
imp 6950 89
imp 1908 6918
all 6952
imp 6953 89
imp 468 6954
imp 6955 89
imp 6956 89
imp 1123 6957
imp 6958 89
imp 6951 6959
imp 6942 6960
all 6961
= 791 0
imp 6963 1055
= 184 785
imp 6965 89
all 6966
imp 6967 89
+ 1246 17
= 6969 127
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6968 6974
imp 6975 89
imp 1946 6976
imp 6977 89
imp 6964 6978
imp 6979 89
imp 1950 436
imp 432 6981
all 6982
imp 6983 89
imp 1908 6984
imp 6985 89
imp 6986 89
imp 436 6987
imp 6988 89
imp 1950 482
all 6990
imp 6991 89
imp 432 6992
imp 6993 89
imp 6994 89
imp 1908 6995
imp 6996 89
imp 6989 6997
imp 6980 6998
all 6999
all 7000
spec 1077 127 1471
spec 7001 17 7002
spec 6962 5 7003
spec 6928 1 7004
mp 1072 7005 1471
mp 641 7006 1471
mp 490 6903 7007
intro 7008
mp 6902 1471 7009
intro 7010
gen 7011
mp 6812 6891 7012
intro 7013
dne 7014
mp 6810 1471 7015
intro 7016
gen 7017
mp 6805 6807 7018
intro 7019
dne 7020
mp 1085 1471 7021
intro 7022
subst 6780 0 5 6435 6784
mp 6766 6767 7024
intro 7025
mp 1085 1471 7026
intro 7027
mp 6169 7023 7028
intro 7029
dne 7030
intro 7031
gen 7032
gen 7033
intro 7034
gen 7035
mp 6750 6791 7036
mp 1089 6741 7037
intro 7038
imp 468 6918
all 7040
imp 7041 89
imp 468 7042
imp 7043 89
imp 7044 89
imp 472 7045
imp 7046 89
imp 7047 6899
imp 1123 761
all 7049
imp 7050 89
imp 436 7051
imp 7052 89
imp 7053 89
imp 468 7054
imp 7055 89
imp 432 6918
all 7057
imp 7058 89
imp 468 7059
imp 7060 89
imp 7061 89
imp 436 7062
imp 7063 89
imp 7056 7064
all 7065
spec 780 17 1471
spec 7066 127 7067
spec 7048 1 7068
imp 6926 7047
imp 5604 7070
imp 468 6943
all 7072
imp 7073 89
imp 1123 7074
imp 7075 89
imp 7076 89
imp 472 7077
imp 7078 89
imp 7079 6951
imp 4791 7080
all 7081
imp 472 6981
all 7083
imp 7084 89
imp 1908 7085
imp 7086 89
imp 7087 89
imp 432 7088
imp 7089 89
imp 7090 6989
imp 4842 7091
all 7092
all 7093
spec 646 127 1471
spec 7094 5 7095
spec 7082 17 7096
spec 7071 1 7097
imp 6379 546
+ 316 5
= 7100 142
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 717 7105
imp 7106 89
imp 1870 7107
imp 7108 89
imp 7099 7109
imp 7110 89
= 1009 1295
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7111 7118
imp 569 4561
= 576 312
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 401 7125
imp 7126 89
imp 575 7127
imp 7128 89
imp 7120 7129
imp 7130 89
+ 791 276
= 299 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7131 7139
all 7140
spec 759 17 1471
spec 7141 127 7142
spec 7119 5 7143
mp 1072 7144 1471
mp 5593 7098 7145
mp 641 7146 1471
mp 633 7069 7147
intro 7148
intro 7149
gen 7150
gen 7151
gen 7152
gen 7153
mp 1078 7039 7154
intro 7155
+ 148 316
= 325 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 1043
imp 1043 7164
imp 7166 89
imp 7165 7167
+ 312 17
+ 7169 962
= 961 7170
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 5510
imp 5510 7177
imp 7179 89
imp 7178 7180
imp 7181 89
+ 371 1246
= 1245 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 5514
imp 5514 7190
imp 7192 89
imp 7191 7193
imp 7194 89
all 7195
spec 386 127 1471
spec 7196 17 7197
spec 7182 1 7198
mp 7165 1471 1471
intro 7200
intro 7201
mp 7168 7199 7202
intro 7203
dne 7204
= 961 972
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
= 1 150
refl 25
law 7214
subst 7213 25 5 1471 7215
subst 7212 5 25 7216 1471
mp 7164 7205 7217
intro 7218
mp 1044 1471 7219
mp 7166 1471 1471
intro 7221
intro 7222
mp 7168 7199 7223
intro 7224
dne 7225
mp 1043 7226 1471
subst 7212 25 5 1471 7227
intro 7228
mp 1045 7220 7229
intro 7230
intro 7231
gen 7232
gen 7233
gen 7234
gen 7235
mp 1053 7156 7236
intro 7237
+ 821 823
= 7239 4500
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 717 7247
imp 7248 89
imp 7249 89
all 7250
= 55 51
imp 7252 89
all 7253
imp 7254 89
= 55 312
imp 7256 89
all 7257
imp 7258 89
imp 1123 926
imp 468 7260
all 7261
imp 7262 89
imp 7259 7263
imp 7264 89
imp 7265 89
imp 6059 7266
imp 7267 89
= 5315 1922
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 4548 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 1870 7281
imp 97 7282
imp 7268 7283
= 70 312
imp 7285 89
all 7286
imp 7287 89
= 70 791
imp 7289 89
all 7290
imp 7291 89
imp 1908 432
imp 1123 7293
all 7294
imp 7295 89
imp 7292 7296
imp 7297 89
imp 7298 89
imp 7288 7299
imp 7300 89
= 7 785
imp 7302 89
all 7303
imp 7304 89
= 5325 2200
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7305 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 1904 7318
imp 266 7319
imp 7301 7320
all 7321
imp 1908 473
all 7323
imp 7324 89
imp 464 7325
imp 7326 89
imp 7327 89
imp 7292 7328
imp 7329 89
+ 787 313
= 7331 326
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 652 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 551 7344
imp 266 7345
imp 7330 7346
all 7347
all 7348
spec 914 17 1471
spec 7349 127 7350
spec 7322 51 7351
spec 7284 51 7352
imp 468 438
all 7354
imp 468 927
all 7356
imp 7357 89
imp 97 7358
imp 7359 89
imp 7360 89
imp 6059 7361
imp 7362 89
imp 7355 7363
spec 937 17 1471
spec 7364 127 7365
mp 5831 7366 1471
mp 6068 7353 7367
spec 97 51 1471
mp 7255 7368 7369
mp 1000 7370 1471
imp 1880 2170
imp 7372 89
imp 7373 89
imp 1604 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
+ 3034 823
= 7380 4500
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 717 7388
imp 7389 89
imp 7390 89
all 7391
imp 1123 6060
all 7393
imp 7394 89
imp 6059 7395
imp 7396 89
imp 7397 89
imp 7259 7398
imp 7399 89
= 55 791
imp 7401 89
all 7402
imp 7403 89
imp 1908 7260
all 7405
imp 7406 89
imp 7259 7407
imp 7408 89
imp 7409 89
imp 7404 7410
imp 7411 89
+ 787 801
= 7413 1922
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 4548 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 1870 7426
imp 97 7427
imp 7412 7428
= 70 785
imp 7430 89
all 7431
imp 7432 89
imp 1950 7293
all 7434
imp 7435 89
imp 7292 7436
imp 7437 89
imp 7438 89
imp 7433 7439
imp 7440 89
* 1958 17
+ 7442 1912
= 7443 2200
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7305 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 1904 7456
imp 266 7457
imp 7441 7458
all 7459
= 70 782
imp 7461 89
all 7462
imp 7463 89
imp 2228 473
all 7465
imp 7466 89
imp 464 7467
imp 7468 89
imp 7469 89
imp 7464 7470
imp 7471 89
* 2236 17
+ 7473 313
= 7474 326
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 652 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 551 7487
imp 266 7488
imp 7472 7489
all 7490
all 7491
spec 914 142 1471
spec 7492 127 7493
spec 7460 51 7494
spec 7429 51 7495
imp 1908 438
all 7497
imp 1908 927
all 7499
imp 7500 89
imp 97 7501
imp 7502 89
imp 7503 89
imp 7404 7504
imp 7505 89
imp 7498 7506
spec 937 142 1471
spec 7507 127 7508
mp 1873 7509 1471
mp 7400 7496 7510
mp 7255 7511 7369
mp 1000 7512 1471
imp 2441 89
= 1329 0
* 127 823
+ 6523 7516
= 1 7517
imp 7515 7518
= 246 1273
imp 7520 89
all 7521
imp 7522 89
+ 1276 5
* 312 820
* 142 3034
+ 7525 7526
= 7524 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 1739 7532
imp 7533 89
imp 7523 7534
imp 7535 89
imp 7519 7536
imp 7537 89
imp 7538 89
all 7539
= 1 7527
imp 569 7541
* 785 142
* 791 7543
* 782 127
* 312 7545
+ 7544 7546
= 576 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 401 7552
imp 7553 89
imp 575 7554
imp 7555 89
imp 7542 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
* 17 316
+ 6522 7562
spec 591 7563 1471
spec 7561 1004 7564
imp 2433 89
imp 2449 7566
imp 7567 89
imp 7568 89
imp 2085 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
spec 7572 1 1471
mp 7535 1471 1471
intro 7576
intro 7577
mp 7537 1471 7578
intro 7579
dne 7580
= 246 1912
imp 7582 89
all 7583
imp 7584 89
imp 250 7585
imp 2224 7586
spec 945 791 1471
spec 7587 312 7588
mp 1946 7589 1471
mp 1904 7590 1471
mp 7523 7581 7591
mp 7533 7592 4336
intro 7593
dne 7594
mp 1739 1471 7595
+ 7547 1912
= 7597 2426
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
+ 7547 789
= 1913 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
* 785 783
* 791 2231
+ 7613 7614
+ 7615 1961
= 2884 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
+ 7615 1959
= 7624 2845
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 2891
imp 7623 7632
spec 3006 1 3007
spec 3232 7517 7634
spec 7633 142 7635
+ 7547 1679
= 1754 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
= 1961 2022
imp 7645 89
all 7646
imp 7647 89
imp 2400 2883
imp 7648 7649
all 7650
= 2239 127
imp 7652 89
all 7653
imp 7654 89
imp 349 2910
imp 7655 7656
all 7657
all 7658
spec 623 791 1471
spec 7659 1329 7660
spec 7651 1 7661
spec 4873 7517 7662
= 1329 1329
spec 4863 312 1471
refl 1329
law 7666
mp 7664 7665 7667
intro 7668
mp 4865 7663 7669
= 1273 0
imp 7671 7541
= 246 1676
imp 7673 89
all 7674
imp 7675 89
+ 1679 5
= 7677 7547
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 2085 7682
imp 7683 89
imp 7676 7684
imp 7685 89
imp 7672 7686
imp 7687 89
+ 7615 2025
= 2100 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7688 7696
= 1 7547
imp 569 7698
= 576 7615
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 401 7704
imp 7705 89
imp 575 7706
imp 7707 89
imp 7699 7708
imp 7709 89
* 1958 791
* 782 7711
* 2236 312
* 785 7713
+ 7712 7714
+ 7715 276
= 299 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7710 7723
all 7724
spec 759 7517 1471
spec 7725 1329 7726
spec 7697 1 7727
mp 7538 7728 1471
mp 7644 7670 7729
mp 7612 7636 7730
+ 142 0
add0 142
law 7733
+ 785 0
+ 7735 1961
= 1960 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
refl 7517
law 7744
+ 7546 1912
+ 0 789
= 7746 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
+ 7544 1912
= 7755 2426
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
+ 7613 1959
= 7763 2442
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
+ 7614 1959
= 7771 2845
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
+ 785 17
+ 7779 1961
= 7624 7780
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7778 7787
imp 7770 7788
+ 7712 2237
= 7790 3046
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
+ 7712 127
+ 7798 2237
+ 782 17
+ 7800 2239
= 7799 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 2883 7808
imp 7797 7809
all 7810
* 2236 785
* 1958 7812
+ 7813 2501
= 7814 2504
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
+ 7813 127
+ 7822 2501
+ 148 2503
= 7823 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 2910 7831
imp 7821 7832
all 7833
all 7834
+ 980 3088
+ 148 3090
= 7836 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 3107 7844
imp 3098 7845
all 7846
all 7847
all 7848
spec 995 791 1471
spec 7849 6523 7850
spec 7835 142 7851
spec 7811 7516 7852
spec 7789 0 7853
= 7763 2845
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
spec 53 142 1471
* 785 51
+ 7863 1961
= 1960 7864
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
refl 6523
law 7872
+ 7543 1912
= 7874 2178
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
+ 783 1959
= 7882 3273
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
* 17 783
+ 7890 1959
+ 6012 1961
= 7891 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7889 7899
+ 7711 2237
= 7901 2969
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
* 17 7711
+ 7909 2237
+ 866 2239
= 7910 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7908 7918
all 7919
+ 864 2501
+ 866 2503
= 7921 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 2995 7929
all 7930
all 7931
spec 878 791 1471
spec 7932 821 7933
spec 7920 51 7934
spec 7900 142 7935
mp 7881 7936 1471
subst 7871 6523 6523 7873 7937
subst 7861 6048 142 7862 7938
mp 7762 7854 7939
= 1246 7526
imp 7941 89
all 7942
imp 7943 89
+ 0 1961
= 1960 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 5564 7952
spec 369 791 1471
spec 7953 7516 7954
* 791 163
= 7956 7516
spec 7942 163 1471
* 785 161
= 7959 1
* 5 6170
= 1 7526
= 7526 1
* 5 791
* 127 7964
* 17 785
* 142 7966
= 7967 1
* 6217 791
spec 6500 791 6506
* 163 791
* 161 785
* 1 785
= 7972 7973
refl 7971
law 7975
subst 7974 163 6217 6510 7976
= 1 7972
spec 6516 791 6517
subst 7978 7971 7965 7979 7976
subst 7968 7971 7969 7977 7980
subst 7968 7969 7961 7970 7981
= 7526 341
= 1246 7973
spec 66 791 1471
spec 7984 5 7985
refl 7516
law 7987
subst 7983 823 7964 7986 7988
subst 7963 7965 7961 7982 7989
subst 7962 7516 7961 7990 7988
* 791 6217
* 785 864
= 7993 1
* 5 820
* 17 7543
= 7996 70
spec 7984 127 7985
refl 7995
law 7999
subst 7997 820 6170 7998 8000
* 7964 127
* 7966 1
* 17 1246
= 8003 8004
spec 6504 791 6505
spec 8005 127 8006
* 823 127
* 3034 142
= 8009 5863
refl 8008
law 8011
subst 8010 823 7964 7986 8012
= 1 8009
* 785 70
= 5524 8015
* 1912 1
* 782 59
= 8017 8018
all 8019
spec 86 791 1471
spec 8020 5 8021
spec 8016 127 8022
subst 8014 8008 7992 8023 8012
subst 7994 8008 8002 8013 8024
subst 7994 8002 7995 8007 8025
subst 7994 7995 7961 8001 8026
= 7959 1246
refl 7956
law 8029
subst 8028 163 6217 6510 8030
subst 7960 7992 7961 8027 8031
subst 7960 7961 7516 7991 8032
mp 7957 7958 8033
intro 8034
mp 7944 7955 8035
mp 7754 7940 8036
subst 7743 7517 7517 7745 8037
subst 7631 7732 142 7734 8038
mp 7604 7731 8039
mp 2433 1471 8040
+ 7547 801
= 8042 1247
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
+ 7547 1246
= 1255 8050
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
+ 7615 789
= 3660 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
+ 7615 1912
= 8066 2854
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 4099
imp 8065 8074
spec 3233 1 3234
spec 4682 7517 8076
spec 8075 127 8077
= 789 2022
imp 8079 89
all 8080
imp 8081 89
imp 2400 2891
imp 8082 8083
all 8084
spec 4882 1329 4883
spec 8085 1 8086
spec 4733 7517 8087
= 6324 1329
spec 4723 791 1471
= 1 1273
spec 7984 312 7985
subst 8091 1329 6324 8092 7667
mp 8089 8090 8093
intro 8094
mp 4725 8088 8095
mp 7644 8096 7729
mp 8057 8078 8097
+ 7516 6523
+ 7526 7525
= 8100 1
* 17 4747
+ 7961 8102
= 7527 1
+ 8102 7961
* 127 6324
+ 8106 1
+ 1 8106
= 8107 8108
spec 15 8102 1471
spec 8109 7961 8110
+ 8102 7516
+ 8106 7526
= 8113 8107
refl 8112
law 8115
subst 8114 7516 7961 7990 8116
+ 1 7526
= 7527 8118
= 7525 1
* 312 6170
= 8121 1
* 864 312
* 6175 1
* 127 316
= 8124 8125
spec 6622 142 6623
spec 8126 312 8127
* 798 791
= 8129 4751
refl 6482
law 8131
subst 8130 161 864 6487 8132
= 1 8129
* 798 1
* 312 276
= 8135 8136
spec 5886 17 5887
spec 8137 312 8138
subst 8134 6482 6495 8139 8132
subst 8122 6482 8123 8133 8140
subst 8122 8123 8102 8128 8141
= 7525 316
spec 4752 17 4753
subst 8143 821 1133 8144 7873
subst 8120 6495 8102 8142 8145
subst 8119 6523 8102 8146 7745
subst 8104 8112 8105 8117 8147
subst 8104 8105 8103 8111 8148
subst 7541 7517 8103 8149 7745
+ 7961 6523
* 17 6180
+ 8152 7525
+ 8152 1
= 8153 8154
refl 8151
law 8156
subst 8155 6523 8102 8146 8157
+ 1 7525
= 8100 8159
refl 8099
law 8161
subst 8160 7516 7961 7990 8162
subst 8101 8151 8103 8158 8163
subst 8101 8103 7517 8150 8164
+ 7614 7613
+ 8166 1912
= 8167 2854
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
+ 127 0
add0 127
law 8176
+ 791 0
+ 8178 789
= 1913 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
+ 7544 801
+ 0 1246
= 8187 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
+ 7546 801
= 8196 1247
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
+ 7614 1912
= 8204 2426
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
+ 7613 1912
= 8212 2854
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
+ 791 17
+ 8220 789
= 8167 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8219 8228
imp 8211 8229
+ 7714 1959
= 8231 2442
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
+ 7714 127
+ 8239 1959
= 8240 7780
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 2891 8247
imp 8238 8248
all 8249
* 2500 791
* 782 8251
+ 8252 2237
= 8253 2240
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
+ 8252 127
+ 8261 2237
+ 148 2239
= 8262 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 2883 8270
imp 8260 8271
all 8272
all 8273
+ 980 2501
= 8275 7824
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 2910 8282
imp 3321 8283
all 8284
all 8285
all 8286
spec 995 312 1471
spec 8287 7516 8288
spec 8274 127 8289
spec 8250 6523 8290
spec 8230 0 8291
= 8204 2854
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
* 127 51
spec 53 127 1471
* 791 51
+ 8302 789
= 1913 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
+ 7545 801
= 8311 2162
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
+ 2231 1912
= 8319 2178
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
* 17 2231
+ 8327 1912
+ 6012 789
= 8328 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8326 8336
+ 7713 1959
= 8338 2464
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
* 17 7713
+ 8346 1959
= 8347 5376
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 8345 8354
all 8355
+ 864 2237
= 8357 7911
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 3222 8364
all 8365
all 8366
spec 878 312 1471
spec 8367 823 8368
spec 8356 51 8369
spec 8337 127 8370
mp 8318 8371 1471
subst 8310 7516 7516 7988 8372
subst 8299 8300 127 8301 8373
mp 8203 8292 8374
= 962 7525
imp 8376 89
all 8377
imp 8378 89
= 1913 7747
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 5523 8386
spec 369 312 1471
spec 8387 6523 8388
* 312 161
= 8390 6523
spec 8377 161 1471
* 791 798
= 8393 1
= 1 7525
subst 8395 6523 8102 8146 7873
* 312 864
* 791 6175
= 8398 1
* 17 1004
* 127 1329
= 8401 276
refl 8400
law 8403
subst 8402 1004 4747 4754 8404
* 1133 142
* 6170 1
* 127 962
= 8407 8408
spec 6622 312 6623
spec 8409 142 8410
* 821 142
* 820 312
= 8413 5856
refl 8412
law 8415
subst 8414 821 1133 8144 8416
= 1 8413
* 820 1
* 791 276
= 8419 8420
* 801 1
* 785 59
= 8422 8423
all 8424
spec 86 312 1471
spec 8425 17 8426
spec 8421 142 8427
subst 8418 8412 8397 8428 8416
subst 8399 8412 8406 8417 8429
subst 8399 8406 8400 8411 8430
subst 8399 8400 8102 8405 8431
= 8393 962
refl 8390
law 8434
subst 8433 161 864 6487 8435
subst 8394 8397 8102 8432 8436
subst 8394 8102 6523 8396 8437
mp 8391 8392 8438
intro 8439
mp 8379 8389 8440
mp 8195 8375 8441
subst 8186 8099 8099 8162 8442
subst 8174 8175 127 8177 8443
subst 2433 8099 7517 8165 8444
subst 8073 127 127 4563 8445
mp 8049 8098 8446
mp 1880 8041 8447
intro 8448
mp 2436 7596 8449
intro 8450
mp 2439 7575 8451
intro 8452
mp 7574 1471 8453
intro 8454
gen 8455
mp 7540 7565 8456
intro 8457
dne 8458
intro 8459
mp 7387 1471 1471
intro 8461
intro 8462
mp 7389 1471 8463
intro 8464
dne 8465
mp 7387 8460 8466
intro 8467
mp 717 1471 1471
intro 8469
intro 8470
mp 7389 1471 8471
intro 8472
dne 8473
mp 717 8468 8474
intro 8475
mp 7390 8476 1471
mp 7514 1471 8477
intro 8478
gen 8479
mp 7392 7513 8480
intro 8481
dne 8482
intro 8483
mp 7246 1471 1471
intro 8485
intro 8486
mp 7248 1471 8487
intro 8488
dne 8489
mp 7246 8484 8490
intro 8491
mp 7248 1471 8471
intro 8493
dne 8494
mp 717 8492 8495
intro 8496
mp 7249 8497 1471
mp 7379 1471 8498
intro 8499
gen 8500
mp 7251 7371 8501
intro 8502
dne 8503
intro 8504
mp 5831 8505 5988
intro 8506
intro 8507
intro 8508
gen 8509
gen 8510
gen 8511
gen 8512
mp 1039 7238 8513
intro 8514
+ 142 127
+ 8516 823
= 8517 982
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
+ 8516 962
= 981 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
+ 791 142
+ 8533 801
+ 312 142
+ 8535 1246
= 8534 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
+ 8535 801
= 8544 4509
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
= 8534 4509
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8551 8558
imp 8543 8559
+ 785 312
+ 8561 1912
= 8562 2200
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
= 8562 2854
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 4099 8576
imp 8569 8577
all 8578
spec 4683 150 4684
spec 8579 18 8580
spec 8560 25 8581
+ 8220 801
+ 7169 1246
= 8583 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 5314 8591
+ 7779 1912
+ 371 789
= 8593 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 4662 8601
all 8602
+ 148 1959
+ 371 1961
= 8604 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 4679 8612
all 8613
all 8614
spec 959 142 1471
spec 8615 127 8616
spec 8603 17 8617
spec 8592 5 8618
mp 970 8619 1471
mp 8532 8582 8620
+ 311 801
+ 315 1246
= 8622 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 4702 8630
+ 17 312
+ 8632 1912
+ 315 789
= 8633 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 4711 8641
all 8642
+ 311 1959
+ 315 1961
= 8644 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 4679 8652
all 8653
all 8654
spec 366 142 1471
spec 8655 5 8656
spec 8643 1 8657
spec 8631 17 8658
mp 979 8659 1471
mp 8524 8621 8660
intro 8661
intro 8662
gen 8663
gen 8664
gen 8665
gen 8666
gen 8667
mp 996 8515 8668
intro 8669
+ 980 894
= 8671 8525
imp 8672 89
all 8673
imp 8674 89
spec 8541 5 1471
spec 8673 1 1471
= 8671 1
+ 325 17
+ 312 894
+ 8680 127
= 8681 1
+ 326 17
+ 4530 127
= 8684 1
+ 5856 315
= 1 8517
= 8517 1
+ 315 5856
+ 127 142
+ 8690 7964
= 8691 1
+ 5856 127
+ 17 8693
+ 7964 1
+ 127 8695
+ 7964 128
= 8696 8697
+ 142 8
+ 5 143
= 8699 8700
all 8701
spec 34 17 1471
spec 8702 5856 8703
spec 8698 127 8704
+ 127 5856
+ 17 8706
+ 142 7964
+ 127 8708
= 8709 128
+ 1 142
= 143 8711
spec 15 127 1471
spec 8712 5856 8713
refl 8707
law 8715
subst 8710 8706 8693 8714 8716
+ 8690 1
+ 127 143
= 8718 8719
+ 142 5
+ 8721 1
= 8722 8699
all 8723
spec 23 17 1471
spec 8724 127 8725
spec 8720 5856 8726
subst 8692 8707 8694 8717 8727
subst 8692 8694 8686 8705 8728
+ 8690 823
= 8730 8718
spec 4752 1 4753
refl 317
law 8733
subst 8731 316 5856 8732 8734
+ 1 823
= 8517 8736
spec 8712 17 8713
refl 948
law 8739
subst 8737 371 315 8738 8740
subst 8688 317 8689 8735 8741
subst 8688 8689 8686 8729 8742
subst 8687 948 8686 8743 8740
+ 8693 17
+ 7964 142
+ 8746 127
= 8747 1
+ 5856 371
+ 7964 8516
= 8750 8695
refl 8749
law 8752
subst 8751 371 315 8738 8753
+ 8746 1
+ 7964 143
= 8755 8756
+ 7966 5
+ 8758 1
+ 7966 8
= 8759 8760
all 8761
spec 23 5856 1471
spec 8762 127 8763
spec 8757 17 8764
subst 8748 8749 8686 8754 8765
+ 1 127
= 8684 8767
= 4530 1
= 4530 143
refl 326
law 8771
subst 8770 316 5856 8732 8772
subst 8769 8706 8693 8714 8773
refl 8683
law 8775
subst 8768 326 8693 8774 8776
subst 8685 8745 8686 8766 8777
subst 8685 8686 948 8744 8778
= 8681 8767
refl 8679
law 8781
subst 8780 325 326 1471 8782
subst 8682 8683 948 8779 8783
+ 5865 311
= 1 8681
+ 5865 142
+ 8787 17
* 17 791
+ 8789 312
+ 8790 127
= 8791 1
+ 5865 148
+ 8789 980
+ 8789 1
= 8794 8795
+ 312 1
+ 1 312
= 8797 8798
spec 15 142 1471
spec 8799 17 8800
refl 8793
law 8802
subst 8796 148 311 8801 8803
+ 8790 1
+ 8789 8797
= 8805 8806
* 127 785
+ 8808 5
+ 8809 1
+ 8808 8
= 8810 8811
all 8812
spec 23 5865 1471
spec 8813 142 8814
spec 8807 17 8815
subst 8792 8793 8785 8804 8816
= 8680 1
+ 142 5865
spec 8799 5865 8800
= 8680 8797
spec 4752 5 4753
refl 325
law 8823
subst 8821 313 5865 8822 8824
subst 8818 8819 8787 8820 8825
subst 8780 325 8787 8826 8782
subst 8682 8788 8785 8817 8827
subst 8786 8679 8785 8828 8782
+ 311 5865
+ 127 312
+ 8831 8789
= 8832 1
+ 17 8787
+ 127 8795
+ 8789 128
= 8835 8836
spec 8702 5865 8703
spec 8837 142 8838
+ 17 8819
+ 312 8789
+ 127 8841
= 8842 128
refl 8840
law 8844
subst 8843 8819 8787 8820 8845
+ 8831 1
+ 127 8797
= 8847 8848
spec 8724 142 8725
spec 8849 5865 8850
subst 8833 8840 8834 8846 8851
subst 8833 8834 8785 8839 8852
+ 8831 894
= 8854 8847
refl 314
law 8856
subst 8855 313 5865 8822 8857
+ 1 894
= 8671 8859
refl 947
law 8861
subst 8860 148 311 8801 8862
subst 8678 314 8830 8858 8863
subst 8678 8830 8785 8853 8864
subst 8678 8785 8679 8829 8865
subst 8678 8679 948 8784 8866
mp 949 8677 8867
intro 8868
mp 8675 8676 8869
intro 8870
mp 8543 1471 8871
intro 8872
gen 8873
mp 329 1471 8874
intro 8875
dne 8876
mp 8532 1471 8877
intro 8878
gen 8879
mp 332 1471 8880
intro 8881
dne 8882
intro 8883
gen 8884
gen 8885
gen 8886
gen 8887
mp 960 8670 8888
intro 8889
+ 3162 1
= 8891 69
imp 8892 89
all 8893
imp 8894 89
= 246 3162
imp 8896 89
all 8897
imp 8898 89
= 8891 5
imp 8900 89
all 8901
imp 8902 89
imp 8903 250
imp 8899 8904
spec 1494 3162 1495
spec 8905 59 8906
= 51 3162
imp 4445 250
spec 125 51 1471
spec 8909 3162 8910
mp 8908 8911 3349
mp 8899 8907 8912
= 8891 163
imp 8914 89
all 8915
imp 8916 89
imp 250 8917
imp 551 8918
+ 3261 1
= 8920 339
imp 8921 89
all 8922
imp 8923 89
imp 123 8924
imp 1000 8925
all 8926
= 8920 163
imp 8928 89
all 8929
imp 8930 89
imp 123 8931
imp 551 8932
all 8933
all 8934
spec 172 51 1471
spec 8935 5 8936
spec 8927 51 8937
spec 8919 1 8938
mp 575 8939 1471
mp 250 8940 1471
mp 8895 8913 8941
intro 8942
intro 8943
gen 8944
gen 8945
mp 946 8890 8946
intro 8947
spec 97 5 1471
mp 922 1471 8949
spec 97 1 1471
mp 97 1471 8951
spec 917 1 1471
spec 916 51 8953
spec 1175 1 1471
mp 432 8955 1471
mp 436 8956 1471
mp 437 8954 8957
intro 8958
intro 8959
gen 8960
mp 929 8952 8961
intro 8962
mp 932 8950 8963
intro 8964
intro 8965
gen 8966
gen 8967
mp 938 8948 8968
intro 8969
spec 92 5 1471
subst 288 5 1 1471 8971
intro 8972
gen 8973
gen 8974
mp 918 8970 8975
intro 8976
= 7380 963
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 717 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
= 7380 1295
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
all 7421
imp 9000 89
imp 1870 9001
imp 6959 9002
imp 1950 761
all 9004
imp 9005 89
imp 436 9006
imp 9007 89
imp 9008 89
imp 1908 9009
imp 9010 89
+ 7442 339
= 9012 351
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 575 9022
imp 9011 9023
all 9024
spec 862 142 1471
spec 9025 127 9026
spec 9003 17 9027
mp 1132 9028 1471
mp 1000 9029 1471
= 7413 1247
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
imp 4548 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
= 1 6142
imp 6383 9044
+ 962 5
= 9046 866
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 4548 9051
imp 9052 89
imp 1904 9053
imp 9054 89
imp 9045 9055
imp 9056 89
imp 9057 89
all 9058
imp 569 6433
= 576 5846
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 401 9065
imp 9066 89
imp 575 9067
imp 9068 89
imp 9060 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
spec 591 64 1471
spec 9074 142 9075
= 7443 2426
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 7305 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
spec 9087 1 1471
mp 9054 1471 1471
intro 9091
intro 9092
mp 9056 1471 9093
intro 9094
dne 9095
mp 1904 9096 1471
mp 4548 1471 1471
intro 9098
intro 9099
mp 9052 9097 9100
intro 9101
dne 9102
mp 4548 1471 9103
* 782 5846
+ 9105 801
= 9106 1247
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
+ 9105 1246
= 7413 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
* 1958 127
+ 9122 1912
* 1958 4747
+ 9124 789
= 9123 9125
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
+ 9124 1912
= 9133 2854
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
= 9123 2854
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9140 9147
imp 9132 9148
+ 2495 1959
= 9150 2464
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
= 9150 2845
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 2891 9164
imp 9157 9165
all 9166
* 791 6142
spec 3233 962 3234
spec 9167 9168 9169
spec 9149 127 9170
+ 5846 1246
= 1255 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
+ 4747 789
= 3660 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
+ 866 1912
+ 8102 789
= 9188 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9187 9196
spec 8367 1 8368
spec 5385 6142 9198
spec 9197 791 9199
imp 6963 6433
+ 1246 5
= 9202 5846
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 7305 9207
imp 9208 89
imp 1946 9209
imp 9210 89
imp 9201 9211
imp 9212 89
= 1913 9180
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9213 9220
= 1 5846
imp 569 9222
= 576 4747
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 401 9228
imp 9229 89
imp 575 9230
imp 9231 89
imp 9223 9232
imp 9233 89
+ 6324 276
= 299 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9234 9242
all 9243
spec 759 6142 1471
spec 9244 312 9245
spec 9221 1 9246
mp 9057 9247 1471
mp 9179 9200 9248
mp 9121 9171 9249
+ 5286 789
= 1913 9251
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
* 823 17
* 3034 127
= 9260 1
* 5 8789
* 785 866
= 1 9263
= 9263 1
* 5 894
* 17 796
= 9267 70
spec 7984 17 7985
refl 9266
law 9270
subst 9268 894 8789 9269 9271
* 7964 17
spec 8005 17 8006
= 9260 5849
refl 9259
law 9276
subst 9275 823 7964 7986 9277
= 1 9260
spec 8016 17 8022
subst 9279 9259 9168 9280 9277
subst 9265 9259 9273 9278 9281
subst 9265 9273 9266 9274 9282
subst 9265 9266 9262 9272 9283
refl 9168
law 9285
subst 9264 9168 9262 9284 9286
* 7966 127
= 9288 1
subst 9289 9266 9262 9272 9274
subst 9261 9273 9262 9290 9278
subst 9261 9262 9168 9287 9291
+ 791 1246
= 8311 9293
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
+ 785 789
= 8319 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
* 2231 17
+ 9309 1912
+ 3034 789
= 9310 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9308 9318
* 7713 17
+ 9320 1959
= 9321 5337
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 8345 9328
all 9329
+ 161 2237
+ 653 2239
= 9331 9332
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 3222 9339
all 9340
all 9341
spec 892 312 1471
spec 9342 823 9343
spec 9330 142 9344
spec 9319 17 9345
mp 9300 9346 1471
subst 9258 9259 9168 9292 9347
subst 9140 161 127 1471 9348
mp 9113 9250 9349
mp 9037 9104 9350
intro 9351
mp 9040 9090 9352
intro 9353
mp 9089 1471 9354
intro 9355
gen 9356
mp 9059 9076 9357
intro 9358
dne 9359
mp 9043 1471 9360
intro 9361
gen 9362
mp 8999 9030 9363
intro 9364
dne 9365
mp 8990 1471 9366
intro 9367
gen 9368
mp 265 1471 9369
intro 9370
dne 9371
intro 9372
intro 9373
intro 9374
gen 9375
gen 9376
gen 9377
gen 9378
mp 915 8977 9379
intro 9380
* 791 653
+ 798 9382
= 9383 5251
imp 9384 89
all 9385
imp 9386 89
spec 5266 69 1471
+ 161 6670
+ 653 6680
= 9389 9390
spec 9385 70 1471
= 9383 1
* 325 17
* 8680 127
= 9395 1
* 326 17
* 4530 127
= 9398 1
* 1 1133
+ 9400 866
+ 708 7956
= 1 9402
= 9402 1
+ 866 9400
+ 5846 1
+ 1 5846
= 9406 9407
spec 15 866 1471
spec 9408 9400 9409
+ 866 6680
+ 5846 7956
= 9412 9406
= 7956 1
* 312 6100
= 7992 1
* 1 821
= 7995 59
refl 9417
law 9419
subst 9418 821 1133 8144 9420
* 5856 17
* 7964 1
* 5 962
= 9423 9424
spec 85 312 5869
spec 9425 17 9426
* 316 17
= 8008 5849
refl 9428
law 9430
subst 9429 316 5856 8732 9431
= 1 8008
spec 8425 1 8426
spec 5885 17 9434
subst 9433 9428 9415 9435 9431
subst 9416 9428 9422 9432 9436
subst 9416 9422 9417 9427 9437
subst 9416 9417 9400 9421 9438
= 7956 962
refl 6680
law 9441
subst 9440 70 6100 6106 9442
subst 9414 9415 9400 9439 9443
refl 9411
law 9445
subst 9413 6680 9400 9444 9446
+ 1 7956
= 9402 9448
refl 9390
law 9450
subst 9449 653 866 6585 9451
subst 9404 9411 9405 9447 9452
subst 9404 9405 9401 9410 9453
subst 9403 9390 9401 9454 9451
* 8693 17
* 8746 127
= 9457 1
+ 9422 653
+ 8002 708
= 9460 1
+ 9400 653
+ 7961 708
+ 7961 1
= 9463 9464
refl 9462
law 9466
subst 9465 653 866 6585 9467
+ 1 708
= 9460 9469
= 8002 1
subst 9471 9417 9400 9421 9427
refl 9459
law 9473
subst 9470 9422 9400 9472 9474
subst 9461 9462 9401 9468 9475
* 8746 1
+ 9423 341
= 9477 9478
* 8758 1
+ 8003 59
= 9480 9481
all 9482
spec 80 5856 1471
spec 9483 127 9484
spec 9479 17 9485
subst 9458 9459 9401 9476 9486
= 9398 5849
refl 9397
law 9489
subst 9488 326 8693 8774 9490
subst 9399 9456 9401 9487 9491
subst 9399 9401 9390 9455 9492
= 9395 5849
refl 9394
law 9495
subst 9494 325 326 1471 9496
subst 9396 9397 9390 9493 9497
* 5 1133
+ 9499 864
= 1 9395
* 8787 17
* 8790 127
= 9503 1
* 5865 17
+ 9505 161
* 8789 127
+ 9507 798
= 9508 1
+ 9499 161
* 17 6170
+ 9511 798
+ 9511 1
= 9512 9513
refl 9510
law 9515
subst 9514 161 864 6487 9516
= 9508 799
= 9507 1
* 5 821
* 17 820
= 9521 70
refl 9520
law 9523
subst 9522 821 1133 8144 9524
* 8789 1
* 17 962
= 9526 9527
spec 6504 312 6505
spec 9528 17 9529
subst 9519 9520 9499 9525 9530
refl 9506
law 9532
subst 9518 9505 9499 9531 9533
subst 9509 9510 9500 9517 9534
* 8790 1
+ 9526 316
= 9536 9537
* 8809 1
* 8808 1
+ 9540 59
= 9539 9541
all 9542
spec 80 5865 1471
spec 9543 142 9544
spec 9538 17 9545
subst 9504 9506 9500 9535 9546
subst 9494 325 8787 8826 9496
subst 9396 9502 9500 9547 9548
subst 9501 9394 9500 9549 9496
+ 864 9499
+ 6175 1
+ 1 6175
= 9552 9553
spec 15 864 1471
spec 9554 9499 9555
+ 864 6670
+ 6175 9382
= 9558 9552
= 9382 1
* 312 6142
* 791 866
= 9562 1
* 313 17
* 894 127
= 9565 5849
refl 9564
law 9567
subst 9566 313 5865 8822 9568
= 1 9565
* 791 70
= 6335 9571
spec 8425 5 8426
spec 9572 17 9573
subst 9570 9564 9561 9574 9568
subst 9563 9564 9505 9569 9575
subst 9563 9505 9520 9530 9576
subst 9563 9520 9499 9525 9577
= 9382 962
spec 6104 5 6105
refl 6670
law 9581
subst 9579 69 6142 9580 9582
subst 9560 9561 9499 9578 9583
refl 9557
law 9585
subst 9559 6670 9499 9584 9586
+ 1 9382
= 9383 9588
refl 9389
law 9590
subst 9589 161 864 6487 9591
subst 9393 9557 9551 9587 9592
subst 9393 9551 9500 9556 9593
subst 9393 9500 9394 9550 9594
subst 9393 9394 9390 9498 9595
mp 9391 9392 9596
intro 9597
mp 9387 9388 9598
intro 9599
mp 5268 1471 9600
intro 9601
gen 9602
mp 329 1471 9603
intro 9604
dne 9605
mp 5258 1471 9606
intro 9607
gen 9608
mp 332 1471 9609
intro 9610
dne 9611
intro 9612
gen 9613
gen 9614
gen 9615
gen 9616
mp 893 9381 9617
intro 9618
+ 6175 823
+ 5846 962
= 9620 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
+ 6185 801
+ 4747 1246
= 9629 9630
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
= 9558 9621
imp 9638 89
all 9639
imp 9640 89
spec 9635 69 1471
= 9557 9411
spec 9639 70 1471
= 9558 1
* 17 325
* 127 8680
= 9647 1
* 17 326
* 127 4530
= 9650 1
= 1 9412
= 9412 1
subst 9653 9405 9401 9410 9447
subst 9652 9411 9401 9654 9446
* 17 8693
* 127 8746
= 9657 1
* 17 5856
+ 9659 866
+ 7965 5846
= 9661 9407
= 7965 1
* 6100 312
spec 6613 312 6614
* 70 312
= 7971 4751
refl 9666
law 9668
subst 9667 70 6100 6106 9669
= 1 7971
spec 6503 312 6624
subst 9671 9666 9659 9672 9669
subst 9663 9666 9664 9670 9673
subst 9663 9664 9400 9665 9674
refl 9660
law 9676
subst 9662 9659 9400 9675 9677
* 127 8695
+ 7965 276
= 9679 9680
* 142 8
+ 339 341
= 9682 9683
all 9684
spec 74 17 1471
spec 9685 5856 9686
spec 9681 127 9687
subst 9658 9660 9401 9678 9688
= 9650 276
refl 9649
law 9691
subst 9690 326 8693 8774 9692
subst 9651 9656 9401 9689 9693
subst 9651 9401 9411 9655 9694
= 9647 276
refl 9646
law 9697
subst 9696 325 326 1471 9698
subst 9648 9649 9411 9695 9699
= 1 9647
* 17 8787
* 127 8790
= 9703 1
* 17 5865
+ 9705 864
* 127 8789
+ 9707 6175
= 9708 9553
= 9707 1
* 6142 312
= 6606 6629
spec 6504 17 6505
spec 9712 312 9713
* 69 312
* 653 791
= 9716 4751
refl 9715
law 9718
subst 9717 69 6142 9580 9719
= 1 9716
= 1097 6570
spec 6622 5 6623
spec 9722 312 9723
subst 9721 9715 9705 9724 9719
subst 9710 9715 9711 9720 9725
subst 9710 9711 9499 9714 9726
refl 9706
law 9728
subst 9709 9705 9499 9727 9729
* 127 8795
+ 9707 276
= 9731 9732
spec 9685 5865 9686
spec 9733 142 9734
subst 9704 9706 9500 9730 9735
subst 9696 325 8787 8826 9698
subst 9648 9702 9500 9736 9737
subst 9701 9646 9500 9738 9698
subst 9645 9551 9500 9556 9587
subst 9645 9500 9646 9739 9740
subst 9645 9646 9411 9700 9741
mp 9643 9644 9742
intro 9743
mp 9641 9642 9744
intro 9745
mp 9637 1471 9746
intro 9747
gen 9748
mp 329 1471 9749
intro 9750
dne 9751
mp 9628 1471 9752
intro 9753
gen 9754
mp 332 1471 9755
intro 9756
dne 9757
intro 9758
gen 9759
gen 9760
gen 9761
gen 9762
mp 879 9619 9763
intro 9764
+ 796 894
+ 801 962
+ 9767 142
= 9766 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 490 9781
+ 7545 821
+ 1912 316
+ 9784 142
= 9783 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 7056 9798
all 9799
spec 846 17 1471
spec 9800 5 9801
spec 9782 1 9802
mp 769 9803 1471
= 895 5586
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 8999 89
= 7413 9293
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
= 7443 9301
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
= 791 208
imp 9836 89
all 9837
spec 251 312 1471
mp 1904 9839 1471
+ 7473 1959
+ 782 1961
= 9841 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
+ 791 864
* 1958 9853
+ 9854 1912
= 9855 9301
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
+ 142 6100
spec 9850 9863 1471
+ 312 6217
* 782 9865
+ 9866 7543
= 9867 9293
imp 9868 89
all 9869
imp 9870 89
spec 9860 127 1471
* 785 9863
+ 9873 820
+ 3034 5
* 791 9875
+ 312 9876
= 9874 9877
spec 9869 9875 1471
= 9867 1
+ 7543 820
* 1246 17
+ 9881 9882
+ 783 7543
* 1912 127
+ 9884 9885
= 9886 1
+ 7380 312
+ 9888 9882
+ 7545 6100
+ 9890 791
+ 9891 9885
+ 7545 17
* 1 9893
+ 791 9894
= 9892 9895
subst 3139 791 208 1471 3141
* 6 17
+ 7545 9898
+ 9899 791
+ 9900 9885
= 9901 1
* 1 7966
+ 7966 312
+ 5 9904
+ 9903 9905
+ 64 9906
* 208 9875
+ 312 9908
* 6 9893
+ 791 9910
= 1 9911
= 9911 1
+ 5 7966
+ 9903 9914
+ 64 9915
+ 312 9916
* 127 782
* 5 9918
+ 17 9918
+ 9919 9920
+ 6142 9921
+ 791 9922
= 9923 1
+ 312 9915
+ 64 9925
+ 791 9921
+ 6142 9927
+ 6142 1
= 9928 9929
= 9927 1
+ 312 9914
+ 9903 9932
+ 791 9920
+ 9919 9934
+ 9919 1
= 9935 9936
= 9934 1
+ 312 7966
+ 5 9939
+ 791 9918
+ 17 9941
= 9942 25
+ 791 1
+ 1 791
= 9944 9945
spec 15 312 1471
spec 9946 7966 9947
refl 9940
law 9949
subst 9943 9939 9904 9948 9950
+ 791 25
+ 17 9944
= 9952 9953
+ 785 8
+ 785 1
+ 5 9956
= 9955 9957
all 9958
spec 34 312 1471
spec 9959 5 9960
spec 9954 7966 9961
subst 9938 9940 9905 9951 9962
refl 9933
law 9964
subst 9937 9932 9905 9963 9965
+ 791 9936
+ 9919 9944
= 9967 9968
spec 9959 9903 9960
spec 9969 9914 9970
subst 9931 9933 9906 9966 9971
refl 9926
law 9973
subst 9930 9925 9906 9972 9974
+ 791 9929
+ 6142 9944
= 9976 9977
spec 9959 64 9960
spec 9978 9915 9979
subst 9924 9926 9907 9975 9980
= 9911 9944
= 9910 1
* 246 9914
* 4981 9920
= 9985 1
+ 64 9903
+ 9914 9987
+ 6142 9919
+ 9920 9989
= 9990 1
+ 9903 7966
+ 64 9992
+ 5 9993
+ 9919 9918
+ 6142 9995
+ 17 9996
= 9997 1
+ 5 9992
+ 64 9999
+ 17 9995
+ 6142 10001
= 10002 9929
+ 17 9936
+ 9919 25
= 10004 10005
+ 127 8
+ 5 128
= 10007 10008
all 10009
spec 34 5 1471
spec 10010 9903 10011
spec 10006 7966 10012
refl 10000
law 10014
subst 10003 9999 9915 10013 10015
+ 17 9929
+ 6142 25
= 10017 10018
spec 10010 64 10011
spec 10019 9992 10020
subst 9998 10000 9916 10016 10021
+ 7966 9987
+ 5 10023
+ 9918 9989
+ 17 10025
= 10026 25
= 10025 1
+ 7966 9903
+ 64 10029
+ 9918 9919
+ 6142 10031
= 10032 9929
+ 9918 1
+ 1 9918
= 10034 10035
spec 15 7966 1471
spec 10036 9903 10037
refl 10030
law 10039
subst 10033 10029 9992 10038 10040
+ 9918 9929
+ 6142 10034
= 10042 10043
* 142 1958
+ 10045 8
+ 10045 1
+ 5 10047
= 10046 10048
all 10049
spec 34 7966 1471
spec 10050 64 10051
spec 10044 9903 10052
subst 10028 10030 9993 10041 10053
refl 10024
law 10055
subst 10027 10023 9993 10054 10056
+ 9920 1
+ 17 10034
= 10058 10059
= 174 10007
all 10061
spec 23 5 1471
spec 10062 7966 10063
spec 10060 9987 10064
subst 9991 10024 9994 10057 10065
subst 9991 9994 9916 10022 10066
* 51 9914
* 1 9914
+ 10068 10069
* 51 9920
* 5 9920
+ 10071 10072
= 10073 1
+ 9914 10069
+ 9920 10072
= 10076 10058
* 5 25
+ 6142 59
= 10078 10079
spec 73 5 5126
spec 10080 7966 10081
refl 10075
law 10083
subst 10077 10069 9987 10082 10084
+ 1 10072
= 10073 10086
= 10071 1
* 51 7966
+ 4987 10089
* 51 9918
+ 3261 10091
= 10092 1
+ 5 10089
+ 17 10091
= 10095 25
spec 56 7966 1471
refl 10094
law 10098
subst 10096 10089 7966 10097 10099
+ 1 10091
= 10092 10101
spec 56 5 1471
refl 10090
law 10104
subst 10102 4987 5 10103 10105
subst 10093 10094 9914 10100 10106
* 51 25
+ 3261 55
= 10108 10109
spec 5155 5 5156
spec 10110 7966 10111
subst 10088 10090 9914 10107 10112
refl 10070
law 10114
subst 10087 10068 9914 10113 10115
subst 10074 10075 9988 10085 10116
spec 5005 9914 5008
subst 9986 10070 9988 10117 10118
subst 9986 9988 9916 10067 10119
* 246 9875
* 4981 9893
= 10122 5003
= 9893 1
spec 10036 5 10037
= 9893 42
* 1 782
= 789 10127
spec 66 785 1471
spec 10128 17 10129
refl 9875
law 10131
subst 10126 3034 7966 10130 10132
subst 10124 8758 9914 10125 10133
refl 10121
law 10135
subst 10123 9875 9914 10134 10136
= 9910 9894
refl 9908
law 10139
subst 10138 208 246 5087 10140
subst 9983 10121 9984 10137 10141
subst 9983 9984 9916 10120 10142
refl 9909
law 10144
subst 9982 9908 9916 10143 10145
subst 9913 9917 9907 9981 10146
subst 9912 9909 9907 10147 10145
+ 64 9905
+ 10149 9903
+ 9918 791
+ 17 10151
+ 6142 10152
+ 10153 9919
= 10154 1
+ 9905 9903
+ 64 10156
+ 10152 9919
+ 6142 10158
= 10159 9929
= 10158 1
+ 9903 9904
+ 5 10162
spec 10006 9904 10012
+ 9904 9903
+ 5 10165
+ 10151 9919
+ 17 10167
= 10168 25
= 10167 1
+ 9903 312
+ 7966 10171
+ 9918 9936
+ 9919 10034
= 10173 10174
spec 10050 9903 10051
spec 10175 312 10176
+ 312 9903
+ 7966 10178
+ 791 9919
+ 9918 10180
= 10181 10034
spec 9946 9903 9947
refl 10179
law 10184
subst 10182 10178 10171 10183 10185
+ 10151 1
+ 9918 9944
= 10187 10188
+ 10045 5
+ 10190 1
= 10191 10046
all 10192
spec 23 7966 1471
spec 10193 312 10194
spec 10189 9903 10195
subst 10170 10179 10172 10186 10196
subst 10170 10172 10162 10177 10197
refl 10166
law 10199
subst 10169 10165 10162 10198 10200
+ 10152 1
+ 17 10187
= 10202 10203
spec 10062 9904 10063
spec 10204 9903 10205
subst 10161 10166 10163 10201 10206
subst 10161 10163 9906 10164 10207
refl 10157
law 10209
subst 10160 10156 9906 10208 10210
+ 10153 1
+ 6142 10202
= 10212 10213
+ 866 5
+ 10215 1
+ 866 8
= 10216 10217
all 10218
spec 23 64 1471
spec 10219 9905 10220
spec 10214 9903 10221
subst 10155 10157 9907 10211 10222
+ 10149 9882
+ 10153 9885
= 10225 10212
= 9885 1
* 7973 17
* 5 782
* 10229 127
= 10230 1
* 1 3034
* 5 7545
= 10233 59
refl 10232
law 10235
subst 10234 3034 7966 10130 10236
* 10229 1
* 5 789
= 10238 10239
spec 85 785 5869
spec 10240 17 10241
subst 10231 10232 9903 10237 10242
= 9885 5849
spec 10128 1 10129
refl 9882
law 10246
subst 10244 1246 7973 10245 10247
subst 10227 10228 9903 10243 10248
refl 10224
law 10250
subst 10226 9882 9903 10249 10251
+ 1 9885
= 9901 10253
+ 3034 4966
+ 10255 312
= 9900 1
+ 64 9914
+ 10258 312
+ 6142 9920
+ 10260 791
= 10261 1
+ 9914 312
+ 64 10263
+ 9920 791
+ 6142 10265
= 10266 9929
spec 10060 312 10064
refl 10264
law 10269
subst 10267 10263 9905 10268 10270
+ 10260 1
+ 6142 10058
= 10272 10273
spec 10219 9914 10220
spec 10274 312 10275
subst 10262 10264 10149 10271 10276
= 9900 9945
= 9899 1
+ 64 5
+ 7966 10280
+ 6142 17
+ 9918 10282
= 10283 1
+ 64 8758
+ 9918 17
+ 6142 10286
= 10287 9929
refl 10285
law 10289
subst 10288 8758 9914 10125 10290
spec 10044 5 10052
subst 10284 10285 10258 10291 10292
+ 7966 4966
+ 9918 9898
= 10295 10034
= 9898 1
* 246 5
* 4981 17
= 10299 1
+ 5 64
spec 5199 64 5200
+ 4987 64
+ 3261 6142
+ 1 6142
= 10304 10305
refl 10303
law 10307
subst 10306 4987 5 10103 10308
spec 5005 5 5008
subst 10300 10303 10301 10309 10310
subst 10300 10301 10280 10302 10311
= 9898 6100
refl 4966
law 10314
subst 10313 208 246 5087 10315
subst 10297 10298 10280 10312 10316
refl 10294
law 10318
subst 10296 4966 10280 10317 10319
+ 1 9898
= 9899 10321
refl 10255
law 10323
subst 10322 3034 7966 10130 10324
subst 10279 10294 10281 10320 10325
subst 10279 10281 10258 10293 10326
refl 10256
law 10328
subst 10278 10255 10258 10327 10329
subst 10257 10259 10149 10277 10330
+ 10256 9882
refl 10332
law 10333
subst 10254 10256 10149 10331 10334
subst 9902 10224 10150 10252 10335
subst 9902 10150 9907 10223 10336
subst 9902 9907 9909 10148 10337
subst 9896 208 791 9897 10338
= 9886 10253
refl 9883
law 10341
subst 10340 9881 9888 1471 10342
subst 9887 9889 9877 10339 10343
+ 6170 6180
+ 9903 10345
= 1 9886
+ 10345 9903
+ 6180 6201
+ 10349 9919
= 10350 1
+ 9903 6180
+ 6170 10352
+ 6180 9936
+ 6180 1
+ 9919 10355
= 10354 10356
+ 6201 8
+ 6201 1
+ 5 10359
= 10358 10360
all 10361
spec 34 6170 1471
spec 10362 9903 10363
spec 10357 6180 10364
+ 6180 9903
+ 6170 10366
+ 6201 9919
+ 6180 10368
= 10369 10355
+ 1 6201
= 10359 10371
spec 15 6180 1471
spec 10372 9903 10373
refl 10367
law 10375
subst 10370 10366 10352 10374 10376
+ 10349 1
+ 6180 10359
= 10378 10379
+ 6201 5
+ 10381 1
= 10382 10358
all 10383
spec 23 6170 1471
spec 10384 6180 10385
spec 10380 9903 10386
subst 10351 10367 10353 10377 10387
subst 10351 10353 10346 10365 10388
+ 10345 9882
+ 10349 9885
= 10391 10378
refl 10390
law 10393
subst 10392 9882 9903 10249 10394
= 9884 1
+ 6180 6170
spec 10372 6170 10373
+ 6180 820
+ 6201 7543
= 10400 10359
refl 10399
law 10402
subst 10401 820 6170 7998 10403
+ 1 7543
= 9884 10405
spec 10128 142 10129
refl 9881
law 10408
subst 10406 7543 6180 10407 10409
subst 10396 10399 10397 10404 10410
subst 10396 10397 10345 10398 10411
subst 10340 9881 10345 10412 10342
subst 9887 10390 10348 10395 10413
subst 9887 10348 10346 10389 10414
subst 10347 9883 10346 10415 10342
+ 10352 6170
+ 9919 6201
+ 10418 6180
= 10419 1
+ 9903 10397
+ 6201 6180
+ 9919 10422
= 10423 9936
refl 10421
law 10425
subst 10424 10397 10345 10398 10426
+ 10418 1
+ 9919 10359
= 10428 10429
* 17 10045
+ 10431 5
+ 10432 1
+ 10431 8
= 10433 10434
all 10435
spec 23 9903 1471
spec 10436 6180 10437
spec 10430 6170 10438
subst 10420 10421 10346 10427 10439
+ 10352 820
+ 10418 7543
= 10442 10428
refl 10441
law 10444
subst 10443 820 6170 7998 10445
= 9867 10405
= 9866 1
+ 6100 142
* 785 10449
+ 6217 312
* 782 10451
= 10452 1
* 785 6100
+ 10454 7543
* 782 6217
+ 10456 783
= 10457 1
+ 9903 7543
+ 9919 783
= 10460 9936
refl 10459
law 10462
subst 10461 7543 6180 10407 10463
+ 1 783
= 10457 10465
= 10456 1
= 1 9885
* 1959 1
* 1958 59
= 10469 10470
all 10471
spec 86 785 1471
spec 10472 1 10473
spec 8019 17 10474
subst 10468 9882 10454 10475 10247
subst 10467 9882 10228 10248 10476
subst 10467 10228 10232 10242 10477
subst 10467 10232 9903 10237 10478
refl 10455
law 10480
subst 10466 10454 9903 10479 10481
subst 10458 10459 10352 10464 10482
+ 6217 1
* 782 10484
+ 10456 789
= 10485 10486
* 1958 8
+ 1959 1961
= 10488 10489
all 10490
spec 74 785 1471
spec 10491 6100 10492
spec 10487 142 10493
subst 10453 10455 10352 10483 10494
= 9866 789
spec 8799 6100 8800
refl 9873
law 10498
subst 10496 9863 10449 10497 10499
subst 10448 10450 10352 10495 10500
refl 9874
law 10502
subst 10447 9873 10352 10501 10503
subst 9880 10441 10417 10446 10504
subst 9880 10417 10346 10440 10505
subst 9880 10346 9883 10416 10506
subst 9880 9883 9877 10344 10507
mp 9878 9879 10508
intro 10509
mp 9871 9872 10510
intro 10511
mp 9862 9864 10512
intro 10513
mp 9852 1471 10514
intro 10515
gen 10516
mp 9838 9840 10517
intro 10518
dne 10519
mp 9835 1471 10520
intro 10521
gen 10522
mp 828 1471 10523
intro 10524
dne 10525
mp 9825 1471 10526
intro 10527
gen 10528
mp 831 1471 10529
intro 10530
dne 10531
mp 9815 1471 10532
intro 10533
gen 10534
mp 834 1471 10535
intro 10536
dne 10537
mp 9814 1471 10538
intro 10539
gen 10540
mp 837 9804 10541
intro 10542
dne 10543
intro 10544
intro 10545
gen 10546
gen 10547
gen 10548
mp 863 9765 10549
intro 10550
= 143 142
imp 10552 89
all 10553
imp 10554 89
imp 10555 9782
= 8797 312
imp 10557 89
all 10558
imp 10559 89
imp 10560 9799
all 10561
= 128 791
imp 10563 89
all 10564
imp 10565 89
imp 10566 839
all 10567
all 10568
spec 843 17 1471
spec 10569 17 10570
spec 10562 5 10571
spec 10556 1 10572
spec 107 17 1471
mp 6714 10573 10574
mp 769 10575 1471
intro 10576
gen 10577
gen 10578
gen 10579
mp 847 10551 10580
intro 10581
imp 6839 839
all 10583
all 10584
all 10585
imp 843 10586
all 10587
= 128 0
imp 10589 89
all 10590
imp 10591 89
imp 10592 839
all 10593
all 10594
all 10595
ind 843
* 312 0
+ 10598 161
+ 313 341
+ 10600 127
= 10599 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
spec 836 0 1471
* 142 0
+ 10613 8300
+ 339 276
+ 10615 17
= 10614 10616
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
spec 10609 51 1471
* 127 0
+ 10625 6012
+ 10625 70
+ 10627 5
= 10626 10628
imp 10629 89
all 10630
imp 10631 89
spec 10621 0 1471
+ 4909 5116
+ 4909 4917
+ 10635 1
= 10634 10636
spec 10630 0 1471
+ 10625 4909
+ 10639 1
= 10626 10640
imp 472 6772
all 10642
imp 10643 89
imp 6771 10644
imp 10645 89
imp 10646 89
imp 464 10647
imp 10648 89
imp 468 432
imp 1123 10650
all 10651
imp 10652 89
imp 460 10653
imp 10654 89
imp 10655 89
imp 7288 10656
imp 10657 89
imp 6899 119
imp 10658 10659
all 10660
imp 1908 482
all 10662
imp 10663 89
imp 432 10664
imp 10665 89
imp 10666 89
imp 1123 10667
imp 10668 89
imp 10669 119
imp 7330 10670
all 10671
all 10672
spec 495 17 1471
spec 10673 5 10674
spec 10661 1 10675
spec 492 5 10676
mp 769 10677 1471
= 276 127
imp 10679 89
all 10680
imp 10681 89
imp 472 472
imp 436 10683
all 10684
imp 10685 89
imp 10682 10686
imp 10687 89
imp 10688 89
imp 288 10689
imp 10690 89
spec 274 17 1471
mp 10592 10692 1471
subst 546 17 0 10693 4468
spec 505 5 1471
subst 10691 0 17 10694 10695
mp 10649 10678 10696
subst 4451 1 5 10697 4486
= 10626 1
+ 10635 5
+ 10639 17
= 1 10701
= 10701 1
+ 0 5
spec 3 5 1471
= 10701 42
= 10639 1
+ 0 0
add0 0
law 10709
+ 0 4917
+ 0 4909
= 10712 2
mul0 5
law 10714
refl 10711
law 10716
subst 10713 4917 0 10715 10717
+ 1 4909
= 10639 10719
mul0 17
law 10721
refl 10635
law 10723
subst 10720 4909 0 10722 10724
subst 10707 10711 10708 10718 10725
subst 10707 10708 0 10710 10726
refl 10700
law 10728
subst 10706 10635 0 10727 10729
subst 10703 10704 5 10705 10730
subst 10702 10700 5 10731 10729
+ 0 5116
+ 0 6012
= 10734 2
spec 53 5 1471
refl 10733
law 10737
subst 10735 5116 5 10736 10738
+ 1 6012
= 10626 10740
refl 10634
law 10742
subst 10741 4909 0 10722 10743
subst 10699 10733 10704 10739 10744
subst 10699 10704 5 10705 10745
subst 10699 5 10700 10732 10746
subst 10641 5 1 10698 10747
mp 10637 10638 10748
intro 10749
mp 10632 10633 10750
intro 10751
mp 10623 10624 10752
intro 10753
mp 10611 10612 10754
intro 10755
intro 10756
intro 10757
gen 10758
gen 10759
gen 10760
mp 10596 10597 10761
imp 1054 570
+ 341 5
= 10764 127
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 652 10769
imp 10770 89
imp 1000 10771
imp 10772 89
imp 10763 10773
imp 10774 89
imp 10775 89
all 10776
imp 569 546
= 576 142
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
imp 401 10783
imp 10784 89
imp 575 10785
imp 10786 89
imp 10778 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
spec 591 5 1471
spec 10792 17 10793
+ 9767 312
= 9766 10795
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
+ 7545 3034
+ 1912 1246
+ 10810 791
= 10809 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 4458 10766
imp 10825 89
+ 798 787
+ 313 789
+ 10828 791
= 10827 10829
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
all 10840
imp 432 6077
all 10842
imp 10843 89
imp 1115 10844
imp 10845 89
imp 10846 89
imp 280 10847
imp 10848 89
= 128 785
imp 10850 89
all 10851
imp 10852 89
imp 472 6943
all 10854
imp 10855 89
imp 1123 10856
imp 10857 89
imp 10858 89
imp 432 10859
imp 10860 89
+ 820 7442
+ 823 1961
+ 10863 142
= 10862 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10861 10877
imp 10853 10878
= 143 782
imp 10880 89
all 10881
imp 10882 89
+ 796 821
+ 801 316
+ 10885 142
= 10884 10886
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 6722 10899
imp 10883 10900
all 10901
= 128 1958
imp 10903 89
all 10904
imp 10905 89
imp 10906 839
all 10907
all 10908
spec 10909 5 1471
spec 10902 142 10910
spec 10879 17 10911
s 791
= 184 10913
imp 10914 89
all 10915
imp 10916 89
= 703 6
imp 10918 89
all 10919
imp 10920 89
imp 10921 136
spec 254 5 1471
spec 10922 312 10923
= 8797 10913
imp 10925 89
all 10926
imp 10927 89
= 703 791
imp 10929 89
all 10930
imp 10931 89
= 9944 5
imp 10933 89
all 10934
imp 10935 89
imp 10936 4560
imp 10932 10937
= 682 17
imp 10939 89
all 10940
imp 10941 89
= 682 5
imp 10943 89
all 10944
imp 10945 89
imp 123 10946
imp 10942 10947
all 10948
spec 140 6 1471
spec 10949 142 10950
spec 10938 683 10951
mp 4458 10952 1471
mp 10928 10953 1471
mp 10917 10924 10954
mp 6825 10912 10955
imp 1123 6943
all 10957
imp 10958 89
imp 1123 10959
imp 10960 89
imp 10961 89
imp 468 10962
imp 10963 89
imp 10964 10861
imp 4638 10965
imp 1908 6981
all 10967
imp 10968 89
imp 1908 10969
imp 10970 89
imp 10971 89
imp 1123 10972
imp 10973 89
imp 10974 6989
imp 4662 10975
all 10976
imp 2228 436
imp 472 10978
all 10979
imp 10980 89
imp 1950 10981
imp 10982 89
imp 10983 89
imp 432 10984
imp 10985 89
imp 432 10978
all 10987
imp 10988 89
imp 1950 10989
imp 10990 89
imp 10991 89
imp 436 10992
imp 10993 89
imp 10986 10994
imp 4679 10995
all 10996
all 10997
spec 646 142 1471
spec 10998 127 10999
spec 10977 5 11000
spec 10966 17 11001
= 5 127
imp 6379 11003
+ 316 17
= 11005 142
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 4458 11010
imp 11011 89
imp 1870 11012
imp 11013 89
imp 11004 11014
imp 11015 89
imp 6383 4561
= 9046 312
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 4548 11022
imp 11023 89
imp 1904 11024
imp 11025 89
imp 11017 11026
imp 11027 89
= 1255 9293
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11028 11035
= 1 312
imp 569 11037
= 576 791
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 401 11043
imp 11044 89
imp 575 11045
imp 11046 89
imp 11038 11047
imp 11048 89
+ 785 276
= 299 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 11049 11057
all 11058
spec 759 127 1471
spec 11059 142 11060
spec 11036 5 11061
mp 11016 11062 1471
mp 1302 4693 11063
mp 4630 11002 11064
imp 6959 10964
imp 9011 6989
all 11067
spec 780 142 1471
spec 11068 127 11069
spec 11066 17 11070
mp 1132 11071 1471
mp 6085 11065 11072
mp 10849 10956 11073
+ 9122 787
+ 1959 789
+ 11076 785
= 11075 11077
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
* 2236 127
+ 11091 7442
+ 2237 1961
+ 11093 782
= 11092 11094
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
* 2500 127
+ 11108 7473
+ 2501 2239
+ 11110 1958
= 11109 11111
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
* 3087 127
* 2500 17
+ 11125 11126
+ 3088 2503
+ 11128 2236
= 11127 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
+ 312 7543
* 2500 11143
+ 11144 7473
= 11145 11111
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
spec 11140 350 1471
+ 142 820
* 2236 11157
* 1958 312
+ 11158 11159
= 11160 11094
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
spec 11153 127 1471
+ 127 821
* 1958 11169
+ 11170 1953
+ 5 1004
* 1958 11172
+ 11173 789
+ 11174 785
= 11171 11175
imp 11176 89
all 11177
imp 11178 89
spec 11165 9469 1471
* 782 350
+ 11181 796
* 782 9469
+ 11183 801
+ 11184 791
= 11182 11185
spec 11177 5 1471
+ 1953 312
= 11188 785
+ 11159 791
= 11190 782
+ 5259 9122
+ 894 1961
+ 11193 785
= 11192 11194
+ 1 1004
* 1958 11196
+ 11197 787
+ 11198 785
= 11171 11199
imp 11195 11200
imp 11191 11201
* 2236 791
+ 11203 785
= 11204 1958
+ 5286 2495
+ 801 2239
+ 11207 782
= 11206 11208
* 2236 4530
+ 11210 11159
+ 1 1329
* 2236 11212
+ 11213 1959
+ 11214 782
= 11211 11215
imp 11209 11216
imp 11205 11217
all 11218
* 2500 785
+ 11220 782
= 11221 2236
* 782 791
+ 11223 11126
+ 1912 2503
+ 11225 1958
= 11224 11226
* 2500 1255
+ 11228 11203
+ 1 1273
* 2500 11230
+ 11231 2237
+ 11232 1958
= 11229 11233
imp 11227 11234
imp 11222 11235
all 11236
all 11237
* 3087 782
+ 11239 1958
= 11240 2500
* 3087 17
+ 9122 11242
+ 1959 3090
+ 11244 2236
= 11243 11245
* 3087 1913
+ 11247 11108
+ 1 7545
* 3087 11249
+ 11250 2501
+ 11251 2236
= 11248 11252
imp 11246 11253
imp 11241 11254
all 11255
all 11256
all 11257
* 3490 1958
+ 11259 142
= 11260 3087
* 3490 17
+ 708 11262
+ 339 3493
+ 11264 2500
= 11263 11265
* 3490 1960
+ 11267 11125
+ 1 9122
* 3490 11269
+ 11270 3088
+ 11271 2500
= 11268 11272
imp 11266 11273
imp 11261 11274
all 11275
all 11276
all 11277
all 11278
v n14
* 11280 312
+ 11281 142
= 11282 3490
* 11280 17
+ 708 11284
* 11280 1
+ 339 11286
+ 11287 3087
= 11285 11288
* 11280 794
* 3490 127
+ 11290 11291
* 11280 799
+ 11293 3491
+ 11294 3087
= 11292 11295
imp 11289 11296
imp 11283 11297
all 11298
all 11299
all 11300
all 11301
all 11302
v n15
* 11304 312
+ 11305 142
= 11306 11280
* 11304 17
+ 708 11308
* 11304 1
+ 339 11310
+ 11311 791
= 11309 11312
* 11304 794
* 11280 127
+ 11314 11315
* 11304 799
* 11280 5
+ 11317 11318
+ 11319 791
= 11316 11320
imp 11313 11321
imp 11307 11322
all 11323
all 11324
all 11325
all 11326
all 11327
all 11328
v n16
* 11330 312
+ 11331 142
= 11332 785
* 11330 17
+ 708 11334
* 11330 1
+ 339 11336
+ 11337 791
= 11335 11338
* 11330 794
+ 11340 796
* 11330 799
+ 11342 801
+ 11343 791
= 11341 11344
imp 11339 11345
imp 11333 11346
all 11347
all 11348
all 11349
all 11350
all 11351
all 11352
all 11353
spec 814 782 1471
spec 11354 785 11355
spec 11329 791 11356
spec 11303 142 11357
spec 11279 312 11358
spec 11258 127 11359
spec 11238 17 11360
spec 11219 5 11361
spec 11202 1 11362
mp 11189 11363 1471
mp 10830 11364 1471
mp 11186 11187 11365
intro 11366
mp 11179 11180 11367
intro 11368
mp 11167 11168 11369
intro 11370
mp 11155 11156 11371
intro 11372
mp 11142 1471 11373
intro 11374
gen 11375
mp 10832 1471 11376
intro 11377
dne 11378
mp 11124 1471 11379
intro 11380
gen 11381
mp 10835 1471 11382
intro 11383
dne 11384
mp 11107 1471 11385
intro 11386
gen 11387
mp 10838 1471 11388
intro 11389
dne 11390
mp 11090 1471 11391
intro 11392
gen 11393
mp 10841 11074 11394
intro 11395
dne 11396
intro 11397
mp 4458 1471 1471
mp 10765 11399 1471
intro 11400
mp 10826 11398 11401
mp 10824 1471 11402
intro 11403
gen 11404
mp 10767 1471 11405
intro 11406
dne 11407
intro 11408
mp 10768 1471 1471
intro 11410
intro 11411
mp 10770 1471 11412
intro 11413
dne 11414
mp 10768 11409 11415
intro 11416
mp 652 1471 1471
intro 11418
intro 11419
mp 10770 1471 11420
intro 11421
dne 11422
mp 652 11417 11423
intro 11424
mp 10772 1471 1471
intro 11426
intro 11427
mp 10774 1471 11428
intro 11429
dne 11430
= 0 127
imp 11432 89
= 2 142
imp 11434 89
all 11435
imp 11436 89
spec 6870 127 6871
spec 112 127 1471
mp 11437 11438 11439
subst 206 0 127 1471 6876
mp 1054 1471 11441
intro 11442
mp 11433 11440 11443
mp 1000 11431 11444
mp 10771 11425 11445
mp 10808 1471 11446
intro 11447
gen 11448
mp 10777 10794 11449
intro 11450
dne 11451
mp 838 1471 11452
intro 11453
subst 546 17 0 1471 4468
subst 10691 0 17 11455 10695
mp 10649 10678 11456
subst 4451 1 5 11457 4486
subst 10641 5 1 11458 10747
mp 10637 10638 11459
intro 11460
mp 10632 10633 11461
intro 11462
mp 10623 10624 11463
intro 11464
mp 10611 10612 11465
intro 11466
mp 838 1471 11467
intro 11468
mp 1106 11454 11469
intro 11470
dne 11471
intro 11472
intro 11473
gen 11474
gen 11475
gen 11476
intro 11477
gen 11478
mp 10588 10762 11479
mp 844 10582 11480
intro 11481
+ 127 894
* 1958 11483
+ 11484 5863
+ 5 5259
* 1958 11486
+ 11487 6100
+ 11488 785
= 11485 11489
= 1 782
+ 7711 312
= 1 11492
refl 784
law 11494
subst 11493 784 785 1471 11495
refl 785
law 11497
subst 11491 785 784 11496 11498
* 11492 142
+ 11484 11500
= 11501 1
* 783 150
+ 788 11503
* 784 5
+ 800 11505
+ 11506 791
+ 1004 9122
* 7711 148
+ 11508 11509
= 11510 1
+ 792 11503
+ 821 1959
+ 11513 785
+ 11514 11509
= 11515 1
* 5 6201
* 127 6201
+ 11518 791
+ 11517 11519
+ 5825 11520
+ 10127 11521
* 11492 17
+ 11487 11523
+ 11524 785
= 1 11525
= 11525 1
+ 11517 11518
+ 5825 11528
+ 10127 11529
+ 11530 791
* 5 1958
* 791 1958
* 17 11533
* 142 11533
+ 11534 11535
+ 1133 11536
+ 11532 11537
+ 11538 785
= 11539 1
+ 11529 791
+ 10127 11541
+ 11537 785
+ 11532 11543
+ 11532 1
= 11544 11545
= 11543 1
+ 11528 791
+ 5825 11548
+ 11536 785
+ 1133 11550
+ 1133 1
= 11551 11552
+ 11536 1
+ 11535 1
+ 11534 11555
= 11554 11556
* 785 2236
* 127 11558
+ 11559 5
+ 11560 1
+ 11559 8
= 11561 11562
all 11563
spec 23 11517 1471
spec 11564 11518 11565
spec 11557 791 11566
refl 11549
law 11568
subst 11553 11548 11520 11567 11569
+ 11537 1
+ 1133 11554
= 11571 11572
+ 6170 5
+ 11574 1
+ 6170 8
= 11575 11576
all 11577
spec 23 5825 1471
spec 11578 11528 11579
spec 11573 791 11580
subst 11547 11549 11521 11570 11581
refl 11542
law 11583
subst 11546 11541 11521 11582 11584
+ 11538 1
+ 11532 11571
= 11586 11587
* 17 2236
+ 11589 5
+ 11590 1
+ 11589 8
= 11591 11592
all 11593
spec 23 10127 1471
spec 11594 11529 11595
spec 11588 791 11596
subst 11540 11542 11522 11585 11597
+ 1 785
= 11525 11599
= 11524 1
+ 10127 11518
+ 5825 11517
+ 11602 11603
+ 11532 11535
+ 1133 11534
+ 11605 11606
= 11607 1
+ 11518 11603
+ 10127 11609
+ 11535 11606
+ 11532 11611
= 11612 11545
= 11611 1
+ 11518 11517
+ 5825 11615
+ 11535 11534
+ 1133 11617
= 11618 11552
+ 1 11535
= 11555 11620
spec 15 11518 1471
spec 11621 11517 11622
refl 11616
law 11624
subst 11619 11615 11528 11623 11625
+ 11535 11552
+ 1133 11555
= 11627 11628
* 312 11558
+ 11630 8
+ 11630 1
+ 5 11632
= 11631 11633
all 11634
spec 34 11518 1471
spec 11635 5825 11636
spec 11629 11517 11637
subst 11614 11616 11529 11626 11638
refl 11610
law 11640
subst 11613 11609 11529 11639 11641
+ 11605 1
+ 11532 11555
= 11643 11644
spec 11594 11518 11595
spec 11645 11603 11646
subst 11608 11610 11530 11642 11647
+ 11602 11505
+ 11605 11523
= 11650 11643
= 11523 1
+ 142 6201
* 11653 5
+ 312 11533
* 11655 17
= 11656 1
* 6201 5
+ 339 11658
* 11533 17
+ 821 11660
= 11661 1
+ 5825 11658
+ 1133 11660
= 11664 11552
= 11660 1
* 312 10229
* 17 1958
* 791 11668
= 11669 1
* 5865 782
spec 9528 782 9529
* 313 782
* 894 1958
* 1 1958
= 11674 11675
refl 11673
law 11677
subst 11676 313 5865 8822 11678
= 1 11674
spec 9572 782 9573
subst 11680 11673 11667 11681 11678
subst 11670 11673 11671 11679 11682
subst 11670 11671 11517 11672 11683
* 312 1912
* 791 7442
= 11686 962
= 1961 11675
spec 66 782 1471
spec 11688 5 11689
refl 11685
law 11691
subst 11687 1912 10229 11690 11692
* 11533 1
* 791 1961
= 11694 11695
spec 8425 782 8426
spec 11696 5 11697
subst 11666 11685 11667 11693 11698
subst 11666 11667 11517 11684 11699
refl 11663
law 11701
subst 11665 11658 11517 11700 11702
+ 1 11660
= 11661 11704
refl 11659
law 11706
subst 11705 339 5825 6525 11707
subst 11662 11663 11603 11703 11708
* 11655 1
+ 316 11694
= 11710 11711
+ 791 5
* 11713 1
+ 962 59
= 11714 11715
all 11716
spec 80 142 1471
spec 11717 6201 11718
spec 11712 5 11719
subst 11657 11659 11603 11709 11720
= 11523 6100
= 11492 1
+ 6201 142
+ 11533 1
+ 1 11533
= 11725 11726
spec 15 6201 1471
spec 11727 142 11728
= 11492 8798
spec 11688 312 11689
subst 11730 783 6201 11731 11495
subst 11723 11724 11653 11729 11732
refl 11505
law 11734
subst 11722 784 11653 11733 11735
subst 11652 11654 11603 11721 11736
refl 11649
law 11738
subst 11651 11505 11603 11737 11739
+ 1 11523
= 11524 11741
= 11487 1
* 782 9553
+ 5 6185
* 1958 11745
= 11746 1
* 782 6175
+ 789 11748
* 1958 6185
+ 1959 11750
= 11751 1
+ 10127 11748
+ 11532 11750
= 11754 11545
= 11750 1
* 127 783
* 142 7711
= 11758 341
refl 11757
law 11760
subst 11759 783 6201 11731 11761
* 9918 312
* 10045 1
* 142 1961
= 11764 11765
spec 5922 782 5923
spec 11766 312 11767
* 7545 312
* 2231 791
= 11770 4751
spec 11688 127 11689
refl 11769
law 11773
subst 11771 7545 9918 11772 11774
= 1 11770
* 2231 1
* 1958 341
= 11777 11778
* 2237 1
* 2236 59
= 11780 11781
all 11782
spec 86 782 1471
spec 11783 127 11784
spec 11779 312 11785
subst 11776 11769 11748 11786 11774
subst 11756 11769 11763 11775 11787
subst 11756 11763 11757 11768 11788
subst 11756 11757 11518 11762 11789
refl 11753
law 11791
subst 11755 11748 11518 11790 11792
+ 1 11750
= 11751 11794
spec 11688 1 11689
refl 11749
law 11797
subst 11795 789 10127 11796 11798
subst 11752 11753 11602 11793 11799
* 2236 8
+ 2237 2239
= 11801 11802
all 11803
spec 74 782 1471
spec 11804 1 11805
spec 10490 6175 11806
subst 11747 11749 11602 11800 11807
= 11487 1961
= 11486 8
spec 4752 127 4753
refl 799
law 11812
subst 11810 798 6175 11811 11813
refl 800
law 11815
subst 11809 799 9553 11814 11816
subst 11743 11744 11602 11808 11817
refl 11506
law 11819
subst 11742 800 11602 11818 11820
subst 11601 11649 11604 11740 11821
subst 11601 11604 11530 11648 11822
refl 11507
law 11824
subst 11600 11506 11530 11823 11825
subst 11527 11531 11522 11598 11826
subst 11526 11507 11522 11827 11825
+ 5825 791
+ 10127 11829
+ 11830 11528
+ 1133 785
+ 11532 11832
+ 11833 11536
= 11834 1
+ 11829 11528
+ 10127 11836
+ 11832 11536
+ 11532 11838
= 11839 11545
= 11838 1
+ 791 11528
+ 5825 11842
+ 785 11536
+ 1133 11844
= 11845 11552
= 11844 1
+ 791 11518
+ 11517 11848
+ 785 11535
+ 11534 11850
+ 11534 1
= 11851 11852
= 9956 11599
spec 15 791 1471
spec 11854 11518 11855
refl 11849
law 11857
subst 11853 11848 11519 11856 11858
+ 785 11852
+ 11534 9956
= 11860 11861
+ 782 8
+ 782 1
+ 5 11864
= 11863 11865
all 11866
spec 34 791 1471
spec 11867 11517 11868
spec 11862 11518 11869
subst 11847 11849 11520 11859 11870
refl 11843
law 11872
subst 11846 11842 11520 11871 11873
+ 11832 1
+ 1133 9956
= 11875 11876
spec 11578 791 11579
spec 11877 11528 11878
subst 11841 11843 11521 11874 11879
refl 11837
law 11881
subst 11840 11836 11521 11880 11882
+ 11833 1
+ 11532 11875
= 11884 11885
spec 11594 11829 11595
spec 11886 11528 11887
subst 11835 11837 11522 11883 11888
+ 11830 11503
+ 11833 11509
= 11891 11884
= 11509 1
* 6201 405
* 11533 311
= 11895 1
* 6201 127
+ 11658 11897
* 11533 142
+ 11660 11899
= 11900 1
+ 11517 11897
+ 11534 11899
= 11903 11852
= 11899 1
* 312 9918
* 791 10045
= 11907 1
* 6175 782
* 6185 1
* 142 962
= 11910 11911
spec 5922 312 5923
spec 11912 782 11913
* 798 782
* 5259 1958
= 11916 11675
refl 11915
law 11918
subst 11917 798 6175 11811 11919
= 1 11916
* 5259 1
* 791 341
= 11922 11923
spec 8425 127 8426
spec 11924 782 11925
subst 11921 11915 11906 11926 11919
subst 11908 11915 11909 11920 11927
subst 11908 11909 11518 11914 11928
= 7614 962
refl 7546
law 11931
subst 11930 7545 9918 11772 11932
spec 11696 127 11697
subst 11905 7546 11906 11933 11934
subst 11905 11906 11518 11929 11935
refl 11902
law 11937
subst 11904 11897 11518 11936 11938
+ 1 11899
= 11900 11940
refl 11898
law 11942
subst 11941 11658 11517 11700 11943
subst 11901 11902 11528 11939 11944
* 11533 25
+ 11660 11694
= 11946 11947
* 11558 8
* 11558 5
* 11558 1
+ 11950 11951
= 11949 11952
all 11953
spec 74 6201 1471
spec 11954 5 11955
spec 11948 127 11956
subst 11896 11898 11528 11945 11957
* 6201 150
* 11533 148
= 11960 11694
spec 8712 5 8713
refl 11959
law 11963
subst 11961 150 405 11962 11964
* 1 148
= 11509 11966
refl 11503
law 11968
subst 11967 783 6201 11731 11969
subst 11893 11959 11894 11965 11970
subst 11893 11894 11528 11958 11971
refl 11890
law 11973
subst 11892 11503 11528 11972 11974
+ 1 11509
= 11515 11976
= 11514 1
+ 10127 5825
+ 11979 791
+ 11532 1133
+ 11981 1
+ 11532 11552
= 11982 11983
spec 11594 5825 11595
spec 11984 791 11985
= 11514 11599
= 11513 1
+ 5825 10127
+ 1 1133
= 11552 11990
spec 15 5825 1471
spec 11991 10127 11992
+ 5825 789
+ 1133 1959
= 11995 11552
refl 11994
law 11997
subst 11996 789 10127 11796 11998
+ 1 1959
= 11513 12000
refl 790
law 12002
subst 12001 339 5825 6525 12003
subst 11988 11994 11989 11999 12004
subst 11988 11989 11979 11993 12005
refl 792
law 12007
subst 11987 790 11979 12006 12008
subst 11978 11980 11830 11986 12009
refl 11512
law 12011
subst 11977 792 11830 12010 12012
subst 11516 11890 11831 11975 12013
subst 11516 11831 11522 11889 12014
subst 11516 11522 11507 11828 12015
= 11510 11976
refl 11504
law 12018
subst 12017 788 792 1471 12019
subst 11511 11512 11507 12016 12020
* 17 782
+ 5846 11518
+ 12022 12023
+ 11517 12024
= 1 11510
+ 12022 5846
+ 12027 11528
* 127 1958
+ 12029 4747
+ 12030 11536
= 12031 1
+ 11517 12023
+ 12022 12033
+ 12029 11852
+ 12029 1
+ 11534 12036
= 12035 12037
* 142 2236
+ 12039 8
+ 12039 1
+ 5 12041
= 12040 12042
all 12043
spec 34 12022 1471
spec 12044 11517 12045
spec 12038 12023 12046
+ 5846 11528
+ 12022 12048
+ 4747 11536
+ 12029 12050
= 12051 12036
+ 4747 11852
+ 4747 1
+ 11534 12054
= 12053 12055
+ 6324 8
+ 6324 1
+ 5 12058
= 12057 12059
all 12060
spec 34 5846 1471
spec 12061 11517 12062
spec 12056 11518 12063
refl 12049
law 12065
subst 12052 12048 12033 12064 12066
+ 12030 1
+ 12029 12054
= 12068 12069
+ 12039 5
+ 12071 1
= 12072 12040
all 12073
spec 23 12022 1471
spec 12074 5846 12075
spec 12070 11528 12076
subst 12032 12049 12034 12067 12077
subst 12032 12034 12025 12047 12078
+ 12027 11503
+ 12030 11509
= 12081 12068
refl 12080
law 12083
subst 12082 11503 11528 11972 12084
= 11508 1
+ 5846 12022
+ 1 4747
= 12054 12088
spec 15 5846 1471
spec 12089 12022 12090
+ 5846 787
+ 4747 9122
= 12093 12054
spec 11688 17 11689
refl 12092
law 12096
subst 12094 787 12022 12095 12097
= 11508 11269
refl 788
law 12100
subst 12099 708 5846 5859 12101
subst 12086 12092 12087 12098 12102
subst 12086 12087 12027 12091 12103
subst 12017 788 12027 12104 12019
subst 11511 12080 12028 12085 12105
subst 11511 12028 12025 12079 12106
subst 12026 11504 12025 12107 12019
+ 11517 12022
+ 12109 12023
+ 11534 12029
+ 12111 1
= 12112 12037
spec 11564 12022 11565
spec 12113 12023 12114
* 784 127
+ 12109 12116
+ 12111 11500
= 12118 12112
= 11500 1
* 11653 127
* 11655 142
= 12122 1
+ 708 11897
+ 1004 11899
= 12125 1
+ 5846 11897
+ 4747 11899
= 12128 12054
refl 12127
law 12130
subst 12129 11897 11518 11936 12131
= 12125 11940
refl 12124
law 12134
subst 12133 708 5846 5859 12135
subst 12126 12127 12023 12132 12136
spec 11712 127 11719
subst 12123 12124 12023 12137 12138
= 11500 5863
refl 12116
law 12141
subst 12140 784 11653 11733 12142
subst 12120 12121 12023 12139 12143
refl 12117
law 12145
subst 12119 12116 12023 12144 12146
+ 1 11500
= 11501 12148
= 11484 1
+ 5865 17
* 782 12151
+ 8789 127
* 1958 12153
= 12154 1
* 782 5865
+ 12156 787
* 1958 8789
+ 12158 9122
= 12159 1
+ 11517 787
+ 11534 9122
= 12162 11852
refl 12161
law 12164
subst 12163 787 12022 12095 12165
= 12159 11269
= 12158 1
* 5 783
= 7909 70
refl 12169
law 12171
subst 12170 783 6201 11731 12172
* 10229 312
* 11668 1
* 17 1961
= 12175 12176
spec 6504 782 6505
spec 12177 312 12178
* 1912 312
* 7442 791
= 12181 4751
refl 12180
law 12183
subst 12182 1912 10229 11690 12184
= 1 12181
* 7442 1
* 1958 70
= 12187 12188
spec 11783 5 11784
spec 12189 312 12190
subst 12186 12180 12156 12191 12184
subst 12168 12180 12174 12185 12192
subst 12168 12174 12169 12179 12193
subst 12168 12169 11517 12173 12194
refl 12157
law 12196
subst 12167 12156 11517 12195 12197
subst 12160 12161 12109 12166 12198
* 1958 8795
+ 12158 1961
= 12200 12201
spec 11804 5865 11805
spec 12202 17 12203
subst 12155 12157 12109 12199 12204
= 11484 1961
= 11483 1
+ 17 5865
= 128 8767
spec 15 17 1471
spec 12209 5865 12210
= 11483 128
refl 794
law 12213
subst 12212 313 5865 8822 12214
subst 12207 12208 12151 12211 12215
refl 795
law 12217
subst 12206 794 12151 12216 12218
subst 12150 12152 12109 12205 12219
+ 795 12116
refl 12221
law 12222
subst 12149 795 12109 12220 12223
subst 11502 12117 12110 12147 12224
subst 11502 12110 12025 12115 12225
subst 11502 12025 11504 12108 12226
subst 11502 11504 11507 12021 12227
subst 11490 784 785 11499 12228
intro 12229
intro 12230
gen 12231
gen 12232
gen 12233
gen 12234
gen 12235
gen 12236
gen 12237
gen 12238
gen 12239
mp 815 11482 12240
intro 12241
mp 766 1471 1471
intro 12243
intro 12244
mp 768 1471 12245
intro 12246
dne 12247
mp 436 1471 1471
intro 12249
intro 12250
mp 765 12248 12251
intro 12252
dne 12253
mp 436 1471 12254
mp 432 1471 1471
intro 12256
intro 12257
mp 768 1471 12258
intro 12259
dne 12260
mp 432 1471 12261
mp 478 1471 1471
intro 12263
intro 12264
mp 480 1471 12265
intro 12266
dne 12267
mp 475 1471 1471
intro 12269
intro 12270
mp 477 12268 12271
intro 12272
dne 12273
spec 474 1 12274
mp 472 12275 1471
mp 432 12276 1471
intro 12277
intro 12278
gen 12279
mp 771 12262 12280
intro 12281
mp 774 12255 12282
intro 12283
intro 12284
gen 12285
gen 12286
gen 12287
mp 781 12242 12288
intro 12289
imp 545 206
+ 163 1
= 12292 142
imp 12293 89
imp 652 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 551 12299
imp 12300 89
imp 12291 12301
imp 12302 89
imp 12303 89
all 12304
= 531 312
imp 12306 89
imp 422 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 575 12312
imp 12313 89
imp 671 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
spec 679 17 1471
spec 12319 5 12320
+ 312 341
= 340 12322
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
spec 12327 1 1471
+ 127 4909
= 4911 12331
spec 751 0 1471
= 299 1
+ 163 17
= 12335 1
+ 142 10625
= 1 12337
= 12337 1
= 12337 143
refl 12331
law 12341
subst 12340 4909 0 10722 12342
subst 12339 8175 127 8177 12343
subst 12338 12331 127 12344 12342
imp 545 11003
+ 276 17
= 12347 142
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
imp 418 12352
imp 12353 89
imp 551 12354
imp 12355 89
imp 12346 12356
imp 12357 89
imp 1054 569
= 162 312
imp 12360 89
imp 717 12361
imp 12362 89
imp 12363 89
all 12364
imp 12365 89
imp 1000 12366
imp 12367 89
imp 12359 12368
imp 12369 89
imp 1054 4561
= 10764 312
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 652 12376
imp 12377 89
imp 1000 12378
imp 12379 89
imp 12371 12380
imp 12381 89
imp 12382 12293
imp 12370 12383
imp 6379 569
+ 821 1
= 12386 791
imp 12387 89
imp 4548 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 1870 12393
imp 12394 89
imp 12385 12395
imp 12396 89
imp 6379 11037
= 7100 791
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 717 12403
imp 12404 89
imp 1870 12405
imp 12406 89
imp 12398 12407
imp 12408 89
imp 12409 719
imp 12397 12410
all 12411
= 654 785
imp 12413 89
imp 652 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 551 12419
imp 12420 89
imp 648 12421
imp 12422 89
imp 545 3842
= 552 785
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
imp 422 12429
imp 12430 89
imp 551 12431
imp 12432 89
imp 12424 12433
imp 12434 89
= 531 791
imp 12435 12436
imp 12423 12437
all 12438
all 12439
spec 747 127 1471
spec 12440 17 12441
spec 12412 1 12442
spec 12384 5 12443
mp 12303 12444 1471
mp 12358 12445 1471
subst 12336 127 12331 12345 12446
+ 6100 5
= 1 12335
= 12335 42
refl 576
law 12451
subst 12450 70 6100 6106 12452
subst 12449 576 12448 12453 12452
+ 5 6100
spec 5199 6100 5200
= 299 25
refl 4911
law 12458
subst 12457 70 6100 6106 12459
subst 12334 12455 12448 12456 12460
subst 12334 12448 576 12454 12461
subst 12334 576 12331 12447 12462
mp 12332 12333 12463
intro 12464
mp 753 12330 12465
intro 12466
mp 12329 1471 12467
intro 12468
gen 12469
mp 12305 12321 12470
intro 12471
dne 12472
intro 12473
gen 12474
gen 12475
gen 12476
mp 760 12290 12477
intro 12478
imp 1054 545
+ 708 1
= 12481 312
imp 12482 89
imp 717 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 1000 12488
imp 12489 89
imp 12480 12490
imp 12491 89
imp 12382 658
imp 12492 12493
imp 1000 12494
imp 12409 722
imp 12397 12496
imp 1870 12497
all 12498
imp 12436 89
imp 422 12500
imp 12501 89
imp 12435 12502
imp 12423 12503
imp 551 12504
all 12505
all 12506
spec 741 127 1471
spec 12507 17 12508
spec 12499 5 12509
spec 12495 1 12510
mp 551 12511 6880
mp 665 12512 1471
mp 563 12513 1471
mp 532 1471 1471
intro 12515
intro 12516
mp 534 12514 12517
intro 12518
dne 12519
mp 532 1471 12520
intro 12521
+ 653 5
= 12523 1
mp 547 1471 1471
intro 12525
intro 12526
mp 562 1471 12527
intro 12528
dne 12529
mp 545 12530 1471
spec 3 1 1471
= 12523 13
= 653 1
* 0 5
spec 49 5 1471
= 653 6100
refl 69
law 12538
subst 12537 17 0 1471 12539
subst 12534 12535 0 12536 12540
refl 531
law 12542
subst 12533 69 0 12541 12543
subst 12524 2 1 12532 12544
subst 12524 1 127 12531 12545
mp 532 1471 12546
intro 12547
mp 1106 12522 12548
intro 12549
dne 12550
intro 12551
intro 12552
gen 12553
gen 12554
gen 12555
gen 12556
mp 748 12479 12557
intro 12558
mp 662 1471 1471
intro 12560
intro 12561
mp 664 1471 12562
intro 12563
dne 12564
mp 551 12565 1471
= 12523 142
imp 12567 89
imp 1060 12568
imp 12569 89
= 1061 312
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
imp 1060 12575
imp 12576 89
imp 707 12572
imp 12578 89
+ 1004 1
= 12580 791
imp 12581 89
imp 4548 12582
imp 12583 89
= 127 1
imp 1055 89
imp 12585 12586
+ 708 5
= 12588 312
imp 12589 89
imp 4458 12590
imp 12591 89
+ 1004 17
= 12593 791
imp 12594 89
imp 10932 12595
imp 12596 89
+ 313 1
= 12598 791
imp 12599 89
imp 4548 12600
imp 12601 89
= 142 5
imp 12603 725
imp 12604 89
imp 12602 12605
imp 12597 12606
= 682 785
imp 12608 89
all 12609
imp 12610 89
+ 1329 127
= 12612 785
imp 12613 89
imp 12611 12614
imp 12615 89
+ 823 1
= 12617 785
imp 12618 89
imp 7305 12619
imp 12620 89
= 312 5
imp 12585 89
imp 12622 12623
imp 12624 89
imp 12621 12625
imp 12616 12626
all 12627
= 703 782
imp 12629 89
all 12630
imp 12631 89
+ 1273 17
= 12633 782
imp 12634 89
imp 12632 12635
imp 12636 89
= 7 782
imp 12638 89
all 12639
imp 12640 89
+ 801 1
= 12642 782
imp 12643 89
imp 12641 12644
imp 12645 89
= 791 5
imp 12647 725
imp 12648 89
imp 12646 12649
imp 12637 12650
all 12651
all 12652
= 703 1958
imp 12654 89
all 12655
imp 12656 89
= 9893 1958
imp 12658 89
imp 12657 12659
imp 12660 89
= 7 1958
imp 12662 89
all 12663
imp 12664 89
+ 1912 1
= 12666 1958
imp 12667 89
imp 12665 12668
imp 12669 89
imp 12670 727
imp 12661 12671
all 12672
all 12673
all 12674
= 709 2236
imp 12676 89
imp 707 12677
imp 12678 89
= 718 2236
imp 12680 89
imp 717 12681
imp 12682 89
imp 12683 727
imp 12679 12684
all 12685
all 12686
all 12687
all 12688
spec 734 312 1471
spec 12689 142 12690
spec 12675 127 12691
spec 12653 5 12692
spec 12628 1 12693
spec 12607 17 12694
mp 12592 12695 1471
mp 12579 12696 1471
mp 1055 1471 1471
intro 12698
intro 12699
mp 12587 12697 12700
intro 12701
dne 12702
subst 12584 5 17 12703 1471
intro 12704
mp 707 1471 1471
mp 12571 12706 1471
intro 12707
mp 12579 12705 12708
mp 713 1471 12709
intro 12710
gen 12711
mp 12573 1471 12712
intro 12713
dne 12714
intro 12715
mp 12574 1471 1471
intro 12717
intro 12718
mp 12576 1471 12719
intro 12720
dne 12721
mp 12574 12716 12722
intro 12723
mp 1060 1471 1471
intro 12725
intro 12726
mp 12576 1471 12727
intro 12728
dne 12729
mp 1060 12724 12730
intro 12731
imp 1054 6929
imp 1000 12577
imp 12734 89
imp 12733 12735
mp 12734 1471 1471
intro 12737
intro 12738
mp 12736 1471 12739
intro 12740
dne 12741
mp 1000 12742 1471
mp 12577 12732 12743
intro 12744
mp 655 1471 1471
intro 12746
intro 12747
mp 657 1471 12748
intro 12749
dne 12750
mp 655 12745 12751
intro 12752
mp 657 1471 11420
intro 12754
dne 12755
mp 652 12753 12756
intro 12757
mp 658 12758 1471
mp 12570 1471 12759
intro 12760
gen 12761
mp 660 12566 12762
intro 12763
dne 12764
intro 12765
intro 12766
intro 12767
gen 12768
gen 12769
gen 12770
gen 12771
mp 742 12559 12772
intro 12773
= 312 208
imp 12775 89
all 12776
spec 251 142 1471
= 246 512
imp 12779 89
all 12780
imp 12781 89
= 246 681
imp 12783 89
all 12784
imp 12785 89
imp 10946 250
imp 12786 12787
spec 1494 183 1495
spec 12788 142 12789
imp 112 510
spec 190 0 1471
spec 12791 17 12792
mp 6866 12793 6873
mp 12782 12790 12794
intro 12706
intro 12796
mp 712 1471 12797
intro 12798
dne 12799
mp 707 12795 12800
mp 1870 12778 12801
= 142 17
imp 723 89
imp 12803 12804
imp 12805 89
= 682 6
imp 12807 89
all 12808
imp 12809 89
* 208 142
+ 12811 127
= 12812 791
imp 12813 89
imp 12810 12814
imp 12815 89
* 208 17
+ 12817 5
= 12818 791
imp 12819 89
imp 188 12820
imp 12821 89
= 128 312
imp 12823 89
all 12824
imp 12825 89
= 8797 127
imp 12827 89
all 12828
imp 12829 89
= 8 791
imp 12831 89
all 12832
imp 12833 89
= 312 1
imp 12834 12835
imp 10936 12836
spec 229 142 1471
spec 12837 17 12838
= 703 183
imp 12840 89
all 12841
imp 12842 89
* 6 127
+ 12844 17
= 12845 785
+ 58 142
= 12847 785
imp 12848 6816
imp 12846 12849
imp 12843 12850
= 682 512
imp 12852 89
all 12853
imp 12854 89
+ 1222 127
= 12856 782
+ 1224 312
= 12858 782
imp 12859 219
imp 12857 12860
imp 12855 12861
all 12862
= 2690 681
imp 12864 89
all 12865
imp 12866 89
+ 4933 142
= 12868 1958
+ 517 17
= 12870 1958
imp 12871 219
imp 12869 12872
imp 12867 12873
all 12874
all 12875
= 689 2236
= 692 2236
imp 12878 219
imp 12877 12879
imp 687 12880
all 12881
all 12882
all 12883
= 689 2500
= 692 2500
imp 12886 219
imp 12885 12887
imp 687 12888
all 12889
all 12890
all 12891
all 12892
spec 701 791 1471
spec 12893 1 12894
spec 12884 5 12895
spec 12876 127 12896
spec 12863 17 12897
spec 12851 142 12898
mp 188 12899 1471
mp 12819 12900 1471
mp 12813 12901 1471
mp 12830 12839 12902
= 2690 183
imp 12904 89
all 12905
imp 12906 89
* 6 312
+ 12908 142
= 12909 785
+ 58 17
= 12911 785
imp 12912 12834
imp 12910 12913
imp 12907 12914
+ 10913 1
= 12916 512
imp 12917 89
all 12918
imp 12919 89
+ 1222 312
= 12921 782
+ 1224 127
= 12923 782
imp 12924 219
imp 12922 12925
imp 12920 12926
all 12927
s 785
+ 12929 1
= 12930 681
imp 12931 89
all 12932
imp 12933 89
+ 4933 791
= 12935 1958
imp 12936 12872
imp 12934 12937
all 12938
all 12939
spec 12884 127 12895
spec 12940 5 12941
spec 12928 142 12942
spec 12915 17 12943
mp 12810 12944 1471
mp 12813 12945 1471
mp 12819 12946 1471
mp 12826 12903 12947
mp 12803 1471 12948
+ 12811 5
= 12812 12950
= 8711 42
imp 12952 12803
= 8798 13
imp 12954 12622
all 12955
spec 46 127 1471
spec 12956 5 12957
spec 12953 12811 12958
= 12909 1
= 785 1
= 12845 12911
refl 142
law 12963
subst 11037 142 17 12948 12964
refl 12818
law 12966
subst 12962 17 142 12965 12967
= 1 12845
subst 12969 12818 791 1471 12967
subst 12961 12818 12950 12968 12970
subst 12960 791 12950 12971 1471
mp 12951 12959 12972
mp 723 12949 12973
intro 12974
intro 12975
mp 12819 1471 1471
intro 12977
intro 12978
mp 12821 1471 12979
intro 12980
dne 12981
mp 12819 12976 12982
intro 12983
mp 188 1471 1471
intro 12985
intro 12986
mp 12821 1471 12987
intro 12988
dne 12989
mp 188 12984 12990
intro 12991
+ 5849 17
= 12993 785
imp 12994 89
imp 4560 12995
imp 12996 89
subst 12997 312 208 1471 1471
mp 12822 12992 12998
intro 12999
mp 12813 1471 1471
intro 13001
intro 13002
mp 12815 1471 13003
intro 13004
dne 13005
mp 12813 13000 13006
intro 13007
mp 12810 1471 1471
intro 13009
intro 13010
mp 12815 1471 13011
intro 13012
dne 13013
mp 12810 13008 13014
intro 13015
= 2690 5
imp 13017 89
all 13018
imp 13019 89
+ 5856 142
= 13021 785
imp 13022 89
imp 13020 13023
imp 13024 89
subst 13025 312 208 1471 1471
mp 12816 13016 13026
mp 12806 1471 13027
intro 13028
gen 13029
mp 12777 12802 13030
intro 13031
dne 13032
intro 13033
intro 13034
gen 13035
gen 13036
gen 13037
gen 13038
gen 13039
gen 13040
mp 735 12774 13041
intro 13042
* 683 17
+ 13044 142
s 13045
+ 13046 1
= 13047 13045
imp 13048 89
all 13049
imp 13050 89
spec 196 689 1471
* 683 5
+ 13053 127
+ 13054 1
= 13055 13045
imp 13056 89
all 13057
imp 13058 89
= 13047 13054
imp 13060 89
all 13061
imp 13062 89
* 10913 127
+ 13064 312
s 13065
+ 13066 1
* 10913 17
+ 13068 142
= 13067 13069
imp 13070 89
all 13071
imp 13072 89
+ 13069 1
= 13074 5
imp 13075 89
all 13076
imp 13077 89
= 13067 5
imp 13079 89
all 13080
imp 13081 89
imp 13078 13082
imp 13073 13083
* 12929 142
+ 13085 791
s 13086
+ 13087 1
= 13088 17
imp 13089 89
all 13090
imp 13091 89
= 13088 5
imp 13093 89
all 13094
imp 13095 89
imp 123 13096
imp 13092 13097
all 13098
s 689
spec 140 13100 1471
spec 13099 692 13101
spec 13084 689 13102
+ 13044 683
+ 13104 1
= 13105 13054
imp 13106 89
all 13107
imp 13108 89
= 13047 13104
imp 13110 89
all 13111
imp 13112 89
+ 13064 10913
= 13067 13114
imp 13115 89
all 13116
imp 13117 89
+ 13114 1
= 13119 5
imp 13120 89
all 13121
imp 13122 89
imp 13123 13082
imp 13118 13124
+ 688 681
spec 13099 13126 13101
spec 13125 692 13127
+ 13044 681
+ 13129 1
= 13130 13104
imp 13131 89
all 13132
imp 13133 89
= 13047 13129
imp 13135 89
all 13136
imp 13137 89
+ 13064 683
= 13067 13139
imp 13140 89
all 13141
imp 13142 89
+ 13139 1
= 13144 5
imp 13145 89
all 13146
imp 13147 89
imp 13148 13082
imp 13143 13149
+ 688 512
spec 13099 13151 13101
spec 13150 13126 13152
= 13100 13151
= 13046 1
imp 13155 13082
spec 125 13100 1471
spec 13156 13151 13157
= 1 13129
addS 688 127
law 13160
refl 13151
law 13162
subst 13159 13151 13100 13161 13163
mp 13154 13158 13164
mp 13138 13153 13165
+ 13044 1
= 13167 13044
imp 13168 89
all 13169
imp 13170 89
+ 13064 1
= 13172 13064
imp 13173 89
all 13174
imp 13175 89
+ 13064 5
= 13144 13177
imp 13178 89
all 13179
imp 13180 89
imp 13020 13181
imp 13176 13182
+ 13085 1
= 13184 13085
imp 13185 89
all 13186
imp 13187 89
+ 13085 17
+ 13189 1
+ 13085 5
= 13190 13191
imp 13192 89
all 13193
imp 13194 89
imp 123 13195
imp 13188 13196
all 13197
s 782
* 13199 312
+ 13200 1
= 13201 127
imp 13202 89
all 13203
imp 13204 89
+ 13200 17
+ 13206 1
= 13207 150
imp 13208 89
all 13209
imp 13210 89
imp 123 13211
imp 13205 13212
all 13213
all 13214
spec 159 688 1471
spec 13215 688 13216
spec 13198 512 13217
spec 13183 681 13218
spec 107 688 1471
mp 13171 13219 13220
mp 687 13221 1471
mp 13134 13166 13222
mp 13113 13128 13223
+ 13053 1
= 13225 13054
imp 13226 89
all 13227
imp 13228 89
= 13105 13053
imp 13230 89
all 13231
imp 13232 89
= 13119 13068
imp 13234 89
all 13235
imp 13236 89
+ 13068 1
= 13238 5
imp 13239 89
all 13240
imp 13241 89
imp 13242 13123
imp 13237 13243
+ 13085 12929
+ 13245 1
= 13246 17
imp 13247 89
all 13248
imp 13249 89
= 13246 5
imp 13251 89
all 13252
imp 13253 89
imp 123 13254
imp 13250 13255
all 13256
spec 140 13126 1471
spec 13257 691 13258
spec 13244 692 13259
* 683 183
+ 13261 1
= 13262 13053
imp 13263 89
all 13264
imp 13265 89
= 13105 13261
imp 13267 89
all 13268
imp 13269 89
* 10913 512
= 13119 13271
imp 13272 89
all 13273
imp 13274 89
+ 13271 1
= 13276 5
imp 13277 89
all 13278
imp 13279 89
imp 13280 13123
imp 13275 13281
* 681 6
spec 13257 13283 13258
spec 13282 691 13284
= 13126 13283
= 13104 1
imp 13287 13123
spec 125 13126 1471
spec 13288 13283 13289
= 1 13261
mulS 681 5
law 13292
refl 13283
law 13294
subst 13291 13283 13126 13293 13295
mp 13286 13290 13296
mp 13270 13285 13297
= 2690 683
imp 13299 89
all 13300
imp 13301 89
= 12916 10913
imp 13303 89
all 13304
imp 13305 89
* 10913 5
= 13276 13307
imp 13308 89
all 13309
imp 13310 89
imp 4560 13311
imp 13306 13312
= 12930 12929
imp 13314 89
all 13315
imp 13316 89
* 12929 17
+ 13318 1
* 12929 5
= 13319 13320
imp 13321 89
all 13322
imp 13323 89
imp 123 13324
imp 13317 13325
all 13326
+ 13199 1
= 13328 127
imp 13329 89
all 13330
imp 13331 89
* 13199 17
+ 13333 1
= 13334 163
imp 13335 89
all 13336
imp 13337 89
imp 123 13338
imp 13332 13339
all 13340
all 13341
spec 172 681 1471
spec 13342 681 13343
spec 13327 6 13344
spec 13313 1 13345
spec 107 681 1471
mp 13302 13346 13347
mp 201 13348 1471
mp 13266 13298 13349
mp 13233 13260 13350
= 692 692
spec 13227 17 1471
refl 692
law 13354
mp 13352 13353 13355
intro 13356
mp 13229 13351 13357
mp 13109 13224 13358
mp 13063 13103 13359
= 692 689
= 13054 1
imp 13362 13078
spec 125 692 1471
spec 13363 689 13364
= 1 13045
refl 689
law 13367
subst 13366 689 312 1471 13368
subst 13362 312 689 13369 1471
mp 13361 13365 13370
mp 13059 13360 13371
mp 13051 13052 13372
intro 13373
imp 219 89
spec 403 1 1471
spec 402 5 13376
mp 13375 13377 1471
mp 201 13374 13378
intro 13379
dne 13380
intro 13381
intro 13382
intro 13383
gen 13384
gen 13385
gen 13386
gen 13387
gen 13388
gen 13389
mp 702 13043 13390
intro 13391
= 531 142
imp 13393 89
imp 422 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 250 13402
spec 543 5 1471
spec 13403 1 13404
spec 6870 1 6871
spec 112 1 1471
mp 112 13406 13407
subst 206 0 1 1471 6876
mp 206 1471 13409
intro 13410
mp 6868 13408 13411
mp 250 13405 13412
imp 12305 89
imp 1054 206
imp 722 89
all 13416
imp 13417 89
imp 1000 13418
imp 13419 89
imp 13415 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
spec 13423 5 1471
imp 658 12492
imp 722 12397
all 13428
imp 12502 12423
all 13430
all 13431
spec 669 127 1471
spec 13432 17 13433
spec 13429 5 13434
spec 13427 1 13435
mp 535 13436 1471
mp 665 13426 13437
intro 13438
mp 13425 1471 13439
intro 13440
gen 13441
mp 537 1471 13442
intro 13443
dne 13444
mp 13414 1471 13445
intro 13446
gen 13447
mp 540 13413 13448
intro 13449
dne 13450
mp 678 1471 13451
intro 13452
= 0 0
imp 206 13454
+ 4917 1
= 13456 17
imp 13457 89
imp 401 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
imp 250 13463
imp 13464 89
imp 13455 13465
imp 13466 89
spec 676 0 1471
intro 6876
mp 13455 1471 13469
imp 250 6868
spec 204 0 1471
spec 13471 1 13472
mp 250 13473 1471
subst 4451 1 0 1471 4486
mp 6867 13474 13475
intro 13476
dne 13477
intro 13478
mp 13464 13470 13479
intro 13480
mp 13467 13468 13481
intro 13482
mp 678 1471 13483
intro 13484
mp 207 13453 13485
intro 13486
dne 13487
gen 13488
gen 13489
mp 680 13392 13490
intro 13491
spec 13471 17 13472
= 246 183
imp 13494 89
all 13495
imp 13496 89
imp 201 250
imp 13497 13498
spec 1494 208 1495
spec 13499 17 13500
spec 12791 1 12792
mp 112 13502 13407
mp 510 13501 13503
mp 534 1471 6884
intro 13505
dne 13506
mp 422 13504 13507
mp 551 13493 13508
mp 6861 13509 11455
intro 13510
dne 13511
intro 13512
mp 648 1471 13513
spec 659 1 1471
mp 535 13515 1471
intro 13516
intro 13517
mp 662 13514 13518
intro 13519
intro 13520
gen 13521
gen 13522
gen 13523
gen 13524
mp 670 13492 13525
intro 13526
+ 127 69
+ 0 70
= 13528 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
spec 309 1 1471
spec 308 5 13537
+ 142 69
= 13539 13529
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
+ 142 70
= 13528 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
+ 142 163
+ 312 276
= 13555 13556
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
+ 312 163
= 13564 1235
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
= 13555 1235
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13571 13578
imp 13563 13579
+ 312 339
= 13581 351
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
= 13581 342
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 349 13595
imp 13588 13596
all 13597
spec 613 1 1471
spec 612 5 13599
spec 13598 17 13600
spec 13580 0 13601
+ 127 70
= 13539 13603
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
= 299 13556
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13571 13617
spec 361 1 1471
spec 360 17 13619
spec 13618 5 13620
imp 7212 13571
imp 7288 13622
= 276 791
imp 13624 89
all 13625
imp 13626 89
imp 4516 349
imp 13627 13628
all 13629
spec 623 1 1471
spec 622 127 13631
spec 13630 17 13632
spec 13623 5 13633
mp 630 1471 1471
intro 13635
intro 13636
mp 632 1471 13637
intro 13638
dne 13639
mp 472 1471 1471
intro 13641
intro 13642
mp 629 13640 13643
intro 13644
dne 13645
mp 472 13634 13646
mp 333 13647 1471
mp 13610 13621 13648
mp 13554 13602 13649
spec 369 1 1471
spec 368 17 13651
mp 632 1471 12258
intro 13653
dne 13654
mp 432 13652 13655
mp 13546 13650 13656
mp 13536 13538 13657
mp 436 1471 13658
mp 472 1471 13646
imp 1123 432
imp 468 13661
all 13662
imp 13663 89
imp 7288 13664
imp 13665 89
imp 13666 89
imp 460 13667
mp 13666 1471 1471
intro 13669
intro 13670
mp 13668 1471 13671
intro 13672
dne 13673
mp 13663 1471 1471
intro 13675
intro 13676
mp 13665 13674 13677
intro 13678
dne 13679
spec 13662 1 13680
+ 312 69
= 13682 13529
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
spec 308 127 13537
= 13682 13547
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
+ 791 163
= 13698 13556
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
= 13698 1235
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13571 13712
imp 13705 13713
+ 785 339
= 13715 351
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
= 13715 342
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 349 13729
imp 13722 13730
all 13731
spec 612 127 13599
spec 13732 17 13733
spec 13714 0 13734
+ 312 70
= 13539 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
spec 13618 127 13620
= 1264 4509
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 13571
imp 7292 13752
= 276 785
imp 13754 89
all 13755
imp 13756 89
imp 4099 349
imp 13757 13758
all 13759
spec 622 142 13631
spec 13760 17 13761
spec 13753 127 13762
mp 468 13763 1471
imp 4652 11035
spec 4690 127 4691
spec 13765 17 13766
mp 970 13767 1471
mp 5604 13764 13768
mp 13743 13744 13769
mp 13697 13735 13770
mp 432 13652 1471
mp 13546 13771 13772
mp 13689 13690 13773
mp 472 13681 13774
mp 468 13775 1471
intro 13776
intro 13777
gen 13778
mp 635 13660 13779
intro 13780
mp 638 13659 13781
intro 13782
intro 13783
intro 13784
gen 13785
gen 13786
gen 13787
gen 13788
mp 647 13527 13789
intro 13790
+ 312 789
= 3368 13792
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
* 785 653
+ 312 13800
= 13801 1256
imp 13802 89
all 13803
imp 13804 89
spec 13797 69 1471
* 791 69
+ 142 13807
+ 127 9571
= 13808 13809
spec 13803 70 1471
= 13801 1
* 894 5
+ 142 13813
* 796 17
+ 312 13815
= 13816 1
+ 127 6335
* 796 5
+ 142 13819
= 13820 1
* 1 8789
+ 13822 127
* 785 163
+ 142 13824
= 1 13825
= 13825 1
+ 127 13822
spec 8712 13822 8713
= 13825 143
= 13824 1
* 791 6100
* 785 6217
= 13833 1
* 1 894
* 5 796
= 13836 59
refl 13835
law 13838
subst 13837 894 8789 9269 13839
* 4751 17
* 5 785
* 13842 1
* 5 1246
= 13843 13844
spec 85 791 5869
spec 13845 17 13846
* 962 17
* 801 127
= 13849 5849
spec 7984 1 7985
refl 13848
law 13852
subst 13850 962 4751 13851 13853
= 1 13849
spec 8020 1 8021
spec 8424 17 13856
subst 13855 13848 13832 13857 13853
subst 13834 13848 13841 13854 13858
subst 13834 13841 13835 13847 13859
subst 13834 13835 13822 13840 13860
= 13824 1246
refl 9571
law 13863
subst 13862 70 6100 6106 13864
subst 13831 13832 13822 13861 13865
refl 13809
law 13867
subst 13830 9571 13822 13866 13868
subst 13827 13828 13823 13829 13869
subst 13826 13809 13823 13870 13868
= 13820 143
= 13819 1
* 8808 5
= 13874 1
* 17 4751
* 127 13842
= 13877 1
* 6100 791
spec 6613 791 6614
* 70 791
* 163 785
= 13882 7973
refl 13881
law 13884
subst 13883 70 6100 6106 13885
= 1 13882
spec 6503 791 6624
subst 13887 13881 13876 13888 13885
subst 13878 13881 13879 13886 13889
subst 13878 13879 13822 13880 13890
* 127 801
= 13892 276
refl 9527
law 13894
subst 13893 962 4751 13851 13895
* 127 1246
= 9540 13897
spec 6622 791 6623
spec 13898 1 13899
subst 13875 9527 13876 13896 13900
subst 13875 13876 13822 13891 13901
= 13819 64
refl 6335
law 13904
subst 13903 894 8789 9269 13905
subst 13873 9526 13822 13902 13906
refl 13818
law 13908
subst 13872 6335 13822 13907 13909
subst 13821 13828 13823 13829 13910
subst 13821 13823 13809 13871 13911
+ 142 64
= 4530 13913
= 1 796
refl 894
law 13916
subst 13915 894 312 1471 13917
subst 13914 312 894 13918 8772
subst 8769 13818 13809 13912 13919
subst 8818 326 13809 13920 1471
+ 312 6100
= 13816 13922
refl 13814
law 13924
subst 13923 894 312 1471 13925
subst 13817 325 13809 13921 13926
+ 9262 142
= 1 13816
+ 142 9262
spec 8799 9262 8800
= 13816 8797
= 13815 1
* 8789 5
* 8808 17
= 13935 1
* 17 7964
* 127 7966
= 13938 1
* 6142 791
spec 9712 791 9713
* 69 791
* 653 785
= 13943 7973
refl 13942
law 13945
subst 13944 69 6142 9580 13946
= 1 13943
spec 9722 791 9723
subst 13948 13942 13937 13949 13946
subst 13939 13942 13940 13947 13950
subst 13939 13940 9262 13941 13951
* 17 823
* 127 3034
= 13954 276
refl 13953
law 13956
subst 13955 823 7964 7986 13957
spec 13898 5 13899
subst 13936 13953 13937 13958 13959
subst 13936 13937 9262 13952 13960
= 13815 6100
refl 13813
law 13963
subst 13962 894 8789 9269 13964
subst 13933 13934 9262 13961 13965
subst 13932 13813 9262 13966 13925
subst 13817 13930 13928 13931 13967
subst 13929 13814 13928 13968 13925
= 13801 8797
= 13800 1
= 13800 1246
refl 13807
law 13973
subst 13972 69 6142 9580 13974
subst 13971 9168 9262 9284 13975
refl 13808
law 13977
subst 13970 13807 9262 13976 13978
subst 13812 13930 13928 13931 13979
subst 13812 13928 13814 13969 13980
subst 13812 13814 13809 13927 13981
mp 13810 13811 13982
intro 13983
mp 13805 13806 13984
intro 13985
mp 13799 1471 13986
intro 13987
gen 13988
mp 329 1471 13989
intro 13990
dne 13991
mp 1271 1471 13992
intro 13993
gen 13994
mp 332 1471 13995
intro 13996
dne 13997
mp 5730 1471 13998
intro 13999
gen 14000
mp 617 1471 14001
intro 14002
dne 14003
intro 14004
intro 14005
gen 14006
gen 14007
gen 14008
gen 14009
mp 624 13791 14010
intro 14011
= 4655 13792
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
+ 782 1959
+ 791 1961
= 14020 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
* 782 148
+ 785 14029
= 14030 13792
imp 14031 89
all 14032
imp 14033 89
spec 14026 150 1471
* 785 150
+ 791 14036
* 785 25
+ 142 14038
= 14037 14039
spec 14032 25 1471
= 14030 1
+ 791 796
+ 14043 801
+ 785 1953
+ 14045 787
= 14046 1
+ 312 3034
+ 14048 801
+ 791 7545
+ 14050 787
= 14051 1
+ 1264 3034
+ 791 787
+ 14054 7545
= 14055 1
+ 1256 3034
+ 3246 7545
= 14058 1
+ 7966 142
+ 7973 14060
* 782 150
+ 312 14062
= 1 14063
= 14063 1
+ 7973 7966
+ 142 14066
+ 10229 9918
+ 312 14068
= 14069 1
+ 142 7966
+ 7973 14071
+ 312 9918
+ 10229 14073
+ 10229 1
= 14074 14075
spec 8799 7966 8800
refl 14072
law 14078
subst 14076 14071 14060 14077 14079
+ 312 14075
+ 10229 8797
= 14081 14082
+ 791 8
+ 5 9944
= 14084 14085
all 14086
spec 34 142 1471
spec 14087 7973 14088
spec 14083 7966 14089
subst 14070 14072 14061 14080 14090
= 14063 8797
= 14062 1
* 785 42
* 782 405
= 14095 1
+ 1246 3034
+ 1912 7545
= 14098 1
+ 7973 3034
+ 10229 7545
= 14101 14075
refl 14100
law 14103
subst 14102 3034 7966 10130 14104
= 14098 11249
refl 14097
law 14107
subst 14106 1246 7973 10245 14108
subst 14099 14100 14066 14105 14109
* 782 8
+ 1912 789
= 14111 14112
spec 10491 1 10492
spec 14113 17 14114
subst 14096 14097 14066 14110 14115
= 14062 789
spec 12209 1 12210
refl 14038
law 14119
subst 14117 25 42 14118 14120
subst 14093 14094 14066 14116 14121
refl 14039
law 14123
subst 14092 14038 14066 14122 14124
subst 14065 14067 14061 14091 14125
subst 14064 14039 14061 14126 14124
+ 7973 142
+ 14128 7966
+ 10229 312
+ 14130 9918
= 14131 1
+ 14130 1
= 14133 14082
+ 11668 5
+ 14135 1
+ 11668 8
= 14136 14137
all 14138
spec 23 7973 1471
spec 14139 142 14140
spec 14134 7966 14141
subst 14132 14072 14061 14080 14142
+ 14128 3034
+ 14130 7545
= 14145 14133
refl 14144
law 14147
subst 14146 3034 7966 10130 14148
= 14058 11249
= 3246 1
+ 142 7973
spec 8799 7973 8800
= 3246 8797
refl 1256
law 14155
subst 14154 1246 7973 10245 14156
subst 14151 14152 14128 14153 14157
refl 14057
law 14159
subst 14150 1256 14128 14158 14160
subst 14059 14144 14129 14149 14161
subst 14059 14129 14061 14143 14162
subst 14059 14061 14039 14127 14163
= 14055 11249
refl 14053
law 14166
subst 14165 1264 1256 1471 14167
subst 14056 14057 14039 14164 14168
+ 13842 9904
= 1 14055
+ 13842 312
+ 14172 7966
+ 12022 791
+ 14174 9918
= 14175 1
+ 13842 9939
+ 12022 9941
+ 12022 1
= 14178 14179
refl 14177
law 14181
subst 14180 9939 9904 9948 14182
+ 14174 1
+ 12022 9944
= 14184 14185
+ 12029 5
+ 14187 1
+ 12029 8
= 14188 14189
all 14190
spec 23 13842 1471
spec 14191 312 14192
spec 14186 7966 14193
subst 14176 14177 14170 14183 14194
+ 14172 3034
+ 14174 7545
= 14197 14184
refl 14196
law 14199
subst 14198 3034 7966 10130 14200
= 14054 1
+ 312 13842
spec 9946 13842 9947
= 14054 9944
spec 10128 5 10129
refl 1264
law 14207
subst 14205 801 13842 14206 14208
subst 14202 14203 14172 14204 14209
subst 14165 1264 14172 14210 14167
subst 14056 14196 14173 14201 14211
subst 14056 14173 14170 14195 14212
subst 14171 14053 14170 14213 14167
+ 9904 13842
+ 10151 12022
= 14216 1
+ 7966 14172
+ 9918 14179
+ 12022 10034
= 14219 14220
spec 10050 13842 10051
spec 14221 312 14222
+ 7966 14203
+ 791 12022
+ 9918 14225
= 14226 10034
refl 14224
law 14228
subst 14227 14203 14172 14204 14229
spec 10189 13842 10195
subst 14217 14224 14218 14230 14231
subst 14217 14218 14170 14223 14232
+ 9904 801
+ 10151 787
= 14235 10187
refl 14234
law 14237
subst 14236 801 13842 14206 14238
+ 1 787
= 14051 14240
= 14050 1
= 14050 9944
refl 14048
law 14244
subst 14243 3034 7966 10130 14245
subst 14242 9939 9904 9948 14246
refl 14049
law 14248
subst 14241 14048 9904 14247 14249
subst 14052 14234 14215 14239 14250
subst 14052 14215 14170 14233 14251
subst 14052 14170 14053 14214 14252
subst 14052 14053 14039 14169 14253
= 14046 14240
refl 14044
law 14256
subst 14255 14043 14048 1471 14257
subst 14047 14049 14039 14254 14258
+ 8808 791
+ 13842 14260
= 1 14046
+ 14260 13842
* 142 782
+ 14264 785
+ 14265 12022
= 14266 1
+ 13842 791
+ 8808 14268
+ 14264 14179
+ 14264 1
+ 12022 14271
= 14270 14272
* 312 1958
+ 14274 8
+ 14274 1
+ 5 14276
= 14275 14277
all 14278
spec 34 8808 1471
spec 14279 13842 14280
spec 14273 791 14281
+ 791 13842
+ 8808 14283
+ 785 12022
+ 14264 14285
= 14286 14271
spec 11854 13842 11855
refl 14284
law 14289
subst 14287 14283 14268 14288 14290
+ 14265 1
+ 14264 9956
= 14292 14293
+ 14274 5
+ 14295 1
= 14296 14275
all 14297
spec 23 8808 1471
spec 14298 791 14299
spec 14294 13842 14300
subst 14267 14284 14269 14291 14301
subst 14267 14269 14261 14282 14302
+ 14260 801
+ 14265 787
= 14305 14292
refl 14304
law 14307
subst 14306 801 13842 14206 14308
= 14045 1
+ 791 8808
spec 11854 8808 11855
= 14045 9956
spec 10128 127 10129
refl 14043
law 14315
subst 14313 796 8808 14314 14316
subst 14310 14311 14260 14312 14317
subst 14255 14043 14260 14318 14257
subst 14047 14304 14263 14309 14319
subst 14047 14263 14261 14303 14320
subst 14262 14044 14261 14321 14257
+ 13842 8808
+ 791 14323
+ 12022 14264
+ 785 14325
= 14326 1
+ 13842 14311
+ 785 14264
+ 12022 14329
= 14330 14179
refl 14328
law 14332
subst 14331 14311 14260 14312 14333
+ 785 14179
+ 12022 9956
= 14335 14336
spec 11867 13842 11868
spec 14337 8808 14338
subst 14327 14328 14261 14334 14339
= 14030 9956
= 14029 1
* 785 405
* 782 311
= 14344 1
+ 801 796
+ 787 1953
= 14347 1
+ 13842 796
+ 12022 1953
= 14350 14179
refl 14349
law 14352
subst 14351 796 8808 14314 14353
+ 1 1953
= 14347 14355
refl 14346
law 14357
subst 14356 801 13842 14206 14358
subst 14348 14349 14323 14354 14359
* 782 25
+ 787 789
= 14361 14362
spec 10491 5 10492
spec 14363 127 14364
subst 14345 14346 14323 14360 14365
= 14029 789
refl 14036
law 14368
subst 14367 150 405 11962 14369
subst 14342 14343 14323 14366 14370
refl 14037
law 14372
subst 14341 14036 14323 14371 14373
subst 14042 14324 14261 14340 14374
subst 14042 14261 14044 14322 14375
subst 14042 14044 14039 14259 14376
mp 14040 14041 14377
intro 14378
mp 14034 14035 14379
intro 14380
mp 14028 1471 14381
intro 14382
gen 14383
mp 1267 1471 14384
intro 14385
dne 14386
mp 14019 1471 14387
intro 14388
gen 14389
mp 1270 1471 14390
intro 14391
dne 14392
mp 4638 1471 14393
intro 14394
gen 14395
mp 329 1471 14396
intro 14397
dne 14398
mp 4630 1471 14399
intro 14400
gen 14401
mp 332 1471 14402
intro 14403
dne 14404
intro 14405
intro 14406
gen 14407
gen 14408
gen 14409
gen 14410
mp 614 14012 14411
intro 14412
imp 563 89
all 14414
imp 14415 89
imp 12382 89
all 14417
imp 14418 89
spec 14417 1 1471
imp 658 12382
imp 722 12409
all 14422
imp 12502 12435
all 14424
all 14425
spec 567 127 1471
spec 14426 17 14427
spec 14423 5 14428
spec 14421 1 14429
mp 535 14430 1471
mp 563 14420 14431
intro 14432
mp 14419 1471 14433
intro 14434
gen 14435
mp 537 1471 14436
intro 14437
dne 14438
mp 14416 1471 14439
intro 14440
gen 14441
mp 540 13413 14442
intro 14443
dne 14444
mp 590 1471 14445
intro 14446
= 5 5
imp 206 14448
+ 59 17
= 14450 17
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 201 14455
imp 14456 89
imp 250 14457
imp 14458 89
imp 14449 14459
imp 14460 89
spec 588 5 1471
intro 4573
mp 14449 1471 14463
mp 14458 14464 13479
intro 14465
mp 14461 14462 14466
intro 14467
mp 590 1471 14468
intro 14469
mp 207 14447 14470
intro 14471
dne 14472
gen 14473
gen 14474
mp 592 14413 14475
intro 14476
mp 547 1471 13513
mp 422 1471 13507
spec 554 5 1471
mp 534 1471 12517
intro 14481
dne 14482
mp 532 14480 14483
intro 14484
mp 556 14479 14485
intro 14486
intro 14487
mp 560 14478 14488
intro 14489
intro 14490
gen 14491
gen 14492
gen 14493
gen 14494
mp 568 14477 14495
intro 14496
imp 12299 89
all 14498
imp 14499 89
imp 12312 89
all 14501
imp 14502 89
= 7 183
imp 14504 89
all 14505
imp 14506 89
+ 1224 5
= 14508 142
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 14507 14513
imp 14514 89
imp 14515 89
all 14516
spec 529 1 1471
spec 528 17 14518
+ 4933 1
= 14520 312
imp 14521 89
imp 6833 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
= 7 683
imp 14531 89
all 14532
imp 14533 89
+ 688 1
= 14535 791
imp 14536 89
imp 14534 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
spec 14543 1 1471
= 184 512
imp 14547 89
all 14548
imp 14549 89
imp 14550 14510
imp 14551 89
spec 14525 5 1471
mp 14550 1471 1471
mp 14509 14554 1471
intro 14555
mp 14552 14553 14556
intro 14557
mp 14527 14546 14558
intro 14559
mp 14545 1471 14560
intro 14561
gen 14562
mp 14511 1471 14563
intro 14564
dne 14565
intro 14566
mp 14512 1471 1471
intro 14568
intro 14569
mp 14514 1471 14570
intro 14571
dne 14572
mp 14512 14567 14573
intro 14574
mp 14507 1471 1471
intro 14576
intro 14577
mp 14514 1471 14578
intro 14579
dne 14580
mp 14507 14575 14581
intro 14582
mp 14515 14583 1471
mp 14530 1471 14584
intro 14585
gen 14586
mp 14517 14519 14587
intro 14588
dne 14589
subst 14503 208 5 4969 14590
mp 14500 1471 14591
intro 14592
gen 14593
mp 211 4932 14594
intro 14595
dne 14596
intro 14597
gen 14598
gen 14599
mp 544 14497 14600
intro 14601
= 518 183
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 516 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 528 14612
all 14613
= 14508 0
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 14507 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
ind 528
+ 58 0
= 14626 0
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
imp 510 14631
imp 14632 89
spec 14622 0 1471
spec 510 1 1471
mp 510 1471 14635
* 208 0
+ 14637 0
= 14638 0
spec 14628 0 1471
+ 4950 0
= 14641 1
mul0 208
law 14643
add0 14637
law 14645
subst 14642 14637 0 14644 14646
mp 14639 14640 14647
intro 14648
mp 14630 14636 14649
intro 14650
mp 14633 14634 14651
intro 14652
mp 14624 14625 14653
+ 691 5
= 14655 512
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 6833 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
mp 522 1471 1471
intro 14666
intro 14667
mp 524 1471 14668
intro 14669
dne 14670
* 683 1
+ 14672 5
= 14673 681
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 14534 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
= 6 512
imp 14684 89
s 183
+ 14686 1
= 14687 681
imp 14688 89
all 14689
imp 14690 89
+ 691 183
= 14692 512
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 14691 14697
imp 14698 89
spec 14681 6 1471
= 184 681
imp 14701 89
all 14702
imp 14703 89
imp 5198 89
s 512
+ 14706 1
= 14707 5
imp 14708 89
all 14709
imp 14710 89
imp 14705 14711
imp 4560 14712
spec 225 6 1471
spec 14713 512 14714
mp 14704 14715 1471
mp 14685 14716 1471
mp 14691 1471 14717
+ 517 6
= 14719 183
spec 14694 1 1471
+ 688 183
= 14722 1
s 518
+ 688 17
s 14725
= 14726 208
refl 14724
law 14728
subst 14727 518 17 1471 14729
addS 517 5
law 14731
subst 14723 14724 183 14730 14732
mp 14720 14721 14733
intro 14734
mp 14696 14718 14735
intro 14736
mp 14699 14700 14737
intro 14738
mp 14683 1471 14739
intro 14740
+ 691 0
= 14742 512
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
imp 12786 14747
imp 14748 89
spec 14681 0 1471
spec 510 127 1471
mp 12786 1471 14751
* 512 208
+ 14753 0
= 14754 183
spec 14744 208 1471
+ 13283 0
= 14757 1
+ 517 512
= 13126 1
+ 64 1
+ 64 183
= 14761 14762
= 1 681
= 1 183
refl 6
law 14766
subst 14765 6 512 1471 14767
refl 512
law 14769
subst 14764 512 6 14768 14770
+ 58 6
refl 14772
law 14773
subst 14763 6 512 14771 14774
subst 14760 14719 183 14733 14775
mulS 512 1
law 14777
add0 14753
law 14779
subst 14758 14753 14759 14778 14780
subst 14758 14759 183 14776 14781
mp 14755 14756 14782
intro 14783
mp 14746 14752 14784
intro 14785
mp 14749 14750 14786
intro 14787
mp 14683 1471 14788
intro 14789
mp 14685 14741 14790
intro 14791
dne 14792
mp 14683 1471 14793
intro 14794
gen 14795
mp 521 14671 14796
intro 14797
dne 14798
intro 14799
mp 516 1471 1471
intro 14801
intro 14802
mp 524 1471 14803
intro 14804
dne 14805
mp 516 14800 14806
mp 14665 1471 14807
intro 14808
gen 14809
mp 527 1471 14810
intro 14811
dne 14812
intro 14813
gen 14814
mp 14614 14654 14815
gen 14816
mp 530 14602 14817
intro 14818
gen 13503
mp 511 14819 14820
intro 14821
mp 102 1471 6441
spec 92 1 1471
mp 92 1471 14824
intro 1472
gen 14826
mp 499 14825 14827
intro 14828
mp 502 14823 14829
intro 14830
gen 14831
mp 506 14822 14832
intro 14833
imp 432 724
imp 288 14835
spec 455 5 1471
spec 14836 1 14837
mp 487 1471 1471
intro 14839
intro 14840
mp 489 1471 14841
intro 14842
dne 14843
mp 484 1471 1471
intro 14845
intro 14846
mp 486 14844 14847
intro 14848
dne 14849
spec 483 5 14850
mp 460 1471 1471
intro 14852
intro 14853
mp 480 1471 14854
intro 14855
dne 14856
mp 460 14851 14857
mp 464 1471 1471
intro 14859
intro 14860
mp 477 12268 14861
intro 14862
dne 14863
mp 464 14858 14864
mp 266 14838 14865
mp 489 1471 13643
intro 14867
dne 14868
mp 472 12275 14869
mp 486 14844 12258
intro 14871
dne 14872
mp 432 14870 14873
mp 436 14866 14874
intro 14875
intro 14876
gen 14877
gen 14878
gen 14879
gen 14880
mp 496 14834 14881
intro 14882
imp 5671 724
imp 136 14884
spec 229 5 1471
spec 14885 1 14886
imp 207 136
imp 288 14888
spec 269 5 1471
spec 14889 1 14890
mp 266 14891 1471
mp 207 14892 1471
mp 123 14887 14893
spec 269 1 1471
spec 268 5 14895
mp 436 14896 1471
mp 6169 14897 1471
mp 219 14894 14898
mp 119 1471 14899
intro 14900
subst 119 0 5 6435 1471
intro 14902
= 48 17
imp 14904 89
all 14905
imp 14906 89
spec 451 5 1471
subst 432 1 0 1471 1471
mp 14907 14908 14909
mp 569 14903 14910
subst 4451 1 5 14911 4486
mp 119 1471 14912
intro 14913
mp 207 14901 14914
intro 14915
dne 14916
mp 119 1471 14917
intro 14918
subst 724 0 1 13475 1471
intro 14920
spec 451 1 1471
subst 436 5 0 1471 1471
mp 450 14922 14923
mp 206 14921 14924
mp 119 1471 14925
intro 14926
mp 6169 14919 14927
intro 14928
dne 14929
intro 14930
intro 14931
gen 14932
gen 14933
mp 456 14883 14934
intro 14935
spec 49 1 1471
= 1 12535
refl 48
law 14939
subst 14938 48 5 1471 14940
subst 724 48 0 14937 14941
mp 569 1471 14942
intro 14943
gen 14944
mp 449 1471 14945
intro 14946
dne 14947
intro 14948
gen 14949
mp 452 14936 14950
intro 14951
intro 8957
intro 14953
gen 14954
intro 14955
gen 14956
gen 14957
mp 446 14952 14958
intro 14959
+ 5 142
= 703 14961
imp 14962 89
all 14963
imp 14964 89
imp 14965 136
imp 608 14966
+ 5 312
= 184 14968
imp 14969 89
all 14970
imp 14971 89
imp 14972 123
imp 979 14973
all 14974
spec 413 17 1471
spec 14975 5 14976
spec 14967 1 14977
mp 349 14978 1471
= 128 405
imp 14980 89
all 14981
imp 14982 89
= 703 142
imp 14984 89
all 14985
imp 14986 89
imp 6842 4560
imp 14987 14988
spec 10949 17 10950
spec 14989 42 14990
mp 418 14991 1471
spec 14981 1 1471
mp 5199 14993 14118
intro 14994
mp 14983 14992 14995
mp 409 14979 14996
mp 123 14887 14997
= 7 315
imp 14999 89
all 15000
imp 15001 89
= 184 14961
imp 15003 89
all 15004
imp 15005 89
imp 15006 123
imp 601 15007
spec 14975 1 14976
spec 15008 5 15009
mp 358 15010 5658
= 128 315
imp 15012 89
all 15013
imp 15014 89
+ 5 17
spec 6844 15016 6853
mp 422 15017 1471
= 18 15016
spec 15013 5 1471
spec 12209 5 12210
mp 15019 15020 15021
intro 15022
mp 15015 15018 15023
mp 15002 15011 15024
mp 219 14998 15025
intro 15026
intro 15027
intro 15028
gen 15029
gen 15030
gen 15031
mp 428 14960 15032
intro 15033
= 184 17
imp 15035 89
all 15036
imp 15037 89
spec 196 5 1471
+ 405 1
= 15040 17
imp 15041 89
all 15042
imp 15043 89
= 703 311
imp 15045 89
all 15046
imp 15047 89
+ 311 1
= 15049 5
imp 15050 89
all 15051
imp 15052 89
imp 15053 4560
imp 15048 15054
spec 10949 42 10950
spec 15055 5 15056
mp 409 15057 1471
imp 201 15053
imp 601 15059
+ 8632 1
= 15061 5
imp 15062 89
all 15063
imp 15064 89
imp 201 15065
imp 979 15066
all 15067
spec 396 17 1471
spec 15068 1 15069
spec 15060 5 15070
mp 358 15071 5658
imp 5667 422
spec 403 5 1471
spec 15073 1 15074
mp 215 15075 1471
mp 401 15072 15076
mp 15044 15058 15077
mp 15038 15039 15078
intro 15079
dne 15080
intro 15081
intro 15082
gen 15083
gen 15084
gen 15085
mp 414 15034 15086
intro 15087
imp 4451 89
spec 225 1 1471
spec 224 5 15090
mp 219 15091 5675
imp 724 136
spec 125 5 1471
spec 15093 1 15094
subst 4451 1 5 1471 4486
mp 119 15095 15096
mp 123 1471 15097
intro 15098
mp 15089 15092 15099
intro 15100
gen 15101
gen 15102
mp 404 15088 15103
intro 15104
= 25 183
imp 15106 89
all 15107
imp 15108 89
= 128 512
imp 15110 89
all 15111
imp 15112 89
imp 4560 136
imp 15113 15114
= 143 17
imp 15116 89
all 15117
imp 15118 89
imp 123 6842
imp 15119 15120
all 15121
spec 140 5 1471
spec 15122 6 15123
spec 15115 1 15124
spec 117 5 1471
mp 15109 15125 15126
mp 201 15127 1471
= 8718 17
imp 15129 89
all 15130
imp 15131 89
= 174 17
imp 15133 89
all 15134
imp 15135 89
= 8718 150
imp 15137 89
all 15138
imp 15139 89
+ 142 312
+ 15141 1
= 15142 148
imp 15143 89
all 15144
imp 15145 89
= 149 5
imp 15147 89
all 15148
imp 15149 89
= 15142 5
imp 15151 89
all 15152
imp 15153 89
imp 15150 15154
imp 15146 15155
+ 312 791
+ 15157 1
= 15158 17
imp 15159 89
all 15160
imp 15161 89
= 15158 5
imp 15163 89
all 15164
imp 15165 89
imp 123 15166
imp 15162 15167
all 15168
spec 140 315 1471
spec 15169 25 15170
spec 15156 5 15171
= 8797 5
imp 15173 89
all 15174
imp 15175 89
= 15142 8721
imp 15177 89
all 15178
imp 15179 89
imp 15176 15180
imp 10555 15181
+ 7169 1
+ 312 5
= 15183 15184
imp 15185 89
all 15186
imp 15187 89
imp 123 15188
imp 10560 15189
all 15190
= 9944 127
imp 15192 89
all 15193
imp 15194 89
+ 8220 1
= 15196 150
imp 15197 89
all 15198
imp 15199 89
imp 123 15200
imp 15195 15201
all 15202
all 15203
spec 159 17 1471
spec 15204 17 15205
spec 15191 127 15206
spec 15182 1 15207
mp 6714 15208 10574
imp 207 15176
imp 5510 15210
spec 269 127 1471
spec 15211 1 15212
mp 1043 15213 7218
mp 207 15214 1471
mp 6842 15209 15215
mp 15140 15172 15216
= 150 1
imp 15218 15150
spec 125 25 1471
spec 15219 5 15220
mp 120 15221 1471
mp 15136 15217 15222
intro 15223
imp 10946 12623
spec 204 17 1471
spec 15225 5 15226
mp 6848 15227 1471
= 8175 1
= 8175 128
refl 5205
law 15231
subst 15230 0 1 13475 15232
subst 15229 25 5 1471 15233
= 1 8175
add0 17
law 15236
subst 15235 5205 17 15237 15232
subst 12585 5205 5 15234 15238
mp 37 15228 15239
intro 15240
mp 207 15224 15241
mp 15132 1471 15242
intro 15243
gen 15244
mp 122 15128 15245
intro 15246
dne 15247
intro 15248
intro 15249
gen 15250
gen 15251
gen 15252
mp 397 15105 15253
intro 15254
+ 0 341
= 350 15256
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
+ 0 316
= 794 15264
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 15271 1043
spec 309 17 1471
spec 15272 1 15273
+ 371 339
+ 8175 341
= 15275 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
+ 315 313
+ 5205 316
= 15284 15285
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
= 593 15264
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15292 15299
+ 311 823
+ 315 962
= 15301 15302
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 15309 5730
all 15310
imp 8630 4702
all 15312
all 15313
spec 337 17 1471
spec 15314 1 15315
spec 15311 0 15316
spec 15300 5 15317
+ 8516 313
= 15319 594
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
= 1 5205
refl 5073
law 15328
subst 15327 5073 5 5209 15329
refl 8
law 15331
spec 5655 8 5656
mp 379 15333 1471
subst 5654 8 8 15332 15334
subst 15326 5 5073 15330 15335
mp 15283 15318 15336
mp 15263 15274 15337
intro 15338
mp 380 1471 15339
= 15275 351
imp 15341 89
all 15342
imp 15343 89
imp 15344 89
all 15345
imp 15346 89
+ 8516 316
= 794 15348
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
imp 15326 15355
spec 4436 8 4437
spec 15356 5 15357
+ 7732 316
= 794 15359
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
all 15364
imp 15365 89
imp 15299 15292
imp 5730 15309
all 15368
all 8631
all 15370
spec 366 17 1471
spec 15371 1 15372
spec 15369 0 15373
spec 15367 5 15374
imp 1043 15271
spec 369 17 1471
spec 15376 1 15377
mp 288 15378 1471
mp 15263 15375 15379
subst 15366 8 8 15332 15380
subst 15326 5073 5 5209 15381
mp 15347 15358 15382
intro 15383
mp 381 15340 15384
intro 15385
gen 15386
gen 15387
gen 15388
mp 387 15255 15389
intro 15390
= 340 15256
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
+ 17 10625
= 15399 300
imp 15400 89
all 15401
imp 15402 89
spec 15396 0 1471
= 4910 13529
spec 15401 1 1471
= 15399 1
= 163 1
+ 0 163
= 1 15409
= 15409 1
+ 0 6100
spec 3 6100 1471
= 15409 2
refl 13529
law 15415
subst 15414 70 6100 6106 15416
subst 15411 15412 6100 15413 15417
subst 15410 13529 6100 15418 15416
subst 15408 6100 13529 15419 6106
subst 6103 70 5 1471 6108
subst 724 70 13529 15420 15421
= 15399 25
refl 4910
law 15424
subst 15423 4909 0 10722 15425
subst 15407 5073 5 5209 15426
subst 15407 5 13529 15422 15427
mp 15405 15406 15428
intro 15429
mp 15403 15404 15430
intro 15431
mp 15398 1471 15432
intro 15433
gen 15434
mp 265 1471 15435
intro 15436
dne 15437
intro 15438
gen 15439
gen 15440
mp 370 15391 15441
intro 15442
+ 8831 823
+ 8690 962
= 15444 15445
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
+ 142 791
+ 15453 801
+ 15141 1246
= 15454 15455
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
= 8854 15445
imp 15463 89
all 15464
imp 15465 89
spec 15460 5 1471
spec 15464 1 1471
= 8854 1
+ 17 325
+ 127 8680
= 15471 1
+ 17 326
+ 127 4530
= 15474 1
= 1 8730
= 8730 1
subst 15477 8689 8686 8729 8735
subst 15476 317 8686 15478 8734
= 15474 128
refl 15473
law 15481
subst 15480 326 8693 8774 15482
subst 15475 8694 8686 8705 15483
subst 15475 8686 317 15479 15484
= 15471 128
refl 15470
law 15487
subst 15486 325 326 1471 15488
subst 15472 15473 317 15485 15489
= 1 15471
subst 15486 325 8787 8826 15488
subst 15472 8834 8785 8839 15492
subst 15491 15470 8785 15493 15488
subst 15469 8830 8785 8853 8858
subst 15469 8785 15470 15494 15495
subst 15469 15470 317 15490 15496
mp 318 15468 15497
intro 15498
mp 15466 15467 15499
intro 15500
mp 15462 1471 15501
intro 15502
gen 15503
mp 329 1471 15504
intro 15505
dne 15506
mp 15452 1471 15507
intro 15508
gen 15509
mp 332 1471 15510
intro 15511
dne 15512
intro 15513
gen 15514
gen 15515
gen 15516
gen 15517
mp 367 15443 15518
intro 15519
spec 5602 1 1471
= 342 340
spec 5588 5 1471
+ 142 821
= 1 15524
refl 340
law 15526
subst 15525 340 342 1471 15527
mp 15522 15523 15528
intro 15529
mp 5590 15521 15530
intro 15531
mp 5604 1471 15532
intro 15533
gen 15534
mp 345 1471 15535
intro 15536
dne 15537
mp 5593 1471 15538
intro 15539
gen 15540
mp 348 1471 15541
intro 15542
dne 15543
intro 15544
gen 15545
gen 15546
gen 15547
mp 362 15520 15548
intro 15549
= 8680 963
imp 15551 89
all 15552
imp 15553 89
spec 5312 5 1471
spec 15552 1 1471
= 15470 15473
+ 1 8680
+ 1 4530
= 15558 15559
= 8680 4530
imp 15560 15561
+ 1 14043
= 15563 13
= 14043 5
imp 15564 15565
all 15566
spec 46 325 1471
spec 15567 326 15568
spec 15562 17 15569
= 1 15474
subst 15571 15473 8686 15484 15482
subst 15477 8686 15473 15572 15478
subst 15469 317 15473 15573 1471
= 1 8854
subst 15575 314 8785 15495 8857
subst 15472 8785 314 15576 15493
subst 15472 314 15473 15574 15577
mp 15557 15570 15578
mp 327 15556 15579
intro 15580
mp 15554 15555 15581
intro 15582
mp 5314 1471 15583
intro 15584
gen 15585
mp 320 1471 15586
intro 15587
dne 15588
mp 970 1471 15589
intro 15590
gen 15591
mp 323 1471 15592
intro 15593
dne 15594
intro 15595
gen 15596
gen 15597
gen 15598
gen 15599
mp 338 15550 15600
intro 15601
+ 127 161
= 341 15603
imp 15604 89
all 15605
imp 15606 89
= 341 161
imp 15608 89
all 15609
imp 15610 89
= 316 8721
imp 15612 89
all 15613
imp 15614 89
= 316 142
imp 15616 89
all 15617
imp 15618 89
imp 15615 15619
imp 5510 15620
= 962 18
imp 15622 89
all 15623
imp 15624 89
= 962 17
imp 15626 89
all 15627
imp 15628 89
imp 15625 15629
imp 5514 15630
all 15631
spec 297 127 1471
spec 15632 17 15633
spec 15621 163 15634
= 163 163
spec 15609 5 1471
refl 163
law 15638
mp 15636 15637 15639
intro 15640
mp 15611 15635 15641
= 276 299
spec 15605 1 1471
= 339 1
= 1 15603
refl 299
law 15647
subst 15646 299 300 1471 15648
+ 0 339
= 1 15650
= 15650 1
+ 0 5849
spec 3 5849 1471
= 15650 2
refl 300
law 15656
subst 15655 276 5849 5896 15657
subst 15652 15653 5849 15654 15658
subst 15651 300 5849 15659 15657
subst 15645 5849 300 15660 5896
subst 15645 300 299 15649 15661
mp 15643 15644 15662
intro 15663
mp 15607 15642 15664
mp 618 1471 15665
intro 15666
gen 15667
mp 303 1471 15668
intro 15669
dne 15670
mp 280 1471 15671
intro 15672
gen 15673
mp 306 1471 15674
intro 15675
dne 15676
intro 15677
gen 15678
gen 15679
mp 310 15602 15680
intro 15681
= 276 15016
imp 15683 89
all 15684
imp 15685 89
= 341 18
imp 15687 89
all 15688
imp 15689 89
imp 15690 1043
imp 6663 15691
= 316 18
imp 15693 89
all 15694
imp 15695 89
imp 15696 5510
imp 6272 15697
all 15698
spec 292 17 1471
spec 15699 1 15700
spec 15692 5 15701
mp 288 15702 1471
spec 5199 1 5200
subst 1043 8 13 15704 1471
mp 15686 15703 15705
intro 15706
intro 15707
gen 15708
gen 15709
gen 15710
mp 298 15682 15711
intro 15712
= 341 371
imp 15714 89
all 15715
+ 8516 1
= 15717 142
imp 15718 89
all 15719
imp 15720 89
spec 102 142 1471
subst 5514 0 17 11455 15722
intro 15723
+ 0 142
= 8718 15725
imp 15726 89
all 15727
imp 15728 89
= 8722 10704
imp 15730 89
all 15731
imp 15732 89
= 143 0
imp 15734 89
all 15735
imp 15736 89
imp 15733 15737
+ 15184 1
= 15739 18
imp 15740 89
all 15741
imp 15742 89
= 8797 17
imp 15744 89
all 15745
imp 15746 89
imp 15743 15747
all 15748
spec 181 17 1471
spec 15749 0 15750
spec 15738 127 15751
= 15717 15725
imp 15753 89
all 15754
imp 15755 89
= 8718 8516
imp 15757 89
all 15758
imp 15759 89
= 15142 8535
imp 15761 89
all 15762
imp 15763 89
+ 8535 1
= 15765 5
imp 15766 89
all 15767
imp 15768 89
imp 15769 15154
imp 15764 15770
+ 0 127
spec 15169 371 15170
spec 15771 15772 15773
= 315 371
= 8690 1
imp 15776 15154
spec 125 315 1471
spec 15777 371 15778
= 1 8516
refl 371
law 15781
subst 15780 371 315 8738 15782
mp 15775 15779 15783
mp 15760 15774 15784
= 143 15725
imp 15786 89
all 15787
imp 15788 89
= 15765 312
imp 15790 89
all 15791
imp 15792 89
imp 15176 15769
imp 15793 15794
+ 791 312
+ 15796 1
= 15797 17
imp 15798 89
all 15799
imp 15800 89
= 15797 5
imp 15802 89
all 15803
imp 15804 89
imp 123 15805
imp 15801 15806
all 15807
spec 140 371 1471
spec 15808 127 15809
spec 15795 15772 15810
mp 15721 15811 1471
= 127 15772
= 142 1
imp 15814 15176
spec 125 127 1471
spec 15815 15772 15816
= 1 15725
spec 3 127 1471
refl 15772
law 15820
subst 15818 15772 127 15819 15821
mp 15813 15817 15822
mp 15789 15812 15823
mp 15756 15785 15824
mp 15729 15752 15825
mp 10592 10692 15826
mp 545 15724 15827
intro 15828
= 12598 142
imp 15830 89
all 15831
imp 15832 89
= 15717 313
imp 15834 89
all 15835
imp 15836 89
= 15765 894
imp 15838 89
all 15839
imp 15840 89
+ 894 1
= 15842 5
imp 15843 89
all 15844
imp 15845 89
imp 15846 15769
imp 15841 15847
spec 15808 341 15809
spec 15848 127 15849
= 371 341
= 8516 1
imp 15852 15769
spec 125 371 1471
spec 15853 341 15854
= 1 313
refl 341
law 15857
subst 15856 341 371 1471 15858
mp 15851 15855 15859
mp 15837 15850 15860
= 12386 142
imp 15862 89
all 15863
imp 15864 89
= 12598 821
imp 15866 89
all 15867
imp 15868 89
= 15842 820
imp 15870 89
all 15871
imp 15872 89
+ 820 1
= 15874 5
imp 15875 89
all 15876
imp 15877 89
imp 15878 15846
imp 15873 15879
+ 796 1
= 15881 17
imp 15882 89
all 15883
imp 15884 89
= 15881 5
imp 15886 89
all 15887
imp 15888 89
imp 123 15889
imp 15885 15890
all 15891
spec 140 341 1471
spec 15892 339 15893
spec 15880 127 15894
= 9944 791
imp 15896 89
all 15897
imp 15898 89
= 15842 823
imp 15900 89
all 15901
imp 15902 89
imp 123 15903
imp 15899 15904
= 9956 785
imp 15906 89
all 15907
imp 15908 89
+ 3034 1
= 15910 801
imp 15911 89
all 15912
imp 15913 89
imp 123 15914
imp 15909 15915
all 15916
= 11864 127
imp 15918 89
all 15919
imp 15920 89
+ 787 1
= 15922 163
imp 15923 89
all 15924
imp 15925 89
imp 123 15926
imp 15921 15927
all 15928
all 15929
spec 172 142 1471
spec 15930 142 15931
spec 15917 1 15932
spec 15905 5 15933
spec 107 142 1471
mp 10560 15934 15935
mp 219 15936 5675
mp 15869 15895 15937
= 339 127
= 821 1
imp 15940 15878
spec 125 339 1471
spec 15941 127 15942
mp 15939 15943 1471
mp 15865 15938 15944
mp 15833 15861 15945
mp 15721 15829 15946
mp 6667 1471 15947
intro 15948
= 962 142
imp 15950 89
all 15951
imp 15952 89
spec 15951 1 1471
= 5586 8516
= 8736 8711
= 823 142
imp 15956 15957
+ 1 3034
= 15959 13
= 3034 5
imp 15960 15961
all 15962
spec 46 316 1471
spec 15963 127 15964
spec 15958 142 15965
= 961 1
+ 821 316
+ 820 823
= 15969 1
* 312 25
* 791 150
= 15972 1
= 15972 962
refl 15971
law 15975
subst 15974 25 5 1471 15976
subst 15973 313 8516 1471 15977
= 1 15972
* 791 128
+ 820 962
= 15980 15981
* 785 8
+ 801 1246
= 15983 15984
all 15985
spec 74 312 1471
spec 15986 17 15987
spec 15982 1 15988
subst 15979 15971 15968 15989 15976
subst 15970 15971 8516 15978 15990
= 961 8736
= 1 820
refl 821
law 15994
subst 15993 821 142 1471 15995
refl 5586
law 15997
subst 15992 142 821 15996 15998
subst 15967 15968 8516 15991 15999
mp 15955 15966 16000
mp 6664 15954 16001
intro 16002
mp 15953 1471 16003
intro 16004
gen 16005
mp 122 1471 16006
intro 16007
dne 16008
mp 6667 1471 16009
intro 16010
mp 215 15949 16011
intro 16012
dne 16013
mp 6667 1471 16014
intro 16015
gen 16016
mp 15716 1471 16017
intro 16018
dne 16019
mp 6663 1471 16020
intro 16021
gen 16022
mp 279 1471 16023
intro 16024
dne 16025
intro 16026
intro 16027
gen 16028
gen 16029
gen 16030
mp 293 15713 16031
intro 16032
spec 229 1 1471
spec 228 0 16034
mp 273 16035 1471
mp 112 16036 13407
intro 16037
gen 16038
mp 275 16033 16039
intro 16040
= 12292 17
imp 16042 89
all 16043
imp 16044 89
= 128 163
imp 16046 89
all 16047
imp 16048 89
= 143 161
imp 16050 89
all 16051
imp 16052 89
= 162 5
imp 16054 89
all 16055
imp 16056 89
imp 16057 6842
imp 16053 16058
imp 123 15176
imp 15747 16060
all 16061
spec 140 17 1471
spec 16062 70 16063
spec 16059 5 16064
= 143 339
imp 16066 89
all 16067
imp 16068 89
imp 250 16069
spec 261 17 1471
spec 16070 1 16071
mp 250 16072 13412
mp 16049 16065 16073
imp 15408 16057
spec 125 70 1471
spec 16075 5 16076
mp 263 16077 1471
mp 16045 16074 16078
intro 16079
= 163 276
subst 16081 1 0 1471 6108
subst 15408 4909 0 10722 16082
subst 724 70 0 16083 15421
mp 569 1471 16084
intro 16085
mp 207 16080 16086
mp 132 1471 16087
intro 16088
gen 16089
mp 265 1471 16090
intro 16091
dne 16092
intro 16093
intro 16094
gen 16095
gen 16096
mp 270 16041 16097
intro 16098
+ 6012 1
= 16100 69
imp 16101 89
all 16102
imp 16103 89
= 25 6012
imp 16105 89
all 16106
imp 16107 89
= 128 8300
imp 16109 89
all 16110
imp 16111 89
+ 8300 1
= 16113 5
imp 16114 89
all 16115
imp 16116 89
imp 16117 136
imp 16112 16118
spec 15122 5116 15123
spec 16119 59 16120
= 5 5116
spec 15093 5116 15094
= 1 6012
refl 5116
law 16125
subst 16124 5116 5 10736 16126
mp 16122 16123 16127
mp 16108 16121 16128
= 16113 163
imp 16130 89
all 16131
imp 16132 89
imp 250 16133
imp 6714 16134
= 162 339
imp 16136 89
all 16137
imp 16138 89
imp 123 16139
imp 10555 16140
all 16141
= 12386 163
imp 16143 89
all 16144
imp 16145 89
imp 123 16146
imp 12830 16147
all 16148
all 16149
spec 172 5 1471
spec 16150 5 16151
spec 16142 51 16152
spec 16135 1 16153
mp 6710 16154 6736
mp 250 16155 1471
mp 16104 16129 16156
intro 16157
gen 16158
gen 16159
mp 262 16099 16160
intro 16161
+ 5202 1
= 16163 5033
imp 16164 89
all 16165
imp 16166 89
= 8722 18
imp 16168 89
all 16169
imp 16170 89
imp 16171 15119
all 16172
spec 181 5 1471
spec 16173 1 16174
spec 179 51 16175
= 184 5033
imp 16177 89
all 16178
imp 16179 89
= 16163 183
imp 16181 89
all 16182
imp 16183 89
+ 127 51
+ 16185 1
= 16186 512
imp 16187 89
all 16188
imp 16189 89
= 16186 5
imp 16191 89
all 16192
imp 16193 89
imp 4560 16194
imp 16190 16195
+ 142 51
+ 16197 1
= 16198 17
imp 16199 89
all 16200
imp 16201 89
= 16198 5
imp 16203 89
all 16204
imp 16205 89
imp 123 16206
imp 16202 16207
all 16208
spec 140 5033 1471
spec 16209 6 16210
spec 16196 5031 16211
= 5033 6
imp 5204 16194
spec 125 5033 1471
spec 16214 6 16215
subst 14765 6 4981 5219 14767
subst 5204 4981 6 16217 5201
mp 16213 16216 16218
mp 16184 16212 16219
= 7 5033
imp 16221 89
all 16222
imp 16223 89
imp 201 4560
imp 12843 16225
spec 10949 208 10950
spec 16226 5031 16227
mp 188 16228 1471
= 208 5031
imp 5068 201
spec 125 208 1471
spec 16231 5031 16232
subst 5069 5031 246 5037 5085
subst 5068 246 5031 16234 5087
mp 16230 16233 16235
mp 16224 16229 16236
mp 16180 16220 16237
mp 16167 16176 16238
intro 16239
gen 16240
gen 16241
mp 255 16162 16242
intro 16243
spec 213 1 1471
mp 207 16245 13477
intro 16246
gen 16247
mp 252 16244 16248
intro 16249
imp 132 89
= 236 235
= 235 6468
imp 16253 6904
imp 819 16254
= 6468 236
imp 16256 723
imp 15119 16257
all 16258
spec 241 5 1471
spec 16259 17 16260
spec 16255 1 16261
imp 6842 89
imp 16263 6816
spec 221 17 1471
spec 16264 5 16265
mp 16251 16266 1471
mp 1082 16262 16267
* 127 6
= 1 16269
refl 235
law 16271
subst 16270 235 236 1471 16272
mp 16252 16268 16273
subst 570 5 17 16274 4573
mp 37 1471 16275
intro 16276
= 6468 235
= 127 17
imp 16278 16279
imp 147 16280
* 142 208
= 16282 236
imp 16283 12603
imp 15747 16284
all 16285
spec 241 17 1471
spec 16286 5 16287
spec 16281 1 16288
mp 132 16289 1471
mp 237 16290 1471
mp 37 1471 16291
intro 16292
mp 16251 16277 16293
intro 16294
dne 16295
intro 16296
gen 16297
gen 16298
gen 16299
mp 245 16250 16300
intro 16301
= 5173 0
= 142 143
= 1 7732
refl 8175
law 16306
subst 16305 8175 127 8177 16307
subst 16304 0 1 13475 16308
subst 15814 128 17 1471 16309
intro 16310
= 14761 0
= 9929 0
imp 16313 206
spec 233 64 1471
spec 16314 1 16315
+ 6142 5
= 16317 1
* 5 183
= 1 16319
mulS 1 5
law 16321
refl 5173
law 16323
subst 16320 5173 14761 16322 16324
subst 16318 5173 0 1471 16325
mp 16312 16316 16326
mp 206 16311 16327
intro 16328
+ 16269 5173
+ 16269 0
= 16330 16331
+ 1 16319
= 16333 5071
= 16319 0
imp 16334 16335
* 17 512
+ 1 16337
= 16338 13
= 16337 5
imp 16339 16340
all 16341
spec 46 5173 1471
spec 16342 0 16343
spec 16336 16269 16344
* 142 183
+ 16346 16319
= 16347 1
* 128 6
* 8721 183
= 16350 1
* 17 6
* 127 183
= 16353 1
+ 16346 0
= 1 16355
add0 16269
law 16357
refl 16331
law 16359
subst 16356 16331 16269 16358 16360
= 1 16346
refl 16269
law 16363
subst 16362 16269 16352 1471 16364
subst 16354 16269 16331 16361 16365
* 1 183
= 16350 16367
refl 16349
law 16369
subst 16368 128 17 1471 16370
subst 16351 16352 16331 16366 16371
+ 6217 127
+ 64 16373
+ 1 16374
= 1 16350
* 8767 4981
+ 51 17
* 14961 16378
= 16379 1
+ 1 64
+ 16381 16373
+ 5 6142
+ 16383 1
+ 5 9929
= 16384 16385
spec 23 1 1471
spec 22 64 16387
spec 16386 16373 16388
* 1 4981
* 127 4981
+ 16390 16391
* 5 16378
* 142 16378
+ 16393 16394
= 16395 1
+ 16381 16391
+ 16383 16394
= 16398 16384
= 16394 1
+ 127 6217
spec 8712 6217 8713
+ 8300 163
+ 6048 161
= 16404 1
+ 127 163
+ 142 161
= 16407 143
refl 16406
law 16409
subst 16408 163 6217 6510 16410
+ 1 161
= 16404 16412
refl 16403
law 16414
subst 16413 8300 127 8301 16415
subst 16405 16406 16401 16411 16416
* 142 246
+ 6048 341
= 16418 16419
* 312 8
+ 313 316
= 16421 16422
all 16423
spec 74 127 1471
spec 16424 51 16425
spec 16420 5 16426
subst 16400 16403 16401 16417 16427
subst 16400 16401 16373 16402 16428
refl 16397
law 16430
subst 16399 16391 16373 16429 16431
+ 1 16394
= 16395 16433
= 16393 1
+ 52 64
+ 5116 6142
= 16437 10305
refl 16436
law 16439
subst 16438 52 1 5119 16440
spec 5125 5 5127
subst 16435 16436 16381 16441 16442
refl 16392
law 16444
subst 16434 16390 16381 16443 16445
subst 16396 16397 16382 16432 16446
* 14961 1
+ 59 341
= 16448 16449
spec 80 1 1471
spec 79 127 16451
spec 16450 4981 16452
subst 16380 16392 16382 16447 16453
subst 16380 16382 16375 16389 16454
* 8767 6
* 14961 183
= 16457 16448
refl 16456
law 16459
subst 16458 6 4981 5219 16460
spec 8712 1 8713
subst 16368 128 8767 16462 16370
subst 16351 16456 16377 16461 16463
subst 16351 16377 16375 16455 16464
subst 16376 16349 16375 16465 16370
+ 16373 16381
+ 864 142
+ 16468 16383
= 16469 1
+ 64 127
+ 1 16471
+ 6217 16472
+ 6142 142
+ 5 16474
+ 864 16475
= 16476 1
+ 6217 16471
+ 1 16478
+ 864 16474
+ 5 16480
= 16481 8
+ 864 9929
+ 864 1
+ 6142 16484
= 16483 16485
+ 6175 8
+ 5 9552
= 16487 16488
all 16489
spec 34 6217 1471
spec 16490 64 16491
spec 16486 127 16492
refl 16479
law 16494
subst 16482 16478 16374 16493 16495
+ 864 8
+ 5 16484
= 16497 16498
spec 16490 1 16491
spec 16499 16471 16500
subst 16477 16479 16375 16496 16501
+ 127 16381
+ 6217 16503
+ 142 16383
+ 864 16505
= 16506 16484
= 16505 1
+ 127 64
+ 1 16509
+ 142 6142
+ 5 16511
= 16512 8
spec 8712 64 8713
refl 16510
law 16515
subst 16513 16509 16471 16514 16516
+ 312 8
+ 5 8797
= 16518 16519
all 16520
spec 34 127 1471
spec 16521 1 16522
spec 8701 64 16523
subst 16508 16510 16472 16517 16524
refl 16504
law 16526
subst 16507 16503 16472 16525 16527
+ 16468 1
+ 864 143
= 16529 16530
+ 6175 5
+ 16532 1
= 16533 16487
all 16534
spec 23 6217 1471
spec 16535 127 16536
spec 16531 16381 16537
subst 16470 16504 16473 16528 16538
subst 16470 16473 16375 16502 16539
+ 16373 5173
+ 16468 16319
= 16542 16529
= 16319 1
= 16319 59
subst 16545 6 4981 5219 16324
subst 16544 16390 16381 16443 16546
refl 16541
law 16548
subst 16543 5173 16381 16547 16549
= 16347 16333
= 16346 1
= 16346 341
subst 16553 6 4981 5219 16364
subst 16552 16391 16373 16429 16554
refl 16330
law 16556
subst 16551 16269 16373 16555 16557
subst 16348 16541 16467 16550 16558
subst 16348 16467 16375 16540 16559
subst 16348 16375 16349 16466 16560
subst 16348 16349 16331 16372 16561
mp 16332 16345 16562
mp 16303 16329 16563
mp 16279 1471 16564
intro 16565
gen 16566
mp 131 1471 16567
intro 16568
dne 16569
intro 16570
intro 16571
gen 16572
gen 16573
gen 16574
mp 242 16302 16575
intro 16576
+ 5 208
= 16578 0
= 208 0
imp 16579 16580
imp 232 16581
all 16582
= 5071 0
imp 16584 13454
ind 232
mp 16585 16586 13469
= 9 0
nz 8
law 16589
s 18
= 16591 1
+ 17 6
= 1 16593
addS 5 1
law 16595
refl 16578
law 16597
subst 16594 16578 9 16596 16598
subst 16592 16578 0 1471 16599
mp 16588 16590 16600
intro 16601
dne 16602
intro 16603
intro 16604
gen 16605
mp 16583 16587 16606
gen 16607
mp 234 16577 16608
intro 16609
spec 10949 1 10950
spec 6850 5 16611
imp 725 4560
imp 136 16613
spec 225 5 1471
spec 16614 1 16615
mp 123 16616 1471
mp 202 16617 1471
mp 201 16612 16618
mp 219 16619 1471
mp 15038 15039 16620
intro 16621
dne 16622
intro 16623
intro 16624
gen 16625
gen 16626
mp 230 16610 16627
intro 16628
mp 207 16245 1471
= 682 127
imp 16631 89
all 16632
imp 16633 89
spec 16632 1 1471
+ 681 5
= 16636 1
= 1 148
refl 150
law 16639
subst 16638 150 17 1471 16640
subst 546 17 150 16641 4468
= 16636 143
+ 51 8767
+ 127 208
+ 142 6
= 1 16646
= 16646 1
+ 127 246
+ 142 4981
= 16650 1
+ 51 128
+ 51 8721
= 16653 246
refl 16652
law 16655
subst 16654 128 8767 16462 16656
+ 142 246
+ 51 143
= 16658 16659
spec 16521 51 16522
spec 16660 1 16661
subst 16651 16652 16644 16657 16662
= 16646 143
refl 16645
law 16665
subst 16664 208 246 5087 16666
subst 16648 16649 16644 16663 16667
subst 16647 16645 16644 16668 16666
+ 51 127
+ 16670 1
+ 51 142
+ 16672 5
= 16673 1
+ 16672 1
= 16675 16659
spec 5044 127 5045
spec 16676 1 16677
subst 16674 16652 16644 16657 16678
= 16636 13
= 681 1
spec 8712 51 8713
= 1 16197
= 16197 1
s 8175
s 7732
= 16686 208
refl 16685
law 16688
subst 16687 8175 127 8177 16689
addS 127 0
law 16691
subst 16684 16685 512 16690 16692
refl 16185
law 16694
subst 16683 16185 512 16693 16695
subst 16681 16185 16670 16682 16696
refl 703
law 16698
subst 16680 512 16670 16697 16699
subst 16637 16671 16644 16679 16700
subst 16637 16644 16645 16669 16701
subst 16643 208 5 4969 16702
subst 16637 150 17 16642 16703
mp 6845 16635 16704
intro 16705
mp 16634 1471 16706
intro 16707
gen 16708
mp 211 16630 16709
intro 16710
dne 16711
mp 6848 1471 16712
intro 16713
= 127 128
subst 16715 0 1 13475 15238
subst 12585 25 5 1471 16716
mp 37 1471 16717
intro 16718
dne 16719
mp 6848 1471 16720
intro 16721
mp 207 16714 16722
intro 16723
dne 16724
mp 6848 1471 16725
intro 16726
gen 16727
mp 122 1471 16728
intro 16729
dne 16730
intro 16731
intro 16732
gen 16733
gen 16734
mp 226 16629 16735
intro 16736
imp 201 89
= 8 183
imp 16739 89
all 16740
imp 16741 89
imp 16738 16742
all 16743
imp 221 16744
all 16745
imp 112 89
imp 16747 273
all 16748
ind 221
mp 112 1471 13407
intro 16751
dne 16752
intro 16753
gen 16754
mp 16749 16750 16755
= 8 681
imp 16757 89
all 16758
imp 16759 89
spec 190 1 1471
spec 189 17 16761
spec 16264 1 1471
imp 6842 12810
spec 190 17 1471
spec 16764 1 16765
mp 136 16766 1471
subst 10946 208 5 4969 16767
mp 6848 1471 16768
intro 16769
mp 5667 16763 16770
mp 5671 16762 16771
subst 16760 208 5 4969 16772
mp 6745 1471 16773
intro 16774
gen 16775
mp 211 16630 16776
intro 16777
dne 16778
mp 16742 1471 16779
intro 16780
= 8 512
imp 16782 89
all 16783
imp 16784 89
spec 112 6 1471
subst 16785 0 1 13475 16786
mp 16742 1471 16787
intro 16788
mp 207 16781 16789
intro 16790
dne 16791
intro 16792
gen 16793
intro 16794
gen 16795
mp 16746 16756 16796
mp 222 16737 16797
intro 16798
imp 16580 89
= 6 208
imp 16801 89
all 16802
imp 16803 89
imp 16800 16804
imp 213 16805
all 16806
imp 13454 89
= 0 208
imp 16809 89
all 16810
imp 16811 89
imp 16808 16812
ind 213
mp 13454 1471 6876
intro 16815
dne 16816
intro 16817
mp 16813 16814 16818
= 208 208
spec 16802 1 1471
refl 208
law 16822
mp 16820 16821 16823
intro 16824
intro 16825
intro 16826
gen 16827
mp 16807 16819 16828
mp 214 16799 16829
intro 16830
mp 201 16612 1471
spec 125 1 1471
spec 124 5 16833
subst 570 5 1 1471 4573
mp 4451 16834 16835
mp 219 16832 16836
mp 15038 15039 16837
intro 16838
intro 16839
gen 16840
gen 16841
mp 205 16831 16842
intro 16843
nz 1
law 16845
= 16578 5073
+ 1 6
= 16848 5071
= 6 0
imp 16849 16850
+ 1 183
= 16852 13
= 183 5
imp 16853 16854
all 16855
spec 46 208 1471
spec 16856 0 16857
spec 16851 5 16858
= 16593 1
+ 183 5
= 16861 1
subst 16862 5 5073 15330 1471
+ 51 13
= 1 16861
+ 16378 5
= 16866 1
+ 51 18
= 16868 246
refl 5042
law 16870
subst 16869 8 13 15704 16871
+ 16378 1
+ 51 25
= 16873 16874
spec 5044 5 5045
spec 16875 1 16876
subst 16867 5042 16864 16872 16877
= 16861 13
refl 7
law 16880
subst 16879 6 4981 5219 16881
subst 16862 5041 16864 16878 16882
subst 16865 7 16864 16883 16881
+ 5 246
+ 17 4981
= 16886 1
+ 17 246
= 16888 16874
spec 10010 51 10011
spec 16889 1 16890
subst 16887 5042 16864 16872 16891
= 16593 25
subst 16893 208 246 5087 16598
subst 16860 16885 16864 16892 16894
subst 16860 16864 7 16884 16895
subst 16860 7 5073 16863 16896
mp 16847 16859 16897
mp 16580 16846 16898
mp 89 1471 16899
intro 16900
gen 16901
mp 194 1471 16902
intro 16903
dne 16904
intro 16905
gen 16906
mp 197 16844 16907
intro 16908
spec 12841 1 1471
+ 512 5
= 16911 208
subst 570 5 25 7216 4573
= 16911 1
+ 51 42
s 25
s 150
= 1 16917
= 16917 1
+ 42 51
+ 405 51
= 16921 1
+ 1 16378
= 16885 5042
spec 34 1 1471
spec 33 51 16925
spec 16924 17 16926
+ 1 5202
+ 5 16185
= 16929 8
spec 12209 51 12210
refl 16928
law 16932
subst 16930 5202 16378 16931 16933
= 15040 10008
spec 22 17 16387
spec 16935 51 16936
subst 16922 16928 16923 16934 16937
subst 16922 16923 16915 16927 16938
s 42
= 1 16921
+ 42 0
s 16942
+ 405 0
s 16944
= 16945 208
add0 42
law 16947
refl 16943
law 16949
subst 16946 16942 42 16948 16950
addS 42 0
law 16952
subst 16922 16943 16940 16951 16953
refl 16920
law 16955
subst 16941 16920 16940 16954 16956
= 16917 208
refl 16916
law 16959
subst 16958 25 42 14118 16960
subst 16919 16940 16920 16957 16961
subst 16919 16920 16915 16939 16962
subst 16918 16916 16915 16963 16960
+ 16670 5
= 16965 1
+ 51 150
= 16967 246
refl 16874
law 16969
subst 16968 25 42 14118 16970
= 16671 16652
spec 5044 17 5045
spec 16972 1 16973
subst 16966 16874 16915 16971 16974
= 16911 13
= 512 1
= 1 16185
= 16185 1
= 16685 208
refl 5206
law 16981
subst 16980 5205 17 15237 16982
addS 17 0
law 16984
subst 16979 5206 183 16983 16985
refl 5202
law 16987
subst 16978 5202 183 16986 16988
subst 16977 5202 16378 16931 16989
refl 184
law 16991
subst 16976 183 16378 16990 16992
subst 16914 16873 16915 16975 16993
subst 16914 16915 16916 16964 16994
subst 16912 25 5 16913 16995
mp 185 16910 16996
intro 16997
mp 12843 1471 16998
intro 16999
gen 17000
mp 122 1471 17001
intro 17002
dne 17003
intro 17004
gen 17005
gen 17006
mp 191 16909 17007
intro 17008
spec 145 1 1471
+ 128 5
= 17011 18
= 8722 128
= 8721 127
imp 17013 17014
= 15183 8
= 7169 5
imp 17016 17017
all 17018
spec 40 128 1471
spec 17019 17 17020
spec 17015 5 17021
+ 8721 17
= 17023 1
+ 1 405
+ 148 5
= 1 17026
= 17026 1
+ 311 5
= 17029 1
+ 5 8767
spec 10010 1 10011
spec 32 127 17032
+ 17 8721
= 17034 25
refl 10008
law 17036
subst 17035 128 8767 16462 17037
+ 17 143
= 15049 17039
spec 10062 127 10063
spec 17040 1 17041
subst 17030 10008 17031 17038 17042
subst 17030 17031 17025 17033 17043
= 17026 13
refl 174
law 17046
subst 17045 150 405 11962 17047
subst 17028 15040 17025 17044 17048
subst 17027 174 17025 17049 17047
+ 8767 5
+ 14961 17
= 17052 1
+ 1 150
+ 5 148
= 17055 8
refl 17054
law 17057
subst 17056 150 405 11962 17058
+ 14961 1
= 17060 8700
spec 22 127 16387
spec 17061 5 17062
subst 17053 17054 17025 17059 17063
= 17023 42
refl 17011
law 17066
subst 17065 128 8767 16462 17067
subst 17024 17051 17025 17064 17068
subst 17024 17025 174 17050 17069
subst 17024 174 18 1471 17070
mp 17012 17022 17071
mp 129 17010 17072
intro 17073
mp 147 1471 17074
intro 17075
gen 17076
mp 177 1471 17077
intro 17078
dne 17079
intro 17080
gen 17081
gen 17082
gen 17083
mp 182 17009 17084
intro 17085
+ 798 1
= 17087 161
imp 17088 89
all 17089
imp 17090 89
+ 5259 1
= 17092 798
imp 17093 89
all 17094
imp 17095 89
+ 6217 341
+ 798 17097
= 17098 161
spec 17094 17097 1471
+ 864 64
+ 5259 17101
= 17102 5849
= 1 8220
refl 15184
law 17105
subst 17104 15184 142 1471 17106
subst 11037 142 15184 17107 12964
* 8220 5
+ 864 17109
+ 5259 17110
* 8220 1
= 17111 17112
= 1 8721
refl 128
law 17115
subst 17114 128 17 1471 17116
subst 546 17 128 17117 4468
= 17111 1
+ 6217 6175
+ 5856 17120
+ 64 17121
* 15184 128
* 8220 8721
= 1 17124
= 17124 1
* 14968 8767
+ 17 791
* 17128 14961
= 17129 1
+ 64 6217
+ 5856 6175
+ 17131 17132
+ 6142 864
+ 7964 6185
+ 17134 17135
= 17136 1
+ 6217 17132
+ 64 17138
+ 864 17135
+ 6142 17140
= 17141 9929
+ 864 8695
+ 7964 16484
= 17143 17144
spec 16490 5856 16491
spec 17145 6175 17146
refl 17139
law 17148
subst 17142 17138 17121 17147 17149
+ 17134 1
= 17151 16485
spec 10219 6217 10220
spec 17152 17132 17153
subst 17137 17139 17122 17150 17154
* 5 8767
* 312 8767
+ 17156 17157
* 17 14961
* 791 14961
+ 17159 17160
= 17161 1
+ 17131 17157
+ 17134 17160
= 17164 17151
= 17160 1
+ 316 798
+ 823 5259
= 17168 1
+ 5856 798
+ 7964 5259
= 17171 8695
refl 17170
law 17173
subst 17172 798 6175 11811 17174
+ 1 5259
= 17168 17176
refl 17167
law 17178
subst 17177 316 5856 8732 17179
subst 17169 17170 17132 17175 17180
* 791 8
+ 823 962
= 17182 17183
spec 15986 1 15987
spec 17184 127 17185
subst 17166 17167 17132 17181 17186
refl 17163
law 17188
subst 17165 17157 17132 17187 17189
+ 1 17160
= 17161 17191
= 17159 1
+ 59 6217
+ 69 864
+ 1 864
= 17195 17196
= 70 6100
spec 66 5 1471
spec 17198 1 17199
refl 17194
law 17201
subst 17197 59 64 17200 17202
* 127 8
+ 163 276
= 17204 17205
all 17206
spec 74 5 1471
spec 17207 1 17208
spec 72 127 17209
subst 17193 17194 17131 17203 17210
refl 17158
law 17212
subst 17192 17156 17131 17211 17213
subst 17162 17163 17133 17190 17214
* 17128 1
+ 70 962
= 17216 17217
* 150 1
+ 276 59
= 17219 17220
all 17221
spec 80 5 1471
spec 17222 312 17223
spec 17218 8767 17224
subst 17130 17158 17133 17215 17225
subst 17130 17133 17122 17155 17226
* 14968 128
* 17128 8721
= 17229 17216
refl 17228
law 17231
subst 17230 128 8767 16462 17232
* 1 8721
= 17124 17234
spec 9946 5 9947
refl 17123
law 17237
subst 17235 15184 14968 17236 17238
subst 17126 17228 17127 17233 17239
subst 17126 17127 17122 17227 17240
subst 17125 17123 17122 17241 17238
+ 5856 6217
+ 64 17243
+ 6175 17244
+ 7964 864
+ 6142 17246
+ 6185 17247
= 17248 1
+ 6175 17243
+ 64 17250
+ 6185 17246
+ 6142 17252
= 17253 9929
= 17252 1
+ 6175 6217
+ 5856 17256
+ 6185 864
+ 7964 17258
= 17259 8695
+ 6185 1
+ 1 6185
= 17261 17262
spec 15 6175 1471
spec 17263 6217 17264
refl 17257
law 17266
subst 17260 17256 17120 17265 17267
+ 6185 8695
+ 7964 17261
= 17269 17270
+ 6287 8
+ 6287 1
+ 5 17273
= 17272 17274
all 17275
spec 34 6175 1471
spec 17276 5856 17277
spec 17271 6217 17278
subst 17255 17257 17121 17268 17279
refl 17251
law 17281
subst 17254 17250 17121 17280 17282
+ 6185 9929
+ 6142 17261
= 17284 17285
spec 17276 64 17277
spec 17286 17243 17287
subst 17249 17251 17122 17283 17288
* 15184 1
+ 6217 17290
+ 6175 17291
+ 6185 17110
= 17293 17261
= 17110 1
+ 64 5856
+ 6217 17296
+ 6142 7964
+ 864 17298
= 17299 1
+ 6217 5856
+ 64 17301
+ 864 7964
+ 6142 17303
= 17304 9929
= 16484 17196
spec 15 6217 1471
spec 17306 5856 17307
refl 17302
law 17309
subst 17305 17301 17243 17308 17310
spec 16486 5856 16492
subst 17300 17302 17244 17311 17312
= 17110 16484
= 17109 1
* 14968 1
* 17128 5
= 17317 1
+ 59 316
+ 69 823
= 17320 1
+ 64 316
+ 6142 823
= 17323 9929
refl 17322
law 17325
subst 17324 316 5856 8732 17326
= 17320 8736
refl 17319
law 17329
subst 17328 59 64 17200 17330
subst 17321 17322 17296 17327 17331
spec 17218 1 17224
subst 17318 17319 17296 17332 17333
= 17109 64
refl 17290
law 17336
subst 17335 15184 14968 17236 17337
subst 17315 17316 17296 17334 17338
refl 17291
law 17340
subst 17314 17290 17296 17339 17341
subst 17295 17297 17244 17313 17342
refl 17292
law 17344
subst 17294 17291 17244 17343 17345
+ 1 17110
= 17111 17347
+ 798 17291
refl 17349
law 17350
subst 17348 798 6175 11811 17351
subst 17119 17292 17245 17346 17352
subst 17119 17245 17122 17289 17353
subst 17119 17122 17123 17242 17354
subst 17113 128 17 17118 17355
subst 17103 15184 142 17108 17356
mp 17099 17100 17357
intro 17358
mp 17096 1471 17359
intro 17360
gen 17361
mp 131 1471 17362
intro 17363
dne 17364
mp 17091 1471 17365
intro 17366
gen 17367
mp 146 1471 17368
intro 17369
dne 17370
intro 17371
intro 17372
gen 17373
gen 17374
gen 17375
gen 17376
mp 173 17086 17377
intro 17378
+ 980 1
= 17380 148
imp 17381 89
all 17382
imp 17383 89
+ 8533 1
= 17385 980
imp 17386 89
all 17387
imp 17388 89
+ 980 8
= 17390 148
spec 17387 8 1471
+ 8533 18
= 17393 8767
= 17393 15196
= 17393 1
+ 5 8831
+ 1 17397
+ 15184 128
+ 8220 8721
= 1 17400
= 17400 1
+ 14968 8767
+ 17128 14961
= 17404 1
+ 1 8831
+ 5 17406
spec 32 8831 17032
+ 312 8767
+ 5 17409
+ 791 14961
+ 17 17411
= 17412 25
= 17411 1
+ 1 980
+ 5 8533
= 17416 8
spec 9946 127 9947
refl 17415
law 17419
subst 17417 980 8831 17418 17420
spec 9959 1 9960
spec 14086 127 17422
subst 17414 17415 17406 17421 17423
refl 17410
law 17425
subst 17413 17409 17406 17424 17426
+ 17128 1
= 17428 9953
spec 10062 312 10063
spec 17429 8767 17430
subst 17405 17410 17407 17427 17431
subst 17405 17407 17398 17408 17432
+ 14968 128
+ 17128 8721
= 17435 17428
refl 17434
law 17437
subst 17436 128 8767 16462 17438
+ 1 8721
= 17400 17440
refl 17399
law 17442
subst 17441 15184 14968 17236 17443
subst 17402 17434 17403 17439 17444
subst 17402 17403 17398 17433 17445
subst 17401 17399 17398 17446 17443
+ 8831 13
+ 15453 15016
= 17449 1
+ 1 14968
+ 127 17451
+ 5 17128
+ 142 17453
= 17454 1
+ 127 14968
+ 1 17456
+ 142 17128
+ 5 17458
= 17459 8
+ 142 25
= 17461 17039
spec 16521 5 16522
spec 17462 312 17463
refl 17457
law 17465
subst 17460 17456 17397 17464 17466
spec 8701 14968 16523
subst 17455 17457 17398 17467 17468
+ 312 13
+ 127 17470
+ 791 15016
+ 142 17472
= 17473 143
= 17472 1
+ 1 15184
+ 5 8220
= 17477 8
refl 17476
law 17479
subst 17478 15184 14968 17236 17480
spec 14086 5 17422
subst 17475 17476 17451 17481 17482
refl 17471
law 17484
subst 17474 17470 17451 17483 17485
+ 15453 1
+ 142 9944
= 17487 17488
= 15739 16518
all 17490
spec 23 127 1471
spec 17491 312 17492
spec 17489 13 17493
subst 17450 17471 17452 17486 17494
subst 17450 17452 17398 17469 17495
+ 8831 8
+ 15453 18
= 17498 17487
refl 17497
law 17500
subst 17499 8 13 15704 17501
+ 1 18
= 17393 17503
refl 17390
law 17505
subst 17504 980 8831 17418 17506
subst 17396 17497 17448 17502 17507
subst 17396 17448 17398 17496 17508
subst 17396 17398 17399 17447 17509
subst 17395 128 17 17118 17510
subst 17394 15184 142 17108 17511
mp 17391 17392 17512
intro 17513
mp 17389 1471 17514
intro 17515
gen 17516
mp 131 1471 17517
intro 17518
dne 17519
mp 17384 1471 17520
intro 17521
gen 17522
mp 146 1471 17523
intro 17524
dne 17525
intro 17526
intro 17527
gen 17528
gen 17529
gen 17530
gen 17531
mp 160 17379 17532
intro 17533
= 8699 17
spec 12828 8 1471
+ 312 18
= 17537 1
= 17537 13
= 1 7169
refl 8721
law 17541
subst 17540 8721 127 1471 17542
subst 4561 127 8721 17543 4563
+ 1 14961
+ 7169 5
= 1 17546
= 17546 1
+ 8632 5
= 17549 1
+ 5 8711
spec 32 142 17032
+ 17 15184
= 17553 25
spec 8799 1 8800
refl 8700
law 17556
subst 17554 143 8711 17555 17557
+ 17 8797
= 15061 17559
spec 10062 142 10063
spec 17560 1 17561
subst 17550 8700 17551 17558 17562
subst 17550 17551 17545 17552 17563
= 17546 13
spec 8799 5 8800
refl 8722
law 17567
subst 17565 8721 14961 17566 17568
subst 17548 17060 17545 17564 17569
subst 17547 8722 17545 17570 17568
+ 142 13
+ 312 15016
= 17573 1
+ 5 7169
= 17575 8
refl 17440
law 17577
subst 17576 8721 14961 17566 17578
spec 14087 1 14088
spec 16520 5 17580
subst 17574 17440 17545 17579 17581
= 17537 8797
refl 8699
law 17584
subst 17583 8 13 15704 17585
subst 17538 17572 17545 17582 17586
subst 17538 17545 8722 17571 17587
subst 17539 8721 127 17544 17588
subst 17538 128 17 17118 17589
mp 17535 17536 17590
intro 17591
mp 12830 1471 17592
intro 17593
gen 17594
mp 131 1471 17595
intro 17596
dne 17597
mp 15119 1471 17598
intro 17599
gen 17600
mp 131 1471 17601
intro 17602
dne 17603
intro 17604
intro 17605
gen 17606
gen 17607
gen 17608
mp 141 17534 17609
intro 17610
= 5073 1
spec 121 0 1471
= 5205 1
subst 17614 5 1 1471 5209
mp 17612 17613 17615
intro 17616
intro 17617
gen 17618
gen 17619
mp 126 17611 17620
intro 17621
= 5031 208
spec 115 51 1471
= 1 6
subst 17625 208 246 5087 16823
subst 5070 246 208 17626 5037
mp 17623 17624 17627
intro 17628
gen 17629
mp 118 17622 17630
intro 17631
spec 110 1 1471
mp 3 17633 12532
intro 17634
gen 17635
mp 113 17632 17636
intro 17637
= 5071 1
spec 105 0 1471
mp 17639 17640 5077
intro 17641
gen 17642
mp 108 17638 17643
intro 17644
= 5196 0
spec 100 0 1471
mul0 1
law 17648
mp 17646 17647 17649
intro 17650
gen 17651
mp 103 17645 17652
intro 17653
spec 95 1 1471
mp 56 17655 4999
intro 17656
gen 17657
mp 98 17654 17658
intro 17659
spec 90 51 1471
mp 53 17661 5119
intro 17662
gen 17663
mp 93 17660 17664
intro 17665
* 69 208
* 17 236
= 17667 17668
imp 84 17669
all 17670
* 59 0
* 5 5196
= 17672 17673
ind 84
* 69 0
= 17676 1
= 4909 70
= 1 4917
refl 5196
law 17680
subst 17679 5196 0 17649 17681
refl 4917
law 17683
subst 17678 0 5196 17682 17684
= 1 4909
subst 17686 4917 0 10715 17684
subst 6867 4917 17673 17685 17687
mul0 59
law 17689
subst 17677 0 17673 17688 17690
mp 17674 17675 17691
* 653 6
= 17693 1
+ 82 69
* 653 5
+ 17696 653
= 17697 1
+ 83 69
* 127 69
+ 17700 653
= 17701 1
+ 59 5
* 17 17703
+ 69 17
* 127 17705
= 17706 276
= 1 16352
mulS 5 1
law 17709
refl 236
law 17711
subst 17708 236 17703 17710 17712
refl 17704
law 17714
subst 17707 17703 236 17713 17715
= 1 17706
* 127 531
+ 17700 276
= 17718 17719
spec 9685 59 9686
spec 17720 5 17721
subst 17717 17704 17699 17722 17715
subst 17702 17704 17668 17716 17723
+ 1 653
= 17697 17725
refl 17695
law 17727
subst 17726 82 83 1471 17728
subst 17698 17699 17668 17724 17729
mulS 69 1
law 17731
subst 17694 17695 17668 17730 17732
intro 17733
gen 17734
mp 17671 17692 17735
gen 17736
gen 17737
mp 87 17666 17738
intro 17739
* 371 5
= 17741 1
* 1 18
* 5 371
= 17744 1
+ 6100 64
+ 6217 6142
= 17747 1
+ 70 64
+ 163 6142
= 17750 12292
spec 66 1 1471
spec 65 5 17752
refl 17749
law 17754
subst 17751 64 59 17753 17755
= 17747 10305
spec 65 17 17752
refl 17746
law 17759
subst 17757 6100 70 17758 17760
subst 17748 17749 77 17756 17761
* 5 128
+ 6217 59
= 17763 17764
spec 73 17 5126
spec 17765 5 17766
subst 17745 17746 77 17762 17767
* 371 1
* 1 371
= 17769 17770
spec 66 18 1471
spec 17771 1 17772
subst 17742 17743 77 17768 17773
gen 17774
gen 17775
gen 17776
mp 81 17740 17777
intro 17778
* 17 16578
+ 69 235
= 17780 17781
imp 72 17782
all 17783
* 5 5071
+ 59 4917
= 17785 17786
ind 72
* 17 5073
= 17789 1
= 69 1
+ 59 0
+ 69 0
= 17793 531
refl 17792
law 17795
subst 17794 0 4917 17687 17796
= 1 17793
add0 59
law 17799
subst 17798 17792 59 17800 17796
subst 17791 17792 17786 17797 17801
= 17789 70
refl 17785
law 17804
subst 17803 5071 1 5077 17805
subst 17790 59 17786 17802 17806
mp 17787 17788 17807
* 127 16593
= 17809 1
* 17 9
* 127 16591
= 17812 1
+ 68 17
* 127 18
+ 17815 127
= 17816 1
+ 71 17
+ 653 163
+ 17819 127
= 17820 1
+ 70 17
+ 69 17822
+ 163 127
+ 653 17824
= 17825 654
mulS 17 1
law 17827
subst 16270 235 17822 17828 16272
refl 17823
law 17830
subst 17826 17822 235 17829 17831
+ 17819 1
+ 653 12292
= 17833 17834
+ 12588 1
+ 708 8
= 17836 17837
all 17838
spec 23 69 1471
spec 17839 70 17840
spec 17835 17 17841
subst 17821 17823 17781 17832 17842
= 17816 8767
refl 17814
law 17845
subst 17844 68 71 1471 17846
subst 17817 17818 17781 17843 17847
mulS 17 8
law 17849
subst 17813 17814 17781 17848 17850
= 17809 276
refl 17780
law 17853
subst 17852 16578 9 16596 17854
subst 17810 17811 17781 17851 17855
intro 17856
gen 17857
mp 17784 17808 17858
gen 17859
gen 17860
mp 75 17779 17861
intro 17862
= 236 4966
imp 65 17864
all 17865
= 5196 48
ind 65
= 4917 1
subst 14938 48 0 14937 14940
subst 17869 0 48 17870 17649
mp 17867 17868 17871
= 16352 1
= 17705 1
= 1 9898
spec 62 1 1471
spec 61 5 17876
subst 17875 4966 10280 17877 10315
= 17705 42
refl 17703
law 17880
subst 17879 59 64 1471 17881
subst 17874 10280 4966 17878 17882
subst 17873 17703 4966 17883 17710
intro 17884
gen 17885
mp 17866 17872 17886
gen 17887
mp 67 17863 17888
intro 17889
* 6 208
+ 236 208
= 17891 17892
imp 61 17893
all 17894
+ 5196 0
= 14637 17896
ind 61
= 4950 1
+ 4917 0
= 1 17900
add0 5196
law 17902
refl 17896
law 17904
subst 17901 17896 5196 17903 17905
subst 6867 5196 17896 17906 17682
subst 17899 0 17896 17907 14644
mp 17897 17898 17908
* 183 6
= 17910 1
+ 1222 183
= 17912 1
+ 60 6
+ 69 5
+ 17915 183
= 17916 1
+ 60 5
s 17918
+ 17915 17
s 17920
= 17921 1
+ 17703 1
s 17923
+ 17705 5
s 17925
= 17926 1
+ 17703 208
+ 17705 6
= 17929 16848
refl 17928
law 17931
subst 17930 17703 236 17713 17932
= 1 17929
addS 17703 1
law 17935
subst 17934 17928 17924 17936 17932
subst 17927 17928 17892 17933 17937
= 17921 208
+ 17915 1
+ 531 5
= 17940 17941
+ 12523 1
+ 654 5
= 17943 17944
all 17945
spec 29 59 1471
spec 17946 1 17947
spec 17942 5 17948
refl 17919
law 17950
subst 17939 17918 17923 17949 17951
subst 17922 17924 17892 17938 17952
addS 60 5
law 17954
subst 17917 17919 17892 17953 17955
= 17912 16852
subst 17957 58 60 1471 14774
subst 17913 17914 17892 17956 17958
mulS 6 1
law 17960
subst 17911 14772 17892 17959 17961
intro 17962
gen 17963
mp 17895 17909 17964
gen 17965
mp 63 17890 17966
intro 17967
* 51 208
= 17969 208
imp 56 17970
all 17971
* 51 0
= 17973 0
ind 56
mul0 51
law 17976
mp 17974 17975 17977
* 51 6
= 17979 1
+ 55 51
+ 4987 51
= 17982 1
+ 55 0
s 17984
+ 4987 0
s 17986
= 17987 1
s 55
s 4987
= 17990 208
refl 17989
law 17992
subst 17991 55 1 1471 17993
= 17987 208
add0 55
law 17996
refl 17985
law 17998
subst 17995 17984 55 17997 17999
subst 17988 17989 208 17994 18000
addS 55 0
law 18002
subst 17983 17985 208 18001 18003
mulS 51 1
law 18005
subst 17980 17981 208 18004 18006
intro 18007
gen 18008
mp 17972 17978 18009
mp 57 17968 18010
intro 18011
= 5116 1
+ 5196 1
+ 4917 5
= 18015 1
= 18015 13
refl 18014
law 18018
subst 18017 5196 0 17649 18019
subst 18016 2 1 12532 18020
mulS 1 0
law 18022
subst 18013 18014 1 18021 18023
gen 18024
mp 54 18012 18025
intro 18026
* 0 208
= 18028 0
imp 49 18029
all 18030
* 0 0
= 18032 0
ind 49
mul0 0
law 18035
mp 18033 18034 18036
* 0 6
= 18038 1
+ 48 0
+ 12535 0
= 18041 1
add0 48
law 18043
subst 18042 48 0 1471 18044
mulS 0 1
law 18046
subst 18039 18040 0 18045 18047
intro 18048
gen 18049
mp 18031 18037 18050
mp 50 18027 18051
intro 18052
= 128 25
imp 18054 16279
= 143 8
imp 18056 12603
all 18057
spec 40 17 1471
spec 18058 5 18059
spec 18055 1 18060
= 405 1
spec 14 5 5036
subst 18062 13 8 18063 1471
subst 15218 42 8 18064 14118
mp 36 18061 18065
intro 18066
gen 18067
gen 18068
gen 18069
mp 47 18053 18070
intro 18071
+ 17 208
= 18073 16578
imp 18074 37
imp 38 18075
all 18076
= 5073 5071
imp 18078 119
ind 38
subst 17614 5071 1 5077 1471
subst 724 5073 1 18081 15330
intro 18082
mp 18079 18080 18083
= 16916 9
inj 25 8
law 18086
+ 127 6
= 18088 1
subst 18089 16578 9 16596 1471
= 1 18088
addS 17 1
law 18092
refl 18073
law 18094
subst 18091 18073 16916 18093 18095
subst 16919 18073 9 18090 18096
mp 18085 18087 18097
mp 36 1471 18098
intro 18099
intro 18100
gen 18101
mp 18077 18084 18102
gen 18103
gen 18104
mp 41 18072 18105
intro 18106
+ 127 18
= 18108 1
+ 371 5
= 18110 1
+ 15016 1
+ 17 128
= 388 18113
spec 10062 17 10063
spec 18114 1 18115
= 18110 13
refl 19
law 18118
subst 18117 18 15016 15021 18119
subst 18111 18112 31 18116 18120
= 1 18110
+ 371 1
+ 127 25
= 18123 18124
spec 8724 5 8725
spec 18125 1 18126
subst 18122 19 20 18127 18119
subst 18109 19 31 18121 18128
gen 18129
gen 18130
gen 18131
mp 35 18107 18132
intro 18133
+ 17 13
+ 150 17
= 1 18136
spec 8724 1 8725
spec 10061 5 18138
refl 26
law 18140
subst 18137 26 18135 18139 18141
= 18108 128
refl 20
law 18144
subst 18143 8 13 15704 18145
subst 18109 18135 26 18142 18146
subst 18111 20 26 18147 18127
gen 18148
gen 18149
gen 18150
mp 30 18134 18151
intro 18152
+ 18 208
+ 17 16578
= 18154 18155
imp 21 18156
all 18157
+ 8 0
+ 5 5071
= 18159 18160
ind 21
+ 18 0
= 18163 1
= 18 25
= 1 5073
refl 5071
law 18167
subst 18166 5071 1 5077 18168
subst 18165 1 5071 18169 15332
add0 8
law 18171
subst 18164 8 18160 18170 18172
mp 18161 18162 18173
+ 371 6
= 18175 1
s 19
s 18110
= 18178 1
s 20
s 18108
= 18181 1
+ 17 9
+ 127 16591
= 18184 128
refl 18183
law 18186
subst 18185 9 16578 16599 18187
= 1 18184
addS 17 8
law 18190
subst 18189 18183 18180 18191 18187
subst 18182 18183 18155 18188 18192
= 18178 208
refl 18177
law 18195
subst 18194 19 20 1471 18196
subst 18179 18180 18155 18193 18197
addS 18 1
law 18199
subst 18176 18177 18155 18198 18200
intro 18201
gen 18202
mp 18158 18174 18203
gen 18204
gen 18205
mp 24 18153 18206
intro 18207
+ 208 5
= 16578 18209
imp 14 18210
all 18211
= 5071 2
ind 14
= 1 10704
refl 2
law 18216
subst 18215 2 1 12532 18217
subst 17612 1 2 18218 5077
mp 18213 18214 18219
s 13
+ 6 17
= 1 18222
spec 11 1 1471
spec 10 5 18224
refl 18209
law 18226
subst 18223 18209 18221 18225 18227
= 16591 208
refl 9
law 18230
subst 18229 8 13 1471 18231
subst 16592 18221 18209 18228 18232
subst 16860 9 18209 18233 16596
intro 18234
gen 18235
mp 18212 18220 18236
gen 18237
mp 16 18208 18238
intro 18239
+ 6 208
s 16578
= 18241 18242
imp 10 18243
all 18244
+ 208 0
= 18246 5072
ind 10
+ 6 0
= 18249 1
subst 16801 1 5071 18169 16823
add0 208
law 18252
subst 18250 208 5072 18251 18253
mp 18247 18248 18254
+ 183 6
= 18256 1
s 7
s 16861
= 18259 1
s 9
s 16591
= 18262 208
refl 18261
law 18264
subst 18263 9 16578 16599 18265
= 18259 208
refl 18258
law 18268
subst 18267 7 9 1471 18269
subst 18260 18261 18242 18266 18270
addS 6 1
law 18272
subst 18257 18258 18242 18271 18273
intro 18274
gen 18275
mp 18245 18255 18276
gen 18277
mp 12 18240 18278
intro 18279
+ 0 208
= 18281 208
imp 3 18282
all 18283
= 10708 0
ind 3
mp 18285 18286 10710
+ 0 6
= 18288 1
s 2
s 10704
= 18291 208
refl 18290
law 18293
subst 18292 2 1 1471 18294
addS 0 1
law 18296
subst 18289 18290 208 18295 18297
intro 18298
gen 18299
mp 18284 18287 18300
mp 4 18280 18301"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n2 * n2) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n3) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → False)) → False) → ((((((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + ((n0 * n1) * n5)) = (n3 + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + ((n0 * n1) * n5)) = (n4 + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + ((n0 * n1) * n5)) = (n4 + ((n0 * n1) * n6))) → False)) → False) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n2 * n2) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n2 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))) → False)) ∧ ((((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n3) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))) → False)) ∧ ((((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n0 * n1))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + ((n0 * n1) * n5)) = ((Nat.succ 0) + ((n0 * n1) * n6))))) → False)) ∧ (((∃ n5 : Nat, (∃ n6 : Nat, ((n2 + ((n0 * n1) * n5)) = (n3 + ((n0 * n1) * n6))))) → False) ∧ (((∃ n5 : Nat, (∃ n6 : Nat, ((n2 + ((n0 * n1) * n5)) = (n4 + ((n0 * n1) * n6))))) → False) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + ((n0 * n1) * n5)) = (n4 + ((n0 * n1) * n6))))) → False)))))))))))))) :=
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
