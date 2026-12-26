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
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n1
* 1 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
v n2
* 2 14
+ 20 1
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
s 19
+ 29 2
v n6
= 30 31
imp 32 6
all 33
imp 34 6
s 12
+ 36 2
* 29 4
s 38
= 37 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 12
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
v n10
* 12 54
s 55
+ 56 2
s 29
* 58 4
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 2 60
+ 65 55
= 44 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 53 73
imp 35 74
all 75
all 76
s 4
+ 78 2
s 44
* 80 12
s 81
= 79 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 4
= 19 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 77 96
imp 97 6
imp 98 6
imp 28 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
v n9
v n8
* 108 109
* 110 12
+ 19 111
* 110 2
+ 1 113
= 112 114
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
imp 121 6
imp 107 122
imp 123 6
imp 124 6
all 125
imp 126 6
* 44 2
= 128 12
imp 129 6
all 130
imp 131 6
imp 127 132
imp 132 127
imp 134 6
imp 133 135
imp 136 6
all 137
imp 138 6
imp 9 139
imp 140 6
v n5
* 31 142
= 30 143
imp 144 6
all 145
imp 146 6
* 4 4
v n7
* 149 31
* 150 12
+ 148 151
* 150 2
+ 1 153
= 152 154
imp 155 6
all 156
imp 157 6
imp 158 6
all 159
imp 160 6
imp 161 6
imp 147 162
imp 163 6
imp 164 6
imp 147 165
imp 166 6
+ 4 151
= 168 154
imp 169 6
all 170
imp 171 6
imp 172 6
all 173
imp 174 6
imp 175 6
imp 176 6
imp 167 177
imp 178 6
= 37 143
imp 180 6
all 181
imp 182 6
* 19 19
+ 184 151
= 185 154
imp 186 6
all 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
imp 183 193
imp 194 6
imp 195 6
imp 183 196
imp 197 6
+ 19 151
= 199 154
imp 200 6
all 201
imp 202 6
imp 203 6
all 204
imp 205 6
imp 206 6
imp 207 6
imp 198 208
imp 209 6
+ 142 113
= 112 211
imp 212 6
all 213
imp 214 6
imp 215 6
all 216
imp 217 6
imp 218 6
imp 107 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 224 6
all 225
imp 226 6
+ 44 113
= 112 228
imp 229 6
all 230
imp 231 6
imp 232 6
all 233
imp 234 6
imp 235 6
imp 107 236
imp 237 6
imp 238 6
all 239
imp 240 6
imp 241 6
all 242
imp 243 6
+ 19 153
= 168 245
imp 246 6
all 247
imp 248 6
imp 249 6
all 250
imp 251 6
imp 244 252
imp 227 253
imp 210 254
imp 179 255
imp 141 256
all 257
all 258
all 259
all 260
all 261
all 262"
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
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
+ 51 1
= 236 5
imp 237 89
all 238
imp 239 89
imp 240 202
all 241
= 236 6
imp 243 89
all 244
imp 245 89
all 246
s 117
= 7 248
imp 249 89
all 250
imp 251 89
* 248 1
+ 253 5
= 254 17
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
imp 261 89
all 262
imp 263 89
all 264
all 265
= 7 117
imp 267 89
all 268
imp 269 89
+ 69 1
= 271 117
imp 272 89
imp 270 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 278 89
all 279
imp 280 89
imp 240 281
all 282
all 283
= 17 0
= 1 117
imp 285 286
= 236 117
imp 288 89
all 289
imp 290 89
* 117 1
+ 292 5
= 293 132
imp 294 89
all 295
imp 296 89
imp 297 89
imp 270 298
imp 299 89
imp 291 300
imp 301 89
imp 287 302
imp 303 89
imp 275 304
all 305
all 306
all 307
all 308
= 5 0
= 1 17
imp 310 311
= 236 17
imp 313 89
all 314
imp 315 89
= 7 17
imp 317 89
all 318
imp 319 89
+ 70 5
= 321 117
imp 322 89
all 323
imp 324 89
imp 325 89
imp 320 326
imp 327 89
imp 316 328
imp 329 89
imp 312 330
imp 331 89
imp 332 89
all 333
imp 334 89
all 335
all 336
s 51
+ 338 1
* 51 5
s 340
= 339 341
imp 342 89
all 343
imp 344 89
* 1 341
+ 346 51
= 17 347
imp 348 89
all 349
imp 350 89
imp 351 89
imp 345 352
imp 353 89
= 174 0
imp 355 89
all 356
imp 357 89
* 173 117
s 359
= 7 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 5
= 132 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
v n5
* 5 374
s 375
+ 376 1
s 173
* 378 117
s 379
= 377 380
imp 381 89
all 382
imp 383 89
* 1 380
+ 385 375
= 132 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 373 393
imp 358 394
all 395
all 396
imp 354 89
imp 397 398
imp 399 89
imp 400 89
imp 354 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
= 236 69
imp 411 89
all 412
imp 413 89
imp 240 414
imp 316 415
all 416
all 417
= 292 17
imp 419 89
all 420
imp 421 89
= 292 69
imp 423 89
all 424
imp 425 89
imp 422 426
all 427
all 428
all 429
imp 178 113
all 431
all 432
= 25 69
imp 434 89
all 435
imp 436 89
imp 240 437
all 438
all 439
= 8 117
imp 441 89
all 442
imp 443 89
= 59 17
imp 445 89
all 446
imp 447 89
imp 444 448
imp 240 449
all 450
imp 126 89
imp 451 452
imp 453 89
imp 454 89
imp 240 455
imp 456 89
imp 457 89
all 458
imp 459 89
all 460
all 461
* 360 1
+ 463 5
= 464 132
imp 465 89
all 466
imp 467 89
imp 468 89
imp 364 469
imp 470 89
imp 471 373
all 472
all 473
all 474
all 475
imp 373 89
all 477
imp 478 89
all 479
all 480
all 481
* 5 5
* 5 483
s 484
= 58 485
imp 486 89
all 487
imp 488 89
imp 240 489
all 490
* 117 17
* 492 59
* 153 70
= 493 494
all 495
all 496
all 497
all 498
= 236 132
imp 500 89
all 501
imp 502 89
= 8 132
imp 504 89
all 505
imp 506 89
= 59 374
imp 508 89
all 509
imp 510 89
imp 507 511
imp 240 512
all 513
= 25 117
imp 515 89
all 516
imp 517 89
* 173 374
s 519
* 520 5
* 248 374
s 522
* 523 1
s 524
= 521 525
imp 526 89
all 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 320 532
imp 518 533
imp 514 534
imp 503 535
all 536
all 537
all 538
all 539
s 70
* 5 541
+ 542 1
* 17 543
s 544
s 69
* 546 541
= 545 547
all 548
all 549
all 550
= 59 117
imp 552 89
all 553
imp 554 89
imp 209 555
imp 240 556
all 557
* 6 132
s 559
* 560 1
* 248 132
s 562
* 563 17
s 564
= 561 565
imp 566 89
all 567
imp 568 89
imp 270 569
all 570
imp 571 89
all 572
imp 573 89
imp 558 574
imp 316 575
all 576
all 577
s 253
+ 492 5
* 579 580
+ 17 581
* 1 580
+ 583 17
* 584 248
+ 585 5
= 582 586
all 587
all 588
all 589
all 590
= 174 563
imp 592 89
all 593
imp 594 89
* 1 563
+ 596 17
= 374 597
imp 598 89
all 599
imp 600 89
imp 601 89
imp 595 602
imp 603 89
* 563 1
= 605 5
imp 606 89
all 607
imp 608 89
+ 374 5
= 610 597
imp 611 89
all 612
imp 613 89
imp 614 89
imp 595 615
imp 616 89
imp 609 617
imp 604 618
all 619
all 620
all 621
all 622
all 623
= 59 132
imp 625 89
all 626
imp 627 89
imp 444 628
imp 240 629
all 630
= 5 597
imp 632 89
all 633
imp 634 89
imp 635 89
imp 595 636
imp 637 89
= 174 374
imp 639 89
all 640
imp 641 89
v n6
* 173 643
s 644
= 7 645
imp 646 89
all 647
imp 648 89
v n7
* 1 645
+ 651 5
= 650 652
imp 653 89
all 654
imp 655 89
imp 656 89
imp 649 657
imp 658 89
= 117 652
imp 660 89
all 661
imp 662 89
imp 663 89
imp 649 664
imp 665 89
imp 659 666
imp 642 667
all 668
all 669
imp 670 89
imp 638 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 444 676
imp 631 677
imp 291 678
all 679
all 680
all 681
all 682
imp 373 507
all 684
all 685
all 686
all 687
imp 205 320
all 689
all 690
s 132
+ 692 1
s 374
= 693 694
imp 695 89
all 696
imp 697 89
* 692 5
+ 699 117
= 700 374
* 692 1
+ 702 17
= 703 374
imp 704 209
imp 701 705
imp 698 706
all 707
all 708
all 709
all 710
all 711
all 712
= 174 248
imp 714 89
all 715
imp 716 89
+ 253 17
= 718 132
imp 719 89
all 720
imp 721 89
imp 722 89
imp 717 723
imp 724 89
= 254 132
imp 726 89
all 727
imp 728 89
imp 729 89
imp 252 730
imp 731 89
imp 732 109
imp 725 733
all 734
all 735
all 736
all 737
imp 373 471
all 739
all 740
all 741
all 742
= 7 563
imp 744 89
all 745
imp 746 89
+ 596 5
= 374 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 747 753
imp 754 89
imp 755 109
imp 604 756
all 757
all 758
all 759
all 760
all 761
= 133 5
imp 763 89
all 764
imp 765 89
* 173 132
s 767
= 7 768
imp 769 89
all 770
imp 771 89
* 1 768
+ 773 5
= 117 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
imp 659 781
imp 642 782
all 783
all 784
imp 785 89
all 786
imp 787 89
imp 766 788
imp 451 789
imp 240 790
all 791
all 792
all 793
all 794
+ 248 1
s 699
= 796 797
imp 798 89
all 799
imp 800 89
* 1 797
+ 802 117
= 17 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 801 808
imp 809 89
= 174 643
imp 811 89
all 812
imp 813 89
* 173 650
s 815
= 7 816
imp 817 89
all 818
imp 819 89
v n8
* 1 816
+ 822 5
= 821 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 820 828
imp 829 89
imp 830 373
imp 814 831
all 832
all 833
imp 834 89
imp 810 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
all 843
all 844
all 845
all 846
* 173 821
s 848
= 7 849
imp 850 89
all 851
imp 852 89
v n9
* 1 849
+ 855 5
= 854 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 853 861
imp 862 89
imp 863 659
imp 642 864
all 865
all 866
= 174 117
imp 868 89
all 869
imp 870 89
= 374 774
imp 872 89
all 873
imp 874 89
imp 875 89
imp 772 876
imp 877 89
imp 878 659
imp 871 879
imp 867 880
all 881
all 882
all 883
all 884
all 885
all 886
all 887
* 5 650
s 889
+ 890 1
= 891 380
imp 892 89
all 893
imp 894 89
+ 385 889
= 132 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 895 901
imp 902 89
imp 373 903
imp 814 904
all 905
all 906
imp 810 89
imp 907 908
imp 909 89
imp 910 89
imp 354 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
s 643
= 174 920
imp 921 89
all 922
imp 923 89
imp 924 904
all 925
all 926
* 117 374
s 928
+ 929 1
s 692
* 931 5
s 932
= 930 933
imp 934 89
all 935
imp 936 89
* 1 933
+ 938 928
= 17 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 937 944
imp 945 89
imp 946 89
imp 927 947
imp 948 89
imp 949 89
imp 354 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 919 958
all 959
all 960
all 961
imp 919 89
all 963
imp 964 89
all 965
all 966
* 374 5
+ 132 968
* 374 1
+ 117 970
= 969 971
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
+ 117 968
+ 17 970
= 979 980
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 969 980
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 987 994
imp 978 995
all 996
all 997
all 998
all 999
* 132 5
+ 117 1001
* 132 1
+ 17 1003
= 1002 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
+ 17 1001
+ 117 1003
= 1012 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1011 1020
all 1021
all 1022
all 1023
imp 285 310
= 7 132
imp 1026 89
all 1027
imp 1028 89
+ 492 1
= 1030 132
imp 1031 89
imp 1029 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 291 1037
imp 1038 89
imp 1025 1039
imp 1040 89
imp 275 1041
all 1042
all 1043
all 1044
all 1045
imp 310 196
imp 316 278
imp 1048 89
imp 1047 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
all 1054
all 1055
+ 17 153
+ 17 292
= 1057 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
all 1065
all 1066
* 5 643
s 1068
+ 1069 1
= 1070 380
imp 1071 89
all 1072
imp 1073 89
+ 385 1068
= 132 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 373 1082
imp 358 1083
all 1084
all 1085
= 796 341
imp 1087 89
all 1088
imp 1089 89
+ 346 117
= 17 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1090 1096
imp 1097 89
imp 1098 89
imp 1086 1099
imp 1100 89
imp 1101 89
imp 354 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
= 1 51
imp 1110 1111
all 1112
all 1113
= 796 933
imp 1115 89
all 1116
imp 1117 89
+ 938 117
= 17 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1118 1124
imp 1125 89
imp 1126 89
imp 927 1127
imp 1128 89
imp 1129 89
imp 354 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
= 174 650
imp 1139 89
all 1140
imp 1141 89
* 5 821
s 1143
+ 1144 1
= 1145 380
imp 1146 89
all 1147
imp 1148 89
+ 385 1143
= 132 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1149 1155
imp 1156 89
imp 373 1157
imp 1142 1158
all 1159
all 1160
* 694 5
s 1162
= 796 1163
imp 1164 89
all 1165
imp 1166 89
* 1 1163
+ 1168 117
= 17 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1167 1174
imp 1175 89
imp 1176 89
imp 1161 1177
imp 1178 89
imp 1179 89
imp 354 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
* 1 117
= 5 1189
imp 1190 89
imp 1188 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1138 1196
all 1197
all 1198
all 1199
* 5 854
s 1201
+ 1202 1
= 1203 380
imp 1204 89
all 1205
imp 1206 89
+ 385 1201
= 132 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1207 1213
imp 1214 89
imp 373 1215
imp 814 1216
all 1217
all 1218
imp 1219 908
imp 1220 89
imp 1221 89
imp 354 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
+ 821 643
= 174 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 1216
all 1236
all 1237
* 374 117
s 1239
+ 1240 1
+ 643 132
s 1242
* 1243 5
s 1244
= 1241 1245
imp 1246 89
all 1247
imp 1248 89
* 1 1245
+ 1250 1239
= 17 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1249 1256
imp 1257 89
imp 1258 89
imp 1238 1259
imp 1260 89
imp 1261 89
imp 354 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1230 1270
all 1271
all 1272
imp 919 1273
all 1274
all 1275
all 1276
+ 151 968
+ 492 970
= 1278 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 978 1286
all 1287
all 1288
all 1289
all 1290
* 17 132
+ 1292 968
* 17 117
+ 1294 970
= 1293 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 978 1302
all 1303
all 1304
all 1305
all 1306
* 643 5
+ 374 1308
* 643 1
+ 132 1310
= 1309 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
+ 117 1308
+ 17 1310
= 1319 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
+ 1239 1308
+ 151 1310
= 1328 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1327 1336
imp 1318 1337
all 1338
all 1339
all 1340
all 1341
all 1342
+ 17 1308
+ 51 1310
= 1344 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1188 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 814 1158
all 1359
all 1360
imp 1361 908
imp 1362 89
imp 1363 89
imp 354 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 1353
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
+ 650 643
= 174 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 1158
all 1383
all 1384
+ 374 132
s 1386
* 1387 5
s 1388
= 796 1389
imp 1390 89
all 1391
imp 1392 89
* 1 1389
+ 1394 117
= 17 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
imp 1402 89
imp 1385 1403
imp 1404 89
imp 1405 89
imp 354 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 1353
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1377 1419
imp 1358 1420
all 1421
all 1422
all 1423
all 1424
+ 17 968
+ 51 970
= 1426 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 919 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
* 650 643
= 174 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 1158
all 1446
all 1447
* 374 132
s 1449
* 1450 5
s 1451
= 796 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 117
= 17 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1465 89
imp 1448 1466
imp 1467 89
imp 1468 89
imp 354 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 1353
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
all 1482
imp 1440 1483
all 1484
all 1485
all 1486
= 693 1163
imp 1488 89
all 1489
imp 1490 89
+ 1168 132
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 1161 1500
imp 1501 89
imp 1502 89
imp 354 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1188 109
imp 1511 1512
all 1513
all 1514
all 1515
all 1516
= 796 374
imp 1518 89
all 1519
imp 1520 89
* 132 117
+ 1522 17
= 1523 374
imp 1524 89
imp 1521 1525
imp 1526 89
= 7 374
imp 1528 89
all 1529
imp 1530 89
+ 1001 1
= 1532 374
imp 1533 89
imp 1531 1534
imp 1535 89
= 117 5
= 17 1
imp 1538 89
imp 1537 1539
imp 1540 89
imp 1536 1541
imp 1527 1542
all 1543
all 1544
all 1545
all 1546
all 1547
all 1548
imp 304 275
imp 1041 1550
imp 291 1551
all 1552
all 1553
all 1554
all 1555
imp 304 272
imp 1041 1557
all 1558
all 1559
all 1560
all 1561
= 236 374
imp 1563 89
all 1564
imp 1565 89
v n12
* 5 1567
s 1568
+ 1569 1
= 1570 380
imp 1571 89
all 1572
imp 1573 89
+ 385 1568
= 132 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1574 1580
imp 1581 89
imp 373 1582
imp 814 1583
all 1584
all 1585
imp 1586 908
imp 1587 89
imp 1588 89
imp 354 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
v n10
* 1598 5
+ 17 1599
* 1598 1
+ 51 1601
= 1600 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1597 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
= 1310 5
imp 1616 89
all 1617
imp 1618 89
imp 1615 1619
imp 1619 1615
imp 1621 89
imp 1620 1622
imp 1623 89
all 1624
imp 1625 89
imp 1566 1626
imp 1627 89
= 132 0
= 17 117
imp 1629 1630
+ 970 117
= 1632 132
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1521 1637
imp 1638 89
imp 1566 1639
imp 1640 89
imp 1631 1641
imp 1642 89
= 174 821
imp 1644 89
all 1645
imp 1646 89
* 5 1598
s 1648
+ 1649 1
= 1650 380
imp 1651 89
all 1652
imp 1653 89
+ 385 1648
= 132 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1654 1660
imp 1661 89
imp 373 1662
imp 1647 1663
all 1664
all 1665
* 920 5
s 1667
= 693 1668
imp 1669 89
all 1670
imp 1671 89
* 1 1668
+ 1673 132
= 17 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1672 1679
imp 1680 89
imp 1681 89
imp 1666 1682
imp 1683 89
imp 1684 89
imp 354 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1142 1663
all 1694
all 1695
imp 1696 1177
imp 1697 89
imp 1698 89
imp 354 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
* 821 5
+ 117 1708
* 821 1
+ 17 1710
= 1709 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1707 1718
imp 1693 1719
imp 1643 1720
imp 1628 1721
all 1722
all 1723
all 1724
all 1725
all 1726
all 1727
all 1728
s 153
+ 1730 1
= 1731 69
imp 1732 89
all 1733
imp 1734 89
= 796 17
imp 1736 89
all 1737
imp 1738 89
imp 1735 1739
all 1740
all 1741
all 1742
= 693 117
imp 1744 89
all 1745
imp 1746 89
s 151
+ 1748 1
= 1749 153
imp 1750 89
all 1751
imp 1752 89
imp 113 1753
imp 316 1754
imp 1747 1755
all 1756
all 1757
all 1758
all 1759
* 338 5
= 70 1761
imp 1762 89
all 1763
imp 1764 89
* 338 1
= 1766 5
imp 1765 1767
imp 320 1768
imp 240 1769
imp 316 1770
all 1771
all 1772
* 821 643
= 174 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 1216
all 1779
all 1780
* 643 132
s 1782
* 1783 5
s 1784
= 796 1785
imp 1786 89
all 1787
imp 1788 89
* 1 1785
+ 1790 117
= 17 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1789 1796
imp 1797 89
imp 1798 89
imp 1781 1799
imp 1800 89
imp 1801 89
imp 354 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 919 1810
all 1811
all 1812
imp 919 1813
all 1814
all 1815
all 1816
* 650 5
+ 17 1818
* 650 1
+ 51 1820
= 1819 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 919 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1810 1829
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1834 1839
imp 1839 1834
imp 1841 89
imp 1840 1842
imp 1843 89
imp 1511 1844
all 1845
all 1846
all 1847
all 1848
all 1849
= 174 51
imp 1851 89
all 1852
imp 1853 89
imp 1854 394
all 1855
all 1856
s 1761
= 796 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 117
= 17 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
imp 1871 89
imp 1857 1872
imp 1873 89
imp 1874 89
imp 354 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
all 1883
= 174 338
imp 1885 89
all 1886
imp 1887 89
imp 1888 394
all 1889
all 1890
* 117 117
s 1892
+ 1893 1
s 338
* 1895 5
s 1896
= 1894 1897
imp 1898 89
all 1899
imp 1900 89
* 1 1897
+ 1902 1892
= 17 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1901 1908
imp 1909 89
imp 1910 89
imp 1891 1911
imp 1912 89
imp 1913 89
imp 354 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
all 1922
* 17 17
+ 1924 1708
+ 51 1710
= 1925 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
+ 17 1708
= 1934 1926
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
* 338 17
= 1943 132
imp 1942 1944
imp 1933 1945
imp 1718 1946
imp 1693 1947
imp 1643 1948
imp 1628 1949
all 1950
all 1951
all 1952
all 1953
all 1954
all 1955
all 1956
= 236 650
imp 1958 89
all 1959
imp 1960 89
v n14
* 5 1962
s 1963
+ 1964 1
= 1965 380
imp 1966 89
all 1967
imp 1968 89
+ 385 1963
= 132 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1969 1975
imp 1976 89
imp 373 1977
imp 814 1978
all 1979
all 1980
imp 1981 908
imp 1982 89
imp 1983 89
imp 354 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
* 1567 5
+ 17 1993
* 1567 1
+ 51 1995
= 1994 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1992 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
= 1710 5
imp 2010 89
all 2011
imp 2012 89
imp 2009 2013
imp 2013 2009
imp 2015 89
imp 2014 2016
imp 2017 89
all 2018
imp 2019 89
imp 1961 2020
imp 2021 89
= 174 1598
imp 2023 89
all 2024
imp 2025 89
imp 2026 1583
all 2027
all 2028
+ 920 1
s 821
* 2031 5
s 2032
= 2030 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 643
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2029 2047
imp 2048 89
imp 2049 89
imp 354 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
= 174 854
imp 2059 89
all 2060
imp 2061 89
imp 2062 1583
all 2063
all 2064
+ 694 1
s 650
* 2067 5
s 2068
= 2066 2069
imp 2070 89
all 2071
imp 2072 89
* 1 2069
+ 2074 374
= 17 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2073 2080
imp 2081 89
imp 2082 89
imp 2065 2083
imp 2084 89
imp 2085 89
imp 354 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
+ 374 1599
+ 117 1601
= 2095 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
+ 132 1599
+ 17 1601
= 2104 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
+ 1892 1599
= 2113 1602
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
+ 1924 1599
= 2121 1602
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
+ 117 1599
= 2129 1602
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
= 2129 2105
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 1610 2144
imp 2137 2145
imp 2128 2146
imp 2120 2147
imp 2112 2148
imp 2103 2149
imp 2094 2150
imp 2058 2151
imp 2022 2152
all 2153
all 2154
all 2155
all 2156
all 2157
all 2158
all 2159
all 2160
all 2161
imp 814 1663
all 2163
all 2164
imp 2165 908
imp 2166 89
imp 2167 89
imp 354 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
* 854 821
* 2177 5
+ 17 2178
* 2177 1
+ 51 2180
= 2179 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2176 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
= 1003 5
imp 2195 89
all 2196
imp 2197 89
imp 2194 2198
imp 2198 2194
imp 2200 89
imp 2199 2201
imp 2202 89
all 2203
imp 2204 89
imp 291 2205
imp 2206 89
* 643 374
= 174 2208
imp 2209 89
all 2210
imp 2211 89
* 1441 5
+ 1892 2213
* 1441 1
+ 51 2215
= 2214 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2212 2224
imp 2225 89
imp 2226 89
imp 2212 2227
imp 2228 89
+ 117 2213
= 2230 2216
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2238 89
imp 2229 2239
imp 2240 89
= 7 2208
imp 2242 89
all 2243
imp 2244 89
+ 1924 2213
= 2246 2216
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2245 2254
imp 2255 89
imp 2256 89
imp 2245 2257
imp 2258 89
+ 17 2213
= 2260 2216
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2268 89
imp 2259 2269
imp 2270 89
+ 374 2180
= 2179 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2176 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
+ 132 2180
= 2179 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2176 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
+ 17 2215
= 2230 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2305 2313
imp 2288 2314
imp 2271 2315
imp 2241 2316
imp 2207 2317
all 2318
all 2319
all 2320
all 2321
all 2322
all 2323
hyp
intro 2325
* 821 650
* 2327 5
+ 132 2328
* 2327 1
+ 117 2330
= 2329 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
+ 374 2178
= 2339 2289
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
v n11
* 2347 1598
* 2348 5
+ 17 2349
* 2348 1
+ 643 2351
= 2350 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 1597 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
* 1598 854
* 2368 5
+ 643 2369
* 2368 1
+ 374 2371
= 2370 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
+ 650 2349
= 2380 2352
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
+ 643 2349
+ 51 2351
= 2388 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
= 2380 2389
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
* 643 643
+ 2406 2349
= 2407 2389
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
* 650 650
+ 2415 2349
= 2416 2389
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
+ 132 2349
+ 650 2351
= 2424 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 1647 1583
all 2433
all 2434
= 2066 1668
imp 2436 89
all 2437
imp 2438 89
+ 1673 374
= 17 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2439 2445
imp 2446 89
imp 2447 89
imp 2435 2448
imp 2449 89
imp 2450 89
imp 354 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
v n13
* 2460 1567
* 2461 5
+ 17 2462
* 2461 1
+ 51 2464
= 2463 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 1992 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 2013
imp 2013 2478
imp 2480 89
imp 2479 2481
imp 2482 89
all 2483
imp 2484 89
imp 1961 2485
imp 2486 89
= 236 821
imp 2488 89
all 2489
imp 2490 89
v n15
* 5 2492
s 2493
+ 2494 1
= 2495 380
imp 2496 89
all 2497
imp 2498 89
+ 385 2493
= 132 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2499 2505
imp 2506 89
imp 373 2507
imp 814 2508
all 2509
all 2510
imp 2511 908
imp 2512 89
imp 2513 89
imp 354 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
* 1962 2460
* 2523 5
+ 17 2524
* 2523 1
+ 51 2526
= 2525 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2522 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
* 854 1
= 2541 5
imp 2542 89
all 2543
imp 2544 89
imp 2540 2545
imp 2545 2540
imp 2547 89
imp 2546 2548
imp 2549 89
all 2550
imp 2551 89
imp 2491 2552
imp 2553 89
* 5 2460
s 2555
+ 2556 1
= 2557 380
imp 2558 89
all 2559
imp 2560 89
+ 385 2555
= 132 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
imp 373 2569
imp 2062 2570
all 2571
all 2572
= 2030 2069
imp 2574 89
all 2575
imp 2576 89
+ 2074 643
= 17 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 2585 89
imp 2573 2586
imp 2587 89
imp 2588 89
imp 354 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 1142 2570
all 2598
all 2599
imp 2600 1500
imp 2601 89
imp 2602 89
imp 354 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
* 1567 2347
* 2612 5
+ 374 2613
* 2612 1
+ 821 2615
= 2614 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
+ 117 2613
+ 17 2615
= 2624 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
* 821 821
+ 2633 2613
+ 51 2615
= 2634 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
+ 1924 2613
= 2643 2635
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
+ 821 2613
= 2651 2635
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
+ 17 2613
= 2660 2635
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
= 2651 2625
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2668 2675
imp 2659 2676
imp 2650 2677
imp 2642 2678
imp 2632 2679
imp 2623 2680
imp 2611 2681
imp 2597 2682
imp 2554 2683
= 236 854
imp 2685 89
all 2686
imp 2687 89
v n16
* 5 2689
s 2690
+ 2691 1
= 2692 380
imp 2693 89
all 2694
imp 2695 89
+ 385 2690
= 132 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
imp 373 2704
imp 814 2705
all 2706
all 2707
imp 2708 908
imp 2709 89
imp 2710 89
imp 354 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
* 2492 1962
* 2720 5
+ 17 2721
* 2720 1
+ 51 2723
= 2722 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2719 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 1601 5
imp 2738 89
all 2739
imp 2740 89
imp 2737 2741
imp 2741 2737
imp 2743 89
imp 2742 2744
imp 2745 89
all 2746
imp 2747 89
imp 2688 2748
imp 2749 89
imp 2026 1978
all 2751
all 2752
+ 2067 1
= 2754 2033
imp 2755 89
all 2756
imp 2757 89
+ 2038 650
= 17 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 89
imp 2753 2767
imp 2768 89
imp 2769 89
imp 354 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 1647 1978
all 2779
all 2780
imp 2781 2448
imp 2782 89
imp 2783 89
imp 354 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
+ 643 2462
+ 117 2464
= 2793 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
+ 132 2462
+ 17 2464
= 2802 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
+ 1892 2462
= 2811 2465
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
+ 1924 2462
= 2819 2465
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
+ 117 2462
= 2827 2465
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
= 2827 2803
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2473 2842
imp 2835 2843
imp 2826 2844
imp 2818 2845
imp 2810 2846
imp 2801 2847
imp 2792 2848
imp 2778 2849
imp 2750 2850
all 2851
= 236 1598
imp 2853 89
all 2854
imp 2855 89
v n17
* 5 2857
s 2858
+ 2859 1
= 2860 380
imp 2861 89
all 2862
imp 2863 89
+ 385 2858
= 132 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2864 2870
imp 2871 89
imp 373 2872
imp 814 2873
all 2874
all 2875
imp 2876 908
imp 2877 89
imp 2878 89
imp 354 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
* 2689 2492
* 2888 5
+ 17 2889
* 2888 1
+ 51 2891
= 2890 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2887 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
* 2347 1
= 2906 5
imp 2907 89
all 2908
imp 2909 89
imp 2905 2910
imp 2910 2905
imp 2912 89
imp 2911 2913
imp 2914 89
all 2915
imp 2916 89
imp 2856 2917
imp 2918 89
= 174 2347
imp 2920 89
all 2921
imp 2922 89
imp 2923 2508
all 2924
all 2925
+ 2031 1
s 854
* 2928 5
s 2929
= 2927 2930
imp 2931 89
all 2932
imp 2933 89
* 1 2930
+ 2935 821
= 17 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2934 2941
imp 2942 89
imp 2943 89
imp 2926 2944
imp 2945 89
imp 2946 89
imp 354 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2062 2508
all 2956
all 2957
imp 2958 2083
imp 2959 89
imp 2960 89
imp 354 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
+ 650 2524
+ 117 2526
= 2970 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
+ 132 2524
+ 17 2526
= 2979 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
+ 1892 2524
= 2988 2527
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
+ 1924 2524
= 2996 2527
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
+ 117 2524
= 3004 2527
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
= 3004 2980
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 2535 3019
imp 3012 3020
imp 3003 3021
imp 2995 3022
imp 2987 3023
imp 2978 3024
imp 2969 3025
imp 2955 3026
imp 2919 3027
all 3028
all 3029
= 236 2347
imp 3031 89
all 3032
imp 3033 89
v n18
* 5 3035
s 3036
+ 3037 1
= 3038 380
imp 3039 89
all 3040
imp 3041 89
+ 385 3036
= 132 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 373 3050
imp 814 3051
all 3052
all 3053
imp 3054 908
imp 3055 89
imp 3056 89
imp 354 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
* 2857 2689
* 3066 5
+ 17 3067
* 3066 1
+ 51 3069
= 3068 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3065 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
= 1995 5
imp 3084 89
all 3085
imp 3086 89
imp 3083 3087
imp 3087 3083
imp 3089 89
imp 3088 3090
imp 3091 89
all 3092
imp 3093 89
imp 3034 3094
imp 3095 89
= 174 1567
imp 3097 89
all 3098
imp 3099 89
imp 3100 2705
all 3101
all 3102
s 1598
* 3104 5
s 3105
= 2030 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 643
= 17 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
imp 3119 89
imp 3103 3120
imp 3121 89
imp 3122 89
imp 354 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 2026 2705
all 3132
all 3133
= 2066 2033
imp 3135 89
all 3136
imp 3137 89
+ 2038 374
= 17 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3138 3144
imp 3145 89
imp 3146 89
imp 3134 3147
imp 3148 89
imp 3149 89
imp 354 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
+ 374 2721
+ 117 2723
= 3159 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
+ 132 2721
+ 17 2723
= 3168 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
+ 1892 2721
= 3177 2724
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
+ 1924 2721
= 3185 2724
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
+ 117 2721
= 3193 2724
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
= 3193 3169
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 2732 3208
imp 3201 3209
imp 3192 3210
imp 3184 3211
imp 3176 3212
imp 3167 3213
imp 3158 3214
imp 3131 3215
imp 3096 3216
all 3217
all 3218
all 3219
= 236 1567
imp 3221 89
all 3222
imp 3223 89
v n19
* 5 3225
s 3226
+ 3227 1
= 3228 380
imp 3229 89
all 3230
imp 3231 89
+ 385 3226
= 132 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3232 3238
imp 3239 89
imp 373 3240
imp 814 3241
all 3242
all 3243
imp 3244 908
imp 3245 89
imp 3246 89
imp 354 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
* 3035 2857
* 3256 5
+ 17 3257
* 3256 1
+ 51 3259
= 3258 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3255 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
* 2460 1
= 3274 5
imp 3275 89
all 3276
imp 3277 89
imp 3273 3278
imp 3278 3273
imp 3280 89
imp 3279 3281
imp 3282 89
all 3283
imp 3284 89
imp 3224 3285
imp 3286 89
= 174 2460
imp 3288 89
all 3289
imp 3290 89
imp 3291 2873
all 3292
all 3293
s 2347
* 3295 5
s 3296
= 2030 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 643
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
imp 3310 89
imp 3294 3311
imp 3312 89
imp 3313 89
imp 354 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 2062 2873
all 3323
all 3324
imp 3325 2083
imp 3326 89
imp 3327 89
imp 354 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
+ 374 2889
+ 117 2891
= 3337 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
+ 132 2889
+ 17 2891
= 3346 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
+ 1892 2889
= 3355 2892
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
+ 1924 2889
= 3363 2892
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
+ 117 2889
= 3371 2892
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
= 3371 3347
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 2900 3386
imp 3379 3387
imp 3370 3388
imp 3362 3389
imp 3354 3390
imp 3345 3391
imp 3336 3392
imp 3322 3393
imp 3287 3394
all 3395
all 3396
all 3397
all 3398
= 236 2460
imp 3400 89
all 3401
imp 3402 89
v n20
* 5 3404
s 3405
+ 3406 1
= 3407 380
imp 3408 89
all 3409
imp 3410 89
+ 385 3405
= 132 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3411 3417
imp 3418 89
imp 373 3419
imp 814 3420
all 3421
all 3422
imp 3423 908
imp 3424 89
imp 3425 89
imp 354 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
* 3225 3035
* 3435 5
+ 17 3436
* 3435 1
+ 51 3438
= 3437 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3434 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
* 1962 1
= 3453 5
imp 3454 89
all 3455
imp 3456 89
imp 3452 3457
imp 3457 3452
imp 3459 89
imp 3458 3460
imp 3461 89
all 3462
imp 3463 89
imp 3403 3464
imp 3465 89
imp 2026 3051
all 3467
all 3468
imp 3469 2047
imp 3470 89
imp 3471 89
imp 354 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 2062 3051
all 3481
all 3482
imp 3483 2083
imp 3484 89
imp 3485 89
imp 354 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
+ 374 3067
+ 117 3069
= 3495 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
+ 132 3067
+ 17 3069
= 3504 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
+ 1892 3067
= 3513 3070
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
+ 1924 3067
= 3521 3070
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
+ 117 3067
= 3529 3070
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
= 3529 3505
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3078 3544
imp 3537 3545
imp 3528 3546
imp 3520 3547
imp 3512 3548
imp 3503 3549
imp 3494 3550
imp 3480 3551
imp 3466 3552
all 3553
all 3554
all 3555
all 3556
all 3557
v n21
* 5 3559
s 3560
+ 3561 1
= 3562 380
imp 3563 89
all 3564
imp 3565 89
+ 385 3560
= 132 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
imp 373 3574
imp 814 3575
all 3576
all 3577
imp 3578 908
imp 3579 89
imp 3580 89
imp 354 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
* 3404 3225
* 3590 5
+ 17 3591
* 3590 1
+ 51 3593
= 3592 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3589 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 2013
imp 2013 3607
imp 3609 89
imp 3608 3610
imp 3611 89
all 3612
imp 3613 89
imp 1961 3614
imp 3615 89
imp 2026 3241
all 3617
all 3618
imp 3619 2047
imp 3620 89
imp 3621 89
imp 354 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 2062 3241
all 3631
all 3632
imp 3633 2083
imp 3634 89
imp 3635 89
imp 354 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
+ 374 3257
+ 117 3259
= 3645 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
+ 132 3257
+ 17 3259
= 3654 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
+ 1892 3257
= 3663 3260
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
+ 1924 3257
= 3671 3260
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
+ 117 3257
= 3679 3260
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
= 3679 3655
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3268 3694
imp 3687 3695
imp 3678 3696
imp 3670 3697
imp 3662 3698
imp 3653 3699
imp 3644 3700
imp 3630 3701
imp 3616 3702
all 3703
all 3704
all 3705
all 3706
all 3707
all 3708
* 3559 3404
* 3710 5
+ 17 3711
* 3710 1
+ 51 3713
= 3712 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 1992 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 2013
imp 2013 3727
imp 3729 89
imp 3728 3730
imp 3731 89
all 3732
imp 3733 89
imp 1961 3734
imp 3735 89
+ 374 3436
+ 117 3438
= 3737 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
+ 132 3436
+ 17 3438
= 3746 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
+ 1892 3436
= 3755 3439
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
+ 1924 3436
= 3763 3439
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
+ 117 3436
= 3771 3439
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
= 3771 3747
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3447 3786
imp 3779 3787
imp 3770 3788
imp 3762 3789
imp 3754 3790
imp 3745 3791
imp 2094 3792
imp 2058 3793
imp 3736 3794
all 3795
all 3796
all 3797
all 3798
all 3799
all 3800
all 3801
spec 2161 2177 2325
spec 3802 650 3803
spec 3709 643 3804
spec 3558 117 3805
spec 3399 5 3806
spec 3220 17 3807
spec 3030 1 3808
spec 2852 374 3809
spec 2684 132 3810
mp 2487 3811 2325
mp 2459 3812 2325
mp 1597 3813 2325
mp 2432 3814 2325
mp 2359 3815 2325
= 2030 2368
imp 3817 89
all 3818
imp 3819 89
imp 2423 89
imp 3820 3821
imp 3822 89
imp 3823 89
imp 3820 3824
imp 3825 89
imp 2405 89
imp 3826 3827
mp 3826 2325 2325
intro 3829
intro 3830
mp 3828 2325 3831
intro 3832
dne 3833
mp 3823 2325 2325
intro 3835
intro 3836
mp 3825 3834 3837
intro 3838
dne 3839
mp 2423 2325 2325
intro 3841
intro 3842
mp 3822 3840 3843
intro 3844
dne 3845
mp 2423 3816 3846
= 2066 2368
imp 3848 89
all 3849
imp 3850 89
imp 2414 89
imp 3851 3852
imp 3853 89
imp 3854 89
imp 3851 3855
imp 3856 89
imp 2397 89
imp 3857 3858
mp 3857 2325 2325
intro 3860
intro 3861
mp 3859 2325 3862
intro 3863
dne 3864
mp 3854 2325 2325
intro 3866
intro 3867
mp 3856 3865 3868
intro 3869
dne 3870
mp 2414 2325 2325
intro 3872
intro 3873
mp 3853 3871 3874
intro 3875
dne 3876
mp 2414 3847 3877
mp 2405 2325 2325
intro 3879
intro 3880
mp 3828 2325 3881
intro 3882
dne 3883
mp 2405 3878 3884
mp 2397 2325 2325
intro 3886
intro 3887
mp 3859 2325 3888
intro 3889
dne 3890
mp 2397 3885 3891
intro 3892
mp 2359 2325 2325
intro 3894
intro 3895
mp 2361 2325 3896
intro 3897
dne 3898
mp 2359 3893 3899
intro 3900
mp 1597 2325 2325
intro 3902
intro 3903
mp 2361 2325 3904
intro 3905
dne 3906
mp 1597 3901 3907
intro 3908
mp 2362 3909 2325
mp 2387 2325 3910
intro 3911
gen 3912
mp 2364 2325 3913
intro 3914
dne 3915
mp 2379 2325 3916
intro 3917
gen 3918
mp 2367 2325 3919
intro 3920
dne 3921
intro 3922
mp 2279 2325 2325
intro 3924
intro 3925
mp 2281 2325 3926
intro 3927
dne 3928
mp 2279 3923 3929
intro 3930
mp 2176 2325 2325
intro 3932
intro 3933
mp 2281 2325 3934
intro 3935
dne 3936
mp 2176 3931 3937
intro 3938
mp 2282 3939 2325
mp 2346 2325 3940
intro 3941
gen 3942
mp 2284 2325 3943
intro 3944
dne 3945
mp 2338 2325 3946
intro 3947
gen 3948
mp 2287 2325 3949
intro 3950
dne 3951
intro 3952
intro 3953
intro 3954
intro 3955
intro 3956
gen 3957
gen 3958
gen 3959
gen 3960
gen 3961
gen 3962
mp 2324 2326 3963
intro 3964
= 650 0
= 1 643
imp 3966 3967
= 7 821
imp 3969 89
all 3970
imp 3971 89
+ 1710 5
= 3973 650
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3972 3978
imp 3979 89
imp 2491 3980
imp 3981 89
imp 3968 3982
imp 3983 89
imp 3984 89
all 3985
= 1 650
imp 310 3987
= 321 821
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 320 3993
imp 3994 89
imp 316 3995
imp 3996 89
imp 3988 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
spec 336 374 2325
spec 4002 643 4003
* 2347 5
+ 132 4005
+ 117 2906
= 4006 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
= 821 0
imp 4015 3967
= 7 854
imp 4017 89
all 4018
imp 4019 89
+ 2541 5
= 4021 650
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 2688 4028
imp 4029 89
imp 4016 4030
imp 4031 89
imp 4032 89
all 4033
spec 4002 650 4003
+ 374 1993
+ 132 1995
= 4036 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 1142 2508
all 4045
all 4046
imp 4047 1177
imp 4048 89
imp 4049 89
imp 354 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 2719 89
all 4061
imp 4062 89
spec 966 854 2325
spec 4063 5 4064
* 2460 5
+ 643 4066
+ 374 3274
= 4067 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 1142 2705
all 4076
all 4077
imp 4078 1177
imp 4079 89
imp 4080 89
imp 354 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 2887 89
all 4092
imp 4093 89
spec 966 1598 2325
spec 4094 5 4095
* 1962 5
+ 650 4097
+ 643 3453
= 4098 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
+ 821 4097
= 4107 4099
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
+ 821 3453
= 4098 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
* 2492 5
+ 821 4123
* 2492 1
+ 854 4125
= 4124 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
+ 854 4123
+ 17 4125
= 4134 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
= 4124 4135
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4142 4149
imp 4133 4150
* 2689 5
+ 854 4152
* 2689 1
+ 117 4154
= 4153 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
+ 117 4152
+ 17 4154
= 4163 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
= 4153 4164
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4171 4178
imp 4162 4179
all 4180
* 2857 5
+ 132 4182
* 2857 1
+ 117 4184
= 4183 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
+ 117 4182
+ 17 4184
= 4193 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
= 4183 4194
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4201 4208
imp 4192 4209
all 4210
all 4211
spec 999 1567 2325
spec 4212 374 4213
spec 4181 643 4214
spec 4151 132 4215
+ 854 4097
= 4217 4115
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
+ 854 3453
= 4098 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
+ 1598 4125
= 4124 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
+ 1598 4123
= 4241 4135
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 4149
imp 4240 4249
spec 4181 650 4214
spec 4250 643 4251
+ 650 3453
= 4217 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
+ 17 4123
= 4261 4233
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4248 4268
+ 17 4152
= 4270 4155
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4171 4277
all 4278
spec 1023 1567 2325
spec 4279 650 4280
spec 4269 374 4281
mp 4260 4282 2325
mp 4232 4252 4283
+ 117 4097
= 4285 4115
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
+ 117 3453
= 4217 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
+ 132 4125
= 4241 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
+ 132 4123
= 4309 4135
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 4248
imp 4308 4317
+ 2347 4152
= 4319 4155
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
= 4319 4164
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4171 4333
imp 4326 4334
all 4335
spec 4212 650 4213
spec 4336 5 4337
spec 4318 643 4338
imp 1647 2705
all 4340
all 4341
imp 4342 1682
imp 4343 89
imp 4344 89
imp 354 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
= 174 1962
imp 4354 89
all 4355
imp 4356 89
imp 4357 2705
all 4358
all 4359
+ 3104 1
s 1567
* 4362 5
s 4363
= 4361 4364
imp 4365 89
all 4366
imp 4367 89
* 1 4364
+ 4369 1598
= 17 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4368 4375
imp 4376 89
imp 4377 89
imp 4360 4378
imp 4379 89
imp 4380 89
imp 354 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
= 1598 0
= 117 854
imp 4390 4391
= 693 2347
imp 4393 89
all 4394
imp 4395 89
+ 2906 132
= 4397 1598
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4396 4402
imp 4403 89
imp 3034 4404
imp 4405 89
imp 4392 4406
imp 4407 89
+ 51 4154
= 4270 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 3065 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 3087
imp 3087 4422
imp 4424 89
imp 4423 4425
imp 4426 89
all 4427
imp 4428 89
imp 3034 4429
imp 4430 89
+ 17 4182
+ 51 4184
= 4432 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 3255 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 3278
imp 3278 4446
imp 4448 89
imp 4447 4449
imp 4450 89
all 4451
imp 4452 89
imp 3224 4453
imp 4454 89
= 2347 0
= 132 1598
imp 4456 4457
= 2066 1567
imp 4459 89
all 4460
imp 4461 89
+ 1995 374
= 4463 2347
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4462 4468
imp 4469 89
imp 3224 4470
imp 4471 89
imp 4458 4472
imp 4473 89
= 174 2492
imp 4475 89
all 4476
imp 4477 89
imp 4478 2873
all 4479
all 4480
+ 3295 1
s 2460
* 4483 5
s 4484
= 4482 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 2347
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
imp 4498 89
imp 4481 4499
imp 4500 89
imp 4501 89
imp 354 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
= 796 2069
imp 4511 89
all 4512
imp 4513 89
+ 2074 117
= 17 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4514 4520
imp 4521 89
imp 4522 89
imp 3325 4523
imp 4524 89
imp 4525 89
imp 354 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 4248
imp 4510 4535
imp 4474 4536
imp 4455 4537
* 3035 5
+ 17 4539
* 3035 1
+ 51 4541
= 4540 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 3434 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 3457
imp 3457 4555
imp 4557 89
imp 4556 4558
imp 4559 89
all 4560
imp 4561 89
imp 3403 4562
imp 4563 89
= 1567 0
= 374 2347
imp 4565 4566
= 2030 2460
imp 4568 89
all 4569
imp 4570 89
+ 3274 643
= 4572 1567
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4571 4577
imp 4578 89
imp 3403 4579
imp 4580 89
imp 4567 4581
imp 4582 89
= 174 2689
imp 4584 89
all 4585
imp 4586 89
imp 4587 3051
all 4588
all 4589
s 1962
* 4591 5
s 4592
= 693 4593
imp 4594 89
all 4595
imp 4596 89
* 1 4593
+ 4598 132
= 17 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4597 4604
imp 4605 89
imp 4606 89
imp 4590 4607
imp 4608 89
imp 4609 89
imp 354 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
= 796 2033
imp 4619 89
all 4620
imp 4621 89
+ 2038 117
= 17 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4622 4628
imp 4629 89
imp 4630 89
imp 3469 4631
imp 4632 89
imp 4633 89
imp 354 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 4171
imp 4618 4643
imp 4583 4644
imp 4564 4645
all 4646
= 236 1962
imp 4648 89
all 4649
imp 4650 89
* 3225 5
+ 17 4652
* 3225 1
+ 51 4654
= 4653 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 3589 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
= 4125 5
imp 4669 89
all 4670
imp 4671 89
imp 4668 4672
imp 4672 4668
imp 4674 89
imp 4673 4675
imp 4676 89
all 4677
imp 4678 89
imp 4651 4679
imp 4680 89
= 2460 0
= 17 1567
imp 4682 4683
= 796 1962
imp 4685 89
all 4686
imp 4687 89
+ 3453 117
= 4689 2460
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4688 4694
imp 4695 89
imp 4651 4696
imp 4697 89
imp 4684 4698
imp 4699 89
= 174 2857
imp 4701 89
all 4702
imp 4703 89
imp 4704 3241
all 4705
all 4706
s 2492
* 4708 5
s 4709
= 693 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 132
= 17 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
imp 4723 89
imp 4707 4724
imp 4725 89
imp 4726 89
imp 354 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 1142 3241
all 4736
all 4737
imp 4738 1177
imp 4739 89
imp 4740 89
imp 354 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 4201
imp 4735 4750
imp 4700 4751
imp 4681 4752
all 4753
all 4754
= 236 2492
imp 4756 89
all 4757
imp 4758 89
v n22
* 5 4760
s 4761
+ 4762 1
= 4763 380
imp 4764 89
all 4765
imp 4766 89
+ 385 4761
= 132 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4767 4773
imp 4774 89
imp 373 4775
imp 814 4776
all 4777
all 4778
imp 4779 908
imp 4780 89
imp 4781 89
imp 354 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
* 3404 5
+ 17 4791
* 3404 1
+ 51 4793
= 4792 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 4790 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
= 4154 5
imp 4808 89
all 4809
imp 4810 89
imp 4807 4811
imp 4811 4807
imp 4813 89
imp 4812 4814
imp 4815 89
all 4816
imp 4817 89
imp 4759 4818
imp 4819 89
= 1962 0
imp 4821 1630
= 796 2492
imp 4823 89
all 4824
imp 4825 89
+ 4125 117
= 4827 132
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 4826 4832
imp 4833 89
imp 4759 4834
imp 4835 89
imp 4822 4836
imp 4837 89
imp 1647 3420
all 4839
all 4840
imp 4841 1682
imp 4842 89
imp 4843 89
imp 354 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 1142 3420
all 4853
all 4854
imp 4855 1177
imp 4856 89
imp 4857 89
imp 354 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
+ 117 4539
+ 17 4541
= 4867 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4866 4875
imp 4852 4876
imp 4838 4877
imp 4820 4878
all 4879
all 4880
all 4881
v n23
* 5 4883
s 4884
+ 4885 1
= 4886 380
imp 4887 89
all 4888
imp 4889 89
+ 385 4884
= 132 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 4890 4896
imp 4897 89
imp 373 4898
imp 814 4899
all 4900
all 4901
imp 4902 908
imp 4903 89
imp 4904 89
imp 354 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
* 3559 5
+ 17 4914
* 3559 1
+ 51 4916
= 4915 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4913 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 1619
imp 1619 4930
imp 4932 89
imp 4931 4933
imp 4934 89
all 4935
imp 4936 89
imp 1566 4937
imp 4938 89
imp 1647 3575
all 4940
all 4941
imp 4942 1682
imp 4943 89
imp 4944 89
imp 354 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 1142 3575
all 4954
all 4955
imp 4956 1177
imp 4957 89
imp 4958 89
imp 354 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
+ 117 4652
+ 17 4654
= 4968 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4967 4976
imp 4953 4977
imp 1643 4978
imp 4939 4979
all 4980
all 4981
all 4982
all 4983
* 4760 5
+ 17 4985
* 4760 1
+ 51 4987
= 4986 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 1597 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 1619
imp 1619 5001
imp 5003 89
imp 5002 5004
imp 5005 89
all 5006
imp 5007 89
imp 1566 5008
imp 5009 89
+ 117 4791
+ 17 4793
= 5011 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 1707 5019
imp 1693 5020
imp 1643 5021
imp 5010 5022
all 5023
all 5024
all 5025
all 5026
all 5027
spec 1728 1567 2325
spec 5028 2347 5029
spec 4984 1598 5030
spec 4882 854 5031
spec 4755 117 5032
spec 4647 650 5033
spec 4538 5 5034
mp 4431 5035 2325
mp 4408 5036 2325
mp 4389 5037 2325
mp 4353 5038 2325
mp 4300 4339 5039
+ 17 4097
= 5041 4115
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
+ 17 3453
= 4285 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
+ 117 4125
= 4309 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
+ 117 4123
= 5065 4135
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 4316
imp 5064 5073
+ 374 4152
= 5075 4155
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
= 5075 4164
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 4171 5089
imp 5082 5090
all 5091
spec 4212 5 4213
spec 5092 1 5093
spec 5074 643 5094
= 796 1668
imp 5096 89
all 5097
imp 5098 89
+ 1673 117
= 17 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5099 5105
imp 5106 89
imp 5107 89
imp 4342 5108
imp 5109 89
imp 5110 89
imp 354 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 4534 1538
imp 3336 5120
= 693 2033
imp 5122 89
all 5123
imp 5124 89
+ 2038 132
= 17 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5125 5131
imp 5132 89
imp 5133 89
imp 3469 5134
imp 5135 89
imp 5136 89
imp 354 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 4642 109
imp 5145 5146
all 5147
imp 4738 1500
imp 5149 89
imp 5150 89
imp 354 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 4749 109
imp 5159 5160
all 5161
all 5162
spec 1516 2347 2325
spec 5163 117 5164
spec 5148 5 5165
spec 5121 1 5166
mp 4353 5167 2325
imp 642 2873
all 5169
all 5170
* 248 5
s 5172
= 693 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 132
= 17 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
imp 5186 89
imp 5171 5187
imp 5188 89
imp 5189 89
imp 354 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
= 1 132
* 117 338
* 17 338
= 5200 5201
* 132 198
* 117 198
= 5203 5204
= 132 117
imp 5205 5206
* 374 198
= 5208 226
= 374 5
imp 5209 5210
all 5211
spec 234 117 2325
spec 5212 17 5213
spec 5207 51 5214
* 132 338
= 5216 1
* 338 117
* 338 132
= 5219 1
= 2347 1
= 5218 1
+ 17 17
= 1 5200
= 5200 1
+ 51 51
* 17 5226
* 117 5226
= 5228 1
* 17 51
+ 5230 5230
* 117 51
+ 5232 5232
= 5233 1
+ 17 5230
+ 117 5232
= 5236 118
spec 53 17 2325
refl 5235
law 5239
subst 5237 5230 17 5238 5240
+ 1 5232
= 5233 5242
refl 5231
law 5244
subst 5243 5230 17 5238 5245
subst 5234 5235 5223 5241 5246
* 117 236
+ 5232 292
= 5248 5249
* 132 8
+ 1001 1003
= 5251 5252
all 5253
spec 74 17 2325
spec 5254 51 5255
spec 5250 51 5256
subst 5229 5231 5223 5247 5257
= 5200 292
= 1 5226
= 5226 1
+ 51 0
s 5262
= 5263 198
add0 51
law 5265
refl 5263
law 5267
subst 5264 5262 51 5266 5268
addS 51 0
law 5270
subst 5261 5263 338 5269 5271
refl 5226
law 5273
subst 5260 5226 338 5272 5274
refl 5201
law 5276
subst 5259 338 5226 5275 5277
subst 5225 5227 5223 5258 5278
subst 5224 5201 5223 5279 5277
* 5226 17
* 5226 117
= 5282 1
* 51 17
+ 5284 5284
* 51 117
+ 5286 5286
= 5287 1
+ 17 5284
+ 117 5286
= 5290 118
spec 56 17 2325
refl 5289
law 5293
subst 5291 5284 17 5292 5294
+ 1 5286
= 5287 5296
refl 5285
law 5298
subst 5297 5284 17 5292 5299
subst 5288 5289 5223 5295 5300
* 5226 1
+ 55 55
= 5302 5303
+ 51 5
* 5305 1
+ 55 59
= 5306 5307
all 5308
spec 80 51 2325
spec 5309 51 5310
spec 5304 17 5311
subst 5283 5285 5223 5301 5312
= 5218 1189
refl 1943
law 5315
subst 5314 338 5226 5275 5316
subst 5222 5281 5223 5313 5317
subst 5222 5223 5201 5280 5318
= 1 5218
+ 643 4097
+ 51 3453
= 5321 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
+ 2406 4097
= 5331 5322
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 3291 2705
all 5339
all 5340
+ 2928 1
= 5342 3297
imp 5343 89
all 5344
imp 5345 89
+ 3302 854
= 17 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5346 5352
imp 5353 89
imp 5354 89
imp 5341 5355
imp 5356 89
imp 5357 89
imp 354 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
= 17 821
imp 4390 5367
= 796 2347
imp 5369 89
all 5370
imp 5371 89
+ 2906 117
= 5373 854
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 5372 5378
imp 5379 89
imp 3034 5380
imp 5381 89
imp 5368 5382
imp 5383 89
imp 4456 4391
= 693 1567
imp 5386 89
all 5387
imp 5388 89
+ 1995 132
= 5390 1598
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5389 5395
imp 5396 89
imp 3224 5397
imp 5398 89
imp 5385 5399
imp 5400 89
imp 4357 2873
all 5402
all 5403
imp 5404 4378
imp 5405 89
imp 5406 89
imp 354 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
+ 1924 4123
+ 51 4125
= 5416 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
= 4261 5417
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
= 5218 2347
imp 5432 5433
imp 5424 5434
imp 4142 5435
imp 5415 5436
imp 5401 5437
imp 4455 5438
imp 4565 4457
= 2066 2460
imp 5441 89
all 5442
imp 5443 89
+ 3274 374
= 5445 2347
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 3403 5452
imp 5453 89
imp 5440 5454
imp 5455 89
imp 4478 3051
all 5457
all 5458
= 693 4485
imp 5460 89
all 5461
imp 5462 89
+ 4490 132
= 17 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5463 5469
imp 5470 89
imp 5471 89
imp 5459 5472
imp 5473 89
imp 5474 89
imp 354 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
+ 1924 4152
= 5484 4409
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
= 5219 1567
imp 4417 5492
imp 5491 5493
imp 4171 5494
imp 5483 5495
imp 5456 5496
imp 4564 5497
all 5498
= 17 2347
imp 4682 5500
= 4689 1567
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 4688 5506
imp 5507 89
imp 4651 5508
imp 5509 89
imp 5501 5510
imp 5511 89
imp 4587 3241
all 5513
all 5514
imp 5515 4607
imp 5516 89
imp 5517 89
imp 354 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
+ 1924 4182
= 5527 4433
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
= 1943 2460
imp 4441 5535
imp 5534 5536
imp 4201 5537
imp 5526 5538
imp 5512 5539
imp 4681 5540
all 5541
all 5542
+ 1924 4539
= 5544 4542
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
= 1943 1962
imp 4550 5552
imp 5551 5553
imp 4875 5554
imp 4852 5555
imp 4838 5556
imp 4820 5557
all 5558
all 5559
all 5560
+ 1924 4652
= 5562 4655
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 4663 1944
imp 5569 5570
imp 4976 5571
imp 4953 5572
imp 1643 5573
imp 4939 5574
all 5575
all 5576
all 5577
all 5578
+ 1924 4791
= 5580 4794
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 4802 1944
imp 5587 5588
imp 5019 5589
imp 1693 5590
imp 1643 5591
imp 5010 5592
all 5593
all 5594
all 5595
all 5596
all 5597
spec 1956 1567 2325
spec 5598 2347 5599
spec 5579 1598 5600
spec 5561 821 5601
spec 5543 17 5602
spec 5499 643 5603
spec 5439 132 5604
mp 4431 5605 2325
mp 5384 5606 2325
mp 5366 5607 2325
mp 4114 5608 2325
mp 5338 5609 2325
mp 5330 5610 2325
subst 5320 1943 1598 5611 5316
subst 5221 1943 5201 5319 5612
= 4098 5322
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
+ 2415 4097
= 5622 5322
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
= 5219 2347
imp 5432 5630
imp 5424 5631
imp 4248 5632
imp 4510 5633
imp 4474 5634
imp 4455 5635
* 338 374
= 5637 1567
imp 4417 5638
imp 5491 5639
imp 4171 5640
imp 4618 5641
imp 4583 5642
imp 4564 5643
all 5644
imp 4735 5538
imp 4700 5646
imp 4681 5647
all 5648
all 5649
spec 5561 854 5601
spec 5650 117 5651
spec 5645 650 5652
spec 5636 374 5653
mp 4431 5654 2325
mp 4408 5655 2325
mp 4389 5656 2325
mp 4260 5657 2325
mp 5629 5658 2325
mp 5621 5659 2325
subst 5220 1598 5201 5613 5660
+ 117 117
= 1 5219
* 5226 132
= 5664 1
* 51 132
+ 5666 5666
= 5667 1
+ 132 5666
= 5669 133
spec 56 117 2325
refl 5290
law 5672
subst 5670 5286 117 5671 5673
+ 1 5666
= 5667 5675
refl 5287
law 5677
subst 5676 5286 117 5671 5678
subst 5668 5290 5662 5674 5679
spec 5304 117 5311
subst 5665 5287 5662 5680 5681
* 1 132
= 5219 5683
refl 5218
law 5685
subst 5684 338 5226 5275 5686
subst 5220 5282 5662 5682 5687
subst 5663 5218 5662 5688 5686
* 132 5226
= 5690 1
* 132 51
+ 5692 5692
= 5693 1
+ 132 5692
= 5695 133
spec 53 117 2325
refl 5236
law 5698
subst 5696 5232 117 5697 5699
+ 1 5692
= 5693 5701
refl 5233
law 5703
subst 5702 5232 117 5697 5704
subst 5694 5236 5662 5700 5705
* 132 236
+ 5692 1003
= 5707 5708
* 374 8
+ 968 970
= 5710 5711
all 5712
spec 74 117 2325
spec 5713 51 5714
spec 5709 51 5715
subst 5691 5233 5662 5706 5716
= 5216 1003
refl 5200
law 5719
subst 5718 338 5226 5275 5720
subst 5217 5228 5662 5717 5721
subst 5217 5662 5218 5689 5722
subst 5217 5218 5201 5661 5723
mp 5202 5215 5724
refl 117
law 5726
subst 5199 117 17 5725 5727
subst 5198 17 117 5728 2325
mp 5119 5168 5729
= 4261 4135
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
spec 1066 1567 2325
spec 5737 5 5738
subst 4316 5 1 5730 5739
mp 5056 5095 5740
= 4107 5049
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
= 4261 4126
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 4142 5755
spec 4279 643 4280
spec 5756 1 5757
imp 1647 2873
all 5759
all 5760
imp 5761 5108
imp 5762 89
imp 5763 89
imp 354 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 4142
imp 5415 5773
imp 5401 5774
imp 4455 5775
imp 3483 4523
imp 5777 89
imp 5778 89
imp 354 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 4171
imp 5483 5788
imp 5456 5789
imp 4564 5790
all 5791
imp 5526 4750
imp 5512 5793
imp 4681 5794
all 5795
all 5796
spec 4882 821 5031
spec 5797 17 5798
spec 5792 643 5799
spec 5776 1 5800
mp 4431 5801 2325
mp 5384 5802 2325
mp 5366 5803 2325
mp 4089 5804 2325
mp 5748 5758 5805
mp 5048 5741 5806
mp 4292 5040 5807
mp 4224 4284 5808
mp 4122 4216 5809
mp 4114 5810 2325
mp 4106 2325 5811
intro 5812
gen 5813
mp 4091 4096 5814
intro 5815
dne 5816
mp 4075 2325 5817
intro 5818
gen 5819
mp 4060 4065 5820
intro 5821
dne 5822
mp 4044 2325 5823
intro 5824
gen 5825
mp 4034 4035 5826
intro 5827
dne 5828
mp 4014 2325 5829
intro 5830
gen 5831
mp 3986 4004 5832
intro 5833
dne 5834
intro 5835
intro 5836
intro 5837
intro 5838
intro 5839
intro 5840
intro 5841
intro 5842
intro 5843
gen 5844
gen 5845
gen 5846
gen 5847
gen 5848
gen 5849
gen 5850
gen 5851
gen 5852
mp 2162 3965 5853
intro 5854
* 5 2347
s 5856
+ 5857 1
= 5858 380
imp 5859 89
all 5860
imp 5861 89
+ 385 5856
= 132 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5862 5868
imp 5869 89
imp 373 5870
imp 1647 5871
all 5872
all 5873
imp 5874 5108
imp 5875 89
imp 5876 89
imp 354 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 1597 89
all 5888
imp 5889 89
spec 966 374 2325
spec 5890 17 5891
= 5218 374
= 1310 5219
imp 5894 89
all 5895
imp 5896 89
= 693 643
imp 5898 89
all 5899
imp 5900 89
= 236 643
imp 5902 89
all 5903
imp 5904 89
= 7 650
imp 5906 89
all 5907
imp 5908 89
= 1820 1761
imp 5910 89
all 5911
imp 5912 89
= 1766 643
imp 5913 5914
imp 5909 5915
imp 240 5916
imp 1961 5917
spec 1772 374 2325
spec 5918 117 5919
imp 814 2570
all 5921
all 5922
imp 5923 908
imp 5924 89
imp 5925 89
imp 354 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
+ 17 4005
+ 51 2906
= 5935 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5934 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
= 1820 5
imp 5950 89
all 5951
imp 5952 89
imp 5949 5953
imp 5953 5949
imp 5955 89
imp 5954 5956
imp 5957 89
all 5958
imp 5959 89
imp 5905 5960
mp 5905 2325 2325
intro 5962
intro 5963
mp 5961 2325 5964
intro 5965
dne 5966
mp 5905 5920 5967
= 0 117
imp 5969 89
= 2 132
imp 5971 89
all 5972
imp 5973 89
= 0 1
imp 5975 89
imp 5976 240
imp 102 5977
spec 215 0 2325
spec 5978 117 5979
spec 102 117 2325
mp 5974 5980 5981
= 117 0
* 854 5
+ 117 5984
+ 51 2541
= 5985 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
+ 17 5984
= 5994 5986
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
+ 17 2541
= 5985 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
= 2104 2096
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 2144 2112
imp 6016 6017
+ 374 4005
= 6019 4007
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
+ 117 4005
+ 17 2906
= 6027 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
= 6019 6028
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6035 6042
imp 6026 6043
all 6044
+ 132 1993
+ 117 1995
= 6046 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
+ 117 1993
+ 17 1995
= 6055 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
= 6046 6056
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6063 6070
imp 6054 6071
all 6072
all 6073
spec 999 650 2325
spec 6074 5 6075
spec 6045 1 6076
spec 6018 51 6077
+ 117 2541
= 5994 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
= 1600 2096
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 2144 6093
= 5935 4007
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6035 6101
all 6102
spec 1023 650 2325
spec 6103 1 6104
spec 6094 5 6105
+ 132 5984
= 6107 6079
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
+ 132 2541
= 5994 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
+ 374 1601
= 2129 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
= 2095 2105
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 2144
imp 6130 6138
= 4006 6028
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6035 6146
imp 4014 6147
all 6148
spec 6074 1 6075
spec 6149 17 6150
spec 6139 5 6151
= 6107 6002
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
= 1600 6123
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6137 6166
spec 6103 17 6104
spec 6167 1 6168
imp 2062 5871
all 6170
all 6171
imp 6172 2083
imp 6173 89
imp 6174 89
imp 354 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
= 374 0
= 117 132
imp 6184 6185
+ 1310 132
= 6187 374
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 5901 6192
imp 6193 89
imp 5905 6194
imp 6195 89
imp 6186 6196
imp 6197 89
imp 5961 89
= 643 0
= 132 374
imp 6200 6201
= 2066 650
imp 6203 89
all 6204
imp 6205 89
+ 1820 374
= 6207 643
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6206 6212
imp 6213 89
imp 1961 6214
imp 6215 89
imp 6202 6216
imp 6217 89
imp 2065 4523
imp 6219 89
imp 6220 89
imp 354 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 6137
imp 2058 6230
imp 6218 6231
imp 2022 6232
+ 17 4066
+ 51 3274
= 6234 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 2522 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 2545
imp 2545 6248
imp 6250 89
imp 6249 6251
imp 6252 89
all 6253
imp 6254 89
imp 2491 6255
imp 6256 89
= 374 643
imp 3966 6258
= 2030 821
imp 6260 89
all 6261
imp 6262 89
+ 1710 643
= 6264 650
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6263 6269
imp 6270 89
imp 2491 6271
imp 6272 89
imp 6259 6273
imp 6274 89
imp 2923 2570
all 6276
all 6277
= 693 2930
imp 6279 89
all 6280
imp 6281 89
+ 2935 132
= 17 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6282 6288
imp 6289 89
imp 6290 89
imp 6278 6291
imp 6292 89
imp 6293 89
imp 354 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 2026 2570
all 6303
all 6304
imp 6305 4631
imp 6306 89
imp 6307 89
imp 354 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 6035
imp 6302 6317
imp 6275 6318
imp 6257 6319
all 6320
= 5041 5322
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 2719 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 2741
imp 2741 6334
imp 6336 89
imp 6335 6337
imp 6338 89
all 6339
imp 6340 89
imp 2688 6341
imp 6342 89
= 17 650
imp 4015 6344
= 796 854
imp 6346 89
all 6347
imp 6348 89
+ 2541 117
= 6350 821
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6349 6355
imp 6356 89
imp 2688 6357
imp 6358 89
imp 6345 6359
imp 6360 89
imp 3100 1978
all 6362
all 6363
= 693 3106
imp 6365 89
all 6366
imp 6367 89
+ 3111 132
= 17 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6368 6374
imp 6375 89
imp 6376 89
imp 6364 6377
imp 6378 89
imp 6379 89
imp 354 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 1142 1978
all 6389
all 6390
imp 6391 1177
imp 6392 89
imp 6393 89
imp 354 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 6063
imp 6388 6403
imp 6361 6404
imp 6343 6405
all 6406
all 6407
imp 2887 5432
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 2910
imp 2910 6413
imp 6415 89
imp 6414 6416
imp 6417 89
all 6418
imp 6419 89
imp 2856 6420
imp 6421 89
= 854 0
imp 6423 1630
= 796 1598
imp 6425 89
all 6426
imp 6427 89
+ 1601 117
= 6429 132
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6428 6434
imp 6435 89
imp 2856 6436
imp 6437 89
imp 6424 6438
imp 6439 89
imp 1647 2508
all 6441
all 6442
imp 6443 1682
imp 6444 89
imp 6445 89
imp 354 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
+ 117 4066
+ 17 3274
= 6455 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 4058 6463
imp 6454 6464
imp 6440 6465
imp 6422 6466
all 6467
all 6468
all 6469
imp 4422 1619
imp 1619 4422
imp 6472 89
imp 6471 6473
imp 6474 89
all 6475
imp 6476 89
imp 1566 6477
imp 6478 89
imp 4089 5056
imp 4353 6480
imp 1643 6481
imp 6479 6482
all 6483
all 6484
all 6485
all 6486
imp 1597 4441
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 1619
imp 1619 6492
imp 6494 89
imp 6493 6495
imp 6496 89
all 6497
imp 6498 89
imp 1566 6499
imp 6500 89
imp 1707 5072
imp 1693 6502
imp 1643 6503
imp 6501 6504
all 6505
all 6506
all 6507
all 6508
all 6509
spec 1728 650 2325
spec 6510 643 6511
spec 6487 374 6512
spec 6470 132 6513
spec 6408 117 6514
spec 6321 17 6515
spec 6233 1 6516
mp 6199 6517 2325
mp 6198 6518 2325
mp 6183 6519 2325
mp 5885 6520 2325
mp 6159 6169 6521
mp 6122 6152 6522
mp 6114 6523 2325
mp 6086 6106 6524
mp 6009 6078 6525
imp 358 5871
all 6527
all 6528
imp 6529 1099
imp 6530 89
imp 6531 89
imp 354 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 358 1583
all 6541
all 6542
imp 6543 1099
imp 6544 89
imp 6545 89
imp 354 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 1111
spec 1113 643 2325
spec 6555 1 6556
imp 642 1583
all 6558
all 6559
imp 6560 5187
imp 6561 89
imp 6562 89
imp 354 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
subst 6571 117 0 2325 2325
mp 6540 6557 6572
= 1600 2105
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
spec 1066 650 2325
spec 6580 1 6581
subst 2144 1 51 6573 6582
mp 6001 6526 6583
mp 5993 2325 6584
intro 6585
refl 0
law 6587
subst 196 0 117 2325 6588
mp 5983 6586 6589
intro 6590
mp 5970 5982 6591
mp 503 5968 6592
mp 6195 2325 2325
intro 6594
intro 6595
mp 6197 2325 6596
intro 6597
dne 6598
mp 5905 6599 5967
mp 5901 2325 2325
intro 6601
intro 6602
mp 6193 6600 6603
intro 6604
dne 6605
mp 5901 6593 6606
* 854 338
= 174 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 1583
all 6613
all 6614
* 650 338
s 6616
* 6617 5
s 6618
= 796 6619
imp 6620 89
all 6621
imp 6622 89
* 1 6619
+ 6624 117
= 17 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 6623 6630
imp 6631 89
imp 6632 89
imp 6615 6633
imp 6634 89
imp 6635 89
imp 354 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 1610
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
= 1310 5216
imp 6650 89
all 6651
imp 6652 89
imp 6649 6653
imp 6653 6649
imp 6655 89
imp 6654 6656
mp 5959 2325 2325
intro 6658
intro 6659
mp 5961 2325 6660
intro 6661
dne 6662
spec 5958 5200 6663
mp 6654 2325 2325
intro 6665
intro 6666
mp 6657 6664 6667
intro 6668
dne 6669
imp 1888 1083
all 6671
all 6672
= 796 1897
imp 6674 89
all 6675
imp 6676 89
+ 1902 117
= 17 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6677 6683
imp 6684 89
imp 6685 89
imp 6673 6686
imp 6687 89
imp 6688 89
imp 354 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 1610
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 6649
imp 6649 6702
imp 6704 89
imp 6703 6705
= 693 2069
imp 6707 89
all 6708
imp 6709 89
+ 2074 132
= 17 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6710 6716
imp 6717 89
imp 6718 89
imp 2065 6719
imp 6720 89
imp 6721 89
imp 354 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 919 5944
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
* 1598 643
= 174 6736
imp 6737 89
all 6738
imp 6739 89
imp 6740 2570
all 6741
all 6742
* 821 132
s 6744
* 6745 5
s 6746
= 796 6747
imp 6748 89
all 6749
imp 6750 89
* 1 6747
+ 6752 117
= 17 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6751 6758
imp 6759 89
imp 6760 89
imp 6743 6761
imp 6762 89
imp 6763 89
imp 354 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 5944
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6735 6777
imp 6777 6735
imp 6779 89
imp 6778 6780
imp 6781 89
imp 6730 6782
imp 6305 5134
imp 6784 89
imp 6785 89
imp 354 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 919 2004
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
* 2347 643
= 174 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 1978
all 6805
all 6806
* 854 132
s 6808
* 6809 5
s 6810
= 796 6811
imp 6812 89
all 6813
imp 6814 89
* 1 6811
+ 6816 117
= 17 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6815 6822
imp 6823 89
imp 6824 89
imp 6807 6825
imp 6826 89
imp 6827 89
imp 354 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 2004
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6799 6841
imp 6841 6799
imp 6843 89
imp 6842 6844
imp 6845 89
imp 6794 6846
all 6847
imp 6391 1500
imp 6849 89
imp 6850 89
imp 354 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 919 6243
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 1778 2508
all 6865
all 6866
imp 6867 1799
imp 6868 89
imp 6869 89
imp 354 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 6243
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6864 6883
imp 6883 6864
imp 6885 89
imp 6884 6886
imp 6887 89
imp 6859 6888
all 6889
all 6890
imp 919 6329
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 1810 6329
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6896 6901
imp 6901 6896
imp 6903 89
imp 6902 6904
imp 6905 89
imp 1511 6906
all 6907
all 6908
all 6909
spec 1849 650 2325
spec 6910 643 6911
spec 6891 117 6912
spec 6848 1 6913
spec 6783 338 6914
mp 5885 6915 2325
mp 6703 2325 2325
intro 6917
intro 6918
mp 6706 6916 6919
intro 6920
dne 6921
+ 1924 5984
= 6923 5986
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 1922 6931
imp 6932 89
* 1 1
spec 6700 6934 2325
spec 1922 1 2325
mp 1922 2325 6936
+ 1892 5984
= 6938 5986
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
+ 1892 2541
= 6923 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
* 132 132
+ 6954 1601
= 2113 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
+ 6954 1599
= 6963 2105
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
= 2113 2105
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6970 6977
imp 6962 6978
+ 6954 4005
= 6980 4007
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
= 6980 6028
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6035 6994
imp 6987 6995
all 6996
spec 6074 6934 6075
spec 6997 483 6998
spec 6979 51 6999
+ 132 1601
= 2129 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
+ 151 1601
= 2113 7009
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 2144 7016
imp 7008 7017
+ 374 2906
= 4006 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
+ 1522 4005
* 374 17
+ 7028 2906
= 7027 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 6035 7036
imp 7026 7037
all 7038
+ 1239 1993
+ 151 1995
= 7040 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 6063 7048
imp 4044 7049
all 7050
all 7051
+ 374 4066
+ 132 3274
= 7053 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
+ 1239 4066
+ 151 3274
= 7062 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 6463 7070
imp 7061 7071
all 7072
all 7073
all 7074
spec 1342 650 2325
spec 7075 1 7076
spec 7052 5 7077
spec 7039 1 7078
spec 7018 5 7079
mp 6086 7080 6524
mp 6086 7081 6524
mp 6953 7000 7082
mp 6945 7083 2325
mp 6930 6937 7084
intro 7085
mp 6933 6935 7086
intro 7087
mp 6702 6922 7088
mp 6649 6670 7089
subst 5953 5200 5218 5723 7090
mp 5897 6607 7091
mp 5893 2325 7092
intro 7093
gen 7094
mp 5887 5892 7095
intro 7096
dne 7097
intro 7098
intro 7099
intro 7100
intro 7101
intro 7102
intro 7103
gen 7104
gen 7105
gen 7106
gen 7107
gen 7108
gen 7109
gen 7110
mp 1957 5855 7111
intro 7112
imp 1854 1083
all 7114
all 7115
imp 7116 1872
imp 7117 89
imp 7118 89
imp 354 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
* 117 132
s 7128
+ 7129 1
= 7130 1897
imp 7131 89
all 7132
imp 7133 89
+ 1902 7128
= 17 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7134 7140
imp 7141 89
imp 7142 89
imp 6673 7143
imp 7144 89
imp 7145 89
imp 354 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7127 7154
spec 961 1 2325
spec 960 51 7156
spec 7155 1 7157
spec 1883 1 2325
mp 1883 7158 7159
gen 7160
mp 1923 7113 7161
intro 7162
spec 56 1 2325
= 7130 1858
imp 7165 89
all 7166
imp 7167 89
+ 1863 7128
= 17 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7168 7174
imp 7175 89
imp 7176 89
imp 7116 7177
imp 7178 89
imp 7179 89
imp 354 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 1110 7188
spec 960 0 7156
spec 7189 51 7190
spec 409 1 2325
mp 409 7191 7192
subst 7127 55 1 7164 7193
gen 7194
mp 1884 7163 7195
intro 7196
* 854 650
= 174 7198
imp 7199 89
all 7200
imp 7201 89
imp 7202 1663
all 7203
all 7204
* 650 374
s 7206
* 7207 5
s 7208
= 796 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 117
= 17 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
imp 7222 89
imp 7205 7223
imp 7224 89
imp 7225 89
imp 354 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 1942
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
spec 7237 1 2325
imp 1188 7234
imp 6740 5871
all 7242
all 7243
imp 7244 6761
imp 7245 89
imp 7246 89
imp 354 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 1230 7255
all 7256
imp 1647 1216
all 7258
all 7259
imp 7260 2448
imp 7261 89
imp 7262 89
imp 354 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 2062 1663
all 7272
all 7273
imp 7274 4523
imp 7275 89
imp 7276 89
imp 354 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 6804 1583
all 7286
all 7287
imp 7288 6825
imp 7289 89
imp 7290 89
imp 354 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 919 7299
all 7300
all 7301
imp 7285 7302
imp 814 5871
all 7304
all 7305
imp 7306 908
imp 7307 89
imp 7308 89
imp 354 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 1778 2570
all 7318
all 7319
imp 7320 1799
imp 7321 89
imp 7322 89
imp 354 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 919 7331
all 7332
all 7333
imp 7317 7334
all 7335
spec 1816 132 2325
spec 7336 117 7337
spec 7303 17 7338
mp 7271 7339 2325
spec 7257 5 7340
spec 7241 1 7341
mp 919 7342 2325
mp 1810 2325 7343
mp 1828 7344 2325
intro 7345
mp 1836 7240 7346
intro 7347
intro 7348
mp 1828 2325 2325
intro 7350
intro 7351
mp 1830 2325 7352
intro 7353
dne 7354
mp 1828 7349 7355
intro 7356
mp 919 2325 2325
intro 7358
intro 7359
mp 1830 2325 7360
intro 7361
dne 7362
mp 919 7357 7363
intro 7364
mp 1831 7365 2325
mp 7239 2325 7366
intro 7367
gen 7368
mp 1833 2325 7369
intro 7370
dne 7371
intro 7372
mp 1840 2325 7373
imp 1188 1942
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 1188 89
all 7380
imp 1230 89
all 7382
imp 7383 89
spec 966 17 2325
spec 7384 5 7385
imp 7260 5108
imp 7387 89
imp 7388 89
imp 354 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 6001 89
imp 7397 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
spec 7401 1 2325
mp 1188 2325 2325
= 693 7209
imp 7406 89
all 7407
imp 7408 89
+ 7214 132
= 17 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7409 7415
imp 7416 89
imp 7417 89
imp 7205 7418
imp 7419 89
imp 7420 89
imp 354 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
* 1598 821
= 174 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 5871
all 7435
all 7436
s 1774
* 7438 5
s 7439
= 2066 7440
imp 7441 89
all 7442
imp 7443 89
* 1 7440
+ 7445 374
= 17 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7444 7451
imp 7452 89
imp 7453 89
imp 7437 7454
imp 7455 89
imp 7456 89
imp 354 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
= 796 7440
imp 7466 89
all 7467
imp 7468 89
+ 7445 117
= 17 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 7469 7475
imp 7476 89
imp 7477 89
imp 7437 7478
imp 7479 89
imp 7480 89
imp 354 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 1538
imp 7465 7490
* 2347 854
= 174 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 1583
all 7497
all 7498
s 7198
* 7500 5
s 7501
= 693 7502
imp 7503 89
all 7504
imp 7505 89
* 1 7502
+ 7507 132
= 17 7508
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 7506 7513
imp 7514 89
imp 7515 89
imp 7499 7516
imp 7517 89
imp 7518 89
imp 354 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
= 796 7502
imp 7528 89
all 7529
imp 7530 89
+ 7507 117
= 17 7532
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 7531 7537
imp 7538 89
imp 7539 89
imp 7499 7540
imp 7541 89
imp 7542 89
imp 354 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 109
imp 7527 7552
all 7553
imp 2600 1177
imp 7555 89
imp 7556 89
imp 354 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 109
imp 2611 7566
all 7567
all 7568
spec 1516 374 2325
spec 7569 151 7570
spec 7554 5 7571
spec 7491 1 7572
mp 7429 7573 2325
imp 7397 7489
imp 2176 7299
all 7576
imp 7274 2586
imp 7578 89
imp 7579 89
imp 354 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 2026 5871
all 7589
all 7590
imp 7591 4631
imp 7592 89
imp 7593 89
imp 354 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
* 1567 643
= 174 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 2570
all 7608
all 7609
* 1598 132
s 7611
* 7612 5
s 7613
= 796 7614
imp 7615 89
all 7616
imp 7617 89
* 1 7614
+ 7619 117
= 17 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7618 7625
imp 7626 89
imp 7627 89
imp 7610 7628
imp 7629 89
imp 7630 89
imp 354 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 919 7639
all 7640
all 7641
imp 7602 7642
imp 1778 1978
all 7644
all 7645
imp 7646 1799
imp 7647 89
imp 7648 89
imp 354 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 919 7657
all 7658
all 7659
imp 1597 7660
all 7661
spec 1816 374 2325
spec 7662 132 7663
spec 7643 117 7664
mp 7588 7665 2325
spec 7577 17 7666
spec 7575 1 7667
mp 1188 7668 2325
mp 7234 7574 7669
subst 6001 5 1 7670 2325
mp 1941 7405 7671
intro 7672
mp 7376 7404 7673
intro 7674
mp 7403 2325 7675
intro 7676
gen 7677
mp 7381 7386 7678
intro 7679
dne 7680
intro 7681
mp 1835 2325 7352
intro 7683
dne 7684
mp 1828 7682 7685
intro 7686
mp 1810 2325 2325
intro 7688
intro 7689
mp 1835 2325 7690
intro 7691
dne 7692
mp 1810 7687 7693
intro 7694
mp 1836 7695 2325
mp 7379 2325 7696
intro 7697
gen 7698
mp 1838 2325 7699
intro 7700
dne 7701
intro 7702
mp 1841 7374 7703
intro 7704
intro 7705
gen 7706
gen 7707
gen 7708
gen 7709
gen 7710
mp 1850 7197 7711
intro 7712
* 821 920
= 174 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 1216
all 7719
all 7720
* 643 692
s 7722
* 7723 5
s 7724
= 796 7725
imp 7726 89
all 7727
imp 7728 89
* 1 7725
+ 7730 117
= 17 7731
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 7729 7736
imp 7737 89
imp 7738 89
imp 7721 7739
imp 7740 89
imp 7741 89
imp 354 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 1138 7750
all 7751
imp 1812 7752
all 7753
* 650 0
= 174 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 1158
all 7760
all 7761
* 374 0
s 7763
* 7764 5
s 7765
= 796 7766
imp 7767 89
all 7768
imp 7769 89
* 1 7766
+ 7771 117
= 17 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 7770 7777
imp 7778 89
imp 7779 89
imp 7762 7780
imp 7781 89
imp 7782 89
imp 354 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 1110 7791
all 7792
ind 1812
* 821 0
= 174 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 1216
all 7800
all 7801
* 643 0
s 7803
* 7804 5
s 7805
= 796 7806
imp 7807 89
all 7808
imp 7809 89
* 1 7806
+ 7811 117
= 17 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 7810 7817
imp 7818 89
imp 7819 89
imp 7802 7820
imp 7821 89
imp 7822 89
imp 354 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
= 1 5
imp 358 904
all 7833
all 7834
imp 7835 1099
imp 7836 89
imp 7837 89
imp 354 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 1111
spec 1113 5 2325
spec 7847 1 7848
mp 1110 7849 2325
refl 1
law 7851
subst 7832 1 51 7850 7852
imp 642 1216
all 7854
all 7855
= 339 5173
imp 7857 89
all 7858
imp 7859 89
+ 5178 51
= 17 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7860 7866
imp 7867 89
imp 7868 89
imp 7856 7869
imp 7870 89
imp 7871 89
imp 354 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
* 17 0
* 117 0
= 1 7882
mul0 17
law 7884
refl 7881
law 7886
subst 7883 7881 0 7885 7887
spec 409 117 2325
subst 7880 0 7881 7888 7889
subst 7831 51 1 7853 7890
intro 7891
gen 7892
mp 7793 7794 7893
= 174 2067
imp 7895 89
all 7896
imp 7897 89
imp 7898 1158
all 7899
all 7900
s 694
* 7902 5
s 7903
= 796 7904
imp 7905 89
all 7906
imp 7907 89
* 1 7904
+ 7909 117
= 17 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7908 7915
imp 7916 89
imp 7917 89
imp 7901 7918
imp 7919 89
imp 7920 89
imp 354 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
= 5 5683
imp 7930 89
imp 7397 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7929 7936
imp 924 1216
all 7938
all 7939
imp 7940 1127
imp 7941 89
imp 7942 89
imp 354 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
* 1 374
= 5 7952
imp 7953 89
imp 1707 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7951 7959
all 7960
spec 1199 17 2325
spec 7961 5 7962
spec 7937 1 7963
mp 1138 7964 2325
* 854 2067
= 174 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 1663
all 7971
all 7972
* 650 694
s 7974
* 7975 5
s 7976
= 693 7977
imp 7978 89
all 7979
imp 7980 89
* 1 7977
+ 7982 132
= 17 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 7981 7988
imp 7989 89
imp 7990 89
imp 7973 7991
imp 7992 89
imp 7993 89
imp 354 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
* 1598 2031
= 174 8003
imp 8004 89
all 8005
imp 8006 89
imp 8007 5871
all 8008
all 8009
s 7714
* 8011 5
s 8012
= 796 8013
imp 8014 89
all 8015
imp 8016 89
* 1 8013
+ 8018 117
= 17 8019
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 8017 8024
imp 8025 89
imp 8026 89
imp 8010 8027
imp 8028 89
imp 8029 89
imp 354 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
refl 5
law 8039
subst 311 5 1189 2325 8040
imp 642 5871
all 8042
all 8043
* 132 650
s 8045
+ 8046 1
= 8047 5173
imp 8048 89
all 8049
imp 8050 89
+ 5178 8045
= 17 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
imp 8059 89
imp 8044 8060
imp 8061 89
imp 8062 89
imp 354 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
+ 151 132
* 132 173
+ 1239 374
= 8074 1
+ 1292 132
* 374 248
= 1 8077
= 8077 1
+ 51 17
* 132 8080
+ 51 117
* 374 8082
= 8083 1
+ 132 1292
+ 374 1
+ 1 374
= 8086 8087
spec 15 132 2325
spec 8088 1292 8089
+ 5692 151
* 374 51
+ 8092 1239
= 8093 1
+ 132 151
+ 374 1239
= 8096 8086
= 970 7952
spec 66 132 2325
spec 8098 17 8099
refl 8095
law 8101
subst 8097 151 1292 8100 8102
+ 1 1239
= 8093 8104
spec 53 132 2325
refl 8091
law 8107
subst 8105 5692 132 8106 8108
subst 8094 8095 8085 8103 8109
* 374 236
+ 8092 970
= 8111 8112
* 643 8
+ 1308 1310
= 8114 8115
all 8116
spec 74 132 2325
spec 8117 51 8118
spec 8113 17 8119
subst 8084 8091 8085 8110 8120
subst 8084 8085 8076 8090 8121
= 8077 970
= 248 1
+ 17 51
+ 1 117
= 118 8126
spec 15 17 2325
spec 8127 51 8128
+ 117 51
= 1 8130
= 8130 1
+ 17 0
s 8133
+ 117 0
s 8135
= 8136 198
add0 17
law 8138
refl 8134
law 8140
subst 8137 8133 17 8139 8141
addS 17 0
law 8143
subst 8132 8134 173 8142 8144
refl 8125
law 8146
subst 8131 8125 173 8145 8147
subst 8124 8125 8080 8129 8148
refl 8073
law 8150
subst 8123 173 8080 8149 8151
subst 8079 8081 8076 8122 8152
subst 8078 8073 8076 8153 8151
= 8074 8087
refl 8072
law 8156
subst 8155 151 1292 8100 8157
subst 8075 8076 8073 8154 8158
+ 7430 1598
= 174 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 5871
all 8165
all 8166
s 1522
+ 8168 1
+ 1774 821
s 8170
* 8171 5
s 8172
= 8169 8173
imp 8174 89
all 8175
imp 8176 89
* 1 8173
+ 8178 1522
= 17 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8177 8184
imp 8185 89
imp 8186 89
imp 8167 8187
imp 8188 89
imp 8189 89
imp 354 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 7602 8198
+ 7492 643
= 174 8200
imp 8201 89
all 8202
imp 8203 89
imp 8204 1583
all 8205
all 8206
+ 7198 132
s 8208
* 8209 5
s 8210
= 1241 8211
imp 8212 89
all 8213
imp 8214 89
* 1 8211
+ 8216 1239
= 17 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8215 8222
imp 8223 89
imp 8224 89
imp 8207 8225
imp 8226 89
imp 8227 89
imp 354 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 1597 8236
all 8237
* 1567 1598
+ 8239 643
= 174 8240
imp 8241 89
all 8242
imp 8243 89
imp 8244 2570
all 8245
all 8246
+ 7430 132
s 8248
* 8249 5
s 8250
= 1241 8251
imp 8252 89
all 8253
imp 8254 89
* 1 8251
+ 8256 1239
= 17 8257
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 8255 8262
imp 8263 89
imp 8264 89
imp 8247 8265
imp 8266 89
imp 8267 89
imp 354 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 5934 8276
all 8277
all 8278
imp 7489 8279
imp 1235 1978
all 8281
all 8282
imp 8283 1259
imp 8284 89
imp 8285 89
imp 354 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 1992 8294
all 8295
all 8296
imp 1597 8297
all 8298
spec 1276 374 2325
spec 8299 151 8300
spec 8280 1 8301
spec 7575 1 2325
mp 1188 8303 2325
mp 7234 8302 8304
spec 8238 132 8305
spec 8199 117 8306
mp 7588 8307 2325
subst 8071 8072 8073 8159 8308
subst 8038 1189 5 8041 8309
intro 8310
mp 1190 2325 2325
intro 8312
intro 8313
mp 1192 2325 8314
intro 8315
dne 8316
mp 1190 8311 8317
intro 8318
intro 7405
intro 8320
mp 1192 2325 8321
intro 8322
dne 8323
mp 1188 8319 8324
intro 8325
mp 1193 8326 2325
mp 8002 2325 8327
intro 8328
gen 8329
mp 1195 7965 8330
intro 8331
dne 8332
intro 8333
gen 8334
intro 8335
gen 8336
mp 7754 7894 8337
intro 8338
gen 8339
gen 8340
gen 8341
mp 1817 7713 8342
intro 8343
= 1761 17
= 1943 1
= 153 1
= 153 292
= 8 51
imp 8349 89
all 8350
imp 8351 89
spec 219 1 2325
spec 218 51 8353
= 7 338
imp 8355 89
all 8356
imp 8357 89
spec 432 1 2325
spec 431 51 8359
* 5 117
s 8361
+ 8362 1
= 8363 5218
imp 8364 89
all 8365
imp 8366 89
+ 546 1
= 8368 1761
imp 8369 89
all 8370
imp 8371 89
imp 8372 1888
spec 1742 1 2325
spec 1741 338 8374
spec 8373 17 8375
= 7 5219
imp 8377 89
all 8378
imp 8379 89
* 5 338
* 1 17
= 5201 1
= 292 1189
spec 66 17 2325
spec 8384 1 8385
= 1 153
refl 70
law 8388
subst 8387 70 1761 2325 8389
subst 8346 70 8382 8386 8390
+ 5 5
= 1 1943
* 5226 5
= 5281 1
+ 340 340
= 5285 1
+ 5 340
= 5289 25
spec 56 5 2325
refl 8398
law 8401
subst 8399 340 5 8400 8402
+ 1 5284
= 5285 8404
refl 8396
law 8406
subst 8405 340 5 8400 8407
subst 8397 8398 8392 8403 8408
spec 5304 5 5311
subst 8395 8396 8392 8409 8410
= 1943 8382
refl 1761
law 8413
subst 8412 338 5226 5275 8414
subst 8346 8394 8392 8411 8415
subst 8393 1761 8392 8416 8414
* 5 5226
= 5227 1
* 5 51
+ 8420 8420
= 5231 1
+ 5 8420
= 5235 25
spec 53 5 2325
refl 8423
law 8426
subst 8424 8420 5 8425 8427
+ 1 5230
= 5231 8429
refl 8421
law 8431
subst 8430 8420 5 8425 8432
subst 8422 8423 8392 8428 8433
* 17 236
+ 5230 70
= 8435 8436
* 117 8
+ 153 292
= 8438 8439
all 8440
spec 74 5 2325
spec 8441 51 8442
spec 8437 51 8443
subst 8419 8421 8392 8434 8444
= 5201 70
refl 8381
law 8447
subst 8446 338 5226 5275 8448
subst 8383 8418 8392 8445 8449
subst 8383 8392 1761 8417 8450
subst 8383 1761 8382 8391 8451
s 5200
+ 8453 1
= 8454 5
imp 8455 89
all 8456
imp 8457 89
subst 5320 1943 5223 5318 5316
subst 5225 5223 1943 8459 5279
= 339 338
imp 8461 89
all 8462
imp 8463 89
= 236 338
imp 8465 89
all 8466
imp 8467 89
= 796 132
imp 8469 89
all 8470
imp 8471 89
= 339 5
imp 8473 89
all 8474
imp 8475 89
= 8454 1001
imp 8477 89
all 8478
imp 8479 89
imp 8476 8480
imp 8468 8481
imp 8472 8482
= 693 374
imp 8484 89
all 8485
imp 8486 89
= 1749 968
imp 8488 89
all 8489
imp 8490 89
imp 113 8491
imp 316 8492
imp 8487 8493
all 8494
= 2066 117
imp 8496 89
all 8497
imp 8498 89
s 7028
+ 8500 1
= 8501 153
imp 8502 89
all 8503
imp 8504 89
imp 113 8505
imp 316 8506
imp 8499 8507
all 8508
all 8509
spec 1759 5 2325
spec 8510 17 8511
spec 8495 338 8512
spec 8483 338 8513
mp 871 8514 2325
spec 246 51 2325
mp 8468 8515 8516
spec 97 338 2325
mp 8464 8517 8518
subst 8458 5201 1943 8460 8519
subst 8380 8381 8382 8452 8520
mp 8367 8376 8521
mp 8358 8360 8522
mp 8352 8354 8523
spec 5978 1 5979
spec 102 1 2325
mp 102 8525 8526
= 0 1761
= 236 1943
imp 8529 89
all 8530
imp 8531 89
imp 240 5976
spec 194 0 2325
spec 8533 1761 8534
= 236 1761
imp 8536 89
all 8537
imp 8538 89
imp 240 8539
imp 8468 8540
spec 417 338 2325
spec 8541 5 8542
mp 8468 8543 8516
mp 316 8544 2325
mp 8532 8535 8545
= 7882 1
= 7882 292
subst 7832 1 0 2325 7852
subst 8548 0 1 8549 7887
subst 8547 70 1761 2325 8550
subst 5975 7881 1761 8551 7888
mp 8528 8546 8552
intro 8553
subst 196 0 1 2325 6588
mp 196 8554 8555
intro 8556
mp 5976 8527 8557
mp 240 8524 8558
subst 8348 1 51 8559 8389
subst 8347 5230 17 5238 8560
subst 8346 70 17 8561 8390
mp 8345 2325 8562
intro 8563
gen 8564
mp 1764 2325 8565
intro 8566
dne 8567
intro 8568
intro 8569
intro 8570
intro 8571
gen 8572
gen 8573
mp 1773 8344 8574
intro 8575
* 692 17
+ 8577 1
= 8578 153
imp 8579 89
all 8580
imp 8581 89
= 1749 8577
imp 8583 89
all 8584
imp 8585 89
* 694 117
= 1241 8587
imp 8588 89
all 8589
imp 8590 89
+ 8587 1
= 8592 5
imp 8593 89
all 8594
imp 8595 89
= 1241 5
imp 8597 89
all 8598
imp 8599 89
imp 8596 8600
imp 8591 8601
+ 1783 1
= 8603 17
imp 8604 89
all 8605
imp 8606 89
= 8603 5
imp 8608 89
all 8609
imp 8610 89
imp 113 8611
imp 8607 8612
all 8613
spec 130 1730 2325
spec 8614 5172 8615
spec 8602 70 8616
+ 151 51
+ 8618 1
= 8619 8577
imp 8620 89
all 8621
imp 8622 89
= 1749 8618
imp 8624 89
all 8625
imp 8626 89
+ 1239 51
= 1241 8628
imp 8629 89
all 8630
imp 8631 89
+ 8628 1
= 8633 5
imp 8634 89
all 8635
imp 8636 89
imp 8637 8600
imp 8632 8638
+ 153 51
spec 8614 8640 8615
spec 8639 5172 8641
= 1730 8640
= 1748 1
imp 8644 8600
spec 115 1730 2325
spec 8645 8640 8646
+ 51 8361
= 1 8618
= 8618 1
+ 8361 51
+ 1292 1
+ 1 1292
= 8652 8653
spec 15 8361 2325
spec 8654 51 8655
+ 1 51
= 8618 8657
= 1003 5683
spec 66 117 2325
spec 8659 5 8660
refl 8640
law 8662
subst 8658 153 8361 8661 8663
subst 8650 8651 8648 8656 8664
subst 8649 8640 8648 8665 8663
+ 1292 51
= 1 8667
= 8667 1
+ 8361 0
s 8670
+ 1292 0
s 8672
= 8673 198
add0 8361
law 8675
refl 8671
law 8677
subst 8674 8670 8361 8676 8678
addS 8361 0
law 8680
subst 8669 8671 8362 8679 8681
refl 8651
law 8683
subst 8668 8651 8362 8682 8684
= 1748 198
refl 1730
law 8687
subst 8686 153 8361 8661 8688
subst 8644 8362 8651 8685 8689
subst 8644 8651 8648 8656 8690
subst 8644 8648 8640 8666 8691
mp 8643 8647 8692
mp 8627 8642 8693
+ 151 17
+ 8695 1
= 8696 8577
imp 8697 89
all 8698
imp 8699 89
= 8619 8695
imp 8701 89
all 8702
imp 8703 89
+ 1239 117
= 8633 8705
imp 8706 89
all 8707
imp 8708 89
+ 8705 1
= 8710 5
imp 8711 89
all 8712
imp 8713 89
imp 8714 8637
imp 8709 8715
+ 1782 51
+ 8717 1
= 8718 17
imp 8719 89
all 8720
imp 8721 89
= 8718 5
imp 8723 89
all 8724
imp 8725 89
imp 113 8726
imp 8722 8727
all 8728
+ 153 5
spec 130 8640 2325
spec 8729 8730 8731
spec 8716 5172 8732
= 152 151
imp 8734 89
all 8735
imp 8736 89
+ 1239 1
= 8738 1239
imp 8739 89
all 8740
imp 8741 89
+ 1239 5
= 8633 8743
imp 8744 89
all 8745
imp 8746 89
imp 240 8747
imp 8742 8748
+ 1782 1
= 8750 1782
imp 8751 89
all 8752
imp 8753 89
+ 1782 17
+ 8755 1
+ 1782 5
= 8756 8757
imp 8758 89
all 8759
imp 8760 89
imp 113 8761
imp 8754 8762
all 8763
+ 7206 1
= 8765 117
imp 8766 89
all 8767
imp 8768 89
+ 7206 17
+ 8770 1
= 8771 140
imp 8772 89
all 8773
imp 8774 89
imp 113 8775
imp 8769 8776
all 8777
all 8778
spec 149 153 2325
spec 8779 153 8780
spec 8764 51 8781
spec 8749 5 8782
spec 97 153 2325
mp 8737 8783 8784
mp 316 8785 2325
mp 8704 8733 8786
= 8730 5172
= 8695 1
imp 8789 8714
spec 115 8730 2325
spec 8790 5172 8791
+ 5 8361
= 1 8577
= 8577 1
* 8082 5
+ 51 132
* 8797 17
= 8798 1
+ 340 153
+ 5284 151
= 8801 1
+ 5 153
+ 17 151
= 8804 25
refl 8803
law 8806
subst 8805 153 8361 8661 8807
+ 1 151
= 8801 8809
refl 8800
law 8811
subst 8810 340 5 8400 8812
subst 8802 8803 8793 8808 8813
* 8797 1
+ 55 1003
= 8815 8816
spec 5309 117 5310
spec 8817 5 8818
subst 8799 8800 8793 8814 8819
= 8577 8382
= 692 1
+ 1 132
= 133 8823
spec 15 117 2325
spec 8824 51 8825
+ 132 51
= 1 8827
= 8827 1
+ 132 0
s 8830
= 8831 198
add0 117
law 8833
refl 8136
law 8835
subst 8832 8135 117 8834 8836
addS 117 0
law 8838
subst 8829 8136 248 8837 8839
refl 8130
law 8841
subst 8828 8130 248 8840 8842
subst 8822 8130 8082 8826 8843
refl 5172
law 8845
subst 8821 248 8082 8844 8846
subst 8795 8796 8793 8820 8847
subst 8794 5172 8793 8848 8846
+ 8361 5
spec 8654 5 8655
= 8695 42
refl 8730
law 8853
subst 8852 153 8361 8661 8854
subst 8789 8850 8793 8851 8855
subst 8789 8793 5172 8849 8856
mp 8788 8792 8857
mp 8700 8787 8858
mp 8623 8694 8859
mp 8586 8617 8860
= 2066 132
imp 8862 89
all 8863
imp 8864 89
= 8592 1001
imp 8866 89
all 8867
imp 8868 89
imp 126 8869
imp 8865 8870
= 2030 374
imp 8872 89
all 8873
imp 8874 89
* 920 17
+ 8876 1
= 8877 968
imp 8878 89
all 8879
imp 8880 89
imp 113 8881
imp 8875 8882
all 8883
= 2754 117
imp 8885 89
all 8886
imp 8887 89
* 2067 17
+ 8889 1
= 8890 153
imp 8891 89
all 8892
imp 8893 89
imp 113 8894
imp 8888 8895
all 8896
all 8897
spec 162 248 2325
spec 8898 17 8899
spec 8884 5 8900
spec 8871 1 8901
mp 1747 8902 2325
mp 113 8903 2325
mp 8582 8861 8904
intro 8905
intro 8906
intro 8907
gen 8908
gen 8909
gen 8910
gen 8911
mp 1760 8576 8912
intro 8913
imp 518 89
imp 452 270
spec 690 5 2325
spec 8916 17 8917
= 1731 153
imp 8919 89
all 8920
imp 8921 89
spec 186 70 2325
= 271 153
imp 8924 89
all 8925
imp 8926 89
= 1749 492
imp 8928 89
all 8929
imp 8930 89
= 1030 5
imp 8932 89
all 8933
imp 8934 89
= 1749 5
imp 8936 89
all 8937
imp 8938 89
imp 8935 8939
imp 8931 8940
= 1241 17
imp 8942 89
all 8943
imp 8944 89
imp 113 8600
imp 8945 8946
all 8947
spec 130 541 2325
spec 8948 59 8949
spec 8941 70 8950
mp 1735 8951 2325
= 118 132
imp 8953 89
all 8954
imp 8955 89
= 1030 1001
imp 8957 89
all 8958
imp 8959 89
imp 113 8960
imp 8956 8961
= 133 374
imp 8963 89
all 8964
imp 8965 89
= 152 968
imp 8967 89
all 8968
imp 8969 89
imp 113 8970
imp 8966 8971
all 8972
= 8086 117
imp 8974 89
all 8975
imp 8976 89
+ 7028 1
= 8978 153
imp 8979 89
all 8980
imp 8981 89
imp 113 8982
imp 8977 8983
all 8984
all 8985
spec 162 5 2325
spec 8986 17 8987
spec 8973 1 8988
spec 8962 1 8989
mp 518 8990 2325
spec 97 1 2325
mp 97 8991 8992
mp 8927 8952 8993
mp 8922 8923 8994
intro 8995
mp 8915 8918 8996
intro 8997
gen 8998
gen 8999
gen 9000
mp 1743 8914 9001
intro 9002
imp 6184 196
+ 1308 1
= 9005 374
imp 9006 89
imp 5909 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 5905 9012
imp 9013 89
imp 9004 9014
imp 9015 89
imp 9016 89
all 9017
= 271 643
imp 9019 89
imp 270 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 316 9025
imp 9026 89
imp 1047 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
spec 1055 117 2325
spec 9032 132 9033
imp 7299 1610
imp 9035 89
imp 9036 89
all 9037
imp 7639 5944
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 2923 1583
all 9044
all 9045
= 796 2930
imp 9047 89
all 9048
imp 9049 89
+ 2935 117
= 17 9051
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 9050 9056
imp 9057 89
imp 9058 89
imp 9046 9059
imp 9060 89
imp 9061 89
imp 354 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 1610
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 1445 1978
all 9076
all 9077
imp 9078 1466
imp 9079 89
imp 9080 89
imp 354 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 2004
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
all 9094
imp 5949 9095
imp 1477 6243
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
all 9101
imp 6799 9102
all 9103
spec 1486 650 2325
spec 9104 643 9105
spec 9096 374 9106
= 1310 643
imp 9108 89
all 9109
imp 9110 89
imp 9075 9111
imp 9111 9075
imp 9113 89
imp 9112 9114
spec 5958 374 6663
mp 9113 2325 2325
intro 9117
intro 9118
mp 9115 9116 9119
intro 9120
dne 9121
spec 92 374 2325
mp 9111 9122 9123
mp 9075 9107 9124
spec 9043 1 9125
= 2095 7001
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
+ 643 4005
= 9134 6028
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
+ 8092 2906
= 5935 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
+ 854 6800
= 174 9150
imp 9151 89
all 9152
imp 9153 89
imp 9154 1583
all 9155
all 9156
+ 650 6808
s 9158
* 9159 5
s 9160
= 1241 9161
imp 9162 89
all 9163
imp 9164 89
* 1 9161
+ 9166 1239
= 17 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9165 9172
imp 9173 89
imp 9174 89
imp 9157 9175
imp 9176 89
imp 9177 89
imp 354 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
= 2030 9161
imp 9187 89
all 9188
imp 9189 89
+ 9166 643
= 17 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9190 9196
imp 9197 89
imp 9198 89
imp 9157 9199
imp 9200 89
imp 9201 89
imp 354 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
* 1567 650
+ 1598 9211
= 174 9212
imp 9213 89
all 9214
imp 9215 89
imp 9216 2570
all 9217
all 9218
* 1598 374
+ 821 9220
s 9221
* 9222 5
s 9223
= 2754 9224
imp 9225 89
all 9226
imp 9227 89
* 1 9224
+ 9229 650
= 17 9230
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 9228 9235
imp 9236 89
imp 9237 89
imp 9219 9238
imp 9239 89
imp 9240 89
imp 354 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
= 796 9224
imp 9250 89
all 9251
imp 9252 89
+ 9229 117
= 17 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 9253 9259
imp 9260 89
imp 9261 89
imp 9219 9262
imp 9263 89
imp 9264 89
imp 354 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
= 132 1
imp 9273 9274
imp 9249 9275
* 2460 821
+ 2347 9277
= 174 9278
imp 9279 89
all 9280
imp 9281 89
imp 9282 1978
all 9283
all 9284
s 9150
* 9286 5
s 9287
= 693 9288
imp 9289 89
all 9290
imp 9291 89
* 1 9288
+ 9293 132
= 17 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 9292 9299
imp 9300 89
imp 9301 89
imp 9285 9302
imp 9303 89
imp 9304 89
imp 354 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
= 796 9288
imp 9314 89
all 9315
imp 9316 89
+ 9293 117
= 17 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 9317 9323
imp 9324 89
imp 9325 89
imp 9285 9326
imp 9327 89
imp 9328 89
imp 354 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 109
imp 9313 9338
all 9339
imp 4047 1500
imp 9341 89
imp 9342 89
imp 354 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 4058 109
imp 9351 9352
all 9353
all 9354
+ 132 1308
spec 1516 650 2325
spec 9355 9356 9357
spec 9340 117 9358
spec 9276 70 9359
imp 642 2570
all 9361
all 9362
= 2754 5173
imp 9364 89
all 9365
imp 9366 89
+ 5178 650
= 17 9368
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 9367 9373
imp 9374 89
imp 9375 89
imp 9363 9376
imp 9377 89
imp 9378 89
imp 354 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
= 643 1
+ 1308 132
* 650 17
+ 9390 374
= 9391 1
+ 1068 132
+ 374 9390
= 1 9394
= 9394 1
+ 132 1068
spec 8088 1068 8089
= 9394 8086
* 1 650
= 1820 9400
spec 66 643 2325
spec 9401 5 9402
refl 9356
law 9404
subst 9399 1308 1068 9403 9405
subst 9396 9397 9393 9398 9406
subst 9395 9356 9393 9407 9405
= 9391 8087
refl 9389
law 9410
subst 9409 1308 1068 9403 9411
subst 9392 9393 9356 9408 9412
= 1 9391
imp 6200 310
+ 9390 1
= 9416 643
imp 9417 89
imp 3972 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 1961 9423
imp 9424 89
imp 9415 9425
imp 9426 89
imp 3966 285
* 821 117
+ 9429 1
= 9430 650
imp 9431 89
imp 4020 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 2491 9437
imp 9438 89
imp 9428 9439
imp 9440 89
imp 3984 9417
imp 9441 9442
imp 4015 310
= 7 1598
imp 9445 89
all 9446
imp 9447 89
* 854 17
+ 9449 1
= 9450 821
imp 9451 89
imp 9448 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 2688 9457
imp 9458 89
imp 9444 9459
imp 9460 89
imp 4015 3987
= 4021 821
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 4020 9467
imp 9468 89
imp 2688 9469
imp 9470 89
imp 9462 9471
imp 9472 89
+ 1708 1
= 9474 650
imp 9473 9475
imp 9461 9476
all 9477
= 1030 854
imp 9479 89
imp 1029 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 291 9485
imp 9486 89
imp 1025 9487
imp 9488 89
= 1 821
imp 285 9490
= 293 854
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 270 9496
imp 9497 89
imp 291 9498
imp 9499 89
imp 9491 9500
imp 9501 89
= 271 821
imp 9502 9503
imp 9489 9504
all 9505
all 9506
spec 1561 374 2325
spec 9507 643 9508
spec 9478 5 9509
spec 9443 132 9510
mp 9427 9511 2325
mp 6218 9512 2325
subst 9414 9389 374 9513 9411
subst 9388 9389 9356 9413 9514
subst 9387 374 9356 9515 2325
mp 9210 9360 9516
= 174 9211
imp 9518 89
all 9519
imp 9520 89
imp 9521 2570
all 9522
all 9523
s 9220
* 9525 5
s 9526
= 796 9527
imp 9528 89
all 9529
imp 9530 89
* 1 9527
+ 9532 117
= 17 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9531 9538
imp 9539 89
imp 9540 89
imp 9524 9541
imp 9542 89
imp 9543 89
imp 354 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
* 643 117
s 9553
+ 9554 1
= 9555 9224
imp 9556 89
all 9557
imp 9558 89
+ 9229 9553
= 17 9560
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 9559 9565
imp 9566 89
imp 9567 89
imp 9219 9568
imp 9569 89
imp 9570 89
imp 354 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9552 9579
+ 2347 643
= 174 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 1978
all 9586
all 9587
* 650 117
s 9589
+ 9590 1
+ 854 132
s 9592
* 9593 5
s 9594
= 9591 9595
imp 9596 89
all 9597
imp 9598 89
* 1 9595
+ 9600 9589
= 17 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9599 9606
imp 9607 89
imp 9608 89
imp 9588 9609
imp 9610 89
imp 9611 89
imp 354 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 1992 9620
all 9621
+ 1567 643
= 174 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 2508
all 9628
all 9629
+ 1598 132
s 9631
* 9632 5
s 9633
= 1241 9634
imp 9635 89
all 9636
imp 9637 89
* 1 9634
+ 9639 1239
= 17 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 9638 9645
imp 9646 89
imp 9647 89
imp 9630 9648
imp 9649 89
imp 9650 89
imp 354 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 2522 9659
all 9660
all 9661
imp 6316 9662
imp 1235 2705
all 9664
all 9665
imp 9666 1259
imp 9667 89
imp 9668 89
imp 354 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 2719 9677
all 9678
all 9679
imp 1992 9680
all 9681
spec 1276 650 2325
spec 9682 132 9683
spec 9663 17 9684
mp 2094 9685 2325
spec 9622 1308 9686
spec 9580 1 9687
mp 7299 9688 2325
mp 9186 9517 9689
subst 5199 117 70 9690 5727
= 6027 5936
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
+ 1294 4005
+ 5230 2906
= 9699 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9698 9707
+ 1292 1993
+ 1294 1995
= 9709 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 6054 9717
all 9718
+ 132 4066
+ 117 3274
= 9720 9721
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
+ 1292 4066
+ 1294 3274
= 9729 9730
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9728 9737
all 9738
all 9739
spec 1306 821 2325
spec 9740 1 9741
spec 9719 51 9742
spec 9708 17 9743
mp 1609 9744 2325
subst 9149 70 117 9691 9745
subst 9141 5230 17 5238 9746
intro 9747
mp 1609 2325 2325
intro 9749
intro 9750
mp 9035 2325 9751
intro 9752
dne 9753
mp 1609 9748 9754
intro 9755
mp 7299 2325 2325
intro 9757
intro 9758
mp 9035 2325 9759
intro 9760
dne 9761
mp 7299 9756 9762
intro 9763
mp 9036 9764 2325
mp 9133 2325 9765
intro 9766
gen 9767
mp 9038 9126 9768
intro 9769
dne 9770
mp 6114 2325 9771
intro 9772
gen 9773
mp 9018 9034 9774
intro 9775
dne 9776
intro 9777
intro 9778
intro 9779
intro 9780
gen 9781
gen 9782
gen 9783
gen 9784
gen 9785
gen 9786
gen 9787
mp 1729 9003 9788
intro 9789
imp 285 89
imp 5983 285
+ 1522 1
= 9793 374
imp 9794 89
imp 1531 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 503 9800
imp 9801 89
imp 9792 9802
imp 9803 89
imp 5983 5199
+ 1003 5
= 9806 374
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 1029 9811
imp 9812 89
imp 503 9813
imp 9814 89
imp 9805 9815
imp 9816 89
imp 9817 1034
imp 9804 9818
imp 503 9819
imp 1629 310
= 7 643
imp 9822 89
all 9823
imp 9824 89
= 8978 643
imp 9826 89
imp 9825 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 1566 9832
imp 9833 89
imp 9821 9834
imp 9835 89
= 1 374
imp 1629 9837
+ 970 5
= 9839 643
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 1531 9844
imp 9845 89
imp 1566 9846
imp 9847 89
imp 9838 9848
imp 9849 89
imp 9850 1536
imp 9836 9851
imp 1566 9852
all 9853
= 1030 650
imp 9855 89
imp 1029 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 291 9861
imp 9862 89
imp 1025 9863
imp 9864 89
imp 285 3967
= 293 650
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 270 9871
imp 9872 89
imp 291 9873
imp 9874 89
imp 9866 9875
imp 9876 89
imp 9877 9022
imp 9865 9878
imp 291 9879
all 9880
all 9881
spec 1555 117 2325
spec 9882 17 9883
spec 9854 5 9884
spec 9820 1 9885
= 0 17
imp 9887 89
= 2 117
imp 9889 89
all 9890
imp 9891 89
spec 5978 17 5979
spec 102 17 2325
mp 9892 9893 9894
subst 196 0 17 2325 6588
mp 285 2325 9896
intro 9897
mp 9888 9895 9898
mp 291 9886 9899
mp 1041 9900 2325
mp 304 9901 2325
mp 272 2325 2325
intro 9903
intro 9904
mp 274 9902 9905
intro 9906
dne 9907
mp 272 2325 9908
intro 9909
= 580 1
mp 287 2325 2325
intro 9912
intro 9913
mp 303 2325 9914
intro 9915
dne 9916
mp 285 9917 2325
spec 3 1 2325
= 580 13
= 492 1
* 0 5
spec 49 5 2325
= 492 8382
refl 69
law 9925
subst 9924 17 0 2325 9926
subst 9921 9922 0 9923 9927
refl 271
law 9929
subst 9920 69 0 9928 9930
subst 9911 2 1 9919 9931
subst 9911 1 117 9918 9932
mp 272 2325 9933
intro 9934
mp 9791 9910 9935
intro 9936
dne 9937
intro 9938
intro 9939
gen 9940
gen 9941
gen 9942
gen 9943
mp 1562 9790 9944
intro 9945
mp 1038 2325 2325
intro 9947
intro 9948
mp 1040 2325 9949
intro 9950
dne 9951
mp 291 9952 2325
= 174 132
imp 9954 89
all 9955
imp 9956 89
= 580 132
imp 9958 89
imp 9957 9959
imp 9960 89
+ 1003 17
= 9962 374
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 9957 9967
imp 9968 89
imp 1521 9964
imp 9970 89
+ 1449 1
= 9972 643
imp 9973 89
imp 9825 9974
imp 9975 89
= 117 1
= 5 17
imp 9978 89
imp 9977 9979
+ 1522 5
= 9981 374
imp 9982 89
imp 642 9983
imp 9984 89
= 796 643
imp 9986 89
all 9987
imp 9988 89
+ 1449 17
= 9990 643
imp 9991 89
imp 9989 9992
imp 9993 89
+ 968 1
= 9995 643
imp 9996 89
imp 9825 9997
imp 9998 89
= 132 5
imp 10000 1539
imp 10001 89
imp 9999 10002
imp 9994 10003
= 693 650
imp 10005 89
all 10006
imp 10007 89
+ 2208 117
= 10009 650
imp 10010 89
imp 10008 10011
imp 10012 89
= 9005 650
imp 10014 89
imp 5909 10015
imp 10016 89
imp 9977 89
imp 5210 10018
imp 10019 89
imp 10017 10020
imp 10013 10021
all 10022
= 796 821
imp 10024 89
all 10025
imp 10026 89
+ 1441 17
= 10028 821
imp 10029 89
imp 10027 10030
imp 10031 89
+ 1818 1
= 10033 821
imp 10034 89
imp 3972 10035
imp 10036 89
= 643 5
imp 10038 1539
imp 10039 89
imp 10037 10040
imp 10032 10041
all 10042
all 10043
+ 9429 17
= 10045 854
imp 10046 89
imp 6349 10047
imp 10048 89
= 9474 854
imp 10050 89
imp 4020 10051
imp 10052 89
imp 10053 1541
imp 10049 10054
all 10055
all 10056
all 10057
= 1523 1598
imp 10059 89
imp 1521 10060
imp 10061 89
= 1532 1598
imp 10063 89
imp 1531 10064
imp 10065 89
imp 10066 1541
imp 10062 10067
all 10068
all 10069
all 10070
all 10071
spec 1548 374 2325
spec 10072 132 10073
spec 10058 117 10074
spec 10044 5 10075
spec 10023 1 10076
spec 10004 17 10077
mp 9985 10078 2325
mp 9971 10079 2325
mp 9978 2325 2325
intro 10081
intro 10082
mp 9980 10080 10083
intro 10084
dne 10085
subst 9976 5 17 10086 2325
intro 10087
mp 1521 2325 2325
mp 9963 10089 2325
intro 10090
mp 9971 10088 10091
mp 1527 2325 10092
intro 10093
gen 10094
mp 9965 2325 10095
intro 10096
dne 10097
intro 10098
mp 9966 2325 2325
intro 10100
intro 10101
mp 9968 2325 10102
intro 10103
dne 10104
mp 9966 10099 10105
intro 10106
mp 9957 2325 2325
intro 10108
intro 10109
mp 9968 2325 10110
intro 10111
dne 10112
mp 9957 10107 10113
intro 10114
= 5 132
imp 5983 10116
imp 503 9969
imp 10118 89
imp 10117 10119
mp 10118 2325 2325
intro 10121
intro 10122
mp 10120 2325 10123
intro 10124
dne 10125
mp 503 10126 2325
mp 9969 10115 10127
intro 10128
mp 1031 2325 2325
intro 10130
intro 10131
mp 1033 2325 10132
intro 10133
dne 10134
mp 1031 10129 10135
intro 10136
mp 1029 2325 2325
intro 10138
intro 10139
mp 1033 2325 10140
intro 10141
dne 10142
mp 1029 10137 10143
intro 10144
mp 1034 10145 2325
mp 9961 2325 10146
intro 10147
gen 10148
mp 1036 9953 10149
intro 10150
dne 10151
intro 10152
intro 10153
intro 10154
gen 10155
gen 10156
gen 10157
gen 10158
mp 1556 9946 10159
intro 10160
= 374 198
imp 10162 89
all 10163
spec 241 132 2325
= 236 248
imp 10166 89
all 10167
imp 10168 89
= 236 692
imp 10170 89
all 10171
imp 10172 89
= 693 5
imp 10174 89
all 10175
imp 10176 89
imp 10177 240
imp 10173 10178
imp 113 240
imp 316 10180
all 10181
spec 130 51 2325
spec 10182 173 10183
spec 10179 132 10184
imp 102 246
spec 180 0 2325
spec 10186 17 10187
mp 9892 10188 9894
mp 10169 10185 10189
intro 10089
intro 10191
mp 1526 2325 10192
intro 10193
dne 10194
mp 1521 10190 10195
mp 1566 10165 10196
= 132 17
imp 1537 89
imp 10198 10199
imp 10200 89
= 693 6
imp 10202 89
all 10203
imp 10204 89
* 198 132
+ 10206 117
= 10207 643
imp 10208 89
imp 10205 10209
imp 10210 89
* 198 17
+ 10212 5
= 10213 643
imp 10214 89
imp 178 10215
imp 10216 89
= 118 374
imp 10218 89
all 10219
imp 10220 89
+ 643 1
= 10222 5
imp 10223 89
all 10224
imp 10225 89
= 8 643
imp 10227 89
all 10228
imp 10229 89
= 374 1
imp 10230 10231
imp 10226 10232
spec 219 132 2325
spec 10233 17 10234
= 796 173
imp 10236 89
all 10237
imp 10238 89
* 6 117
+ 10240 17
= 10241 650
+ 58 132
= 10243 650
imp 10244 507
imp 10242 10245
imp 10239 10246
= 693 248
imp 10248 89
all 10249
imp 10250 89
* 173 5
+ 10252 117
= 10253 821
* 173 1
+ 10255 374
= 10256 821
imp 10257 209
imp 10254 10258
imp 10251 10259
all 10260
= 2066 692
imp 10262 89
all 10263
imp 10264 89
+ 5172 132
= 10266 854
= 718 854
imp 10268 209
imp 10267 10269
imp 10265 10270
all 10271
all 10272
= 700 1598
= 703 1598
imp 10275 209
imp 10274 10276
imp 698 10277
all 10278
all 10279
all 10280
= 700 2347
= 703 2347
imp 10283 209
imp 10282 10284
imp 698 10285
all 10286
all 10287
all 10288
all 10289
spec 712 643 2325
spec 10290 1 10291
spec 10281 5 10292
spec 10273 117 10293
spec 10261 17 10294
spec 10247 132 10295
mp 178 10296 2325
mp 10214 10297 2325
mp 10208 10298 2325
mp 8977 10235 10299
= 2066 173
imp 10301 89
all 10302
imp 10303 89
* 6 374
+ 10305 132
= 10306 650
+ 58 17
= 10308 650
imp 10309 10230
imp 10307 10310
imp 10304 10311
= 2030 248
imp 10313 89
all 10314
imp 10315 89
+ 10252 374
= 10317 821
+ 10255 117
= 10319 821
imp 10320 209
imp 10318 10321
imp 10316 10322
all 10323
= 2754 692
imp 10325 89
all 10326
imp 10327 89
+ 5172 643
= 10329 854
imp 10330 10269
imp 10328 10331
all 10332
all 10333
spec 10281 117 10292
spec 10334 5 10335
spec 10324 132 10336
spec 10312 17 10337
mp 10205 10338 2325
mp 10208 10339 2325
mp 10214 10340 2325
mp 10221 10300 10341
mp 10198 2325 10342
+ 10206 5
= 10207 10344
= 8823 42
imp 10346 10198
= 8087 13
imp 10348 5210
all 10349
spec 46 117 2325
spec 10350 5 10351
spec 10347 10206 10352
= 10306 1
= 650 1
= 10241 10308
refl 132
law 10357
subst 9837 132 17 10342 10358
refl 10213
law 10360
subst 10356 17 132 10359 10361
= 1 10241
subst 10363 10213 643 2325 10361
subst 10355 10213 10344 10362 10364
subst 10354 643 10344 10365 2325
mp 10345 10353 10366
mp 1537 10343 10367
intro 10368
intro 10369
mp 10214 2325 2325
intro 10371
intro 10372
mp 10216 2325 10373
intro 10374
dne 10375
mp 10214 10370 10376
intro 10377
mp 178 2325 2325
intro 10379
intro 10380
mp 10216 2325 10381
intro 10382
dne 10383
mp 178 10378 10384
intro 10385
= 796 5
imp 10387 89
all 10388
imp 10389 89
+ 1189 17
= 10391 650
imp 10392 89
imp 10390 10393
imp 10394 89
subst 10395 374 198 2325 2325
mp 10217 10386 10396
intro 10397
mp 10208 2325 2325
intro 10399
intro 10400
mp 10210 2325 10401
intro 10402
dne 10403
mp 10208 10398 10404
intro 10405
mp 10205 2325 2325
intro 10407
intro 10408
mp 10210 2325 10409
intro 10410
dne 10411
mp 10205 10406 10412
intro 10413
= 2066 5
imp 10415 89
all 10416
imp 10417 89
+ 7952 132
= 10419 650
imp 10420 89
imp 10418 10421
imp 10422 89
subst 10423 374 198 2325 2325
mp 10211 10414 10424
mp 10201 2325 10425
intro 10426
gen 10427
mp 10164 10197 10428
intro 10429
dne 10430
intro 10431
intro 10432
gen 10433
gen 10434
gen 10435
gen 10436
gen 10437
gen 10438
mp 1549 10161 10439
intro 10440
= 693 7904
imp 10442 89
all 10443
imp 10444 89
+ 7909 132
= 17 10446
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
imp 10445 10451
imp 10452 89
imp 10453 89
imp 7901 10454
imp 10455 89
imp 10456 89
imp 354 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 7929 109
imp 10465 10466
all 10467
all 10468
imp 1515 10469
all 10470
= 693 341
imp 10472 89
all 10473
imp 10474 89
+ 346 132
= 17 10476
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 10475 10481
imp 10482 89
imp 10483 89
imp 7835 10484
imp 10485 89
imp 10486 89
imp 354 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 7846 109
imp 10495 10496
all 10497
all 10498
ind 1515
imp 358 1158
all 10501
all 10502
imp 10503 1099
imp 10504 89
imp 10505 89
imp 354 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 1111
spec 1113 17 2325
spec 10515 1 10516
mp 7846 10517 2325
subst 7832 1 51 10518 7852
spec 10515 5 10516
mp 10495 10520 2325
subst 1538 51 1 10519 10521
intro 10522
intro 10523
gen 10524
gen 10525
mp 10499 10500 10526
= 17 5683
imp 10528 89
imp 7397 10529
imp 10530 89
imp 10531 89
all 10532
= 174 2031
imp 10534 89
all 10535
imp 10536 89
imp 10537 1216
all 10538
all 10539
s 920
* 10541 5
s 10542
= 796 10543
imp 10544 89
all 10545
imp 10546 89
* 1 10543
+ 10548 117
= 17 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10547 10554
imp 10555 89
imp 10556 89
imp 10540 10557
imp 10558 89
imp 10559 89
imp 354 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 7285 7954
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10568 10573
imp 924 1663
all 10575
all 10576
imp 10577 1127
imp 10578 89
imp 10579 89
imp 354 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 1142 5871
all 10589
all 10590
imp 10591 1177
imp 10592 89
imp 10593 89
imp 354 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
* 1 643
= 5 10603
imp 10604 89
imp 10602 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10588 10610
all 10611
spec 1199 117 2325
spec 10612 17 10613
spec 10574 5 10614
mp 10465 10615 2325
= 17 7952
imp 10617 89
imp 7285 10618
imp 10619 89
imp 10620 89
all 10621
= 693 10543
imp 10623 89
all 10624
imp 10625 89
+ 10548 132
= 17 10627
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 10626 10632
imp 10633 89
imp 10634 89
imp 10540 10635
imp 10636 89
imp 10637 89
imp 354 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
= 174 2928
imp 10647 89
all 10648
imp 10649 89
imp 10650 1663
all 10651
all 10652
s 2067
* 10654 5
s 10655
= 796 10656
imp 10657 89
all 10658
imp 10659 89
* 1 10656
+ 10661 117
= 17 10662
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 10660 10667
imp 10668 89
imp 10669 89
imp 10653 10670
imp 10671 89
imp 10672 89
imp 354 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 7602 10605
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10681 10686
imp 924 5871
all 10688
all 10689
imp 10690 1127
imp 10691 89
imp 10692 89
imp 354 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 1142 1583
all 10702
all 10703
imp 10704 1177
imp 10705 89
imp 10706 89
imp 354 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
= 5 9400
imp 10716 89
imp 10715 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10701 10722
all 10723
spec 1199 132 2325
spec 10724 117 10725
spec 10687 5 10726
mp 10646 10727 2325
= 117 17
* 17 643
= 10730 1
mp 10617 2325 2325
intro 10732
intro 10733
mp 10619 2325 10734
intro 10735
dne 10736
refl 17
law 10738
subst 286 17 7952 10737 10739
= 10730 10603
imp 7274 6719
imp 10742 89
imp 10743 89
imp 354 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
imp 7591 3147
imp 10753 89
imp 10754 89
imp 354 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 7602 1538
imp 10763 10764
imp 9046 6291
imp 10766 89
imp 10767 89
imp 354 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 9070 109
imp 10776 10777
all 10778
spec 10779 5 2325
spec 10765 1 10780
= 117 375
imp 10782 89
imp 10752 10783
mp 10752 2325 2325
intro 10785
intro 10786
mp 10784 2325 10787
intro 10788
dne 10789
mp 10752 10781 10790
mp 7285 2325 2325
intro 10792
intro 10793
mp 10619 2325 10794
intro 10795
dne 10796
mp 7285 10791 10797
refl 375
law 10799
subst 10741 5 1 10798 10800
subst 10731 7952 17 10740 10801
mp 10782 2325 2325
intro 10803
intro 10804
mp 10784 2325 10805
intro 10806
dne 10807
subst 9274 375 17 10802 10808
mp 10729 2325 10809
intro 10810
gen 10811
mp 10622 10728 10812
intro 10813
dne 10814
mp 37 2325 10815
intro 10816
gen 10817
mp 10533 10616 10818
intro 10819
dne 10820
intro 10821
intro 10822
gen 10823
gen 10824
intro 10825
gen 10826
mp 10471 10527 10827
gen 10828
mp 1517 10441 10829
intro 10830
* 650 920
= 174 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 1158
all 10837
all 10838
* 374 692
s 10840
* 10841 5
s 10842
= 796 10843
imp 10844 89
all 10845
imp 10846 89
* 1 10843
+ 10848 117
= 17 10849
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
imp 10847 10854
imp 10855 89
imp 10856 89
imp 10839 10857
imp 10858 89
imp 10859 89
imp 354 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10868 1353
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 1482 10873
all 10874
= 174 7803
imp 10876 89
all 10877
imp 10878 89
imp 10879 904
all 10880
all 10881
* 132 0
s 10883
* 10884 5
s 10885
= 796 10886
imp 10887 89
all 10888
imp 10889 89
* 1 10886
+ 10891 117
= 17 10892
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 10890 10897
imp 10898 89
imp 10899 89
imp 10882 10900
imp 10901 89
imp 10902 89
imp 354 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10911 1435
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
ind 1482
* 1 0
* 5 0
= 1 10919
mul0 1
law 10921
refl 10918
law 10923
subst 10920 10918 0 10922 10924
imp 1086 398
imp 10926 89
imp 10927 89
imp 354 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
+ 51 1001
+ 51 1003
= 10937 10938
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10936 10946
imp 10947 89
imp 7846 1435
imp 10949 89
imp 10950 89
spec 10951 51 2325
spec 409 5 2325
mp 10936 2325 10953
= 1426 980
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
spec 1066 17 2325
spec 10961 51 10962
mp 10945 10954 10963
intro 10964
mp 10948 10952 10965
intro 10966
subst 1377 0 10918 10925 10967
mp 10916 10917 10968
imp 1230 1829
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
+ 59 5
+ 69 17
= 10976 1
+ 64 5
* 17 6
= 1 10979
= 10979 1
* 5 236
* 17 5305
= 10983 1
+ 5 64
= 25 42
spec 15 5 2325
spec 10986 64 10987
+ 8420 59
+ 5230 69
= 10990 1
+ 5 59
+ 17 69
= 10993 25
= 70 8382
spec 66 5 2325
spec 10995 1 10996
refl 10992
law 10998
subst 10994 59 64 10997 10999
+ 1 69
= 10990 11001
refl 10989
law 11003
subst 11002 8420 5 8425 11004
subst 10991 10992 10985 11000 11005
spec 8437 1 8443
subst 10984 10989 10985 11006 11007
subst 10984 10985 10978 10988 11008
= 10979 70
= 6 1
spec 15 1 2325
spec 14 51 11012
+ 5 51
= 1 11014
= 11014 1
+ 1 0
s 11017
+ 5 0
s 11019
= 11020 198
add0 1
law 11022
refl 11018
law 11024
subst 11021 11017 1 11023 11025
addS 1 0
law 11027
subst 11016 11018 198 11026 11028
refl 8657
law 11030
subst 11015 8657 198 11029 11031
subst 11011 8657 236 11013 11032
refl 226
law 11034
subst 11010 198 236 11033 11035
subst 10981 10982 10978 11009 11036
subst 10980 226 10978 11037 11035
= 10976 42
refl 10975
law 11040
subst 11039 59 64 10997 11041
subst 10977 10978 226 11038 11042
= 174 2327
imp 11044 89
all 11045
imp 11046 89
imp 11047 1216
all 11048
all 11049
s 2208
* 11051 5
s 11052
= 796 11053
imp 11054 89
all 11055
imp 11056 89
* 1 11053
+ 11058 117
= 17 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 11057 11064
imp 11065 89
imp 11066 89
imp 11050 11067
imp 11068 89
imp 11069 89
imp 354 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 11078 1829
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
+ 2327 643
= 174 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 1216
all 11089
all 11090
+ 2208 132
s 11092
* 11093 5
s 11094
= 796 11095
imp 11096 89
all 11097
imp 11098 89
* 1 11095
+ 11100 117
= 17 11101
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 11099 11106
imp 11107 89
imp 11108 89
imp 11091 11109
imp 11110 89
imp 11111 89
imp 354 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11120 1829
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 10974 11125
imp 11083 11126
imp 1707 1942
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 2176 1942
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 1382 1663
all 11138
all 11139
imp 11140 1403
imp 11141 89
imp 11142 89
imp 354 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 1942
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11137 11156
imp 11132 11157
all 11158
imp 1188 7398
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 1372 7398
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 1414 7398
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11169 11174
imp 11164 11175
all 11176
all 11177
spec 1424 117 2325
spec 11178 17 11179
spec 11159 59 11180
spec 11127 5 11181
mp 1482 11182 2325
mp 1358 11183 2325
subst 10974 10975 226 11043 11184
intro 11185
gen 11186
mp 10875 10969 11187
intro 11188
gen 11189
gen 11190
gen 11191
mp 1487 10831 11192
intro 11193
+ 821 650
= 174 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 1216
all 11200
all 11201
+ 643 374
s 11203
* 11204 5
s 11205
= 796 11206
imp 11207 89
all 11208
imp 11209 89
* 1 11206
+ 11211 117
= 17 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11210 11217
imp 11218 89
imp 11219 89
imp 11202 11220
imp 11221 89
imp 11222 89
imp 354 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 1829
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 1142 1216
all 11237
all 11238
imp 11239 1177
imp 11240 89
imp 11241 89
imp 354 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 1829
imp 11251 89
imp 11252 89
all 11253
+ 854 821
= 174 11255
imp 11256 89
all 11257
imp 11258 89
imp 11259 1663
all 11260
all 11261
s 1378
* 11263 5
s 11264
= 796 11265
imp 11266 89
all 11267
imp 11268 89
* 1 11265
+ 11270 117
= 17 11271
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
imp 11269 11276
imp 11277 89
imp 11278 89
imp 11262 11279
imp 11280 89
imp 11281 89
imp 354 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 11290 1942
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
= 8169 11206
imp 11296 89
all 11297
imp 11298 89
+ 11211 1522
= 17 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11299 11305
imp 11306 89
imp 11307 89
imp 11202 11308
imp 11309 89
imp 11310 89
imp 354 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
+ 492 1818
= 11320 1821
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 11319 11328
imp 11329 89
spec 11293 59 2325
imp 1666 5108
imp 11332 89
imp 11333 89
imp 354 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
= 1241 11265
imp 11343 89
all 11344
imp 11345 89
+ 11270 1239
= 17 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11346 11352
imp 11353 89
imp 11354 89
imp 11262 11355
imp 11356 89
imp 11357 89
imp 354 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11342 11366
+ 1598 643
= 174 11368
imp 11369 89
all 11370
imp 11371 89
imp 11372 5871
all 11373
all 11374
+ 821 132
s 11376
* 11377 5
s 11378
= 9555 11379
imp 11380 89
all 11381
imp 11382 89
* 1 11379
+ 11384 9553
= 17 11385
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 11383 11390
imp 11391 89
imp 11392 89
imp 11375 11393
imp 11394 89
imp 11395 89
imp 354 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 7317 11404
all 11405
imp 7260 1682
imp 11407 89
imp 11408 89
imp 354 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 9585 1583
all 11418
all 11419
= 1241 9595
imp 11421 89
all 11422
imp 11423 89
+ 9600 1239
= 17 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 11424 11430
imp 11431 89
imp 11432 89
imp 11420 11433
imp 11434 89
imp 11435 89
imp 354 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 1597 11444
all 11445
all 11446
imp 7285 11447
imp 1235 2570
all 11449
all 11450
imp 11451 1259
imp 11452 89
imp 11453 89
imp 354 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 5934 11462
all 11463
all 11464
imp 7317 11465
all 11466
spec 1276 132 2325
spec 11467 117 11468
spec 11448 5 11469
mp 11417 11470 2325
spec 11406 17 11471
spec 11367 1 11472
mp 11250 11473 2325
mp 11319 2325 11474
+ 1522 1708
= 11476 1711
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
* 51 51
spec 56 51 2325
+ 11484 1710
= 1934 11486
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
refl 59
law 11494
+ 117 1818
= 11496 1821
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
+ 132 1708
= 11504 1926
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
+ 5284 1710
= 11476 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 1718 11519
imp 11511 11520
+ 374 5984
= 11522 5986
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
+ 1239 5984
+ 5284 2541
= 11530 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 6009 11538
imp 11529 11539
all 11540
+ 643 1599
= 11542 7001
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
+ 9553 1599
= 11550 7009
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
imp 2144 11557
imp 11549 11558
all 11559
all 11560
+ 132 2906
= 6019 11562
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
+ 1239 4005
+ 151 2906
= 11570 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 6035 11578
imp 11569 11579
all 11580
all 11581
all 11582
spec 1342 374 2325
spec 11583 5 11584
spec 11561 51 11585
spec 11541 1 11586
spec 11521 51 11587
mp 11503 11588 2325
mp 1828 11589 2325
subst 11493 59 59 11495 11590
subst 11483 11484 51 11485 11591
mp 11327 11475 11592
intro 11593
mp 11330 11331 11594
intro 11595
intro 11596
mp 11251 2325 7352
intro 11598
dne 11599
mp 1828 11597 11600
intro 11601
mp 11250 2325 2325
intro 11603
intro 11604
mp 11251 2325 11605
intro 11606
dne 11607
mp 11250 11602 11608
intro 11609
mp 11252 11610 2325
mp 11295 2325 11611
intro 11612
gen 11613
mp 11254 2325 11614
intro 11615
dne 11616
intro 11617
mp 1352 2325 2325
intro 11619
intro 11620
mp 1354 2325 11621
intro 11622
dne 11623
mp 1352 11618 11624
intro 11625
mp 1354 2325 8321
intro 11627
dne 11628
mp 1188 11626 11629
intro 11630
mp 1355 11631 2325
mp 11236 2325 11632
intro 11633
gen 11634
mp 1357 2325 11635
intro 11636
dne 11637
intro 11638
intro 11639
gen 11640
gen 11641
gen 11642
gen 11643
mp 1425 11194 11644
intro 11645
+ 1522 1308
= 11647 1329
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
+ 1522 1310
= 1328 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
+ 1782 1818
+ 1449 1820
= 11663 11664
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
+ 1449 1818
+ 17 1820
= 11672 11673
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
= 11663 11673
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
imp 11680 11687
imp 11671 11688
+ 7206 1708
+ 117 1710
= 11690 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
= 11690 1711
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 1718 11705
imp 11698 11706
all 11707
imp 6009 6159
imp 6114 11709
all 11710
all 11711
spec 999 132 2325
spec 11712 153 11713
spec 11708 69 11714
spec 11689 70 11715
+ 643 1818
+ 374 1820
= 11717 11718
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
* 643 17
+ 11726 1818
+ 7028 1820
= 11727 11728
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11725 11735
+ 650 1708
= 11737 11691
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
+ 9390 1708
+ 492 1710
= 11745 11746
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 11744 11753
all 11754
+ 151 5984
+ 492 2541
= 11756 11757
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 6114 11764
all 11765
all 11766
spec 1290 132 2325
spec 11767 117 11768
spec 11755 17 11769
spec 11736 5 11770
mp 1318 11771 2325
mp 11662 11716 11772
+ 132 1818
+ 117 1820
= 11774 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
+ 1292 1818
+ 1294 1820
= 11783 11784
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 11782 11791
+ 374 1708
= 11793 11691
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
* 17 374
+ 11801 1708
+ 1294 1710
= 11802 11803
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11800 11810
all 11811
+ 1292 5984
+ 1294 2541
= 11813 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 6114 11821
all 11822
all 11823
spec 1306 132 2325
spec 11824 5 11825
spec 11812 1 11826
spec 11792 17 11827
mp 1327 11828 2325
mp 11654 11773 11829
intro 11830
intro 11831
gen 11832
gen 11833
gen 11834
gen 11835
gen 11836
mp 1343 11646 11837
intro 11838
+ 928 1308
+ 7128 1310
= 11840 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
* 132 643
+ 11849 1818
* 132 374
+ 11851 1820
= 11850 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
* 643 492
+ 928 11860
= 11861 11841
imp 11862 89
all 11863
imp 11864 89
spec 11857 69 2325
* 374 69
+ 1292 11867
* 374 70
+ 1294 11869
= 11868 11870
spec 11863 70 2325
= 11861 1
* 17 969
+ 374 11726
* 117 11875
= 11876 1
* 17 971
* 117 9356
= 11879 1
* 1 11801
+ 11881 1294
* 643 153
+ 7128 11883
= 1 11884
= 11884 1
+ 1294 11881
+ 7128 1
+ 1 7128
= 11888 11889
spec 15 1294 2325
spec 11890 11881 11891
= 11884 11888
= 11883 1
* 374 8382
* 643 8361
= 11896 1
* 1 7028
* 5 9553
= 11899 59
= 1310 10603
spec 66 374 2325
spec 11901 17 11902
refl 11898
law 11904
subst 11900 7028 11801 11903 11905
* 7952 17
* 1068 1
* 5 1310
= 11908 11909
spec 86 1 2325
spec 85 374 11911
spec 11910 17 11912
* 970 17
* 1308 117
= 11915 1189
spec 11901 1 11902
refl 11914
law 11918
subst 11916 970 7952 11917 11919
= 1 11915
* 1308 1
* 643 59
= 11922 11923
* 1818 1
* 650 59
= 11925 11926
all 11927
spec 86 374 2325
spec 11928 1 11929
spec 11924 17 11930
subst 11921 11914 11895 11931 11919
subst 11897 11914 11907 11920 11932
subst 11897 11907 11898 11913 11933
subst 11897 11898 11881 11906 11934
= 11883 1310
refl 11869
law 11937
subst 11936 70 8382 8386 11938
subst 11894 11895 11881 11935 11939
refl 11870
law 11941
subst 11893 11869 11881 11940 11942
subst 11886 11887 11882 11892 11943
subst 11885 11870 11882 11944 11942
+ 7952 117
* 17 11946
* 117 9393
= 11948 1
* 17 7952
+ 11950 1294
* 117 1068
+ 11952 7128
= 11953 11889
= 11952 1
* 8382 374
* 8361 1
* 5 292
= 11957 11958
spec 85 17 11911
spec 11959 374 11960
* 70 374
* 153 643
= 11963 10603
refl 11962
law 11965
subst 11964 70 8382 8386 11966
= 1 11963
* 153 1
* 117 59
= 11969 11970
* 1001 1
* 132 59
= 11972 11973
all 11974
spec 86 17 2325
spec 11975 1 11976
spec 11971 374 11977
subst 11968 11962 11950 11978 11966
subst 11955 11962 11956 11967 11979
subst 11955 11956 11881 11961 11980
refl 11951
law 11982
subst 11954 11950 11881 11981 11983
+ 1068 1
* 117 11985
+ 11952 292
= 11986 11987
spec 5254 7952 5255
spec 11988 117 11989
subst 11949 11951 11882 11984 11990
= 11879 292
= 9356 1
+ 117 7952
spec 8824 7952 8825
= 9356 133
refl 971
law 11997
subst 11996 970 7952 11917 11998
subst 11993 11994 11946 11995 11999
refl 11878
law 12001
subst 11992 971 11946 12000 12002
subst 11880 11947 11882 11991 12003
subst 11880 11882 11870 11945 12004
= 11876 292
refl 11874
law 12007
subst 12006 969 971 2325 12008
subst 11877 11878 11870 12005 12009
* 5 11801
+ 12011 1292
= 1 11876
+ 375 132
* 17 12014
+ 10730 374
* 117 12016
= 12017 1
* 17 375
+ 12019 1292
* 117 10730
+ 12021 928
+ 1 928
= 12022 12023
= 12021 1
* 5 17
* 12026 374
* 1294 1
* 17 292
= 12028 12029
all 11971
spec 86 5 2325
spec 12031 17 12032
spec 12030 374 12033
* 69 374
* 492 643
= 12036 10603
spec 8384 5 8385
refl 12035
law 12039
subst 12037 69 12026 12038 12040
= 1 12036
* 492 1
* 117 70
= 12043 12044
spec 11975 5 11976
spec 12045 374 12046
subst 12042 12035 12019 12047 12040
subst 12025 12035 12027 12041 12048
subst 12025 12027 12011 12034 12049
refl 12020
law 12051
subst 12024 12019 12011 12050 12052
+ 10730 1
* 117 12054
+ 12021 292
= 12055 12056
spec 5254 375 5255
spec 12057 132 12058
subst 12018 12020 12012 12053 12059
= 11875 1
+ 132 375
spec 8088 375 8089
= 11875 8086
spec 11901 5 11902
refl 969
law 12066
subst 12064 968 375 12065 12067
subst 12061 12062 12014 12063 12068
subst 12006 969 12014 12069 12008
subst 11877 12015 12012 12060 12070
subst 12013 11874 12012 12071 12008
+ 1292 12011
+ 928 1
= 12074 12023
spec 15 1292 2325
spec 12075 12011 12076
= 11861 12074
= 11860 1
* 374 12026
* 643 1294
= 12081 1
* 5 7028
* 17 9553
= 12084 70
refl 12083
law 12086
subst 12085 7028 11801 11903 12087
* 375 17
* 10730 1
* 17 1310
= 12090 12091
spec 12031 374 12032
spec 12092 17 12093
* 968 17
* 11726 117
= 12096 1189
refl 12095
law 12098
subst 12097 968 375 12065 12099
= 1 12096
* 11726 1
* 643 70
= 12102 12103
spec 11928 5 11929
spec 12104 17 12105
subst 12101 12095 12080 12106 12099
subst 12082 12095 12089 12100 12107
subst 12082 12089 12083 12094 12108
subst 12082 12083 12011 12088 12109
= 11860 1310
refl 11867
law 12112
subst 12111 69 12026 12038 12113
subst 12079 12080 12011 12110 12114
refl 11868
law 12116
subst 12078 11867 12011 12115 12117
subst 11873 12073 12012 12077 12118
subst 11873 12012 11874 12072 12119
subst 11873 11874 11870 12010 12120
mp 11871 11872 12121
intro 12122
mp 11865 11866 12123
intro 12124
mp 11859 2325 12125
intro 12126
gen 12127
mp 974 2325 12128
intro 12129
dne 12130
mp 11848 2325 12131
intro 12132
gen 12133
mp 977 2325 12134
intro 12135
dne 12136
intro 12137
gen 12138
gen 12139
gen 12140
gen 12141
mp 1307 11839 12142
intro 12143
+ 1239 11860
= 12145 11655
imp 12146 89
all 12147
imp 12148 89
spec 11669 69 2325
+ 151 11867
+ 492 11869
= 12151 12152
spec 12147 70 2325
= 12145 1
* 969 17
* 11875 117
= 12157 1
* 971 17
* 9356 117
= 12160 1
+ 1522 11883
= 1 12162
= 12162 1
+ 1 11883
= 12162 12165
spec 8659 17 8660
refl 12152
law 12168
subst 12166 492 1294 12167 12169
subst 12164 11870 11887 11943 12170
subst 12164 11887 11882 11892 12171
subst 12163 12152 11882 12172 12169
* 11946 17
* 9393 117
= 12175 1
+ 11907 492
* 1068 117
+ 12178 1522
= 12179 1
+ 11881 492
* 117 643
* 5 12182
+ 12183 1522
+ 12183 1
= 12184 12185
refl 12181
law 12187
subst 12186 492 1294 12167 12188
+ 1 1522
= 12179 12190
= 12178 1
subst 12192 11898 11881 11906 11913
refl 12177
law 12194
subst 12191 11907 11881 12193 12195
subst 12180 12181 11882 12189 12196
* 9393 1
+ 11908 1003
= 12198 12199
* 17 650
+ 12201 5
* 12202 1
* 12201 1
+ 12204 59
= 12203 12205
all 12206
spec 80 7952 2325
spec 12207 117 12208
spec 12200 17 12209
subst 12176 12177 11882 12197 12210
= 12160 1189
refl 12159
law 12213
subst 12212 971 11946 12000 12214
subst 12161 12174 11882 12211 12215
subst 12161 11882 12152 12173 12216
= 12157 1189
refl 12156
law 12219
subst 12218 969 971 2325 12220
subst 12158 12159 12152 12217 12221
= 1 12157
* 12014 17
* 12016 117
= 12225 1
+ 12089 151
* 10730 117
+ 12228 1239
= 12229 1
+ 12011 151
* 17 12182
+ 12232 1239
+ 12232 1
= 12233 12234
refl 12231
law 12236
subst 12235 151 1292 8100 12237
= 12229 8104
= 12228 1
subst 12240 12083 12011 12088 12094
refl 12227
law 12242
subst 12239 12089 12011 12241 12243
subst 12230 12231 12012 12238 12244
* 12016 1
+ 12090 970
= 12246 12247
* 117 650
+ 12249 5
* 12250 1
* 12249 1
+ 12252 59
= 12251 12253
all 12254
spec 80 375 2325
spec 12255 132 12256
spec 12248 17 12257
subst 12226 12227 12012 12245 12258
subst 12218 969 12014 12069 12220
subst 12158 12224 12012 12259 12260
subst 12223 12156 12012 12261 12220
+ 1 11860
= 12145 12263
refl 12151
law 12265
subst 12264 151 1292 8100 12266
subst 12155 11868 12073 12118 12267
subst 12155 12073 12012 12077 12268
subst 12155 12012 12156 12262 12269
subst 12155 12156 12152 12222 12270
mp 12153 12154 12271
intro 12272
mp 12149 12150 12273
intro 12274
mp 11671 2325 12275
intro 12276
gen 12277
mp 974 2325 12278
intro 12279
dne 12280
mp 11662 2325 12281
intro 12282
gen 12283
mp 977 2325 12284
intro 12285
dne 12286
intro 12287
gen 12288
gen 12289
gen 12290
gen 12291
mp 1291 12144 12292
intro 12293
+ 821 920
= 174 12295
imp 12296 89
all 12297
imp 12298 89
imp 12299 1216
all 12300
all 12301
+ 643 692
s 12303
* 12304 5
s 12305
= 1241 12306
imp 12307 89
all 12308
imp 12309 89
* 1 12306
+ 12311 1239
= 17 12312
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 12310 12317
imp 12318 89
imp 12319 89
imp 12302 12320
imp 12321 89
imp 12322 89
imp 354 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 7951 12331
all 12332
imp 1272 12333
all 12334
+ 650 0
= 174 12336
imp 12337 89
all 12338
imp 12339 89
imp 12340 1158
all 12341
all 12342
+ 374 0
s 12344
* 12345 5
s 12346
= 8169 12347
imp 12348 89
all 12349
imp 12350 89
* 1 12347
+ 12352 1522
= 17 12353
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 12351 12358
imp 12359 89
imp 12360 89
imp 12343 12361
imp 12362 89
imp 12363 89
imp 354 12364
imp 12365 89
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
imp 10514 12372
all 12373
ind 1272
+ 821 0
= 174 12376
imp 12377 89
all 12378
imp 12379 89
imp 12380 1216
all 12381
all 12382
+ 643 0
s 12384
* 12385 5
s 12386
= 796 12387
imp 12388 89
all 12389
imp 12390 89
* 1 12387
+ 12392 117
= 17 12393
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 12391 12398
imp 12399 89
imp 12400 89
imp 12383 12401
imp 12402 89
imp 12403 89
imp 354 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
= 1 69
= 70 17
imp 358 1216
all 12415
all 12416
imp 12417 1099
imp 12418 89
imp 12419 89
imp 354 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 1111
spec 1113 117 2325
spec 12429 1 12430
mp 10514 12431 2325
subst 7832 1 51 12432 7852
subst 12414 51 1 12433 8425
subst 12413 59 5 12434 11495
= 2066 5173
imp 12436 89
all 12437
imp 12438 89
+ 5178 374
= 17 12440
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
imp 12439 12445
imp 12446 89
imp 12447 89
imp 7856 12448
imp 12449 89
imp 12450 89
imp 354 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
= 1 8135
refl 8133
law 12461
subst 12460 8133 17 8139 12462
subst 12459 17 8133 12463 2325
subst 12412 5 59 12435 12464
intro 12465
gen 12466
mp 12374 12375 12467
imp 7898 1663
all 12469
all 12470
imp 12471 7918
imp 12472 89
imp 12473 89
imp 354 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
imp 5885 10605
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12482 12487
spec 10724 5 10725
spec 12488 1 12489
mp 7951 12490 2325
+ 854 2067
= 174 12492
imp 12493 89
all 12494
imp 12495 89
imp 12496 1663
all 12497
all 12498
+ 650 694
s 12500
* 12501 5
s 12502
= 8603 12503
imp 12504 89
all 12505
imp 12506 89
* 1 12503
+ 12508 1782
= 17 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 12507 12514
imp 12515 89
imp 12516 89
imp 12499 12517
imp 12518 89
imp 12519 89
imp 354 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
+ 1598 2031
= 174 12529
imp 12530 89
all 12531
imp 12532 89
imp 12533 5871
all 12534
all 12535
s 12295
* 12537 5
s 12538
= 796 12539
imp 12540 89
all 12541
imp 12542 89
* 1 12539
+ 12544 117
= 17 12545
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 12543 12550
imp 12551 89
imp 12552 89
imp 12536 12553
imp 12554 89
imp 12555 89
imp 354 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
* 292 374
* 1001 643
= 12566 1
* 117 7952
* 132 1068
= 12569 1003
subst 311 5 7952 2325 8040
refl 12568
law 12572
subst 12570 7952 5 12571 12573
* 1 928
= 1 12569
= 12569 1
* 1189 374
* 5 132
* 12579 1
* 5 1003
= 12580 12581
spec 85 117 11911
spec 12582 374 12583
= 12566 10603
spec 8659 1 8660
refl 12565
law 12587
subst 12585 292 1189 12586 12588
= 1 12566
* 968 1
* 374 59
= 12591 12592
all 12593
spec 86 117 2325
spec 12594 1 12595
spec 11974 374 12596
subst 12590 12565 12568 12597 12588
subst 12577 12565 12578 12589 12598
subst 12577 12578 12575 12584 12599
subst 12576 12568 12575 12600 12573
subst 12567 12578 12575 12584 12589
subst 12567 12575 12568 12601 12602
subst 12567 12568 153 12574 12603
* 650 132
* 12605 854
s 12606
+ 12607 1
= 12608 5173
imp 12609 89
all 12610
imp 12611 89
+ 5178 12606
= 17 12613
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 12612 12618
imp 12619 89
imp 12620 89
imp 8044 12621
imp 12622 89
imp 12623 89
imp 354 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
s 138
+ 132 173
+ 374 117
s 12635
= 12636 1
+ 17 132
+ 51 12638
+ 374 248
= 1 12640
= 12640 1
+ 132 8080
+ 374 8082
= 12644 1
+ 51 138
+ 51 12635
= 12647 236
spec 8088 17 8089
refl 12646
law 12650
subst 12648 138 12638 12649 12651
+ 374 236
+ 51 8086
= 12653 12654
+ 643 8
+ 5 10222
= 12656 12657
all 12658
spec 34 132 2325
spec 12659 51 12660
spec 12655 17 12661
subst 12645 12646 12639 12652 12662
= 12640 8086
refl 12634
law 12665
subst 12664 173 8080 8149 12666
subst 12642 12643 12639 12663 12667
subst 12641 12634 12639 12668 12666
+ 12638 51
+ 117 374
+ 12671 51
= 12672 1
+ 17 8797
+ 117 236
+ 51 118
= 12675 12676
+ 132 8
+ 5 133
= 12678 12679
all 12680
spec 34 17 2325
spec 12681 51 12682
spec 12677 132 12683
+ 17 8827
+ 374 51
+ 117 12686
= 12687 118
spec 8088 51 8089
refl 12685
law 12690
subst 12688 8827 8797 12689 12691
+ 12671 1
+ 117 8086
= 12693 12694
+ 132 5
+ 12696 1
= 12697 12678
all 12698
spec 23 17 2325
spec 12699 132 12700
spec 12695 51 12701
subst 12673 12685 12674 12692 12702
subst 12673 12674 12639 12684 12703
s 12638
= 1 12672
+ 12638 0
s 12707
+ 12671 0
s 12709
= 12710 198
add0 12638
law 12712
refl 12708
law 12714
subst 12711 12707 12638 12713 12715
addS 12638 0
law 12717
subst 12673 12708 12705 12716 12718
refl 12670
law 12720
subst 12706 12670 12705 12719 12721
= 12636 198
refl 12633
law 12724
subst 12723 138 12638 12649 12725
subst 12637 12705 12670 12722 12726
subst 12637 12670 12639 12704 12727
subst 12637 12639 12634 12669 12728
+ 854 650
= 174 12730
imp 12731 89
all 12732
imp 12733 89
imp 12734 1663
all 12735
all 12736
+ 650 374
s 12738
* 12739 5
s 12740
= 9555 12741
imp 12742 89
all 12743
imp 12744 89
* 1 12741
+ 12746 9553
= 17 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12745 12752
imp 12753 89
imp 12754 89
imp 12737 12755
imp 12756 89
imp 12757 89
imp 354 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
+ 1598 821
= 174 12767
imp 12768 89
all 12769
imp 12770 89
imp 12771 5871
all 12772
all 12773
s 1231
* 12775 5
s 12776
= 796 12777
imp 12778 89
all 12779
imp 12780 89
* 1 12777
+ 12782 117
= 17 12783
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 12781 12788
imp 12789 89
imp 12790 89
imp 12774 12791
imp 12792 89
imp 12793 89
imp 354 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
s 12767
= 174 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 5871
all 12808
all 12809
* 117 854
s 12811
+ 12812 1
s 12775
* 12814 5
s 12815
= 12813 12816
imp 12817 89
all 12818
imp 12819 89
* 1 12816
+ 12821 12811
= 17 12822
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
imp 12820 12827
imp 12828 89
imp 12829 89
imp 12810 12830
imp 12831 89
imp 12832 89
imp 354 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12802 12841
imp 924 1583
all 12843
all 12844
* 117 1598
s 12846
+ 12847 1
= 12848 933
imp 12849 89
all 12850
imp 12851 89
+ 938 12846
= 17 12853
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 12852 12858
imp 12859 89
imp 12860 89
imp 12845 12861
imp 12862 89
imp 12863 89
imp 354 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 1597 12872
all 12873
spec 961 374 2325
spec 12874 138 12875
spec 12842 292 12876
= 9591 12777
imp 12878 89
all 12879
imp 12880 89
+ 12782 9589
= 17 12882
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
imp 12881 12887
imp 12888 89
imp 12889 89
imp 12774 12890
imp 12891 89
imp 12892 89
imp 354 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 5885 12901
spec 12902 1 2325
mp 1707 12903 2325
mp 12766 12877 12904
subst 12632 12633 12634 12729 12905
subst 12564 12565 153 12604 12906
intro 12907
mp 7953 2325 2325
intro 12909
intro 12910
mp 7955 2325 12911
intro 12912
dne 12913
mp 7953 12908 12914
intro 12915
mp 1707 2325 2325
intro 12917
intro 12918
mp 7955 2325 12919
intro 12920
dne 12921
mp 1707 12916 12922
intro 12923
mp 7956 12924 2325
mp 12528 2325 12925
intro 12926
gen 12927
mp 7958 12491 12928
intro 12929
dne 12930
intro 12931
gen 12932
intro 12933
gen 12934
mp 12335 12468 12935
intro 12936
gen 12937
gen 12938
gen 12939
mp 1277 12294 12940
intro 12941
imp 10533 89
= 117 7952
imp 12944 89
imp 7285 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
* 694 17
s 12951
= 7 12952
imp 12953 89
all 12954
imp 12955 89
* 1 12952
+ 12957 5
= 117 12958
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
imp 12956 12963
imp 12964 89
imp 12965 89
all 12966
= 374 366
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 364 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
all 12977
spec 481 5 2325
spec 12978 1 12979
spec 479 117 12980
= 132 10603
imp 12982 89
imp 7602 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
spec 12986 1 2325
= 132 347
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 345 12994
imp 12995 89
= 643 366
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 364 13001
imp 13002 89
= 643 1208
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 1207 13008
imp 13009 89
imp 13003 13010
imp 1647 13011
all 13012
all 13013
= 174 1668
imp 13015 89
all 13016
imp 13017 89
+ 1673 17
= 132 13019
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
imp 13018 13024
imp 13025 89
imp 13026 89
imp 13014 13027
imp 13028 89
imp 13029 89
imp 12996 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
spec 7283 17 2325
s 5284
= 339 13037
imp 13038 89
all 13039
imp 13040 89
* 1 13037
+ 13042 51
= 117 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
imp 13041 13048
imp 13049 89
* 378 132
s 13051
= 1145 13052
imp 13053 89
all 13054
imp 13055 89
* 1 13052
+ 13057 1143
= 374 13058
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
imp 13056 13063
imp 13064 89
imp 878 13065
imp 1142 13066
all 13067
all 13068
imp 13069 12966
imp 13070 89
imp 13071 89
imp 13050 13072
imp 13073 89
spec 13033 5 2325
mp 13050 2325 2325
= 796 2031
imp 13077 89
all 13078
imp 13079 89
= 7 523
imp 13081 89
all 13082
imp 13083 89
* 1 523
+ 13085 5
= 643 13086
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 13084 13091
imp 13092 89
s 248
* 13094 374
s 13095
= 1203 13096
imp 13097 89
all 13098
imp 13099 89
* 1 13096
+ 13101 1201
= 643 13102
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
imp 13100 13107
imp 13108 89
imp 13093 13109
imp 13080 13110
* 378 643
s 13112
= 1650 13113
imp 13114 89
all 13115
imp 13116 89
* 1 13113
+ 13118 1648
= 650 13119
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
imp 13117 13124
imp 13125 89
imp 659 13126
imp 10650 13127
all 13128
spec 13129 5 2325
spec 13111 1 13130
+ 650 1
= 13132 2067
imp 13133 89
all 13134
imp 13135 89
+ 821 1
= 13137 5
imp 13138 89
all 13139
imp 13140 89
imp 13141 10390
imp 10027 13142
= 693 17
imp 13144 89
all 13145
imp 13146 89
imp 113 10177
imp 13147 13148
all 13149
spec 130 6 2325
spec 13150 643 13151
spec 13143 920 13152
mp 1142 13153 2325
spec 107 643 2325
mp 13136 13154 13155
mp 7898 13131 13156
mp 878 13157 2325
intro 13158
intro 13159
gen 13160
gen 13161
mp 13069 2325 13162
mp 12965 13163 2325
intro 13164
mp 13071 13076 13165
intro 13166
mp 13074 13075 13167
intro 13168
mp 13035 13036 13169
intro 13170
mp 7285 2325 13171
* 7902 17
s 13173
= 1070 13174
imp 13175 89
all 13176
imp 13177 89
* 1 13174
+ 13179 1068
= 117 13180
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 13178 13185
imp 13186 89
= 693 13174
imp 13188 89
all 13189
imp 13190 89
+ 13179 132
= 117 13192
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
imp 13191 13197
imp 13198 89
* 10541 117
s 13200
= 2066 13201
imp 13202 89
all 13203
imp 13204 89
* 1 13201
+ 13206 374
= 132 13207
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 13205 13212
imp 13213 89
= 7 13201
imp 13215 89
all 13216
imp 13217 89
+ 13206 5
= 132 13219
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 13218 13224
imp 13225 89
imp 13226 9274
imp 13214 13227
* 10654 132
s 13229
= 174 13230
imp 13231 89
all 13232
imp 13233 89
* 1 13230
+ 13235 17
= 374 13236
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 13234 13241
imp 13242 89
= 7 13230
imp 13244 89
all 13245
imp 13246 89
+ 13235 5
= 374 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13247 13253
imp 13254 89
imp 13255 109
imp 13243 13256
all 13257
= 174 523
imp 13259 89
all 13260
imp 13261 89
+ 13085 17
= 643 13263
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 13262 13268
imp 13269 89
imp 13093 109
imp 13270 13271
all 13272
all 13273
= 650 597
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 595 13279
imp 13280 89
= 650 748
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 747 13286
imp 13287 89
imp 13288 109
imp 13281 13289
all 13290
all 13291
all 13292
spec 761 17 2325
spec 13293 5 13294
spec 13274 692 13295
spec 13258 117 13296
spec 13228 7952 13297
mp 13199 13298 2325
= 2066 694
imp 13300 89
all 13301
imp 13302 89
= 2030 920
imp 13304 89
all 13305
imp 13306 89
* 920 117
s 13308
= 7 13309
imp 13310 89
all 13311
imp 13312 89
* 1 13309
+ 13314 5
= 132 13315
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 13313 13320
imp 13321 89
= 891 13201
imp 13323 89
all 13324
imp 13325 89
+ 13206 889
= 132 13327
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 13326 13332
imp 13333 89
imp 13322 13334
imp 13307 13335
imp 7898 13066
all 13337
spec 13338 132 2325
spec 13336 1 13339
spec 97 692 2325
mp 13303 13340 13341
mp 12965 13342 2325
mp 13187 13299 13343
mp 12944 13172 13344
intro 13345
mp 12947 12989 13346
intro 13347
mp 12988 2325 13348
intro 13349
gen 13350
mp 12967 12981 13351
intro 13352
dne 13353
intro 13354
mp 1126 2325 2325
intro 13356
intro 13357
mp 1128 2325 13358
intro 13359
dne 13360
mp 1126 13355 13361
intro 13362
mp 927 2325 2325
intro 13364
intro 13365
mp 1128 2325 13366
intro 13367
dne 13368
mp 927 13363 13369
intro 13370
mp 1129 2325 2325
intro 13372
intro 13373
mp 1131 2325 13374
intro 13375
dne 13376
mp 1129 13371 13377
intro 13378
mp 354 2325 2325
intro 13380
intro 13381
mp 1131 2325 13382
intro 13383
dne 13384
mp 354 13379 13385
intro 13386
mp 1132 13387 2325
mp 12950 2325 13388
intro 13389
gen 13390
mp 1134 2325 13391
intro 13392
dne 13393
mp 12943 2325 13394
intro 13395
gen 13396
mp 1137 2325 13397
intro 13398
dne 13399
intro 13400
gen 13401
gen 13402
gen 13403
mp 1200 12942 13404
intro 13405
= 5 51
= 17 51
= 693 13037
imp 13409 89
all 13410
imp 13411 89
+ 13042 132
= 117 13413
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 13412 13418
imp 13419 89
= 7 13037
imp 13421 89
all 13422
imp 13423 89
+ 13042 5
= 117 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 13424 13430
imp 13431 89
imp 13432 9977
imp 13420 13433
s 5286
= 174 13435
imp 13436 89
all 13437
imp 13438 89
* 1 13435
+ 13440 17
= 132 13441
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 13439 13446
imp 13447 89
= 7 13435
imp 13449 89
all 13450
imp 13451 89
+ 13440 5
= 132 13453
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
imp 13452 13458
imp 13459 89
imp 13460 109
imp 13448 13461
all 13462
= 643 597
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 595 13468
imp 13469 89
= 643 748
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 747 13475
imp 13476 89
imp 13477 109
imp 13470 13478
all 13479
all 13480
all 13481
spec 761 5 2325
spec 13482 1 13483
spec 759 0 13484
spec 13463 17 13485
spec 13434 51 13486
mp 1098 13487 2325
mp 354 13488 2325
intro 13489
mp 1098 2325 2325
intro 13491
intro 13492
mp 1100 2325 13493
intro 13494
dne 13495
mp 1098 13490 13496
intro 13497
mp 1086 2325 2325
intro 13499
intro 13500
mp 1100 2325 13501
intro 13502
dne 13503
mp 1086 13498 13504
intro 13505
mp 1101 2325 2325
intro 13507
intro 13508
mp 1103 2325 13509
intro 13510
dne 13511
mp 1101 13506 13512
intro 13513
mp 1103 2325 13382
intro 13515
dne 13516
mp 354 13514 13517
intro 13518
mp 1104 13519 2325
mp 13408 2325 13520
intro 13521
gen 13522
mp 1106 2325 13523
intro 13524
dne 13525
mp 13407 2325 13526
intro 13527
gen 13528
mp 1109 2325 13529
intro 13530
dne 13531
intro 13532
gen 13533
gen 13534
mp 1114 13406 13535
intro 13536
+ 5 7881
+ 5 70
= 13538 13539
imp 13540 89
all 13541
imp 13542 89
spec 1063 0 2325
+ 1 10919
= 13545 13545
spec 13541 0 2325
refl 13545
law 13548
mp 13546 13547 13549
intro 13550
mp 13543 13544 13551
intro 13552
gen 13553
gen 13554
mp 1067 13537 13555
intro 13556
= 271 132
imp 13558 89
imp 270 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
imp 240 13567
spec 283 5 2325
spec 13568 1 13569
mp 196 2325 8555
intro 13571
mp 5976 8527 13572
mp 240 13570 13573
imp 285 196
+ 153 1
= 13576 132
imp 13577 89
imp 1029 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 291 13583
imp 13584 89
imp 13575 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 5983 196
imp 1536 89
all 13592
imp 13593 89
imp 503 13594
imp 13595 89
imp 13591 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
spec 13599 5 2325
imp 1034 9804
imp 1536 9836
all 13604
imp 9022 9865
all 13606
all 13607
spec 1045 117 2325
spec 13608 17 13609
spec 13605 5 13610
spec 13603 1 13611
mp 275 13612 2325
mp 1041 13602 13613
intro 13614
mp 13601 2325 13615
intro 13616
gen 13617
mp 277 2325 13618
intro 13619
dne 13620
mp 13590 2325 13621
intro 13622
gen 13623
mp 280 13574 13624
intro 13625
dne 13626
mp 1054 2325 13627
intro 13628
= 0 0
imp 196 13630
+ 10919 1
= 13632 17
imp 13633 89
imp 320 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 240 13639
imp 13640 89
imp 13631 13641
imp 13642 89
spec 1052 0 2325
intro 6588
mp 13631 2325 13645
spec 8533 1 8534
mp 240 13647 2325
mp 5975 13648 8549
intro 13649
dne 13650
intro 13651
mp 13640 13646 13652
intro 13653
mp 13643 13644 13654
intro 13655
mp 1054 2325 13656
intro 13657
mp 197 13629 13658
intro 13659
dne 13660
gen 13661
gen 13662
mp 1056 13557 13663
intro 13664
spec 8533 17 8534
= 236 173
imp 13667 89
all 13668
imp 13669 89
imp 191 240
imp 13670 13671
spec 10182 198 10183
spec 13672 17 13673
spec 10186 1 10187
mp 102 13675 8526
mp 246 13674 13676
mp 270 2325 2325
intro 13678
intro 13679
mp 274 2325 13680
intro 13681
dne 13682
mp 270 13677 13683
mp 291 13666 13684
subst 286 17 0 2325 10739
mp 9887 13685 13686
intro 13687
dne 13688
intro 13689
mp 1025 2325 13690
spec 1035 1 2325
mp 275 13692 2325
intro 13693
intro 13694
mp 1038 13691 13695
intro 13696
intro 13697
gen 13698
gen 13699
gen 13700
gen 13701
mp 1046 13665 13702
intro 13703
+ 132 970
= 979 13705
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
+ 374 1310
= 9356 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
spec 13718 1 2325
= 1004 1002
spec 13707 5 2325
+ 132 7028
= 1 13724
refl 1002
law 13726
subst 13725 1002 1004 2325 13727
mp 13722 13723 13728
intro 13729
mp 13709 13721 13730
intro 13731
mp 13720 2325 13732
intro 13733
gen 13734
mp 1007 2325 13735
intro 13736
dne 13737
mp 13712 2325 13738
intro 13739
gen 13740
mp 1010 2325 13741
intro 13742
dne 13743
intro 13744
gen 13745
gen 13746
gen 13747
mp 1024 13704 13748
intro 13749
+ 117 1310
= 1309 13751
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
+ 132 1820
= 11717 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
+ 374 1818
= 13767 13759
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
all 13772
+ 374 1710
= 11737 13774
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
+ 821 5984
+ 643 2541
= 13782 13783
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
* 821 138
+ 650 13791
= 13792 13774
imp 13793 89
all 13794
imp 13795 89
spec 13788 140 2325
* 650 140
+ 643 13798
* 650 25
+ 132 13800
= 13799 13801
spec 13794 25 2325
= 13792 1
+ 643 9589
+ 13805 1818
+ 650 6744
* 821 17
+ 13807 13808
= 13809 1
+ 9394 1818
+ 643 9429
+ 13812 13808
= 13813 1
+ 13767 9390
+ 643 13808
+ 13816 9429
= 13817 1
+ 13759 9390
+ 11793 9429
= 13820 1
+ 12201 132
+ 9400 13822
* 821 140
+ 374 13824
= 1 13825
= 13825 1
+ 9400 12201
+ 132 13828
* 117 821
+ 1143 13830
+ 374 13831
= 13832 1
+ 132 12201
+ 9400 13834
+ 374 13830
+ 1143 13836
+ 1143 1
= 13837 13838
spec 8088 12201 8089
refl 13835
law 13841
subst 13839 13834 13822 13840 13842
+ 374 13838
+ 1143 8086
= 13844 13845
spec 12659 9400 12660
spec 13846 12201 13847
subst 13833 13835 13823 13843 13848
= 13825 8086
= 13824 1
* 650 42
+ 5 117
* 821 13853
= 13854 1
+ 1820 9390
+ 1708 9429
= 13857 1
+ 9400 9390
+ 1143 9429
= 13860 13838
* 1 821
= 1710 13862
spec 66 650 2325
spec 13863 17 13864
refl 13859
law 13866
subst 13861 9390 12201 13865 13867
+ 1 9429
= 13857 13869
spec 13863 1 13864
refl 13856
law 13872
subst 13870 1820 9400 13871 13873
subst 13858 13859 13828 13868 13874
* 821 8
+ 1708 1710
= 13876 13877
* 854 8
+ 5984 2541
= 13879 13880
all 13881
spec 74 650 2325
spec 13882 1 13883
spec 13878 17 13884
subst 13855 13856 13828 13875 13885
= 13824 1710
spec 8127 1 8128
refl 13800
law 13889
subst 13887 25 42 13888 13890
subst 13851 13852 13828 13886 13891
refl 13801
law 13893
subst 13850 13800 13828 13892 13894
subst 13827 13829 13823 13849 13895
subst 13826 13801 13823 13896 13894
+ 9400 132
+ 13898 12201
+ 1143 374
+ 13900 13830
= 13901 1
+ 13900 1
= 13903 13845
* 17 854
+ 13905 5
+ 13906 1
+ 13905 8
= 13907 13908
all 13909
spec 23 9400 2325
spec 13910 132 13911
spec 13904 12201 13912
subst 13902 13835 13823 13843 13913
+ 13898 9390
+ 13900 9429
= 13916 13903
refl 13915
law 13918
subst 13917 9390 12201 13865 13919
= 13820 13869
= 11793 1
+ 132 9400
spec 8088 9400 8089
= 11793 8086
refl 13759
law 13926
subst 13925 1820 9400 13871 13927
subst 13922 13923 13898 13924 13928
refl 13819
law 13930
subst 13921 13759 13898 13929 13931
subst 13821 13915 13899 13920 13932
subst 13821 13899 13823 13914 13933
subst 13821 13823 13801 13897 13934
= 13817 13869
refl 13815
law 13937
subst 13936 13767 13759 2325 13938
subst 13818 13819 13801 13935 13939
+ 12201 374
+ 889 13941
= 1 13817
+ 889 374
+ 13944 12201
* 17 821
+ 13946 643
+ 13947 13830
= 13948 1
+ 374 12201
+ 889 13950
+ 643 13830
+ 13946 13952
+ 13946 1
= 13953 13954
+ 1 643
= 10222 13956
spec 15 374 2325
spec 13957 12201 13958
refl 13951
law 13960
subst 13955 13950 13941 13959 13961
+ 13947 1
+ 13946 10222
= 13963 13964
+ 12811 5
+ 13966 1
+ 12811 8
= 13967 13968
all 13969
spec 23 889 2325
spec 13970 374 13971
spec 13965 12201 13972
subst 13949 13951 13942 13962 13973
+ 13944 9390
+ 13947 9429
= 13976 13963
refl 13975
law 13978
subst 13977 9390 12201 13865 13979
= 13816 1
+ 374 889
spec 13957 889 13958
= 13816 10222
spec 13863 5 13864
refl 13767
law 13986
subst 13984 1818 889 13985 13987
subst 13981 13982 13944 13983 13988
subst 13936 13767 13944 13989 13938
subst 13818 13975 13945 13980 13990
subst 13818 13945 13942 13974 13991
subst 13943 13815 13942 13992 13938
+ 13941 889
+ 13830 643
+ 13995 13946
= 13996 1
+ 12201 13944
+ 13830 13954
+ 13830 1
+ 13946 14000
= 13999 14001
* 132 854
+ 14003 8
+ 14003 1
+ 5 14005
= 14004 14006
all 14007
spec 34 12201 2325
spec 14008 889 14009
spec 14002 374 14010
+ 12201 13982
+ 643 13946
+ 13830 14013
= 14014 14000
refl 14012
law 14016
subst 14015 13982 13944 13983 14017
+ 13995 1
+ 13830 10222
= 14019 14020
+ 14003 5
+ 14022 1
= 14023 14004
all 14024
spec 23 12201 2325
spec 14025 374 14026
spec 14021 889 14027
subst 13997 14012 13998 14018 14028
subst 13997 13998 13942 14011 14029
+ 13941 1818
+ 13995 13808
= 14032 14019
refl 14031
law 14034
subst 14033 1818 889 13985 14035
+ 1 13808
= 13813 14037
= 13812 1
= 13812 10222
refl 9394
law 14041
subst 14040 9390 12201 13865 14042
subst 14039 13950 13941 13959 14043
refl 13811
law 14045
subst 14038 9394 13941 14044 14046
subst 13814 14031 13994 14036 14047
subst 13814 13994 13942 14030 14048
subst 13814 13942 13815 13993 14049
subst 13814 13815 13801 13940 14050
= 13809 14037
refl 13806
law 14053
subst 14052 13805 9394 2325 14054
subst 13810 13811 13801 14051 14055
+ 12249 643
+ 889 14057
= 1 13809
+ 14057 889
* 132 821
+ 14061 650
+ 14062 13946
= 14063 1
+ 889 643
+ 12249 14065
+ 14061 13954
+ 14061 1
+ 13946 14068
= 14067 14069
* 374 854
+ 14071 8
+ 14071 1
+ 5 14073
= 14072 14074
all 14075
spec 34 12249 2325
spec 14076 889 14077
spec 14070 643 14078
+ 643 889
+ 12249 14080
+ 650 13946
+ 14061 14082
= 14083 14068
+ 1 650
= 13132 14085
spec 15 643 2325
spec 14086 889 14087
refl 14081
law 14089
subst 14084 14080 14065 14088 14090
+ 14062 1
+ 14061 13132
= 14092 14093
+ 14071 5
+ 14095 1
= 14096 14072
all 14097
spec 23 12249 2325
spec 14098 643 14099
spec 14094 889 14100
subst 14064 14081 14066 14091 14101
subst 14064 14066 14058 14079 14102
+ 14057 1818
+ 14062 13808
= 14105 14092
refl 14104
law 14107
subst 14106 1818 889 13985 14108
= 13807 1
+ 643 12249
spec 14086 12249 14087
= 13807 13132
spec 13863 117 13864
refl 13805
law 14115
subst 14113 9589 12249 14114 14116
subst 14110 14111 14057 14112 14117
subst 14052 13805 14057 14118 14054
subst 13810 14104 14060 14109 14119
subst 13810 14060 14058 14103 14120
subst 14059 13806 14058 14121 14054
+ 889 12249
+ 643 14123
+ 13946 14061
+ 650 14125
= 14126 1
+ 889 14111
+ 650 14061
+ 13946 14129
= 14130 13954
refl 14128
law 14132
subst 14131 14111 14057 14112 14133
+ 650 13954
+ 13946 13132
= 14135 14136
+ 821 8
+ 5 13137
= 14138 14139
all 14140
spec 34 643 2325
spec 14141 889 14142
spec 14137 12249 14143
subst 14127 14128 14058 14134 14144
= 13792 13132
= 13791 1
* 650 13853
* 821 12638
= 14149 1
+ 1818 9589
+ 13808 6744
= 14152 1
+ 889 9589
+ 13946 6744
= 14155 13954
refl 14154
law 14157
subst 14156 9589 12249 14114 14158
+ 1 6744
= 14152 14160
refl 14151
law 14162
subst 14161 1818 889 13985 14163
subst 14153 14154 14123 14159 14164
* 821 25
+ 13808 1710
= 14166 14167
spec 13882 5 13883
spec 14168 117 14169
subst 14150 14151 14123 14165 14170
= 13791 1710
spec 8824 5 8825
refl 13798
law 14174
subst 14172 140 13853 14173 14175
subst 14147 14148 14123 14171 14176
refl 13799
law 14178
subst 14146 13798 14123 14177 14179
subst 13804 14124 14058 14145 14180
subst 13804 14058 13806 14122 14181
subst 13804 13806 13801 14056 14182
mp 13802 13803 14183
intro 14184
mp 13796 13797 14185
intro 14186
mp 13790 2325 14187
intro 14188
gen 14189
mp 13770 2325 14190
intro 14191
dne 14192
mp 13781 2325 14193
intro 14194
gen 14195
mp 13773 2325 14196
intro 14197
dne 14198
mp 13766 2325 14199
intro 14200
gen 14201
mp 974 2325 14202
intro 14203
dne 14204
mp 13758 2325 14205
intro 14206
gen 14207
mp 977 2325 14208
intro 14209
dne 14210
intro 14211
intro 14212
gen 14213
gen 14214
gen 14215
gen 14216
mp 1000 13750 14217
intro 14218
imp 1138 89
all 14220
imp 14221 89
imp 965 14222
all 14223
imp 1110 89
all 14225
imp 14226 89
ind 965
spec 14225 51 2325
mp 409 14229 7192
intro 14230
mp 14227 14228 14231
imp 7929 89
all 14233
imp 14234 89
spec 14233 8382 2325
s 12182
+ 14237 1
= 14238 7904
imp 14239 89
all 14240
imp 14241 89
+ 7909 12182
= 17 14243
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
imp 14242 14248
imp 14249 89
imp 14250 89
imp 7901 14251
imp 14252 89
imp 14253 89
imp 354 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
imp 1188 14262
s 12249
+ 14264 1
= 14265 933
imp 14266 89
all 14267
imp 14268 89
+ 938 12249
= 17 14270
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
imp 14269 14275
imp 14276 89
imp 14277 89
imp 7940 14278
imp 14279 89
imp 14280 89
imp 354 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 1230 14289
all 14290
spec 961 17 2325
spec 14291 5 14292
spec 14263 1 14293
mp 919 14294 2325
mp 958 14236 14295
intro 14296
mp 14235 2325 14297
intro 14298
gen 14299
mp 964 2325 14300
intro 14301
dne 14302
intro 14303
gen 14304
mp 14224 14232 14305
gen 14306
mp 967 14219 14307
intro 14308
s 11849
+ 14310 1
= 14311 7904
imp 14312 89
all 14313
imp 14314 89
+ 7909 11849
= 17 14316
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 14315 14321
imp 14322 89
imp 14323 89
imp 7901 14324
imp 14325 89
imp 14326 89
imp 354 14327
imp 14328 89
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
* 374 650
s 14336
+ 14337 1
= 14338 10543
imp 14339 89
all 14340
imp 14341 89
+ 10548 14336
= 17 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14342 14348
imp 14349 89
imp 14350 89
imp 10540 14351
imp 14352 89
imp 14353 89
imp 354 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
= 7 520
imp 14363 89
all 14364
imp 14365 89
* 1 520
+ 14367 5
= 643 14368
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 14366 14373
imp 14374 89
imp 14375 373
imp 10537 14376
all 14377
all 14378
imp 14379 89
imp 14350 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 659 373
imp 10650 14388
all 14389
all 14390
imp 14391 89
imp 10669 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
= 854 823
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 820 14405
imp 14406 89
imp 14407 373
imp 814 14408
all 14409
all 14410
imp 14411 89
imp 810 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
all 14420
all 14421
spec 846 5 2325
spec 14422 1 14423
spec 844 248 14424
spec 14400 1292 14425
* 643 821
s 14427
+ 14428 1
= 14429 10656
imp 14430 89
all 14431
imp 14432 89
+ 10661 14427
= 17 14434
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 14433 14439
imp 14440 89
imp 14441 89
imp 10653 14442
imp 14443 89
imp 14444 89
imp 354 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
= 174 3104
imp 14454 89
all 14455
imp 14456 89
imp 14457 5871
all 14458
all 14459
* 650 854
s 14461
+ 14462 1
s 2031
* 14464 5
s 14465
= 14463 14466
imp 14467 89
all 14468
imp 14469 89
* 1 14466
+ 14471 14461
= 17 14472
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 14470 14477
imp 14478 89
imp 14479 89
imp 14460 14480
imp 14481 89
imp 14482 89
imp 354 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
= 117 347
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 345 14496
imp 14497 89
= 374 1655
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
imp 1654 14503
imp 14504 89
imp 12974 14505
imp 10650 14506
all 14507
all 14508
= 117 14434
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 14433 14514
imp 14515 89
imp 14516 89
imp 14509 14517
imp 14518 89
imp 14519 89
imp 14498 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
spec 14489 5 2325
spec 14523 1 2325
= 339 13435
imp 14528 89
all 14529
imp 14530 89
+ 13440 51
= 132 14532
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14531 14537
imp 14538 89
= 236 920
imp 14540 89
all 14541
imp 14542 89
= 236 2067
imp 14544 89
all 14545
imp 14546 89
s 5666
= 7 14548
imp 14549 89
all 14550
imp 14551 89
* 1 14548
+ 14553 5
= 374 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 14552 14559
imp 14560 89
imp 14561 13432
imp 14547 14562
spec 14378 0 2325
spec 14563 51 14564
spec 246 374 2325
mp 14543 14565 14566
mp 14539 14567 2325
mp 354 2325 14568
= 5 650
imp 14570 89
* 378 374
s 14572
= 1203 14573
imp 14574 89
all 14575
imp 14576 89
* 1 14573
+ 14578 1201
= 643 14579
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14577 14584
imp 14585 89
+ 378 1
= 14587 2031
imp 14588 89
all 14589
imp 14590 89
+ 13094 1
= 14592 2928
imp 14593 89
all 14594
imp 14595 89
* 13094 643
s 14597
= 7 14598
imp 14599 89
all 14600
imp 14601 89
* 1 14598
+ 14603 5
= 650 14604
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 14602 14609
imp 14610 89
* 13094 132
s 14612
= 7 14613
imp 14614 89
all 14615
imp 14616 89
* 1 14613
+ 14618 5
= 374 14619
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
imp 14617 14624
imp 14625 89
imp 14611 14626
imp 14596 14627
imp 830 14375
imp 14457 14629
all 14630
spec 14631 6 2325
spec 14628 13862 14632
= 14592 6
imp 14634 89
all 14635
imp 14636 89
imp 10390 14637
spec 180 6 2325
spec 14638 650 14639
mp 1647 14640 2325
mp 14591 14633 14641
* 248 643
s 14643
= 7 14644
imp 14645 89
all 14646
imp 14647 89
* 1 14644
+ 14649 5
= 650 14650
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
imp 14648 14655
imp 14656 89
= 1650 14598
imp 14658 89
all 14659
imp 14660 89
+ 14603 1648
= 650 14662
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
imp 14661 14667
imp 14668 89
imp 14657 14669
imp 6349 14670
* 378 650
s 14672
= 5858 14673
imp 14674 89
all 14675
imp 14676 89
* 1 14673
+ 14678 5856
= 821 14679
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 14677 14684
imp 14685 89
imp 830 14686
imp 2026 14687
all 14688
spec 14689 5 2325
spec 14671 1 14690
mp 1647 14691 2325
all 14631
= 174 3295
imp 14694 89
all 14695
imp 14696 89
imp 14697 864
all 14698
all 14699
= 796 2928
imp 14701 89
all 14702
imp 14703 89
imp 755 14657
imp 14704 14705
imp 14700 14706
= 174 4362
imp 14708 89
all 14709
imp 14710 89
* 173 854
s 14712
= 7 14713
imp 14714 89
all 14715
imp 14716 89
* 1 14713
+ 14718 5
= 1598 14719
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14717 14724
imp 14725 89
imp 14726 830
imp 14711 14727
all 14728
all 14729
imp 14375 830
imp 14457 14731
imp 14730 14732
all 14733
* 173 1598
s 14735
= 7 14736
imp 14737 89
all 14738
imp 14739 89
* 1 14736
+ 14741 5
= 2347 14742
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
imp 14740 14747
imp 14748 89
imp 14749 863
imp 642 14750
all 14751
all 14752
imp 659 863
imp 871 14754
imp 14753 14755
all 14756
all 14757
* 173 2347
s 14759
= 7 14760
imp 14761 89
all 14762
imp 14763 89
* 1 14760
+ 14765 5
= 1567 14766
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 14764 14771
imp 14772 89
= 1598 652
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 649 14778
imp 14779 89
imp 14773 14780
imp 642 14781
all 14782
all 14783
= 821 774
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 772 14789
imp 14790 89
imp 14791 14726
imp 871 14792
imp 14784 14793
all 14794
all 14795
all 14796
* 173 1567
s 14798
= 7 14799
imp 14800 89
all 14801
imp 14802 89
* 1 14799
+ 14804 5
= 2460 14805
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
imp 14803 14810
imp 14811 89
imp 14812 659
imp 642 14813
all 14814
all 14815
imp 878 14749
imp 871 14817
imp 14816 14818
all 14819
all 14820
all 14821
all 14822
= 1962 856
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 853 14828
imp 14829 89
imp 14830 659
imp 642 14831
all 14832
all 14833
= 1567 652
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
imp 649 14839
imp 14840 89
imp 878 14841
imp 871 14842
imp 14834 14843
all 14844
all 14845
all 14846
all 14847
all 14848
spec 887 374 2325
spec 14849 132 14850
spec 14823 117 14851
spec 14797 17 14852
spec 14758 2067 14853
spec 14734 5 14854
spec 14707 1 14855
mp 14693 14856 2325
mp 10537 14857 2325
mp 373 14858 2325
mp 14375 14692 14859
mp 14586 14642 14860
intro 14861
= 25 821
imp 14863 89
all 14864
imp 14865 89
imp 1539 10390
imp 126 14867
spec 215 5 2325
spec 14868 650 14869
= 796 6
imp 14871 89
all 14872
imp 14873 89
imp 14874 126
spec 432 5 2325
spec 14875 650 14876
mp 10537 14877 2325
mp 14866 14870 14878
mp 14571 14879 2325
mp 1647 14862 14880
mp 1215 2325 14881
intro 14882
* 17 1598
s 14884
+ 14885 1
s 6
* 14887 132
s 14888
= 14886 14889
imp 14890 89
all 14891
imp 14892 89
* 1 14889
+ 14894 14884
= 374 14895
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
imp 14893 14900
imp 14901 89
subst 311 5 650 2325 8040
s 2928
* 14904 132
s 14905
= 1650 14906
imp 14907 89
all 14908
imp 14909 89
* 1 14906
+ 14911 1648
= 374 14912
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 14910 14917
imp 14918 89
* 2031 117
s 14920
= 7 14921
imp 14922 89
all 14923
imp 14924 89
* 1 14921
+ 14926 5
= 132 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 14925 14932
imp 14933 89
= 2754 14921
imp 14935 89
all 14936
imp 14937 89
+ 14926 650
= 132 14939
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14938 14944
imp 14945 89
* 2928 132
s 14947
= 2927 14948
imp 14949 89
all 14950
imp 14951 89
* 1 14948
+ 14953 821
= 374 14954
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 14952 14959
imp 14960 89
= 7 14948
imp 14962 89
all 14963
imp 14964 89
+ 14953 5
= 374 14966
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
imp 14965 14971
imp 14972 89
imp 14973 10355
imp 14961 14974
* 3104 374
s 14976
= 174 14977
imp 14978 89
all 14979
imp 14980 89
* 1 14977
+ 14982 17
= 643 14983
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 14981 14988
imp 14989 89
= 7 14977
imp 14991 89
all 14992
imp 14993 89
+ 14982 5
= 643 14995
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14994 15000
imp 15001 89
imp 15002 109
imp 14990 15003
all 15004
= 174 14644
imp 15006 89
all 15007
imp 15008 89
+ 14649 17
= 650 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15009 15015
imp 15016 89
imp 14657 109
imp 15017 15018
all 15019
all 15020
= 821 597
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 595 15026
imp 15027 89
= 821 748
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
imp 747 15033
imp 15034 89
imp 15035 109
imp 15028 15036
all 15037
all 15038
all 15039
spec 761 117 2325
spec 15040 17 15041
spec 15021 650 15042
spec 15005 643 15043
spec 14975 1 15044
* 2031 374
s 15046
= 2754 15047
imp 15048 89
all 15049
imp 15050 89
* 1 15047
+ 15052 650
= 643 15053
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 15051 15058
imp 15059 89
= 2927 2031
imp 15061 89
all 15062
imp 15063 89
= 5342 2928
imp 15065 89
all 15066
imp 15067 89
* 2928 643
s 15069
= 7 15070
imp 15071 89
all 15072
imp 15073 89
* 1 15070
+ 15075 5
= 650 15076
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 15074 15081
imp 15082 89
imp 15083 14973
imp 15068 15084
spec 14631 650 2325
spec 15085 643 15086
spec 97 2067 2325
mp 15064 15087 15088
mp 15060 15089 2325
mp 14946 15045 15090
= 174 560
imp 15092 89
all 15093
imp 15094 89
* 1 560
+ 15096 17
= 374 15097
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
imp 15095 15102
imp 15103 89
subst 15104 5 650 2325 2325
mp 14934 15091 15105
subst 14919 643 1 15106 2325
subst 14902 650 5 14903 15107
mp 1215 2325 15108
intro 15109
mp 14571 14883 15110
intro 15111
dne 15112
intro 15113
intro 15114
gen 15115
gen 15116
mp 10540 2325 15117
mp 14350 15118 2325
intro 15119
mp 14353 14569 15120
intro 15121
mp 14356 14527 15122
intro 15123
mp 14525 14526 15124
intro 15125
intro 15126
mp 14379 2325 2325
intro 15128
intro 15129
mp 14381 2325 15130
intro 15131
dne 15132
mp 14379 15127 15133
intro 15134
mp 14350 2325 2325
intro 15136
intro 15137
mp 14381 2325 15138
intro 15139
dne 15140
mp 14350 15135 15141
intro 15142
mp 14382 15143 2325
mp 14491 2325 15144
intro 15145
gen 15146
mp 14384 2325 15147
intro 15148
dne 15149
mp 14453 2325 15150
intro 15151
gen 15152
mp 14387 14426 15153
intro 15154
dne 15155
intro 15156
mp 810 2325 2325
intro 15158
intro 15159
mp 909 2325 15160
intro 15161
dne 15162
mp 810 15157 15163
intro 15164
mp 907 2325 2325
intro 15166
intro 15167
mp 909 2325 15168
intro 15169
dne 15170
mp 907 15165 15171
intro 15172
mp 910 2325 2325
intro 15174
intro 15175
mp 912 2325 15176
intro 15177
dne 15178
mp 910 15173 15179
intro 15180
mp 912 2325 13382
intro 15182
dne 15183
mp 354 15181 15184
intro 15185
mp 913 15186 2325
mp 14362 2325 15187
intro 15188
gen 15189
mp 915 2325 15190
intro 15191
dne 15192
mp 14335 2325 15193
intro 15194
gen 15195
mp 918 2325 15196
intro 15197
dne 15198
intro 15199
gen 15200
gen 15201
gen 15202
mp 962 14309 15203
intro 15204
* 248 650
s 15206
= 7 15207
imp 15208 89
all 15209
imp 15210 89
* 1 15207
+ 15212 5
= 821 15213
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
imp 15211 15218
imp 15219 89
imp 15220 89
all 15221
imp 863 89
all 15223
imp 15224 89
= 1598 366
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 364 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
all 15235
spec 481 643 2325
spec 15236 374 15237
spec 15225 5 15238
= 174 15207
imp 15240 89
all 15241
imp 15242 89
+ 15212 17
= 821 15244
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 15243 15249
imp 15250 89
* 692 821
s 15252
= 7 15253
imp 15254 89
all 15255
imp 15256 89
* 1 15253
+ 15258 5
= 854 15259
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 15257 15264
imp 15265 89
* 692 643
s 15267
= 174 15268
imp 15269 89
all 15270
imp 15271 89
* 1 15268
+ 15273 17
= 650 15274
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
imp 15272 15279
imp 15280 89
= 7 15268
imp 15282 89
all 15283
imp 15284 89
+ 15273 5
= 650 15286
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 15285 15291
imp 15292 89
imp 15293 109
imp 15281 15294
* 694 650
s 15296
= 174 15297
imp 15298 89
all 15299
imp 15300 89
* 1 15297
+ 15302 17
= 821 15303
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 15301 15308
imp 15309 89
= 7 15297
imp 15311 89
all 15312
imp 15313 89
+ 15302 5
= 821 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 15314 15320
imp 15321 89
imp 15322 109
imp 15310 15323
all 15324
* 248 821
s 15326
= 174 15327
imp 15328 89
all 15329
imp 15330 89
* 1 15327
+ 15332 17
= 854 15333
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 15331 15338
imp 15339 89
= 7 15327
imp 15341 89
all 15342
imp 15343 89
+ 15332 5
= 854 15345
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
imp 15344 15350
imp 15351 89
imp 15352 109
imp 15340 15353
all 15354
all 15355
= 1598 597
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
imp 595 15361
imp 15362 89
= 1598 748
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 747 15368
imp 15369 89
imp 15370 109
imp 15363 15371
all 15372
all 15373
all 15374
spec 761 374 2325
spec 15375 132 15376
spec 15356 17 15377
spec 15325 1 15378
spec 15295 5 15379
imp 15266 15293
imp 8487 15381
imp 814 14727
all 15383
spec 15384 17 2325
spec 15382 1 15385
mp 8472 15386 2325
mp 15220 15387 2325
mp 13093 15380 15388
mp 13270 15389 2325
subst 15266 1 5 15390 2325
mp 15251 2325 15391
intro 15392
gen 15393
mp 15222 15239 15394
intro 15395
dne 15396
intro 15397
intro 15398
intro 15399
gen 15400
gen 15401
gen 15402
gen 15403
gen 15404
gen 15405
gen 15406
mp 888 15205 15407
intro 15408
imp 507 448
imp 240 15410
all 15411
+ 374 17
+ 15413 1
= 15414 5
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 15412 15419
imp 15420 89
imp 15421 89
imp 240 15422
imp 15423 89
imp 15424 89
all 15425
+ 643 117
+ 15427 1
= 15428 5
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 451 15433
imp 15434 89
imp 15435 89
imp 240 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
spec 461 118 2325
spec 15441 5 15442
imp 863 373
imp 1142 15444
all 15445
all 15446
imp 15447 89
imp 1499 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 830 781
imp 814 15457
all 15458
all 15459
imp 15460 89
all 15461
= 8086 5
imp 15463 89
all 15464
imp 15465 89
= 8 374
imp 15467 89
all 15468
imp 15469 89
imp 15470 448
imp 240 15471
all 15472
imp 863 781
imp 1142 15474
all 15475
all 15476
imp 15477 89
all 15478
imp 15479 89
imp 10226 15480
imp 15473 15481
imp 240 15482
= 13132 5
imp 15484 89
all 15485
imp 15486 89
imp 14726 781
imp 642 15488
all 15489
all 15490
imp 15491 89
all 15492
imp 15493 89
imp 15487 15494
imp 451 15495
imp 240 15496
all 15497
= 2347 652
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 649 15503
imp 15504 89
imp 15505 781
imp 642 15506
all 15507
all 15508
imp 15509 89
all 15510
imp 15511 89
imp 13141 15512
imp 451 15513
imp 240 15514
all 15515
all 15516
spec 794 132 2325
spec 15517 117 15518
spec 15498 17 15519
spec 15483 1 15520
mp 240 15521 2325
mp 15412 15522 2325
= 8086 15413
imp 15524 89
all 15525
imp 15526 89
= 10222 15427
imp 15528 89
all 15529
imp 15530 89
imp 15432 10226
imp 15531 15532
= 13132 17
imp 15534 89
all 15535
imp 15536 89
imp 113 15487
imp 15537 15538
all 15539
spec 130 132 2325
spec 15540 12696 15541
spec 15533 1 15542
= 12696 12696
spec 15525 5 2325
refl 12696
law 15546
mp 15544 15545 15547
intro 15548
mp 15527 15543 15549
mp 15418 15550 2325
mp 15466 15523 15551
imp 14726 373
imp 1647 15553
all 15554
all 15555
imp 15556 89
imp 2447 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
s 8587
= 693 15566
imp 15567 89
all 15568
imp 15569 89
* 1 15566
+ 15571 132
= 5 15572
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
imp 15570 15577
imp 15578 89
= 132 14368
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
imp 14366 15584
imp 15585 89
= 117 14368
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 14366 15591
imp 15592 89
imp 15586 15593
imp 1142 15594
all 15595
all 15596
imp 15597 89
imp 15579 15598
imp 15599 89
imp 15600 89
all 15601
imp 15470 555
imp 240 15603
all 15604
imp 10230 628
imp 240 15606
all 15607
* 920 132
s 15609
= 174 15610
imp 15611 89
all 15612
imp 15613 89
* 1 15610
+ 15615 17
= 5 15616
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 15614 15621
imp 15622 89
= 374 652
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
imp 649 15628
imp 15629 89
imp 15630 666
imp 1647 15631
all 15632
all 15633
imp 15634 89
imp 15623 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 444 15640
imp 15608 15641
imp 291 15642
imp 444 511
imp 240 15644
all 15645
= 5 13263
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
imp 13262 15651
imp 15652 89
= 643 823
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
imp 820 15658
imp 15659 89
= 117 823
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 820 15665
imp 15666 89
imp 15660 15667
imp 642 15668
all 15669
all 15670
imp 15671 89
imp 15653 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 507 15677
imp 15646 15678
imp 503 15679
all 15680
spec 682 1 2325
spec 681 5 15682
spec 15681 117 15683
spec 15643 17 15684
mp 316 15685 2325
mp 15605 15686 2325
= 15428 17
imp 15688 89
all 15689
imp 15690 89
= 118 15427
imp 15692 89
all 15693
imp 15694 89
+ 650 132
= 133 15696
imp 15697 89
all 15698
imp 15699 89
+ 15696 1
= 15701 5
imp 15702 89
all 15703
imp 15704 89
imp 15705 766
imp 15700 15706
= 8086 17
imp 15708 89
all 15709
imp 15710 89
imp 113 15466
imp 15711 15712
all 15713
spec 130 17 2325
spec 15714 15413 15715
spec 15707 5 15716
+ 17 374
= 15718 15413
spec 15693 374 2325
spec 8127 374 8128
mp 15719 15720 15721
intro 15722
mp 15695 15717 15723
mp 15691 15724 2325
mp 122 15687 15725
imp 14749 373
imp 2062 15727
all 15728
all 15729
imp 15730 89
imp 2585 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
spec 15737 1 2325
imp 863 15593
imp 1142 15741
all 15742
all 15743
imp 15744 89
imp 15579 15745
imp 15746 89
spec 15560 17 2325
mp 15579 2325 2325
= 374 14650
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 14648 15754
imp 15755 89
= 132 14650
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
imp 14648 15761
imp 15762 89
imp 15756 15763
imp 10027 15764
= 374 823
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 820 15770
imp 15771 89
imp 15660 15772
imp 2062 15773
all 15774
spec 15775 5 2325
spec 15765 1 15776
mp 1142 15777 2325
* 248 854
s 15779
= 7 15780
imp 15781 89
all 15782
imp 15783 89
* 1 15780
+ 15785 5
= 1598 15786
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
imp 15784 15791
imp 15792 89
imp 15793 15756
imp 10027 15794
imp 14749 15660
imp 2062 15796
all 15797
spec 15798 5 2325
spec 15795 1 15799
mp 1142 15800 2325
mp 863 15801 2325
mp 15586 15778 15802
intro 15803
intro 15804
gen 15805
gen 15806
mp 15744 15749 15807
intro 15808
mp 15747 15748 15809
intro 15810
mp 15562 15740 15811
intro 15812
intro 15813
mp 15597 2325 2325
intro 15815
intro 15816
mp 15599 2325 15817
intro 15818
dne 15819
mp 15597 15814 15820
intro 15821
intro 15749
intro 15823
mp 15599 2325 15824
intro 15825
dne 15826
mp 15579 15822 15827
intro 15828
mp 15600 15829 2325
mp 15739 2325 15830
intro 15831
gen 15832
mp 15602 15726 15833
intro 15834
dne 15835
mp 15565 2325 15836
intro 15837
gen 15838
mp 15462 15552 15839
intro 15840
dne 15841
intro 15842
mp 15418 2325 2325
intro 15844
intro 15845
mp 15420 2325 15846
intro 15847
dne 15848
mp 15418 15843 15849
intro 15850
mp 15412 2325 2325
intro 15852
intro 15853
mp 15420 2325 15854
intro 15855
dne 15856
mp 15412 15851 15857
intro 15858
mp 15421 2325 2325
intro 15860
intro 15861
mp 15423 2325 15862
intro 15863
dne 15864
mp 15421 15859 15865
intro 15866
mp 240 2325 2325
intro 15868
intro 15869
mp 15423 2325 15870
intro 15871
dne 15872
mp 240 15867 15873
intro 15874
mp 15424 15875 2325
mp 15456 2325 15876
intro 15877
gen 15878
mp 15426 15443 15879
intro 15880
dne 15881
gen 15882
gen 15883
gen 15884
gen 15885
mp 847 15409 15886
intro 15887
imp 830 15593
imp 9957 15889
all 15890
all 15891
imp 15892 89
all 15893
imp 15894 89
imp 444 15895
all 15896
= 25 17
imp 15898 89
all 15899
imp 15900 89
spec 15896 5 2325
spec 97 5 2325
mp 15901 15902 15903
intro 15904
= 174 692
imp 15906 89
all 15907
imp 15908 89
imp 15909 15889
all 15910
all 15911
imp 15912 89
all 15913
imp 15914 89
imp 270 15915
imp 15896 15916
all 15917
= 2 17
imp 15919 89
all 15920
imp 15921 89
imp 358 782
all 15923
all 15924
imp 15925 89
all 15926
imp 15927 89
imp 15922 15928
ind 15896
= 0 366
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 364 15935
imp 15936 89
imp 14375 15937
imp 358 15938
all 15939
all 15940
spec 15926 0 2325
= 174 17
imp 15943 89
all 15944
imp 15945 89
spec 186 5 2325
= 796 0
imp 15948 89
all 15949
imp 15950 89
imp 102 10390
imp 15951 15952
spec 13150 0 13151
spec 15953 5 15954
mp 358 15955 2325
spec 102 5 2325
mp 15922 15956 15957
mp 15946 15947 15958
intro 15959
dne 15960
intro 15961
intro 15962
gen 15963
gen 15964
mp 15941 15942 15965
intro 15966
intro 15967
mp 15929 15930 15968
mp 444 2325 2325
= 174 694
imp 15971 89
all 15972
imp 15973 89
imp 863 666
imp 15974 15975
all 15976
all 15977
imp 15978 89
all 15979
imp 15980 89
imp 14657 89
all 15982
imp 830 89
all 15984
imp 15985 89
= 854 366
imp 15987 89
all 15988
imp 15989 89
imp 15990 89
imp 364 15991
imp 15992 89
imp 15993 89
all 15994
imp 15995 89
all 15996
spec 481 374 2325
spec 15997 132 15998
spec 15986 5 15999
imp 14726 15667
imp 924 16001
all 16002
all 16003
imp 16004 89
all 16005
imp 16006 89
* 692 374
s 16008
= 174 16009
imp 16010 89
all 16011
imp 16012 89
* 1 16009
+ 16014 17
= 5 16015
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
imp 16013 16020
imp 16021 89
imp 15772 15667
imp 814 16023
all 16024
all 16025
imp 16026 89
imp 16022 16027
imp 16028 89
imp 16029 89
all 16030
= 59 643
imp 16032 89
all 16033
imp 16034 89
imp 15470 16035
imp 240 16036
all 16037
* 694 643
s 16039
= 174 16040
imp 16041 89
all 16042
imp 16043 89
* 1 16040
+ 16045 17
= 5 16046
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
imp 16044 16051
imp 16052 89
= 643 856
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
imp 853 16058
imp 16059 89
= 117 856
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
imp 853 16065
imp 16066 89
imp 16060 16067
imp 1142 16068
all 16069
all 16070
imp 16071 89
imp 16053 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
imp 15470 16077
imp 16038 16078
imp 1566 16079
= 59 650
imp 16081 89
all 16082
imp 16083 89
imp 444 16084
imp 240 16085
all 16086
= 5 15244
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
imp 15243 16092
imp 16093 89
= 650 14719
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
imp 14717 16099
imp 16100 89
= 117 14719
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 14717 16106
imp 16107 89
imp 16101 16108
imp 642 16109
all 16110
all 16111
imp 16112 89
imp 16094 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 10230 16118
imp 16087 16119
imp 5905 16120
all 16121
= 821 652
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 649 16127
imp 16128 89
imp 16129 666
imp 642 16130
all 16131
all 16132
imp 16133 89
imp 638 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
imp 444 16139
imp 631 16140
imp 291 16141
all 16142
all 16143
spec 682 5 2325
spec 16144 117 16145
spec 16122 17 16146
spec 16080 1 16147
mp 503 16148 2325
= 8 650
imp 16150 89
all 16151
imp 16152 89
imp 16153 16035
imp 240 16154
spec 16155 1 2325
mp 240 16156 2325
= 133 643
imp 16158 89
all 16159
imp 16160 89
= 25 374
imp 16162 89
all 16163
imp 16164 89
imp 15466 113
imp 16165 16166
spec 130 1 2325
spec 129 117 16168
spec 16167 374 16169
mp 507 16170 2325
mp 16161 16171 2325
mp 10230 16157 16172
intro 16173
intro 16174
gen 16175
mp 514 16149 16176
= 13132 132
imp 16178 89
all 16179
imp 16180 89
imp 13141 113
imp 14866 16182
spec 129 643 16168
spec 16183 117 16184
* 692 650
s 16186
= 7 16187
imp 16188 89
all 16189
imp 16190 89
* 1 16187
+ 16192 5
= 821 16193
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 16191 16198
imp 16199 89
= 8 821
imp 16201 89
all 16202
imp 16203 89
imp 16200 16204
= 8 854
imp 16206 89
all 16207
imp 16208 89
imp 863 16209
all 16210
= 8 1598
imp 16212 89
all 16213
imp 16214 89
imp 15232 16215
all 16216
all 16217
spec 687 643 2325
spec 16218 374 16219
spec 16211 17 16220
spec 16205 1 16221
mp 14657 16222 2325
mp 16153 16185 16223
mp 16181 16224 2325
mp 507 16177 16225
imp 14749 16067
imp 7898 16227
all 16228
all 16229
imp 16230 89
all 16231
imp 16232 89
spec 16231 1 2325
= 5 374
imp 16235 89
= 796 650
imp 16237 89
all 16238
imp 16239 89
= 643 15345
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 15344 16245
imp 16246 89
= 132 15345
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
imp 15344 16252
imp 16253 89
imp 16247 16254
imp 16240 16255
= 374 14719
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 14717 16261
imp 16262 89
imp 16101 16263
imp 1647 16264
all 16265
spec 16266 5 2325
spec 16256 1 16267
mp 814 16268 2325
* 248 1598
s 16270
= 7 16271
imp 16272 89
all 16273
imp 16274 89
* 1 16271
+ 16276 5
= 2347 16277
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
imp 16275 16282
imp 16283 89
imp 16284 16247
imp 16240 16285
imp 14773 16101
imp 1647 16287
all 16288
spec 16289 5 2325
spec 16286 1 16290
mp 814 16291 2325
mp 14726 16292 2325
mp 15772 16269 16293
intro 16294
= 25 643
imp 16296 89
all 16297
imp 16298 89
spec 14868 374 14869
spec 14875 374 14876
mp 924 16301 2325
mp 16299 16300 16302
mp 16236 16303 2325
mp 814 16295 16304
mp 15667 2325 16305
intro 16306
* 6 821
s 16308
= 174 16309
imp 16310 89
all 16311
imp 16312 89
* 1 16309
+ 16314 17
= 132 16315
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
imp 16313 16320
imp 16321 89
subst 311 5 374 2325 8040
* 920 854
s 16324
= 7 16325
imp 16326 89
all 16327
imp 16328 89
* 1 16325
+ 16330 5
= 1598 16331
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
imp 16329 16336
imp 16337 89
* 2067 821
s 16339
= 7 16340
imp 16341 89
all 16342
imp 16343 89
* 1 16340
+ 16345 5
= 132 16346
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
imp 16344 16351
imp 16352 89
= 693 16325
imp 16354 89
all 16355
imp 16356 89
+ 16330 132
= 1598 16358
imp 16359 89
all 16360
imp 16361 89
imp 16362 89
imp 16357 16363
imp 16364 89
* 2067 1598
s 16366
= 2066 16367
imp 16368 89
all 16369
imp 16370 89
* 1 16367
+ 16372 374
= 2347 16373
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
imp 16371 16378
imp 16379 89
= 7 16367
imp 16381 89
all 16382
imp 16383 89
+ 16372 5
= 2347 16385
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
imp 16384 16390
imp 16391 89
imp 16392 9274
imp 16380 16393
* 2031 2347
s 16395
= 174 16396
imp 16397 89
all 16398
imp 16399 89
* 1 16396
+ 16401 17
= 1567 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
imp 16400 16407
imp 16408 89
= 7 16396
imp 16410 89
all 16411
imp 16412 89
+ 16401 5
= 1567 16414
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 16413 16419
imp 16420 89
imp 16421 109
imp 16409 16422
all 16423
* 248 1567
s 16425
= 174 16426
imp 16427 89
all 16428
imp 16429 89
* 1 16426
+ 16431 17
= 2460 16432
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
imp 16430 16437
imp 16438 89
= 7 16426
imp 16440 89
all 16441
imp 16442 89
+ 16431 5
= 2460 16444
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
imp 16443 16449
imp 16450 89
imp 16451 109
imp 16439 16452
all 16453
all 16454
= 1962 597
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 595 16460
imp 16461 89
= 1962 748
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 747 16467
imp 16468 89
imp 16469 109
imp 16462 16470
all 16471
all 16472
all 16473
spec 761 854 2325
spec 16474 821 16475
spec 16455 374 16476
spec 16424 117 16477
spec 16394 1 16478
mp 16365 16479 2325
mp 16338 16480 2325
subst 16353 117 1 16481 2325
intro 16482
* 6 1598
s 16484
= 174 16485
imp 16486 89
all 16487
imp 16488 89
* 1 16485
+ 16490 17
= 2347 16491
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
imp 16489 16496
imp 16497 89
refl 374
law 16499
subst 3967 374 5 16323 16500
subst 16498 5 374 16501 2325
mp 16338 16483 16502
subst 16322 374 5 16323 16503
mp 15667 2325 16504
intro 16505
mp 16236 16307 16506
intro 16507
dne 16508
intro 16509
intro 16510
gen 16511
gen 16512
mp 16004 16234 16513
intro 16514
intro 16515
mp 16026 2325 2325
intro 16517
intro 16518
mp 16028 2325 16519
intro 16520
dne 16521
mp 16026 16516 16522
intro 16523
mp 16022 2325 2325
intro 16525
intro 16526
mp 16028 2325 16527
intro 16528
dne 16529
mp 16022 16524 16530
intro 16531
mp 16029 16532 2325
mp 16233 2325 16533
intro 16534
gen 16535
mp 16031 16226 16536
intro 16537
dne 16538
mp 16007 2325 16539
intro 16540
gen 16541
mp 15983 16000 16542
intro 16543
dne 16544
mp 15981 2325 16545
intro 16546
gen 16547
mp 15894 15970 16548
intro 16549
dne 16550
intro 16551
= 25 173
imp 16553 89
all 16554
imp 16555 89
imp 191 113
imp 16556 16557
spec 129 198 16168
spec 16558 17 16559
spec 107 1 2325
mp 107 16560 16561
mp 270 16562 2325
mp 444 16552 16563
intro 16564
intro 16565
gen 16566
mp 15918 15969 16567
mp 15897 15905 16568
intro 16569
intro 16570
intro 16571
gen 16572
gen 16573
gen 16574
gen 16575
mp 795 15888 16576
intro 16577
+ 605 5
= 16579 374
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
imp 747 16584
imp 16585 89
+ 605 17
= 16587 374
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
imp 595 16592
imp 16593 89
= 796 16009
imp 16595 89
all 16596
imp 16597 89
* 16009 1
+ 16599 117
= 16600 643
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
imp 16598 16605
imp 16606 89
= 7 16009
imp 16608 89
all 16609
imp 16610 89
+ 16599 5
= 16612 643
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 16611 16617
imp 16618 89
imp 16619 1538
imp 16607 16620
* 16040 1
+ 16622 17
= 16623 650
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
imp 16044 16628
imp 16629 89
= 7 16040
imp 16631 89
all 16632
imp 16633 89
+ 16622 5
= 16635 650
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
imp 16634 16640
imp 16641 89
imp 16642 109
imp 16630 16643
all 16644
= 718 821
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
imp 717 16650
imp 16651 89
= 254 821
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
imp 252 16657
imp 16658 89
imp 16659 109
imp 16652 16660
all 16661
all 16662
spec 737 132 2325
spec 16663 359 16664
spec 16645 5 16665
spec 16621 1 16666
+ 16014 5
= 643 16668
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 16611 16673
imp 16674 89
imp 16675 16619
* 645 1
+ 16677 5
= 16678 650
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 649 16683
imp 16684 89
imp 659 16685
all 16686
= 821 366
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 364 16692
imp 16693 89
= 464 821
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 364 16699
imp 16700 89
imp 16694 16701
all 16702
all 16703
spec 742 132 2325
spec 16704 117 16705
spec 16687 17 16706
spec 16676 5 16707
mp 604 16708 2325
mp 16594 16667 16709
spec 16676 1 16707
mp 755 16711 2325
mp 16586 16710 16712
intro 16713
intro 16714
gen 16715
gen 16716
gen 16717
gen 16718
gen 16719
mp 762 16578 16720
intro 16721
mp 364 2325 2325
intro 16723
intro 16724
mp 372 2325 16725
intro 16726
dne 16727
mp 364 2325 16728
mp 370 2325 2325
intro 16730
intro 16731
mp 372 2325 16732
intro 16733
dne 16734
spec 16589 1 2325
* 563 5
+ 16737 17
= 16738 1
subst 9837 132 366 2325 10358
= 16738 42
= 605 596
spec 66 360 2325
spec 16742 1 16743
refl 464
law 16745
subst 16741 463 365 16744 16746
subst 16739 366 132 16740 16747
mp 465 16736 16748
intro 16749
mp 16591 2325 16750
intro 16751
gen 16752
mp 369 16735 16753
intro 16754
dne 16755
mp 468 16729 16756
intro 16757
intro 16758
gen 16759
gen 16760
gen 16761
gen 16762
mp 743 16722 16763
intro 16764
imp 704 89
all 16766
+ 699 17
= 700 16768
= 8823 8126
imp 16770 5206
spec 10350 17 10351
spec 16771 699 16772
+ 12951 132
= 16774 1
* 694 1
+ 16776 117
+ 12951 117
= 16777 16778
imp 444 1538
imp 126 16780
spec 219 5 2325
spec 16781 1 16782
= 796 694
imp 16784 89
all 16785
imp 16786 89
= 693 920
imp 16788 89
all 16789
imp 16790 89
+ 1162 117
= 16792 643
+ 16776 132
= 16794 643
imp 16795 209
imp 16793 16796
imp 16791 16797
= 2066 2067
imp 16799 89
all 16800
imp 16801 89
+ 1667 132
= 16803 650
* 920 1
+ 16805 374
= 16806 650
imp 16807 209
imp 16804 16808
imp 16802 16809
all 16810
= 2030 2031
imp 16812 89
all 16813
imp 16814 89
+ 2068 374
= 16816 821
* 2067 1
+ 16818 17
= 16819 821
imp 16820 209
imp 16817 16821
imp 16815 16822
all 16823
all 16824
= 693 2928
imp 16826 89
all 16827
imp 16828 89
+ 2032 117
= 16830 854
* 2031 1
+ 16832 17
= 16833 854
imp 16834 209
imp 16831 16835
imp 16829 16836
all 16837
all 16838
all 16839
all 10281
spec 712 374 2325
spec 16841 132 16842
spec 16840 17 16843
spec 16825 117 16844
spec 16811 1 16845
spec 16798 5 16846
mp 16787 16847 2325
mp 704 16848 2325
mp 701 16849 2325
mp 113 16783 16850
= 2066 920
imp 16852 89
all 16853
imp 16854 89
= 16774 643
= 16777 643
imp 16857 444
imp 16856 16858
imp 16855 16859
= 2030 2067
imp 16861 89
all 16862
imp 16863 89
+ 1667 374
= 16865 650
+ 16805 132
= 16867 650
imp 16868 209
imp 16866 16869
imp 16864 16870
all 16871
= 2754 2031
imp 16873 89
all 16874
imp 16875 89
+ 2068 643
= 16877 821
imp 16878 16821
imp 16876 16879
all 16880
all 16881
spec 16840 117 16843
spec 16882 17 16883
spec 16872 5 16884
spec 16860 1 16885
mp 698 16886 2325
mp 701 16887 2325
mp 704 16888 2325
mp 209 16851 16889
subst 311 5 1 16890 8040
subst 7832 1 5 16891 7852
refl 16768
law 16893
subst 16779 5 1 16892 16894
= 1 16792
refl 703
law 16897
subst 16896 703 374 2325 16898
subst 9388 703 16768 16895 16899
subst 16775 374 16768 16900 2325
mp 16769 16773 16901
mp 10729 2325 16902
intro 16903
gen 16904
mp 16767 2325 16905
intro 16906
dne 16907
mp 37 2325 16908
intro 16909
gen 16910
mp 721 2325 16911
intro 16912
dne 16913
intro 16914
mp 729 2325 2325
intro 16916
intro 16917
mp 731 2325 16918
intro 16919
dne 16920
mp 729 16915 16921
intro 16922
mp 252 2325 2325
intro 16924
intro 16925
mp 731 2325 16926
intro 16927
dne 16928
mp 252 16923 16929
intro 16930
mp 732 16931 2325
intro 16932
mp 722 2325 2325
intro 16934
intro 16935
mp 724 2325 16936
intro 16937
dne 16938
mp 722 16933 16939
intro 16940
mp 717 2325 2325
intro 16942
intro 16943
mp 724 2325 16944
intro 16945
dne 16946
mp 717 16941 16947
intro 16948
mp 725 16949 2325
intro 16950
intro 16951
gen 16952
gen 16953
gen 16954
gen 16955
mp 738 16765 16956
intro 16957
s 16774
+ 16959 1
= 16960 16774
imp 16961 89
all 16962
imp 16963 89
spec 186 700 2325
+ 16792 1
= 16966 16774
imp 16967 89
all 16968
imp 16969 89
= 16960 16792
imp 16971 89
all 16972
imp 16973 89
+ 13308 374
s 16975
+ 16976 1
+ 8876 132
= 16977 16978
imp 16979 89
all 16980
imp 16981 89
+ 16978 1
= 16983 5
imp 16984 89
all 16985
imp 16986 89
= 16977 5
imp 16988 89
all 16989
imp 16990 89
imp 16987 16991
imp 16982 16992
* 2067 132
+ 16994 643
s 16995
+ 16996 1
= 16997 17
imp 16998 89
all 16999
imp 17000 89
= 16997 5
imp 17002 89
all 17003
imp 17004 89
imp 113 17005
imp 17001 17006
all 17007
s 700
spec 130 17009 2325
spec 17008 703 17010
spec 16993 700 17011
+ 12951 694
+ 17013 1
= 17014 16792
imp 17015 89
all 17016
imp 17017 89
= 16960 17013
imp 17019 89
all 17020
imp 17021 89
+ 13308 920
= 16977 17023
imp 17024 89
all 17025
imp 17026 89
+ 17023 1
= 17028 5
imp 17029 89
all 17030
imp 17031 89
imp 17032 16991
imp 17027 17033
+ 699 692
spec 17008 17035 17010
spec 17034 703 17036
+ 12951 692
+ 17038 1
= 17039 17013
imp 17040 89
all 17041
imp 17042 89
= 16960 17038
imp 17044 89
all 17045
imp 17046 89
+ 13308 694
= 16977 17048
imp 17049 89
all 17050
imp 17051 89
+ 17048 1
= 17053 5
imp 17054 89
all 17055
imp 17056 89
imp 17057 16991
imp 17052 17058
+ 699 248
spec 17008 17060 17010
spec 17059 17035 17061
= 17009 17060
= 16959 1
imp 17064 16991
spec 115 17009 2325
spec 17065 17060 17066
= 1 17038
addS 699 117
law 17069
refl 17060
law 17071
subst 17068 17060 17009 17070 17072
mp 17063 17067 17073
mp 17047 17062 17074
+ 12951 1
= 17076 12951
imp 17077 89
all 17078
imp 17079 89
+ 13308 1
= 17081 13308
imp 17082 89
all 17083
imp 17084 89
+ 13308 5
= 17053 17086
imp 17087 89
all 17088
imp 17089 89
imp 10418 17090
imp 17085 17091
+ 16994 1
= 17093 16994
imp 17094 89
all 17095
imp 17096 89
+ 16994 17
+ 17098 1
+ 16994 5
= 17099 17100
imp 17101 89
all 17102
imp 17103 89
imp 113 17104
imp 17097 17105
all 17106
+ 15046 1
= 17108 117
imp 17109 89
all 17110
imp 17111 89
+ 15046 17
+ 17113 1
= 17114 140
imp 17115 89
all 17116
imp 17117 89
imp 113 17118
imp 17112 17119
all 17120
all 17121
spec 149 699 2325
spec 17122 699 17123
spec 17107 248 17124
spec 17092 692 17125
spec 97 699 2325
mp 17080 17126 17127
mp 698 17128 2325
mp 17043 17075 17129
mp 17022 17037 17130
+ 1162 1
= 17132 16792
imp 17133 89
all 17134
imp 17135 89
= 17014 1162
imp 17137 89
all 17138
imp 17139 89
= 17028 8876
imp 17141 89
all 17142
imp 17143 89
= 8877 5
imp 17145 89
all 17146
imp 17147 89
imp 17148 17032
imp 17144 17149
+ 16994 2067
+ 17151 1
= 17152 17
imp 17153 89
all 17154
imp 17155 89
= 17152 5
imp 17157 89
all 17158
imp 17159 89
imp 113 17160
imp 17156 17161
all 17162
spec 130 17035 2325
spec 17163 702 17164
spec 17150 703 17165
* 694 173
+ 17167 1
= 17168 1162
imp 17169 89
all 17170
imp 17171 89
= 17014 17167
imp 17173 89
all 17174
imp 17175 89
* 920 248
= 17028 17177
imp 17178 89
all 17179
imp 17180 89
+ 17177 1
= 17182 5
imp 17183 89
all 17184
imp 17185 89
imp 17186 17032
imp 17181 17187
* 692 6
spec 17163 17189 17164
spec 17188 702 17190
= 17035 17189
= 17013 1
imp 17193 17032
spec 115 17035 2325
spec 17194 17189 17195
= 1 17167
mulS 692 5
law 17198
refl 17189
law 17200
subst 17197 17189 17035 17199 17201
mp 17192 17196 17202
mp 17176 17191 17203
= 17182 1667
imp 17205 89
all 17206
imp 17207 89
imp 10390 17208
imp 13307 17209
= 2754 2067
imp 17211 89
all 17212
imp 17213 89
= 8890 2068
imp 17215 89
all 17216
imp 17217 89
imp 113 17218
imp 17214 17219
all 17220
= 2927 117
imp 17222 89
all 17223
imp 17224 89
* 2031 17
+ 17226 1
= 17227 153
imp 17228 89
all 17229
imp 17230 89
imp 113 17231
imp 17225 17232
all 17233
all 17234
spec 162 692 2325
spec 17235 692 17236
spec 17221 6 17237
spec 17210 1 17238
mp 13303 17239 13341
mp 191 17240 2325
mp 17172 17204 17241
mp 17140 17166 17242
= 703 703
spec 17134 17 2325
mp 17244 17245 16898
intro 17246
mp 17136 17243 17247
mp 17018 17131 17248
mp 16974 17012 17249
= 703 700
= 16792 1
imp 17252 16987
spec 115 703 2325
spec 17253 700 17254
= 1 16774
refl 700
law 17257
subst 17256 700 374 2325 17258
subst 17252 374 700 17259 2325
mp 17251 17255 17260
mp 16970 17250 17261
mp 16964 16965 17262
intro 17263
imp 209 89
spec 690 1 2325
spec 689 5 17266
mp 17265 17267 2325
mp 191 17264 17268
intro 17269
dne 17270
intro 17271
intro 17272
intro 17273
gen 17274
gen 17275
gen 17276
gen 17277
gen 17278
gen 17279
mp 713 16958 17280
intro 17281
imp 7832 89
spec 215 1 2325
spec 214 5 17284
imp 452 444
spec 211 5 2325
spec 17286 1 17287
mp 205 17288 2325
mp 209 17285 17289
imp 1538 126
spec 115 5 2325
spec 17291 1 17292
subst 7832 1 5 2325 7852
mp 109 17293 17294
mp 113 2325 17295
intro 17296
mp 17283 17290 17297
intro 17298
gen 17299
gen 17300
mp 691 17282 17301
intro 17302
+ 5 365
= 17304 132
spec 16163 365 2325
* 5 563
+ 17 17307
= 17308 1
spec 10986 365 10987
subst 17309 366 132 16740 17310
mp 17305 17306 17311
intro 17312
mp 16165 2325 17313
intro 17314
gen 17315
mp 369 16735 17316
intro 17317
dne 17318
intro 17319
gen 17320
gen 17321
gen 17322
gen 17323
mp 688 17303 17324
intro 17325
s 10305
* 17327 1
* 16009 17
s 17329
= 17328 17330
imp 17331 89
all 17332
imp 17333 89
imp 1029 17334
all 17335
imp 17336 89
all 17337
imp 209 511
imp 240 17339
all 17340
* 6 643
s 17342
* 17343 1
* 14644 17
s 17345
= 17344 17346
imp 17347 89
all 17348
imp 17349 89
imp 270 17350
all 17351
imp 17352 89
all 17353
imp 17354 89
imp 17341 17355
imp 503 17356
spec 577 17 2325
spec 17357 5 17358
mp 291 17359 2325
mp 631 17360 2325
+ 16014 117
= 5 17362
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
imp 16598 17367
imp 17368 89
imp 830 15667
imp 814 17370
all 17371
all 17372
imp 17373 89
imp 17369 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
s 16737
* 562 374
+ 17381 17
* 17380 17382
+ 374 17383
= 17384 597
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
imp 595 17389
imp 17390 89
* 16040 117
s 17392
* 16039 650
+ 17394 132
* 17393 17395
+ 650 17396
= 17397 652
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
imp 649 17402
imp 17403 89
imp 659 17404
imp 642 17405
all 17406
all 17407
imp 17408 89
imp 17391 17409
imp 17410 89
s 463
* 359 132
+ 17413 5
* 17412 17414
+ 132 17415
spec 17377 17416 2325
= 25 562
imp 17418 89
all 17419
imp 17420 89
imp 126 14874
spec 180 5 2325
spec 17422 359 17423
= 133 562
imp 17425 89
all 17426
imp 17427 89
= 25 132
imp 17429 89
all 17430
imp 17431 89
imp 15466 126
imp 10221 17433
= 133 17
imp 17435 89
all 17436
imp 17437 89
imp 113 766
imp 17438 17439
all 17440
spec 130 5 2325
spec 17441 117 17442
spec 17434 359 17443
mp 17432 17444 2325
+ 5666 1
= 17446 562
imp 17447 89
all 17448
imp 17449 89
= 133 5666
imp 17451 89
all 17452
imp 17453 89
* 51 374
= 8086 17455
imp 17456 89
all 17457
imp 17458 89
+ 17455 1
= 17460 5
imp 17461 89
all 17462
imp 17463 89
imp 17464 15466
imp 17459 17465
= 10222 17
imp 17467 89
all 17468
imp 17469 89
imp 113 10226
imp 17470 17471
all 17472
spec 130 117 2325
spec 17473 5286 17474
spec 17466 359 17475
= 117 5286
imp 9274 15466
spec 115 117 2325
spec 17478 5286 17479
= 1 5666
refl 5286
law 17482
subst 17481 5286 117 5671 17483
mp 17477 17480 17484
mp 17454 17476 17485
= 133 132
imp 17487 89
all 17488
imp 17489 89
= 17460 699
imp 17491 89
all 17492
imp 17493 89
imp 15466 17494
imp 10173 17495
= 236 694
imp 17497 89
all 17498
imp 17499 89
+ 5284 1
= 17501 1162
imp 17502 89
all 17503
imp 17504 89
imp 113 17505
imp 17500 17506
all 17507
= 17501 153
imp 17509 89
all 17510
imp 17511 89
imp 113 17512
imp 291 17513
all 17514
all 17515
spec 162 51 2325
spec 17516 173 17517
spec 17508 117 17518
spec 17496 117 17519
spec 246 17 2325
mp 10169 17520 17521
spec 97 117 2325
mp 17490 17522 17523
mp 17450 17486 17524
mp 17428 17445 17525
mp 17421 17424 17526
mp 595 2325 17527
* 1 17414
+ 17529 132
* 17530 360
+ 17531 5
= 17416 17532
spec 17386 17530 2325
s 605
* 17535 17382
+ 374 17536
* 1 17382
+ 17538 374
* 17539 563
+ 17540 17
= 17537 17541
s 16599
* 16008 643
+ 17544 5
* 17543 17545
+ 643 17546
* 1 17545
+ 17548 643
* 17549 16009
+ 17550 5
= 17547 17551
all 17552
s 16622
* 16039 17
+ 17555 5
* 17554 17556
+ 17 17557
* 1 17556
+ 17559 17
* 17560 16040
+ 17561 5
= 17558 17562
all 17563
all 17564
spec 590 359 2325
spec 17565 132 17566
spec 17553 5 17567
spec 17542 1 17568
mp 17533 17534 17569
intro 17570
mp 17388 17528 17571
intro 17572
mp 17391 2325 17573
= 16677 17396
imp 17575 89
all 17576
imp 17577 89
* 15207 1
= 17579 5
imp 17580 89
all 17581
imp 17582 89
+ 821 5
= 17584 15244
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
imp 15243 17589
imp 17590 89
imp 17583 17591
imp 15251 17592
+ 17544 117
* 17330 17594
= 174 15253
imp 17596 89
all 17597
imp 17598 89
+ 15258 17
= 854 17600
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
imp 17599 17605
imp 17606 89
* 15253 1
= 17608 5
imp 17609 89
all 17610
imp 17611 89
+ 854 5
= 17613 17600
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 17599 17618
imp 17619 89
imp 17612 17620
imp 17607 17621
all 17622
= 174 15780
imp 17624 89
all 17625
imp 17626 89
+ 15785 17
= 1598 17628
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
imp 17627 17633
imp 17634 89
* 15780 1
= 17636 5
imp 17637 89
all 17638
imp 17639 89
+ 1598 5
= 17641 17628
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
imp 17627 17646
imp 17647 89
imp 17640 17648
imp 17635 17649
all 17650
all 17651
= 2347 597
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
imp 595 17657
imp 17658 89
+ 2347 5
= 17660 597
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
imp 595 17665
imp 17666 89
imp 609 17667
imp 17659 17668
all 17669
all 17670
all 17671
spec 623 643 2325
spec 17672 374 17673
spec 17652 5 17674
spec 17623 1 17675
spec 17593 17595 17676
mp 659 17677 2325
= 16677 17393
imp 17679 89
all 17680
imp 17681 89
* 920 650
s 17683
* 17684 132
s 17685
= 17579 17686
imp 17687 89
all 17688
imp 17689 89
* 17686 5
= 17579 17691
imp 17692 89
all 17693
imp 17694 89
imp 17690 17695
= 17608 17
imp 17697 89
all 17698
imp 17699 89
= 17608 69
imp 17701 89
all 17702
imp 17703 89
imp 17700 17704
all 17705
spec 429 17327 2325
spec 17706 17330 17707
spec 17696 17594 17708
* 6 650
s 17710
* 17711 1
= 17712 17686
imp 17713 89
all 17714
imp 17715 89
imp 9825 17716
spec 17717 5 2325
mp 642 17718 2325
mp 17682 17709 17719
mp 17578 17678 17720
intro 17721
intro 17722
gen 17723
gen 17724
mp 17408 17574 17725
intro 17726
mp 17411 17417 17727
intro 17728
mp 17379 2325 17729
intro 17730
gen 17731
mp 17338 17361 17732
intro 17733
dne 17734
intro 17735
intro 17736
intro 17737
gen 17738
gen 17739
gen 17740
gen 17741
mp 683 17326 17742
intro 17743
mp 595 2325 2325
intro 17745
intro 17746
mp 603 2325 17747
intro 17748
dne 17749
mp 595 2325 17750
mp 601 2325 2325
intro 17752
intro 17753
mp 603 2325 17754
intro 17755
dne 17756
+ 643 17
= 17758 17362
imp 17759 89
all 17760
imp 17761 89
= 16599 17
imp 17763 89
all 17764
+ 650 117
+ 16045 132
= 17766 17767
imp 17768 89
all 17769
imp 17770 89
* 8 16009
+ 17772 117
= 17758 17773
spec 17769 8 2325
* 18 16040
+ 17776 132
= 8126 17777
* 5 16009
+ 17779 117
refl 643
law 17781
subst 3987 643 17780 2325 17782
* 17 16040
+ 17784 132
+ 17785 1
= 17786 17777
* 16040 5
= 1 17788
refl 16599
law 17790
subst 17789 16599 17 2325 17791
subst 286 17 16599 17792 10739
+ 17785 17788
= 17794 1
* 1 11851
* 5 11851
+ 375 117
+ 17797 17798
+ 5 17799
+ 7952 17800
+ 17796 17801
+ 1 17802
= 1 17777
= 17777 1
+ 17797 375
+ 5 17806
+ 7952 17807
+ 17796 17808
+ 1 17809
+ 17810 117
* 374 643
* 5 17812
* 17 17812
+ 17814 10730
+ 17 17815
+ 1068 17816
+ 17813 17817
+ 5 17818
+ 17819 132
= 17820 1
+ 17809 117
+ 1 17822
+ 17818 132
+ 5 17824
= 17825 8
= 17824 1
+ 17808 117
+ 17796 17828
+ 17817 132
+ 17813 17830
+ 17813 1
= 17831 17832
= 17830 1
+ 17807 117
+ 7952 17835
+ 17816 132
+ 1068 17837
= 17838 11985
= 17837 1
+ 17806 117
+ 5 17841
+ 17815 132
+ 17 17843
= 17844 25
+ 17815 1
+ 17814 12054
= 17846 17847
* 643 650
* 117 17849
+ 17850 5
+ 17851 1
+ 17850 8
= 17852 17853
all 17854
spec 23 17797 2325
spec 17855 375 17856
spec 17848 117 17857
refl 17842
law 17859
subst 17845 17841 17799 17858 17860
+ 17816 1
+ 17 17846
= 17862 17863
+ 117 8
= 164 17865
all 17866
spec 23 5 2325
spec 17867 17806 17868
spec 17864 117 17869
subst 17840 17842 17800 17861 17870
refl 17836
law 17872
subst 17839 17835 17800 17871 17873
+ 17817 1
+ 1068 17862
= 17875 17876
+ 12202 1
+ 12201 8
= 17878 17879
all 17880
spec 23 7952 2325
spec 17881 17807 17882
spec 17877 117 17883
subst 17834 17836 17801 17874 17884
refl 17829
law 17886
subst 17833 17828 17801 17885 17887
+ 17818 1
+ 17813 17875
= 17889 17890
* 17 17849
+ 17892 5
+ 17893 1
+ 17892 8
= 17894 17895
all 17896
spec 23 17796 2325
spec 17897 17808 17898
spec 17891 117 17899
subst 17827 17829 17802 17888 17900
refl 17823
law 17902
subst 17826 17822 17802 17901 17903
+ 17819 1
+ 5 17889
= 17905 17906
spec 23 1 2325
spec 22 17809 17908
spec 17907 117 17909
subst 17821 17823 17803 17904 17910
= 17777 8823
= 17776 1
+ 11851 374
+ 51 17914
* 13 17915
+ 5 17
+ 17812 643
+ 51 17918
* 17917 17919
= 17920 1
+ 17796 7952
+ 1 17922
+ 17923 17807
+ 17813 1068
+ 5 17925
+ 17926 17816
= 17927 1
+ 17922 17807
+ 1 17929
+ 17925 17816
+ 5 17931
= 17932 8
+ 17925 1
+ 17813 11985
= 17934 17935
spec 17897 7952 17898
spec 17936 17807 17937
refl 17930
law 17939
subst 17933 17929 17809 17938 17940
+ 17926 1
+ 5 17934
= 17942 17943
spec 22 17922 17908
spec 17944 17807 17945
subst 17928 17930 17810 17941 17946
* 1 17915
* 5 17915
+ 17948 17949
* 5 17919
* 17 17919
+ 17951 17952
= 17953 1
+ 17923 17949
+ 17926 17952
= 17956 17942
= 17952 1
* 5 17914
+ 8420 17959
* 17 17918
+ 5230 17961
= 17962 1
+ 5 17959
+ 17 17961
= 17965 25
+ 17812 1
* 17 17967
+ 17814 70
= 17968 17969
spec 8441 11851 8442
spec 17970 374 17971
refl 17964
law 17973
subst 17966 17959 17806 17972 17974
+ 1 17961
= 17962 17976
refl 17960
law 17978
subst 17977 8420 5 8425 17979
subst 17963 17964 17807 17975 17980
spec 8437 17914 8443
subst 17958 17960 17807 17981 17982
refl 17955
law 17984
subst 17957 17949 17807 17983 17985
+ 1 17952
= 17953 17987
= 17951 1
* 1 17914
+ 52 17990
* 5 17918
+ 8420 17992
= 17993 1
+ 1 17990
+ 5 17992
= 17996 8
* 5 17967
+ 17813 59
= 17998 17999
spec 74 1 2325
spec 73 11851 18001
spec 18000 374 18002
refl 17995
law 18004
subst 17997 17990 17922 18003 18005
+ 1 17992
= 17993 18007
spec 53 1 2325
refl 17991
law 18010
subst 18008 52 1 18009 18011
subst 17994 17995 17923 18006 18012
= 10982 10989
spec 73 51 18001
spec 18014 17914 18015
subst 17989 17991 17923 18013 18016
refl 17950
law 18018
subst 17988 17948 17923 18017 18019
subst 17954 17955 17924 17986 18020
* 17917 1
+ 59 70
= 18022 18023
spec 80 1 2325
spec 79 5 18025
spec 18024 17915 18026
subst 17921 17950 17924 18021 18027
subst 17921 17924 17810 17947 18028
* 13 16009
* 17917 16040
= 18031 18022
= 16040 1
+ 17914 51
+ 17918 51
= 18035 1
+ 51 374
+ 11851 18037
+ 17812 236
+ 51 17967
= 18039 18040
+ 17849 8
+ 17849 1
+ 5 18043
= 18042 18044
all 18045
spec 34 11851 2325
spec 18046 51 18047
spec 18041 374 18048
+ 11851 12686
+ 643 51
+ 17812 18051
= 18052 17967
spec 13957 51 13958
refl 18050
law 18055
subst 18053 12686 18037 18054 18056
+ 17918 1
+ 17812 10222
= 18058 18059
+ 17849 5
+ 18061 1
= 18062 18042
all 18063
spec 23 11851 2325
spec 18064 374 18065
spec 18060 51 18066
subst 18036 18050 18038 18057 18067
subst 18036 18038 17915 18049 18068
s 17914
= 1 18035
+ 17914 0
s 18072
+ 17918 0
s 18074
= 18075 198
add0 17914
law 18077
refl 18073
law 18079
subst 18076 18072 17914 18078 18080
addS 17914 0
law 18082
subst 18036 18073 18070 18081 18083
refl 18034
law 18085
subst 18071 18034 18070 18084 18086
= 16040 198
= 16039 1
* 8797 374
* 18037 643
= 18091 1
+ 374 11851
spec 13957 11851 13958
+ 17455 11851
* 51 643
+ 18096 17812
+ 1 17812
= 18097 18098
spec 56 374 2325
refl 18095
law 18101
subst 18099 17455 374 18100 18102
* 18037 1
+ 55 970
= 18104 18105
spec 5309 132 5310
spec 18106 374 18107
subst 18092 18095 18093 18103 18108
subst 18092 18093 17914 18094 18109
= 16039 10603
= 694 1
= 1 12686
= 12686 1
= 12345 198
add0 132
law 18116
refl 8831
law 18118
subst 18115 8830 132 18117 18119
addS 132 0
law 18121
subst 18114 8831 692 18120 18122
refl 8827
law 18124
subst 18113 8827 692 18123 18125
subst 18112 8827 8797 12689 18126
refl 16008
law 18128
subst 18111 692 8797 18127 18129
subst 18089 18090 17914 18110 18130
refl 16009
law 18132
subst 18088 16008 17914 18131 18133
subst 18033 18070 18034 18087 18134
subst 18033 18034 17915 18069 18135
refl 18030
law 18137
subst 18032 16009 17915 18136 18138
= 17776 16045
spec 10986 1 10987
refl 17772
law 18142
subst 18140 8 13 18141 18143
subst 17913 18030 17916 18139 18144
subst 17913 17916 17810 18029 18145
refl 17773
law 18147
subst 17912 17772 17810 18146 18148
subst 17805 17811 17803 17911 18149
subst 17804 17773 17803 18150 18148
+ 17800 17923
+ 10730 132
+ 17814 18153
+ 17 18154
+ 18155 17926
= 18156 1
+ 7952 17799
+ 17796 18158
+ 1 18159
+ 5 18160
+ 1068 18154
+ 17813 18162
+ 5 18163
+ 17 18164
= 18165 1
+ 5 18159
+ 1 18167
+ 17 18163
+ 5 18169
= 18170 8
= 18169 1
+ 5 18158
+ 17796 18173
+ 17 18162
+ 17813 18175
= 18176 17832
+ 17 11985
+ 1068 25
= 18178 18179
+ 5 118
= 17865 18181
all 18182
spec 34 5 2325
spec 18183 7952 18184
spec 18180 17799 18185
refl 18174
law 18187
subst 18177 18173 17801 18186 18188
+ 17 17832
+ 17813 25
= 18190 18191
spec 18183 17796 18184
spec 18192 18158 18193
subst 18172 18174 17802 18189 18194
refl 18168
law 18196
subst 18171 18167 17802 18195 18197
spec 18183 1 18184
spec 32 18159 18199
subst 18166 18168 17803 18198 18200
+ 17799 17923
+ 5 18202
+ 18154 17926
+ 17 18204
= 18205 25
= 18204 1
+ 7952 17798
+ 17796 18208
+ 1 18209
+ 17797 18210
+ 1068 18153
+ 17813 18212
+ 5 18213
+ 17814 18214
= 18215 1
+ 17797 18209
+ 1 18217
+ 17814 18213
+ 5 18219
= 18220 8
= 18219 1
+ 17797 18208
+ 17796 18223
+ 17814 18212
+ 17813 18225
= 18226 17832
+ 17814 11985
+ 17814 1
+ 1068 18229
= 18228 18230
+ 17850 1
+ 5 18232
= 17853 18233
all 18234
spec 34 17797 2325
spec 18235 7952 18236
spec 18231 17798 18237
refl 18224
law 18239
subst 18227 18223 18158 18238 18240
+ 17814 17832
+ 17813 18229
= 18242 18243
spec 18235 17796 18236
spec 18244 18208 18245
subst 18222 18224 18159 18241 18246
refl 18218
law 18248
subst 18221 18217 18159 18247 18249
+ 17814 8
+ 5 18229
= 18251 18252
spec 18235 1 18236
spec 18253 18209 18254
subst 18216 18218 18160 18250 18255
+ 17798 17923
+ 17797 18257
+ 18153 17926
+ 17814 18259
= 18260 18229
= 18259 1
+ 17796 11946
+ 1 18263
+ 375 18264
+ 17813 9393
+ 5 18266
+ 10730 18267
= 18268 1
+ 375 18263
+ 1 18270
+ 10730 18266
+ 5 18272
= 18273 8
= 18272 1
+ 375 11946
+ 17796 18276
+ 10730 9393
+ 17813 18278
= 18279 17832
+ 10730 11985
+ 1068 12054
= 18281 18282
+ 12249 8
+ 12249 1
+ 5 18285
= 18284 18286
all 18287
spec 34 375 2325
spec 18288 7952 18289
spec 18283 117 18290
refl 18277
law 18292
subst 18280 18276 18208 18291 18293
+ 10730 17832
+ 17813 12054
= 18295 18296
spec 18288 17796 18289
spec 18297 11946 18298
subst 18275 18277 18209 18294 18299
refl 18271
law 18301
subst 18274 18270 18209 18300 18302
+ 10730 8
+ 5 12054
= 18304 18305
spec 18288 1 18289
spec 18306 18263 18307
subst 18269 18271 18210 18303 18308
+ 117 17923
+ 375 18310
+ 132 17926
+ 10730 18312
= 18313 12054
= 18312 1
+ 117 17922
+ 1 18316
+ 132 17925
+ 5 18318
= 18319 8
= 18318 1
+ 17796 11994
+ 17813 9397
= 18323 17832
refl 18322
law 18325
subst 18324 11994 11946 11995 18326
+ 132 17832
+ 17813 133
= 18328 18329
+ 374 8
+ 5 8086
= 18331 18332
all 18333
spec 34 117 2325
spec 18334 17796 18335
spec 18330 7952 18336
subst 18321 18322 18263 18327 18337
refl 18317
law 18339
subst 18320 18316 18263 18338 18340
spec 18334 1 18335
spec 12680 17922 18342
subst 18315 18317 18264 18341 18343
refl 18311
law 18345
subst 18314 18310 18264 18344 18346
+ 18153 1
+ 10730 133
= 18348 18349
+ 12250 1
= 18351 18284
all 18352
spec 23 375 2325
spec 18353 117 18354
spec 18350 17923 18355
subst 18262 18311 18265 18347 18356
subst 18262 18265 18210 18309 18357
refl 18258
law 18359
subst 18261 18257 18210 18358 18360
+ 18154 1
+ 17814 18348
= 18362 18363
spec 17855 17798 17856
spec 18364 17923 18365
subst 18207 18258 18211 18361 18366
subst 18207 18211 18160 18256 18367
refl 18203
law 18369
subst 18206 18202 18160 18368 18370
+ 18155 1
+ 17 18362
= 18372 18373
spec 17867 17799 17868
spec 18374 17923 18375
subst 18157 18203 18161 18371 18376
subst 18157 18161 17803 18201 18377
+ 17800 16599
+ 18155 17788
= 18380 18372
= 17788 1
* 17915 1
* 17919 5
= 18384 1
* 17914 1
+ 55 18386
* 17918 5
+ 340 18388
= 18389 1
+ 1 18386
+ 5 18388
= 18392 8
= 18388 1
* 11851 1
+ 18395 970
* 17812 5
+ 18397 1308
= 18398 1
+ 17796 970
+ 17813 1308
= 18401 17832
refl 18400
law 18403
subst 18402 970 7952 11917 18404
+ 1 1308
= 18398 18406
= 18397 1
* 132 7952
* 374 1068
= 18410 1
* 5683 374
* 375 1
* 5 970
= 18413 18414
spec 85 132 11911
spec 18415 374 18416
* 1003 374
* 968 643
= 18419 10603
spec 8098 1 8099
refl 18418
law 18422
subst 18420 1003 5683 18421 18423
= 1 18419
all 11924
spec 86 132 2325
spec 18426 1 18427
spec 12593 374 18428
subst 18425 18418 18409 18429 18423
subst 18411 18418 18412 18424 18430
subst 18411 18412 17796 18417 18431
* 132 970
* 374 1308
= 18434 970
refl 18433
law 18436
subst 18435 970 7952 11917 18437
* 17812 1
* 374 1310
= 18439 18440
spec 18426 374 18427
spec 18441 1 18442
subst 18408 18433 18409 18438 18443
subst 18408 18409 17796 18432 18444
refl 18396
law 18446
subst 18407 18395 17796 18445 18447
subst 18399 18400 17922 18405 18448
* 17918 1
+ 18439 1310
= 18450 18451
* 18061 1
* 17849 1
+ 18454 59
= 18453 18455
all 18456
spec 80 11851 2325
spec 18457 374 18458
spec 18452 1 18459
subst 18394 18396 17922 18449 18460
refl 18391
law 18462
subst 18393 18386 17922 18461 18463
+ 1 18388
= 18389 18465
refl 18387
law 18467
subst 18466 55 1 7164 18468
subst 18390 18391 17923 18464 18469
* 17919 1
+ 55 18450
= 18471 18472
spec 5309 17914 5310
spec 18473 1 18474
subst 18385 18387 17923 18470 18475
= 17788 64
subst 18477 16009 17915 18136 17791
subst 18382 18383 17923 18476 18478
refl 18379
law 18480
subst 18381 16599 17923 18479 18481
+ 1 17788
= 17794 18483
= 17785 1
= 17785 8823
= 17784 1
= 17784 70
refl 17779
law 18489
subst 18488 16009 17915 18136 18490
subst 18487 17949 17807 17983 18491
refl 17780
law 18493
subst 18486 17779 17807 18492 18494
subst 18485 17835 17800 17871 18495
+ 17780 16599
refl 18497
law 18498
subst 18484 17780 17800 18496 18499
subst 17795 18379 18152 18482 18500
subst 17795 18152 17803 18378 18501
subst 17795 17803 17773 18151 18502
subst 17787 16599 17 17793 18503
subst 17778 17780 643 17783 18504
mp 17774 17775 18505
intro 18506
mp 17771 2325 18507
intro 18508
gen 18509
mp 17765 2325 18510
intro 18511
dne 18512
mp 17762 2325 18513
intro 18514
gen 18515
mp 600 17757 18516
intro 18517
dne 18518
mp 614 17751 18519
intro 18520
intro 18521
intro 18522
gen 18523
gen 18524
gen 18525
gen 18526
gen 18527
mp 624 17744 18528
intro 18529
* 797 1523
+ 117 18531
= 18532 1
* 1 8361
* 1 1294
* 17 1892
* 1 18536
+ 17 1294
+ 5 18538
+ 18537 18539
+ 18535 18540
+ 18534 18541
+ 64 18542
* 5 1523
+ 18544 117
* 18545 692
+ 18546 17
= 1 18547
= 18547 1
+ 18537 18538
+ 18535 18550
+ 18534 18551
+ 64 18552
+ 18553 5
* 5 1292
* 5 7128
* 117 6954
* 5 18557
+ 117 7128
+ 18558 18559
+ 18556 18560
+ 18555 18561
+ 12026 18562
+ 18563 17
= 18564 1
+ 18552 5
+ 64 18566
+ 18562 17
+ 12026 18568
+ 12026 1
= 18569 18570
= 18568 1
+ 18551 5
+ 18534 18573
+ 18561 17
+ 18555 18575
+ 18555 1
= 18576 18577
= 18575 1
+ 18550 5
+ 18535 18580
+ 18560 17
+ 18556 18582
+ 18556 1
= 18583 18584
= 18582 1
+ 18538 5
+ 18537 18587
+ 18559 17
+ 18558 18589
+ 18558 1
= 18590 18591
= 18589 1
+ 5 1294
+ 17 18594
+ 117 25
+ 17 118
= 18596 18597
spec 12681 5 12682
spec 18598 1294 18599
+ 1294 5
+ 17 18601
+ 7128 17
+ 117 18603
= 18604 118
spec 11890 5 11891
refl 18602
law 18607
subst 18605 18601 18594 18606 18608
+ 18559 1
+ 117 11888
= 18610 18611
spec 12699 1294 12700
spec 18612 5 18613
subst 18593 18602 18595 18609 18614
subst 18593 18595 18539 18600 18615
refl 18588
law 18617
subst 18592 18587 18539 18616 18618
+ 18560 1
+ 18558 18610
= 18620 18621
* 374 374
* 132 18623
* 17 18624
+ 18625 5
+ 18626 1
+ 18625 8
= 18627 18628
all 18629
spec 23 18537 2325
spec 18630 18538 18631
spec 18622 5 18632
subst 18586 18588 18540 18619 18633
refl 18581
law 18635
subst 18585 18580 18540 18634 18636
+ 18561 1
+ 18556 18620
= 18638 18639
* 17 11851
+ 18641 5
+ 18642 1
+ 18641 8
= 18643 18644
all 18645
spec 23 18535 2325
spec 18646 18550 18647
spec 18640 5 18648
subst 18579 18581 18541 18637 18649
refl 18574
law 18651
subst 18578 18573 18541 18650 18652
+ 18562 1
+ 18555 18638
= 18654 18655
* 17 928
+ 18657 5
+ 18658 1
+ 18657 8
= 18659 18660
all 18661
spec 23 18534 2325
spec 18662 18551 18663
spec 18656 5 18664
subst 18572 18574 18542 18653 18665
refl 18567
law 18667
subst 18571 18566 18542 18666 18668
+ 18563 1
+ 12026 18654
= 18670 18671
+ 18601 1
+ 1294 8
= 18673 18674
all 18675
spec 23 64 2325
spec 18676 18552 18677
spec 18672 5 18678
subst 18565 18567 18543 18669 18679
= 18547 42
= 18546 1
+ 18535 17
+ 64 18683
* 18684 8082
+ 18556 117
+ 12026 18686
* 18687 8797
= 18688 1
+ 64 18534
+ 18690 18551
+ 12026 18555
+ 18692 1
+ 12026 18577
= 18693 18694
spec 18676 18534 18677
spec 18695 18551 18696
* 64 8082
* 18683 8082
+ 18698 18699
* 12026 8797
* 18686 8797
+ 18701 18702
= 18703 1
+ 18690 18699
+ 18692 18702
= 18706 18693
= 18702 1
+ 18535 18537
+ 18709 18538
+ 18556 18558
+ 18711 1
+ 18556 18591
= 18712 18713
spec 18646 18537 18647
spec 18714 18538 18715
* 18535 8082
* 17 8082
+ 18717 18718
* 18556 8797
* 117 8797
+ 18720 18721
= 18722 1
+ 18709 18718
+ 18711 18721
= 18725 18712
= 18721 1
+ 5230 1294
+ 5232 7128
= 18729 11889
refl 18728
law 18731
subst 18730 5230 17 5238 18732
spec 5250 117 5256
subst 18727 18728 18538 18733 18734
refl 18724
law 18736
subst 18726 18718 18538 18735 18737
+ 1 18721
= 18722 18739
= 18720 1
* 18535 51
* 18535 117
+ 18742 18743
* 18556 51
* 18556 132
+ 18745 18746
= 18747 1
+ 18535 18743
+ 18556 18746
= 18750 18584
= 18746 1
* 1294 117
* 1 18753
* 7128 132
* 5 18755
= 18756 59
* 7128 1
* 117 1003
= 18758 18759
spec 11975 117 11976
spec 18760 117 18761
refl 18754
law 18763
subst 18757 18753 18536 18762 18764
* 18556 1
* 5 18758
= 18766 18767
spec 85 1294 11911
spec 18768 117 18769
subst 18752 18754 18537 18765 18770
refl 18749
law 18772
subst 18751 18743 18537 18771 18773
+ 1 18746
= 18747 18775
spec 53 18535 2325
refl 18744
law 18778
subst 18776 18742 18535 18777 18779
subst 18748 18749 18709 18774 18780
* 18556 236
+ 18745 18766
= 18782 18783
* 18641 8
* 18641 5
* 18641 1
+ 18786 18787
= 18785 18788
all 18789
spec 74 18535 2325
spec 18790 51 18791
spec 18784 117 18792
subst 18741 18744 18709 18781 18793
refl 18719
law 18795
subst 18740 18717 18709 18794 18796
subst 18723 18724 18710 18738 18797
* 18686 1
+ 18766 292
= 18799 18800
* 18642 1
+ 18787 59
= 18802 18803
all 18804
spec 80 18535 2325
spec 18805 17 18806
spec 18801 8082 18807
subst 18708 18719 18710 18798 18808
subst 18708 18710 18551 18716 18809
refl 18705
law 18811
subst 18707 18699 18551 18810 18812
+ 1 18702
= 18703 18814
= 18701 1
* 64 51
* 64 117
+ 18817 18818
* 12026 51
* 12026 132
+ 18820 18821
= 18822 1
+ 64 18818
+ 12026 18821
= 18825 18570
* 12026 1
* 5 70
= 18827 18828
spec 85 5 11911
spec 18829 117 18830
refl 18824
law 18832
subst 18826 18818 18534 18831 18833
+ 1 18821
= 18822 18835
spec 53 64 2325
refl 18819
law 18838
subst 18836 18817 64 18837 18839
subst 18823 18824 18690 18834 18840
* 12026 236
+ 18820 18827
= 18842 18843
* 1294 8
* 1294 5
+ 18846 12028
= 18845 18847
all 18848
spec 74 64 2325
spec 18849 51 18850
spec 18844 117 18851
subst 18816 18819 18690 18841 18852
refl 18700
law 18854
subst 18815 18698 18690 18853 18855
subst 18704 18705 18691 18813 18856
* 18687 1
+ 18827 18799
= 18858 18859
* 18601 1
+ 12028 59
= 18861 18862
all 18863
spec 80 64 2325
spec 18864 18683 18865
spec 18860 8082 18866
subst 18689 18700 18691 18857 18867
subst 18689 18691 18553 18697 18868
* 18684 248
* 18687 692
= 18871 18858
refl 18870
law 18873
subst 18872 248 8082 8844 18874
* 1 692
= 18546 18876
= 18545 1
+ 64 18535
+ 18879 17
+ 12026 18556
+ 18881 1
+ 12026 18584
= 18882 18883
spec 18676 18535 18677
spec 18884 17 18885
= 18545 8126
= 18544 1
* 1 18594
* 5 25
+ 12026 59
= 18890 18891
spec 73 5 18001
spec 18892 1294 18893
= 18544 59
= 1523 1
= 1523 42
refl 580
law 18898
subst 18897 492 1294 12167 18899
subst 18896 18601 18594 18606 18900
refl 583
law 18902
subst 18895 580 18594 18901 18903
subst 18888 18889 18879 18894 18904
refl 584
law 18906
subst 18887 583 18879 18905 18907
subst 18878 18880 18684 18886 18908
refl 585
law 18910
subst 18877 584 18684 18909 18911
subst 18682 18870 18685 18875 18912
subst 18682 18685 18553 18869 18913
refl 586
law 18915
subst 18681 585 18553 18914 18916
subst 18549 18554 18543 18680 18917
subst 18548 586 18543 18918 18916
+ 18537 18594
+ 18535 18920
+ 18534 18921
+ 64 18922
+ 17 18923
+ 17 7128
+ 18558 18925
+ 18556 18926
+ 18555 18927
+ 12026 18928
+ 117 18929
= 18930 1
+ 17 18922
+ 64 18932
+ 117 18928
+ 12026 18934
= 18935 18570
= 18934 1
+ 17 18921
+ 18534 18938
+ 117 18927
+ 18555 18940
= 18941 18577
= 18940 1
+ 17 18920
+ 18535 18944
+ 117 18926
+ 18556 18946
= 18947 18584
= 18946 1
+ 18537 18595
+ 117 18925
+ 18558 18951
= 18952 18591
refl 18950
law 18954
subst 18953 18595 18539 18600 18955
+ 117 18591
+ 18558 118
= 18957 18958
spec 12681 18537 12682
spec 18959 18594 18960
subst 18949 18950 18540 18956 18961
refl 18945
law 18963
subst 18948 18944 18540 18962 18964
+ 117 18584
+ 18556 118
= 18966 18967
spec 12681 18535 12682
spec 18968 18920 18969
subst 18943 18945 18541 18965 18970
refl 18939
law 18972
subst 18942 18938 18541 18971 18973
+ 117 18577
+ 18555 118
= 18975 18976
spec 12681 18534 12682
spec 18977 18921 18978
subst 18937 18939 18542 18974 18979
refl 18933
law 18981
subst 18936 18932 18542 18980 18982
+ 117 18570
+ 12026 118
= 18984 18985
spec 12681 64 12682
spec 18986 18922 18987
subst 18931 18933 18543 18983 18988
= 18532 118
= 18531 1
+ 1 1189
+ 51 18992
* 18993 18594
+ 5 12579
+ 51 18995
* 18996 18925
= 18997 1
+ 18534 18709
+ 64 18999
+ 18594 19000
+ 18555 18711
+ 12026 19002
+ 18925 19003
= 19004 1
+ 18537 1294
+ 18535 19006
+ 18534 19007
+ 64 19008
+ 5 19009
+ 18558 7128
+ 18556 19011
+ 18555 19012
+ 12026 19013
+ 17 19014
= 19015 1
+ 5 19008
+ 64 19017
+ 17 19013
+ 12026 19019
= 19020 18570
= 19019 1
+ 5 19007
+ 18534 19023
+ 17 19012
+ 18555 19025
= 19026 18577
= 19025 1
+ 5 19006
+ 18535 19029
+ 17 19011
+ 18556 19031
= 19032 18584
+ 17 18591
+ 18558 25
= 19034 19035
spec 18183 18537 18184
spec 19036 1294 19037
refl 19030
law 19039
subst 19033 19029 18920 19038 19040
+ 17 18584
+ 18556 25
= 19042 19043
spec 18183 18535 18184
spec 19044 19006 19045
subst 19028 19030 18921 19041 19046
refl 19024
law 19048
subst 19027 19023 18921 19047 19049
+ 17 18577
+ 18555 25
= 19051 19052
spec 18183 18534 18184
spec 19053 19007 19054
subst 19022 19024 18922 19050 19055
refl 19018
law 19057
subst 19021 19017 18922 19056 19058
+ 17 18570
+ 12026 25
= 19060 19061
spec 18183 64 18184
spec 19062 19008 19063
subst 19016 19018 18923 19059 19064
+ 1294 19000
+ 5 19066
+ 7128 19003
+ 17 19068
= 19069 25
= 19068 1
+ 1294 18999
+ 64 19072
+ 7128 19002
+ 12026 19074
= 19075 18570
= 19074 1
+ 1294 18709
+ 18534 19078
+ 7128 18711
+ 18555 19080
= 19081 18577
= 19080 1
+ 1294 18537
+ 18535 19084
+ 7128 18558
+ 18556 19086
= 19087 18584
spec 11890 18537 11891
refl 19085
law 19090
subst 19088 19084 19006 19089 19091
+ 7128 18584
+ 18556 11888
= 19093 19094
+ 11851 8
+ 11851 1
+ 5 19097
= 19096 19098
all 19099
spec 34 1294 2325
spec 19100 18535 19101
spec 19095 18537 19102
subst 19083 19085 19007 19092 19103
refl 19079
law 19105
subst 19082 19078 19007 19104 19106
+ 7128 18577
+ 18555 11888
= 19108 19109
spec 19100 18534 19101
spec 19110 18709 19111
subst 19077 19079 19008 19107 19112
refl 19073
law 19114
subst 19076 19072 19008 19113 19115
+ 7128 18570
+ 12026 11888
= 19117 19118
spec 19100 64 19101
spec 19119 18999 19120
subst 19071 19073 19009 19116 19121
refl 19067
law 19123
subst 19070 19066 19009 19122 19124
+ 18925 1
+ 17 11888
= 19126 19127
spec 17867 1294 17868
spec 19128 19000 19129
subst 19005 19067 19010 19125 19130
subst 19005 19010 18923 19065 19131
* 51 18594
* 18992 18594
+ 19133 19134
* 51 18925
* 18995 18925
+ 19136 19137
= 19138 1
+ 18594 19134
+ 18925 19137
= 19141 19126
= 19137 1
+ 18534 18537
+ 18879 19144
+ 18555 18558
+ 18881 19146
= 19147 1
+ 18535 19144
+ 64 19149
+ 18556 19146
+ 12026 19151
= 19152 18570
+ 18556 18577
+ 18555 18584
= 19154 19155
+ 18641 1
+ 5 19157
= 18644 19158
all 19159
spec 34 18535 2325
spec 19160 18534 19161
spec 19156 18537 19162
refl 19150
law 19164
subst 19153 19149 18999 19163 19165
spec 18884 19144 18885
subst 19148 19150 19000 19166 19167
* 1189 18594
+ 18889 19169
* 5 18925
* 12579 18925
+ 19171 19172
= 19173 1
+ 18879 19169
+ 18881 19172
= 19176 18882
= 19172 1
* 1189 5
* 1189 1294
+ 19179 19180
* 12579 17
* 12579 7128
+ 19182 19183
= 19184 1
+ 18534 19180
+ 18555 19183
= 19187 18577
= 19183 1
* 117 1294
* 1 19190
* 132 7128
* 5 19192
= 19193 59
= 19192 1
* 492 117
* 1522 132
= 19197 5683
refl 19196
law 19199
subst 19198 492 1294 12167 19200
= 1 19197
* 1522 1
* 132 292
= 19203 19204
spec 12594 17 12595
spec 19205 117 19206
subst 19202 19196 19190 19207 19200
subst 19195 19196 18753 19201 19208
subst 19195 18753 18536 18762 19209
refl 19191
law 19211
subst 19194 19190 18536 19210 19212
spec 12582 1294 12583
subst 19189 19191 18537 19213 19214
refl 19186
law 19216
subst 19188 19180 18537 19215 19217
+ 1 19183
= 19184 19219
= 19182 1
* 1 153
* 5 151
= 19223 59
refl 19222
law 19225
subst 19224 153 8361 8661 19226
spec 12582 5 12583
subst 19221 19222 18534 19227 19228
refl 19181
law 19230
subst 19220 19179 18534 19229 19231
subst 19185 19186 19144 19218 19232
* 12579 25
+ 19182 12580
= 19234 19235
* 11801 8
* 11801 5
* 11801 1
+ 19238 19239
= 19237 19240
all 19241
spec 74 1189 2325
spec 19242 5 19243
spec 19236 1294 19244
subst 19178 19181 19144 19233 19245
refl 19175
law 19247
subst 19177 19169 19144 19246 19248
+ 1 19172
= 19173 19250
refl 19170
law 19252
subst 19251 18889 18879 18894 19253
subst 19174 19175 19145 19249 19254
* 18995 1
+ 59 12580
= 19256 19257
spec 79 1189 18025
spec 19258 18594 19259
subst 19143 19170 19145 19255 19260
subst 19143 19145 19000 19168 19261
refl 19140
law 19263
subst 19142 19134 19000 19262 19264
+ 1 19137
= 19138 19266
= 19136 1
* 51 1294
+ 340 19269
* 51 7128
+ 5284 19271
= 19272 1
+ 5 19269
+ 17 19271
= 19275 25
spec 56 1294 2325
refl 19274
law 19278
subst 19276 19269 1294 19277 19279
+ 1 19271
= 19272 19281
refl 19270
law 19283
subst 19282 340 5 8400 19284
subst 19273 19274 18594 19280 19285
* 51 25
+ 5284 55
= 19287 19288
* 51 8
+ 340 55
= 19290 19291
all 19292
spec 74 51 2325
spec 19293 5 19294
spec 19289 1294 19295
subst 19268 19270 18594 19286 19296
refl 19135
law 19298
subst 19267 19133 18594 19297 19299
subst 19139 19140 19001 19265 19300
* 18996 1
+ 55 19256
= 19302 19303
spec 5309 18992 5310
spec 19304 18594 19305
subst 18998 19135 19001 19301 19306
subst 18998 19001 18923 19132 19307
* 18993 580
* 18996 1523
= 19310 19302
refl 19309
law 19312
subst 19311 580 18594 18901 19313
* 1 1523
= 18531 19315
= 797 1
+ 18992 51
+ 18995 51
= 19319 1
+ 51 1189
+ 1 19321
+ 5 236
+ 51 8
= 19323 19324
spec 34 1 2325
spec 33 51 19326
spec 19325 1189 19327
+ 1189 51
+ 1 19329
+ 12579 51
+ 5 19331
= 19332 8
+ 12579 1
+ 1 12579
= 19334 19335
spec 15 1189 2325
spec 19336 51 19337
refl 19330
law 19339
subst 19333 19329 19321 19338 19340
+ 18995 1
+ 5 19334
= 19342 19343
spec 22 1189 17908
spec 19344 51 19345
subst 19320 19330 19322 19341 19346
subst 19320 19322 18993 19328 19347
s 18992
= 1 19319
+ 18992 0
s 19351
+ 18995 0
s 19353
= 19354 198
add0 18992
law 19356
refl 19352
law 19358
subst 19355 19351 18992 19357 19359
addS 18992 0
law 19361
subst 19320 19352 19349 19360 19362
refl 19318
law 19364
subst 19350 19318 19349 19363 19365
= 797 198
= 699 1
* 8082 1
* 8797 5
= 19370 1
+ 55 292
+ 340 1001
= 19373 1
+ 1 292
+ 5 1001
= 19376 8
refl 19375
law 19378
subst 19377 292 1189 12586 19379
+ 1 1001
= 19373 19381
refl 19372
law 19383
subst 19382 55 1 7164 19384
subst 19374 19375 18992 19380 19385
spec 8817 1 8818
subst 19371 19372 18992 19386 19387
= 699 64
refl 253
law 19390
subst 19389 248 8082 8844 19391
subst 19368 19369 18992 19388 19392
refl 579
law 19394
subst 19367 253 18992 19393 19395
subst 19317 19349 19318 19366 19396
subst 19317 19318 18993 19348 19397
refl 581
law 19399
subst 19316 579 18993 19398 19400
subst 18991 19309 18994 19314 19401
subst 18991 18994 18923 19308 19402
refl 582
law 19404
subst 18990 581 18923 19403 19405
subst 18533 18924 18543 18989 19406
subst 18533 18543 586 18919 19407
gen 19408
gen 19409
gen 19410
gen 19411
mp 591 18530 19412
intro 19413
imp 270 17334
all 19415
imp 19416 89
all 19417
imp 19418 89
imp 209 19419
all 19420
spec 19420 1 2325
mp 97 19422 8992
intro 19423
imp 252 17334
all 19425
imp 19426 89
all 19427
imp 19428 89
imp 320 19429
imp 19420 19430
all 19431
= 7 0
imp 19433 89
all 19434
imp 19435 89
imp 19436 569
all 19437
imp 19438 89
all 19439
imp 19440 89
imp 102 19441
ind 19420
s 10240
* 19444 1
* 360 0
s 19446
= 19445 19447
imp 19448 89
all 19449
imp 19450 89
imp 19436 19451
all 19452
spec 19439 0 2325
spec 186 1 2325
imp 102 191
imp 358 19456
imp 113 10390
imp 1739 19458
all 19459
spec 130 198 2325
spec 19460 0 19461
spec 19457 1 19462
mp 19436 19463 2325
mp 102 19464 8526
mp 185 19455 19465
intro 19466
dne 19467
intro 19468
gen 19469
mp 19453 19454 19470
intro 19471
intro 19472
mp 19442 19443 19473
spec 16558 5 16559
mp 107 19475 16561
mp 320 19476 2325
mp 209 2325 19477
= 7 692
imp 19479 89
all 19480
imp 19481 89
* 16040 17
s 19483
= 17344 19484
imp 19485 89
all 19486
imp 19487 89
imp 19482 19488
all 19489
imp 19490 89
all 19491
imp 19492 89
* 523 5
= 19494 17543
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
= 118 117
imp 19501 89
all 19502
imp 19503 89
* 645 5
= 19505 17554
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 1029 19512
imp 17490 19513
imp 16038 19514
imp 1566 19515
imp 10230 16084
imp 240 19517
all 19518
* 816 5
s 17579
= 19520 19521
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
all 19526
imp 19527 89
imp 320 19528
imp 16165 19529
imp 19519 19530
imp 5905 19531
all 19532
= 59 821
imp 19534 89
all 19535
imp 19536 89
imp 507 19537
imp 240 19538
all 19539
* 849 5
* 15327 1
s 19542
= 19541 19543
imp 19544 89
all 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 320 19550
imp 518 19551
imp 19540 19552
imp 1961 19553
all 19554
all 19555
spec 539 117 2325
spec 19556 17 19557
spec 19533 17 19558
spec 19516 5 19559
mp 503 19560 2325
mp 514 19561 2325
spec 97 17 2325
mp 19504 19562 19563
mp 871 19564 2325
= 7 694
imp 19566 89
all 19567
imp 19568 89
* 17684 17
s 19570
= 17712 19571
imp 19572 89
all 19573
imp 19574 89
imp 19569 19575
all 19576
imp 19577 89
all 19578
imp 19579 89
= 7 920
imp 19581 89
all 19582
imp 19583 89
* 16309 1
* 16340 17
s 19586
= 19585 19587
imp 19588 89
all 19589
imp 19590 89
imp 19584 19591
all 19592
imp 19593 89
all 19594
imp 19595 89
* 132 19571
+ 19597 17
* 17684 19598
s 19599
= 17712 19600
imp 19601 89
all 19602
imp 19603 89
imp 19569 19604
all 19605
* 17 17543
+ 19607 1
spec 19594 19608 2325
* 849 1
= 19610 5
imp 19611 89
all 19612
imp 19613 89
s 17788
* 17393 19615
* 117 19615
+ 19617 5
* 16040 19618
s 19619
= 1 19600
* 17684 1
s 19622
* 132 19623
+ 19624 1
* 17684 19625
s 19626
* 17686 19623
= 19627 19628
* 16340 1
s 19630
* 5 19631
+ 19632 1
* 16340 19633
s 19634
* 16340 5
s 19636
* 19637 19631
= 19635 19638
all 19639
spec 550 16040 2325
spec 19640 117 19641
spec 19629 5 19642
refl 19620
law 19644
subst 19621 19620 19616 19643 19645
imp 5199 89
* 17686 19571
= 17712 19648
imp 19649 89
all 19650
imp 19651 89
* 16340 374
s 19653
= 19610 19654
imp 19655 89
all 19656
imp 19657 89
* 19654 5
= 19610 19659
imp 19660 89
all 19661
imp 19662 89
imp 19658 19663
= 17636 17
imp 19665 89
all 19666
imp 19667 89
= 17636 69
imp 19669 89
all 19670
imp 19671 89
imp 19668 19672
all 19673
* 198 643
s 19675
spec 429 19676 2325
spec 19674 17393 19677
spec 19664 19615 19678
= 19585 19654
imp 19680 89
all 19681
imp 19682 89
imp 9825 19683
spec 19684 1 2325
spec 214 132 17284
spec 431 132 8359
mp 19569 19687 2325
mp 15470 19686 19688
mp 19647 19689 2325
mp 1531 19685 19690
mp 17716 19679 19691
mp 19652 2325 19692
intro 19693
* 16340 117
s 19695
* 19654 19696
= 19585 19697
imp 19698 89
all 19699
imp 19700 89
subst 7832 1 132 2325 7852
* 920 821
s 19703
* 19704 1
= 19705 5
imp 19706 89
all 19707
imp 19708 89
* 19615 17393
= 1 19648
* 17686 1
* 1 17686
= 19712 19713
spec 66 17393 2325
spec 19714 19615 19715
refl 19616
law 19717
subst 19711 19616 19710 19716 19718
* 15297 1
= 19720 19571
imp 19721 89
all 19722
imp 19723 89
= 19705 19696
imp 19725 89
all 19726
imp 19727 89
* 19696 5
= 19705 19729
imp 19730 89
all 19731
imp 19732 89
imp 19728 19733
* 2067 854
s 19735
* 19736 1
= 19737 17
imp 19738 89
all 19739
imp 19740 89
= 19737 69
imp 19742 89
all 19743
imp 19744 89
imp 19741 19745
all 19746
spec 429 15268 2325
spec 19747 19615 19748
spec 19734 17393 19749
* 15268 17
= 19751 19615
spec 19722 17 2325
mp 19752 19753 2325
intro 19754
mp 19724 19750 19755
subst 19709 19710 19616 19719 19756
subst 19701 132 1 19702 19757
mp 19652 2325 19758
intro 19759
mp 19647 19694 19760
intro 19761
dne 19762
subst 19614 19616 19620 19646 19763
intro 19764
gen 19765
mp 19606 19609 19766
intro 19767
mp 19596 2325 19768
intro 19769
gen 19770
mp 19497 2325 19771
intro 19772
dne 19773
mp 19580 2325 19774
intro 19775
gen 19776
mp 19500 19565 19777
intro 19778
dne 19779
mp 19493 2325 19780
intro 19781
gen 19782
mp 19418 19478 19783
intro 19784
dne 19785
intro 19786
intro 19787
gen 19788
mp 19432 19474 19789
mp 19421 19424 19790
intro 19791
intro 19792
gen 19793
gen 19794
mp 578 19414 19795
intro 19796
* 17 1730
+ 19798 5
* 117 19799
s 19800
= 19801 1
* 5 1924
* 1 19803
+ 8382 12026
+ 19804 19805
+ 51 19806
s 492
* 19808 1730
= 1 19809
= 19809 1
+ 51 12026
+ 51 8382
* 19812 19813
+ 51 1294
* 19815 8648
= 19816 1
+ 19804 12026
+ 19813 19818
* 5 18536
+ 19820 1294
+ 8648 19821
= 19822 1
+ 8382 19818
+ 51 19824
+ 8361 19821
+ 51 19826
= 19827 236
+ 19820 1
+ 8361 19829
+ 8361 1
+ 19820 19831
= 19830 19832
+ 1292 8
+ 5 8652
= 19834 19835
all 19836
spec 34 8382 2325
spec 19837 19804 19838
spec 19833 12026 19839
refl 19825
law 19841
subst 19828 19824 19806 19840 19842
+ 8648 1
+ 51 19831
= 19844 19845
+ 5305 1
= 19847 19324
all 19848
spec 23 51 2325
spec 19849 8382 19850
spec 19846 19818 19851
subst 19823 19825 19807 19843 19852
* 51 19813
* 12026 19813
+ 19854 19855
* 51 8648
* 1294 8648
+ 19857 19858
= 19859 1
+ 19813 19855
+ 8648 19858
= 19862 19844
= 19858 1
+ 12026 19804
+ 1294 1
+ 1 1294
= 19866 19867
spec 15 12026 2325
spec 19868 19804 19869
* 12026 8382
+ 18820 19871
* 1294 51
* 1294 8361
+ 19873 19874
= 19875 1
+ 12026 19871
+ 1294 19874
= 19878 19866
= 19874 1
* 1 1924
* 5 19881
* 5 1892
* 17 19883
= 19884 1
* 64 1924
spec 18829 1924 18830
* 59 1924
* 69 1892
* 1 1892
= 19889 19890
refl 19888
law 19892
subst 19891 59 64 10997 19893
= 1 19889
spec 12031 1 12032
spec 84 1924 19896
subst 19895 19888 19882 19897 19893
subst 19885 19888 19886 19894 19898
subst 19885 19886 19804 19887 19899
* 17 8382
* 5 19901
* 117 8361
* 17 19903
= 19904 70
= 19903 1
* 8382 17
spec 11959 17 11960
* 70 17
* 153 117
= 19910 1189
refl 19909
law 19912
subst 19911 70 8382 8386 19913
= 1 19910
spec 11971 17 11977
subst 19915 19909 19901 19916 19913
subst 19906 19909 19907 19914 19917
subst 19906 19907 19881 19908 19918
refl 19902
law 19920
subst 19905 19901 19881 19919 19921
spec 12030 8382 12033
subst 19880 19902 19882 19922 19923
subst 19880 19882 19804 19900 19924
refl 19877
law 19926
subst 19879 19871 19804 19925 19927
+ 1 19874
= 19875 19929
spec 53 12026 2325
refl 19872
law 19932
subst 19930 18820 12026 19931 19933
subst 19876 19877 19865 19928 19934
* 1294 236
+ 19873 12028
= 19936 19937
* 7128 8
* 7128 5
+ 19940 18758
= 19939 19941
all 19942
spec 74 12026 2325
spec 19943 51 19944
spec 19938 8382 19945
subst 19864 19872 19865 19935 19946
subst 19864 19865 19818 19870 19947
refl 19861
law 19949
subst 19863 19855 19818 19948 19950
+ 1 19858
= 19859 19952
= 19857 1
* 51 8382
+ 11484 19955
* 51 8361
+ 11484 19957
= 19958 1
+ 51 19955
+ 51 19957
= 19961 236
spec 56 8382 2325
refl 19960
law 19964
subst 19962 19955 8382 19963 19965
+ 1 19957
= 19958 19967
refl 19956
law 19969
subst 19968 11484 51 11485 19970
subst 19959 19960 19813 19966 19971
* 51 236
+ 11484 55
= 19973 19974
spec 19293 51 19294
spec 19975 8382 19976
subst 19954 19956 19813 19972 19977
refl 19856
law 19979
subst 19953 19854 19813 19978 19980
subst 19860 19861 19819 19951 19981
* 19815 1
+ 55 12028
= 19983 19984
spec 5309 12026 5310
spec 19985 19813 19986
subst 19817 19856 19819 19982 19987
subst 19817 19819 19807 19853 19988
* 19812 541
* 19815 1730
= 19991 19983
= 1730 1
+ 8382 51
+ 1 8361
= 19831 19995
spec 15 8382 2325
spec 19996 51 19997
s 8382
= 1 8651
= 8651 1
+ 8382 0
s 20002
= 8671 198
add0 8382
law 20005
refl 20003
law 20007
subst 20004 20002 8382 20006 20008
addS 8382 0
law 20010
subst 20001 20003 19999 20009 20011
refl 19994
law 20013
subst 20000 19994 19999 20012 20014
= 1730 198
refl 541
law 20017
subst 20016 70 8382 8386 20018
subst 19993 19999 19994 20015 20019
subst 19993 19994 19813 19998 20020
refl 19990
law 20022
subst 19992 541 19813 20021 20023
* 1 1730
= 19809 20025
= 19808 1
+ 12026 51
spec 19868 51 19869
s 12026
+ 1294 51
= 1 20031
= 20031 1
+ 12026 0
s 20034
+ 1294 0
s 20036
= 20037 198
add0 12026
law 20039
refl 20035
law 20041
subst 20038 20034 12026 20040 20042
addS 12026 0
law 20044
subst 20033 20035 20030 20043 20045
refl 20028
law 20047
subst 20032 20028 20030 20046 20048
= 19808 198
refl 546
law 20051
subst 20050 69 12026 12038 20052
subst 20027 20030 20028 20049 20053
subst 20027 20028 19812 20029 20054
refl 547
law 20056
subst 20026 546 19812 20055 20057
subst 19811 19990 19814 20024 20058
subst 19811 19814 19807 19989 20059
subst 19810 547 19807 20060 20057
+ 19806 51
+ 8361 1294
+ 19820 20063
+ 20064 51
= 20065 1
+ 51 19805
+ 19804 20067
+ 19820 236
+ 51 19829
= 20069 20070
* 17 18557
+ 20072 8
+ 20072 1
+ 5 20074
= 20073 20075
all 20076
spec 34 19804 2325
spec 20077 51 20078
spec 20071 19805 20079
+ 19805 51
+ 19804 20081
+ 20063 51
+ 19820 20083
= 20084 19829
= 20083 1
+ 8382 19812
+ 8361 236
= 20088 19845
spec 19837 51 19838
spec 20089 12026 20090
+ 8382 20028
+ 8361 20031
= 20093 19831
refl 20092
law 20095
subst 20094 20028 19812 20029 20096
+ 20063 1
+ 8361 19866
= 20098 20099
+ 1292 5
+ 20101 1
= 20102 19834
all 20103
spec 23 8382 2325
spec 20104 12026 20105
spec 20100 51 20106
subst 20086 20092 20087 20097 20107
subst 20086 20087 20067 20091 20108
refl 20082
law 20110
subst 20085 20081 20067 20109 20111
+ 20064 1
+ 19820 20098
= 20113 20114
+ 20072 5
+ 20116 1
= 20117 20073
all 20118
spec 23 19804 2325
spec 20119 19805 20120
spec 20115 51 20121
subst 20066 20082 20068 20112 20122
subst 20066 20068 19807 20080 20123
s 19806
= 1 20065
+ 19806 0
s 20127
+ 20064 0
s 20129
= 20130 198
add0 19806
law 20132
refl 20128
law 20134
subst 20131 20127 19806 20133 20135
addS 19806 0
law 20137
subst 20066 20128 20125 20136 20138
refl 20062
law 20140
subst 20126 20062 20125 20139 20141
= 19801 198
= 19800 1
* 1 12026
+ 20145 5
+ 1 20146
* 17 20147
* 5 1294
+ 20149 17
+ 5 20150
* 117 20151
= 20152 1
* 17 20146
+ 70 20154
* 117 20150
+ 153 20156
= 20157 1
+ 8382 20154
+ 8361 20156
= 20160 19831
= 20156 1
* 17 20145
+ 20163 69
* 117 20149
+ 20165 492
= 20166 1
+ 19804 69
+ 19820 492
= 20169 19829
refl 20168
law 20171
subst 20170 69 12026 12038 20172
+ 1 492
= 20166 20174
= 20165 1
* 17 12026
* 1 20177
* 5 19190
= 20179 59
= 19190 1
* 12026 17
spec 12030 17 12033
* 69 17
= 19196 1189
refl 20184
law 20186
subst 20185 69 12026 12038 20187
= 1 19196
spec 12045 17 12046
subst 20189 20184 20177 20190 20187
subst 20181 20184 20182 20188 20191
subst 20181 20182 19803 20183 20192
refl 20178
law 20194
subst 20180 20177 19803 20193 20195
* 8382 12026
spec 11959 12026 11960
* 70 12026
* 153 1294
= 20200 18535
refl 20199
law 20202
subst 20201 70 8382 8386 20203
= 1 20200
spec 11971 12026 11977
subst 20205 20199 20163 20206 20203
subst 20176 20199 20197 20204 20207
subst 20176 20197 20178 20198 20208
subst 20176 20178 19804 20196 20209
refl 20164
law 20211
subst 20175 20163 19804 20210 20212
subst 20167 20168 19818 20173 20213
+ 20149 1
* 117 20215
+ 20165 292
= 20216 20217
spec 5254 20145 5255
spec 20218 5 20219
subst 20162 20164 19818 20214 20220
refl 20159
law 20222
subst 20161 20154 19818 20221 20223
+ 1 20156
= 20157 20225
refl 20155
law 20227
subst 20226 70 8382 8386 20228
subst 20158 20159 19824 20224 20229
spec 5254 1 5255
spec 8440 20146 20231
subst 20153 20155 19824 20230 20232
subst 20153 19824 19806 19840 20233
= 19800 292
= 19799 1
+ 20146 1
+ 20150 5
= 20238 1
+ 20145 13
+ 20149 8
+ 5 20215
= 20241 20242
* 17 7128
+ 20244 8
+ 20244 1
+ 5 20246
= 20245 20247
all 20248
spec 34 20145 2325
spec 20249 1 20250
spec 20243 5 20251
+ 20145 8
+ 20149 18
= 20254 20215
refl 20253
law 20256
subst 20255 8 13 18141 20257
+ 20150 1
+ 20149 25
= 20259 20260
+ 20244 5
+ 20262 1
= 20263 20245
all 20264
spec 23 20145 2325
spec 20265 5 20266
spec 20261 1 20267
subst 20239 20253 20240 20258 20268
subst 20239 20240 20147 20252 20269
= 19799 13
= 19798 1
* 5 19813
* 17 8648
= 20274 1
+ 5 20145
spec 10986 20145 10987
* 5 8382
+ 8420 20278
* 17 8361
+ 5230 20280
= 20281 1
+ 5 20278
+ 17 20280
= 20284 25
= 20280 1
* 64 17
spec 18829 17 18830
* 59 17
* 69 117
= 20290 1189
refl 20289
law 20292
subst 20291 59 64 10997 20293
= 1 20290
spec 84 17 19896
subst 20295 20289 20278 20296 20293
subst 20286 20289 20287 20294 20297
subst 20286 20287 20145 20288 20298
refl 20283
law 20300
subst 20285 20278 20145 20299 20301
+ 1 20280
= 20281 20303
refl 20279
law 20305
subst 20304 8420 5 8425 20306
subst 20282 20283 20276 20302 20307
spec 8437 8382 8443
subst 20275 20279 20276 20308 20309
subst 20275 20276 20146 20277 20310
= 19798 70
refl 542
law 20313
subst 20312 541 19813 20021 20314
subst 20272 20273 20146 20311 20315
refl 543
law 20317
subst 20271 542 20146 20316 20318
subst 20236 20237 20147 20270 20319
refl 544
law 20321
subst 20235 543 20147 20320 20322
subst 20144 20148 19806 20234 20323
refl 545
law 20325
subst 20143 544 19806 20324 20326
subst 19802 20125 20062 20142 20327
subst 19802 20062 19807 20124 20328
subst 19802 19807 547 20061 20329
gen 20330
gen 20331
gen 20332
mp 551 19797 20333
intro 20334
* 14644 5
* 15268 1
s 20337
= 20336 20338
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
all 20343
imp 20344 89
= 58 374
imp 20346 89
all 20347
spec 16037 198 2325
spec 246 1 2325
mp 246 20349 20350
imp 766 191
imp 9957 20352
spec 19460 17 19461
spec 20353 117 20354
+ 198 5
= 20356 17
spec 268 5 2325
+ 6 17
= 20359 1
+ 51 13
+ 173 5
= 1 20362
= 20362 1
+ 8080 5
= 20365 1
+ 51 18
= 20367 236
refl 19324
law 20369
subst 20368 8 13 18141 20370
+ 8080 1
+ 51 25
= 20372 20373
spec 19849 5 19850
spec 20374 1 20375
subst 20366 19324 20361 20371 20376
= 20362 13
= 173 1
spec 10986 51 10987
= 1 8125
= 8125 1
= 8134 198
add0 5
law 20384
refl 11020
law 20386
subst 20383 11019 5 20385 20387
addS 5 0
law 20389
subst 20382 11020 6 20388 20390
refl 11014
law 20392
subst 20381 11014 6 20391 20393
subst 20379 11014 5305 20380 20394
refl 7
law 20396
subst 20378 6 5305 20395 20397
subst 20364 19847 20361 20377 20398
subst 20363 7 20361 20399 20397
+ 236 5
spec 19849 1 19850
spec 19848 5 20402
= 20359 42
refl 20356
law 20405
subst 20404 198 236 11033 20406
subst 20360 20401 20361 20403 20407
subst 20360 20361 7 20400 20408
subst 20360 7 17 2325 20409
mp 20357 20358 20410
intro 20411
mp 270 20355 20412
mp 8956 20413 2325
mp 1029 20351 20414
* 16187 5
s 19720
= 20416 20417
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
all 20422
imp 20423 89
* 14644 1
* 14643 14643
* 14643 20426
s 20427
= 20425 20428
imp 20429 89
all 20430
= 236 14643
imp 20432 89
all 20433
imp 20434 89
spec 490 519 2325
= 236 699
imp 20437 89
all 20438
imp 20439 89
imp 240 20440
imp 10173 20441
spec 417 173 2325
spec 20442 374 20443
mp 10169 20444 17521
mp 5905 20445 2325
mp 20435 20436 20446
* 694 821
s 20448
* 20449 5
s 19705
= 20450 20451
imp 20452 89
all 20453
imp 20454 89
imp 20455 89
all 20456
imp 20457 89
* 692 16186
* 8577 20459
+ 20460 5
* 16187 20461
= 20462 20417
imp 20463 89
all 20464
imp 20465 89
* 248 14643
* 5172 20467
+ 20468 1
spec 20456 20469 2325
* 14644 20469
* 15268 20468
s 20472
= 20471 20473
spec 20464 20468 2325
= 20462 1
* 14644 20468
+ 20477 20425
* 16187 20460
+ 20479 20416
= 20480 1
+ 20477 20428
* 16186 16186
* 16186 20483
s 20484
+ 20479 20485
= 20486 1
* 644 20468
s 20488
+ 20477 20489
* 15206 20460
s 20491
+ 20479 20492
= 20493 1
+ 14644 644
* 20495 20468
s 20496
+ 16187 15206
* 20498 20460
s 20499
* 1 20460
s 20501
= 20500 20502
= 1 15297
= 15297 1
+ 248 173
* 20506 643
s 20507
+ 692 248
* 20509 650
s 20510
= 20511 1
+ 14643 644
s 20513
= 1 20498
+ 16187 1
+ 16186 1
s 20517
= 20516 20518
spec 11 14643 2325
spec 20519 644 20520
refl 20495
law 20522
subst 20515 20495 20514 20521 20523
= 20511 198
* 20509 1
+ 702 253
= 20526 20527
+ 694 5
* 20529 1
+ 16776 59
= 20530 20531
all 20532
spec 80 248 2325
spec 20533 173 20534
spec 20528 643 20535
refl 20508
law 20537
subst 20525 20507 20513 20536 20538
subst 20512 20514 20495 20524 20539
s 9400
= 15297 20541
+ 248 17
s 20543
= 1 20509
addS 248 17
law 20546
refl 20506
law 20548
subst 20545 20506 20544 20547 20549
= 694 198
+ 692 117
= 1 20552
refl 20543
law 20554
subst 20553 20543 132 2325 20555
refl 692
law 20557
subst 20551 132 20543 20556 20558
subst 18112 20544 20506 20550 20559
refl 15268
law 20561
subst 20542 692 20506 20560 20562
subst 20505 20508 20495 20540 20563
subst 20504 15268 20495 20564 20562
refl 20497
law 20566
subst 20503 20495 15268 20565 20567
+ 20477 20488
s 20569
+ 20479 20491
s 20571
= 20572 198
= 1 20499
* 20498 1
* 16187 1
* 15206 1
+ 20576 20577
= 20575 20578
+ 20449 5
* 20580 1
* 20449 1
+ 20582 59
= 20581 20583
all 20584
spec 80 14644 2325
spec 20585 644 20586
spec 20579 20468 20587
refl 20496
law 20589
subst 20574 20496 20569 20588 20590
refl 20570
law 20592
subst 20573 20569 20496 20591 20593
addS 20477 20488
law 20595
subst 20494 20570 20497 20594 20596
subst 20494 20497 20473 20568 20597
+ 20479 198
= 20486 20599
= 1 20491
= 20491 1
* 173 5172
* 643 20467
* 20603 20604
* 650 20459
* 1 20606
= 20607 20484
* 248 8577
= 1 20609
= 20609 1
* 248 10252
* 248 17
* 692 20613
= 20614 702
refl 20612
law 20616
subst 20615 10252 643 2325 20617
+ 20149 8361
+ 12026 20619
+ 5 20620
= 1 20614
= 20614 1
+ 5 12026
* 8082 20624
* 8797 18538
= 20626 1
+ 20624 20619
+ 18538 1
+ 17 19866
= 20629 20630
spec 17867 12026 17868
spec 20631 20619 20632
* 51 20624
* 117 20624
+ 20634 20635
* 51 18538
* 132 18538
+ 20637 20638
= 20639 1
+ 20624 20635
+ 18538 20638
= 20642 20629
= 20638 1
+ 8361 20149
spec 8654 20149 8655
* 117 12026
+ 153 20647
* 132 1294
+ 151 20649
= 20650 1
+ 8361 20647
+ 1292 20649
= 20653 8652
= 20649 1
* 5 492
* 17 1522
= 20657 70
refl 20656
law 20659
subst 20658 492 1294 12167 20660
* 8361 17
* 1292 1
* 17 1003
= 20663 20664
spec 12031 117 12032
spec 20665 17 20666
* 153 17
* 151 117
= 20669 1189
refl 20668
law 20671
subst 20670 153 8361 8661 20672
= 1 20669
* 151 1
* 132 70
= 20675 20676
spec 12594 5 12595
spec 20677 17 20678
subst 20674 20668 20647 20679 20672
subst 20655 20668 20662 20673 20680
subst 20655 20662 20656 20667 20681
subst 20655 20656 20149 20661 20682
refl 20652
law 20684
subst 20654 20647 20149 20683 20685
+ 1 20649
= 20650 20687
refl 20648
law 20689
subst 20688 153 8361 8661 20690
subst 20651 20652 20645 20686 20691
* 132 25
+ 151 1003
= 20693 20694
spec 5713 5 5714
spec 20695 12026 20696
subst 20644 20648 20645 20692 20697
subst 20644 20645 20619 20646 20698
refl 20641
law 20700
subst 20643 20635 20619 20699 20701
+ 1 20638
= 20639 20703
= 20637 1
* 51 12026
+ 340 20706
+ 5284 19269
= 20708 1
+ 5 20706
+ 17 19269
= 20711 25
spec 56 12026 2325
refl 20710
law 20714
subst 20712 20706 12026 20713 20715
+ 1 19269
= 20708 20717
refl 20707
law 20719
subst 20718 340 5 8400 20720
subst 20709 20710 20624 20716 20721
spec 19289 12026 19295
subst 20705 20707 20624 20722 20723
refl 20636
law 20725
subst 20704 20634 20624 20724 20726
subst 20640 20641 20628 20702 20727
spec 8817 20624 8818
subst 20627 20636 20628 20728 20729
subst 20627 20628 20621 20633 20730
* 8082 10252
* 8797 20613
= 20733 8815
= 20613 1
* 8080 5
* 8082 17
= 20737 1
+ 340 69
+ 5284 492
= 20740 1
+ 5 69
+ 17 492
= 20743 25
refl 20742
law 20745
subst 20744 69 12026 12038 20746
= 20740 20174
refl 20739
law 20749
subst 20748 340 5 8400 20750
subst 20741 20742 20624 20747 20751
= 19369 19372
spec 5309 17 5310
spec 20753 5 20754
subst 20738 20739 20624 20752 20755
= 20613 8382
refl 10252
law 20758
subst 20757 173 8080 8149 20759
subst 20735 20736 20624 20756 20760
refl 20732
law 20762
subst 20734 10252 20624 20761 20763
* 1 20613
= 20614 20765
subst 20766 248 8082 8844 20617
subst 20623 20732 20625 20764 20767
subst 20623 20625 20621 20731 20768
subst 20622 20612 20621 20769 20617
* 8080 8793
+ 17 1292
* 8082 20772
= 20773 1
+ 12026 20149
+ 8793 20775
+ 1294 20244
+ 20772 20777
= 20778 1
+ 8361 20775
+ 5 20780
+ 1292 20777
+ 17 20782
= 20783 25
= 20782 1
+ 12026 20645
+ 1292 20244
+ 1294 20787
= 20788 19866
refl 20786
law 20790
subst 20789 20645 20619 20646 20791
+ 1292 19866
+ 1294 8652
= 20793 20794
+ 928 8
+ 5 12074
= 20796 20797
all 20798
spec 34 8361 2325
spec 20799 12026 20800
spec 20795 20149 20801
subst 20785 20786 20620 20792 20802
refl 20781
law 20804
subst 20784 20780 20620 20803 20805
+ 20772 1
+ 17 8652
= 20807 20808
spec 17867 8361 17868
spec 20809 20775 20810
subst 20779 20781 20621 20806 20811
* 51 8793
* 17 8793
+ 20813 20814
* 51 20772
* 117 20772
+ 20816 20817
= 20818 1
+ 8793 20814
+ 20772 20817
= 20821 20807
= 20817 1
+ 69 20280
* 117 1292
+ 492 20825
= 20826 1
+ 12026 20280
+ 1294 20825
= 20829 19866
= 20825 1
* 12026 117
spec 12030 117 12033
* 492 132
= 20834 5683
refl 20290
law 20836
subst 20835 69 12026 12038 20837
= 1 20834
spec 12045 117 12046
subst 20839 20290 20280 20840 20837
subst 20831 20290 20832 20838 20841
subst 20831 20832 20149 20833 20842
refl 20828
law 20844
subst 20830 20280 20149 20843 20845
+ 1 20825
= 20826 20847
refl 20824
law 20849
subst 20848 69 12026 12038 20850
subst 20827 20828 20775 20846 20851
* 117 25
+ 492 292
= 20853 20854
spec 5254 5 5255
spec 20855 8361 20856
subst 20823 20824 20775 20852 20857
refl 20820
law 20859
subst 20822 20814 20775 20858 20860
+ 1 20817
= 20818 20862
= 20816 1
+ 340 19957
* 51 1292
+ 5284 20866
= 20867 1
+ 5 19957
+ 17 20866
= 20870 25
spec 56 8361 2325
refl 20869
law 20873
subst 20871 19957 8361 20872 20874
+ 1 20866
= 20867 20876
refl 20865
law 20878
subst 20877 340 5 8400 20879
subst 20868 20869 8793 20875 20880
spec 19289 8361 19295
subst 20864 20865 8793 20881 20882
refl 20815
law 20884
subst 20863 20813 8793 20883 20885
subst 20819 20820 20776 20861 20886
spec 20753 8793 20754
subst 20774 20815 20776 20887 20888
subst 20774 20776 20621 20812 20889
* 8080 5172
* 8082 8577
= 20892 19369
refl 20891
law 20894
subst 20893 5172 8793 8848 20895
* 1 8577
= 20609 20897
refl 20603
law 20899
subst 20898 173 8080 8149 20900
subst 20611 20891 20771 20896 20901
subst 20611 20771 20621 20890 20902
subst 20611 20621 20612 20770 20903
subst 20611 20612 14643 20618 20904
subst 20610 20603 14643 20905 20900
* 16186 1
= 20907 20484
= 1 20606
= 20606 1
* 643 248
* 20911 14643
* 650 692
* 20913 16186
* 1 16186
= 20914 20915
spec 9401 248 9402
refl 20912
law 20918
subst 20916 20911 14643 20917 20919
= 1 20914
* 20913 1
* 650 702
= 20922 20923
* 1708 1
* 821 59
= 20925 20926
all 20927
spec 86 643 2325
spec 20928 248 20929
spec 20924 14643 20930
subst 20921 20912 20604 20931 20919
subst 20910 20912 20426 20920 20932
refl 20604
law 20934
subst 20909 20604 20426 20933 20935
refl 20427
law 20937
subst 20908 20426 20604 20936 20938
subst 20608 14643 20603 20906 20939
* 8577 1
* 15206 20941
* 20609 1820
= 20942 20943
* 15252 59
* 699 1710
= 20945 20946
all 20947
* 12951 59
* 1162 70
= 20949 20950
all 20951
all 20952
spec 498 173 2325
spec 20953 643 20954
spec 20948 5172 20955
spec 20944 20467 20956
subst 20602 20605 20427 20940 20957
refl 20488
law 20959
subst 20601 20488 20427 20958 20960
refl 20482
law 20962
subst 20600 20427 20488 20961 20963
subst 20487 20490 20473 20598 20964
+ 20479 1
= 20480 20966
refl 20478
law 20968
subst 20967 20425 20428 2325 20969
subst 20481 20482 20473 20965 20970
+ 20460 1
* 16187 20972
+ 20479 20576
= 20973 20974
* 20449 8
+ 20450 20582
= 20976 20977
all 20978
spec 74 14644 2325
spec 20979 20468 20980
spec 20975 1 20981
subst 20476 20478 20473 20971 20982
mp 20474 20475 20983
intro 20984
mp 20466 20470 20985
intro 20986
mp 20458 2325 20987
intro 20988
gen 20989
mp 20431 20447 20990
intro 20991
dne 20992
mp 20424 2325 20993
intro 20994
gen 20995
mp 20348 20415 20996
intro 20997
dne 20998
mp 20345 2325 20999
intro 21000
gen 21001
mp 319 2325 21002
intro 21003
dne 21004
intro 21005
intro 21006
intro 21007
intro 21008
gen 21009
gen 21010
gen 21011
gen 21012
mp 540 20335 21013
intro 21014
* 1522 69
= 21016 1
* 117 83
* 117 69
* 132 21019
= 21020 1
* 117 18828
* 151 153
= 1 21023
spec 20677 70 20678
refl 494
law 21026
subst 21024 494 21022 21025 21027
= 21020 1003
= 21019 1
* 17 153
= 1 21031
= 21031 1
= 21031 70
refl 18828
law 21035
subst 21034 70 8382 8386 21036
subst 21033 20278 20145 20299 21037
subst 21032 18828 20145 21038 21036
* 17 64
= 20647 1
* 1 69
= 20656 59
refl 21042
law 21044
subst 21043 69 12026 12038 21045
* 8382 5
spec 11959 5 11960
* 70 5
= 20668 8382
refl 21049
law 21051
subst 21050 70 8382 8386 21052
= 1 20668
spec 11971 5 11977
subst 21054 21049 21040 21055 21052
subst 21041 21049 21047 21053 21056
subst 21041 21047 21042 21048 21057
subst 21041 21042 20145 21046 21058
= 21019 292
refl 83
law 21061
subst 21060 59 64 10997 21062
subst 21030 21040 20145 21059 21063
subst 21030 20145 18828 21039 21064
refl 21018
law 21066
subst 21029 83 18828 21065 21067
subst 21021 21022 494 21028 21068
spec 19205 59 19206
subst 21017 21018 494 21069 21070
gen 21071
gen 21072
gen 21073
gen 21074
mp 499 21015 21075
intro 21076
spec 241 1 2325
mp 240 21078 2325
* 17 1924
s 21080
= 10255 21081
imp 21082 89
all 21083
imp 21084 89
s 59
* 6 21086
= 21087 485
spec 21083 21086 2325
s 64
* 198 21090
* 1 6934
s 21092
= 21091 21093
subst 311 5 198 2325 8040
* 6 5
s 21096
* 14887 21097
= 21098 1
+ 6934 21092
+ 6934 21100
+ 6934 21101
+ 1 21102
+ 1 21103
+ 1 21104
+ 51 21105
+ 51 21106
* 198 198
* 198 21108
s 21109
* 6 6
* 6 21111
s 21112
= 1 21113
= 21113 1
+ 21106 51
+ 483 484
+ 483 21117
+ 483 21118
+ 5 21119
+ 5 21120
+ 5 21121
+ 51 21122
+ 21123 51
= 21124 1
+ 21105 51
+ 51 21126
+ 21122 51
+ 51 21128
= 21129 236
= 21128 1
+ 51 21104
+ 1 21132
spec 19325 21104 19327
+ 21104 51
+ 1 21135
+ 21121 51
+ 5 21137
= 21138 8
= 21137 1
+ 51 21103
+ 1 21141
spec 19325 21103 19327
+ 21103 51
+ 1 21144
+ 21120 51
+ 5 21146
= 21147 8
= 21146 1
+ 51 21102
+ 1 21150
spec 19325 21102 19327
+ 21102 51
+ 1 21153
+ 21119 51
+ 5 21155
= 21156 8
= 21155 1
+ 51 21101
+ 6934 21159
+ 483 236
+ 483 1
+ 51 21162
= 21161 21163
+ 1924 8
+ 1924 1
+ 5 21166
= 21165 21167
all 21168
spec 34 6934 2325
spec 21169 51 21170
spec 21164 21101 21171
+ 21101 51
+ 6934 21173
+ 21118 51
+ 483 21175
= 21176 21162
= 21175 1
+ 51 21100
+ 6934 21179
spec 21164 21100 21171
+ 21100 51
+ 6934 21182
+ 21117 51
+ 483 21184
= 21185 21162
= 21184 1
+ 51 21092
+ 6934 21188
spec 21164 21092 21171
+ 21092 51
+ 6934 21191
+ 484 51
+ 483 21193
= 21194 21162
+ 484 1
+ 1 484
= 21196 21197
spec 15 21092 2325
spec 21198 51 21199
refl 21192
law 21201
subst 21195 21191 21188 21200 21202
+ 21117 1
+ 483 21196
= 21204 21205
+ 1924 5
+ 21207 1
= 21208 21165
all 21209
spec 23 6934 2325
spec 21210 21092 21211
spec 21206 51 21212
subst 21187 21192 21189 21203 21213
subst 21187 21189 21179 21190 21214
refl 21183
law 21216
subst 21186 21182 21179 21215 21217
+ 21118 1
+ 483 21204
= 21219 21220
spec 21210 21100 21211
spec 21221 51 21222
subst 21178 21183 21180 21218 21223
subst 21178 21180 21159 21181 21224
refl 21174
law 21226
subst 21177 21173 21159 21225 21227
+ 21119 1
+ 483 21219
= 21229 21230
spec 21210 21101 21211
spec 21231 51 21232
subst 21158 21174 21160 21228 21233
subst 21158 21160 21150 21172 21234
refl 21154
law 21236
subst 21157 21153 21150 21235 21237
+ 21120 1
+ 5 21229
= 21239 21240
spec 22 21102 17908
spec 21241 51 21242
subst 21149 21154 21151 21238 21243
subst 21149 21151 21141 21152 21244
refl 21145
law 21246
subst 21148 21144 21141 21245 21247
+ 21121 1
+ 5 21239
= 21249 21250
spec 22 21103 17908
spec 21251 51 21252
subst 21140 21145 21142 21248 21253
subst 21140 21142 21132 21143 21254
refl 21136
law 21256
subst 21139 21135 21132 21255 21257
+ 21122 1
+ 5 21249
= 21259 21260
spec 22 21104 17908
spec 21261 51 21262
subst 21131 21136 21133 21258 21263
subst 21131 21133 21106 21134 21264
refl 21127
law 21266
subst 21130 21126 21106 21265 21267
+ 21123 1
+ 51 21259
= 21269 21270
spec 19849 21105 19850
spec 21271 51 21272
subst 21125 21127 21107 21268 21273
s 21106
= 1 21124
+ 21106 0
s 21277
+ 21123 0
s 21279
= 21280 198
add0 21106
law 21282
refl 21278
law 21284
subst 21281 21277 21106 21283 21285
addS 21106 0
law 21287
subst 21125 21278 21275 21286 21288
refl 21116
law 21290
subst 21276 21116 21275 21289 21291
= 21113 198
= 21112 1
+ 1 6934
+ 1 21295
+ 51 21296
* 236 21297
+ 5 483
+ 5 21299
+ 51 21300
* 5305 21301
= 21302 1
+ 1 21101
+ 21297 21304
+ 5 21118
+ 21301 21306
= 21307 1
+ 21296 21304
+ 51 21309
+ 21300 21306
+ 51 21311
= 21312 236
= 21311 1
+ 21295 21304
+ 1 21315
+ 21299 21306
+ 5 21317
= 21318 8
= 21317 1
+ 6934 21304
+ 1 21321
+ 483 21306
+ 5 21323
= 21324 8
+ 483 8
+ 5 21162
= 21326 21327
spec 21169 1 21170
spec 21328 21101 21329
refl 21322
law 21331
subst 21325 21321 21103 21330 21332
+ 21299 1
= 21334 21327
spec 22 6934 17908
spec 21335 21304 21336
subst 21320 21322 21104 21333 21337
refl 21316
law 21339
subst 21319 21315 21104 21338 21340
+ 21300 1
+ 5 21334
= 21342 21343
spec 22 21295 17908
spec 21344 21304 21345
subst 21314 21316 21105 21341 21346
refl 21310
law 21348
subst 21313 21309 21105 21347 21349
+ 21301 1
+ 51 21342
= 21351 21352
spec 19849 21296 19850
spec 21353 21304 21354
subst 21308 21310 21106 21350 21355
* 51 21297
* 1 21297
+ 21357 21358
* 51 21301
* 5 21301
+ 21360 21361
= 21362 1
+ 21297 21358
+ 21301 21361
= 21365 21351
= 21361 1
* 1 21296
+ 52 21368
* 5 21300
+ 8420 21370
= 21371 1
+ 1 21368
+ 5 21370
= 21374 8
= 21370 1
* 1 21295
+ 6934 21377
* 5 21299
+ 483 21379
= 21380 21162
* 5 8
+ 483 59
= 21382 21383
spec 73 1 18001
spec 21384 6934 21385
refl 21378
law 21387
subst 21381 21377 21100 21386 21388
spec 21384 21295 21385
subst 21376 21378 21101 21389 21390
refl 21373
law 21392
subst 21375 21368 21101 21391 21393
+ 1 21370
= 21371 21395
refl 21369
law 21397
subst 21396 52 1 18009 21398
subst 21372 21373 21304 21394 21399
spec 18014 21296 18015
subst 21367 21369 21304 21400 21401
refl 21364
law 21403
subst 21366 21358 21304 21402 21404
+ 1 21361
= 21362 21406
= 21360 1
* 51 21296
+ 11484 21409
* 51 21300
+ 11484 21411
= 21412 1
+ 51 21409
+ 51 21411
= 21415 236
= 21411 1
* 51 21295
+ 55 21418
* 51 21299
+ 340 21420
= 21421 1
+ 1 21418
+ 5 21420
= 21424 8
= 21420 1
* 51 6934
+ 55 21427
* 51 483
+ 340 21429
= 21430 1
+ 1 21427
+ 5 21429
= 21433 8
spec 56 6934 2325
refl 21432
law 21436
subst 21434 21427 6934 21435 21437
+ 1 21429
= 21430 21439
refl 21428
law 21441
subst 21440 55 1 7164 21442
subst 21431 21432 21295 21438 21443
spec 19293 1 19294
spec 19292 6934 21445
subst 21426 21428 21295 21444 21446
refl 21423
law 21448
subst 21425 21418 21295 21447 21449
+ 1 21420
= 21421 21451
refl 21419
law 21453
subst 21452 55 1 7164 21454
subst 21422 21423 21296 21450 21455
spec 19292 21295 21445
subst 21417 21419 21296 21456 21457
refl 21414
law 21459
subst 21416 21409 21296 21458 21460
+ 1 21411
= 21412 21462
refl 21410
law 21464
subst 21463 11484 51 11485 21465
subst 21413 21414 21297 21461 21466
spec 19975 21296 19976
subst 21408 21410 21297 21467 21468
refl 21359
law 21470
subst 21407 21357 21297 21469 21471
subst 21363 21364 21305 21405 21472
spec 5309 1 5310
spec 5308 21297 21474
subst 21303 21359 21305 21473 21475
subst 21303 21305 21106 21356 21476
* 236 21108
* 5305 21111
= 21479 5306
= 21111 1
* 236 236
* 5305 5305
= 21483 1
+ 236 21295
spec 19848 21295 20402
* 1 236
+ 19973 21487
* 51 5305
* 5 5305
+ 21489 21490
= 21491 1
+ 236 21487
+ 5305 21490
= 21494 19847
= 21490 1
+ 52 6934
+ 8420 483
+ 1 483
= 21498 21499
refl 21497
law 21501
subst 21500 52 1 18009 21502
spec 18014 1 18015
subst 21496 21497 21295 21503 21504
refl 21493
law 21506
subst 21495 21487 21295 21505 21507
+ 1 21490
= 21491 21509
= 21489 1
+ 11484 340
= 21512 1
+ 51 55
+ 51 340
= 21515 236
refl 21514
law 21517
subst 21516 55 1 7164 21518
+ 1 340
= 21512 21520
refl 19974
law 21522
subst 21521 11484 51 11485 21523
subst 21513 21514 236 21519 21524
spec 19975 1 19976
subst 21511 19974 236 21525 21526
refl 21488
law 21528
subst 21510 19973 236 21527 21529
subst 21492 21493 21485 21508 21530
spec 5308 236 21474
subst 21484 21488 21485 21531 21532
subst 21484 21485 21297 21486 21533
* 236 198
* 5305 6
= 21536 5306
refl 21535
law 21538
subst 21537 198 236 11033 21539
* 1 6
= 21111 21541
refl 21108
law 21543
subst 21542 198 236 11033 21544
subst 21481 21535 21482 21540 21545
subst 21481 21482 21297 21534 21546
refl 21478
law 21548
subst 21480 21108 21297 21547 21549
* 1 21111
= 21112 21551
refl 21109
law 21553
subst 21552 198 236 11033 21554
subst 21294 21478 21298 21550 21555
subst 21294 21298 21106 21477 21556
refl 21110
law 21558
subst 21293 21109 21106 21557 21559
subst 21115 21275 21116 21292 21560
subst 21115 21116 21107 21274 21561
subst 21114 21110 21107 21562 21559
+ 51 236
+ 51 21295
* 21564 21565
+ 51 5305
+ 51 21299
* 21567 21568
= 21569 1
+ 1 21304
+ 51 21571
+ 21565 21572
+ 5 21306
+ 51 21574
+ 21568 21575
= 21576 1
+ 21295 21572
+ 51 21578
+ 21299 21575
+ 51 21580
= 21581 236
= 21580 1
+ 6934 21572
+ 1 21584
+ 483 21575
+ 5 21586
= 21587 8
= 21586 1
+ 6934 21571
+ 51 21590
+ 483 21574
+ 51 21592
= 21593 236
= 21592 1
spec 21328 21304 21329
subst 21595 21322 21104 21333 21596
refl 21591
law 21598
subst 21594 21590 21104 21597 21599
spec 21164 21571 21171
subst 21589 21591 21132 21600 21601
refl 21585
law 21603
subst 21588 21584 21132 21602 21604
spec 21335 21572 21336
subst 21583 21585 21133 21605 21606
subst 21583 21133 21106 21134 21607
refl 21579
law 21609
subst 21582 21578 21106 21608 21610
+ 21568 1
+ 51 21334
= 21612 21613
spec 19849 21295 19850
spec 21614 21572 21615
subst 21577 21579 21107 21611 21616
* 51 21565
* 236 21565
+ 21618 21619
* 51 21568
* 5305 21568
+ 21621 21622
= 21623 1
+ 21565 21619
+ 21568 21622
= 21626 21612
= 21622 1
+ 1 21100
+ 21565 21629
+ 5 21117
+ 21568 21631
= 21632 1
+ 21295 21629
+ 51 21634
+ 21299 21631
+ 51 21636
= 21637 236
= 21636 1
+ 6934 21629
+ 1 21640
+ 483 21631
+ 5 21642
= 21643 8
spec 21328 21100 21329
refl 21641
law 21646
subst 21644 21640 21304 21645 21647
spec 21335 21629 21336
subst 21639 21641 21571 21648 21649
refl 21635
law 21651
subst 21638 21634 21571 21650 21652
spec 21614 21629 21615
subst 21633 21635 21572 21653 21654
* 1 21565
+ 21618 21656
* 5 21568
+ 21621 21658
= 21659 1
+ 21565 21656
+ 21568 21658
= 21662 21612
= 21658 1
+ 52 21377
+ 8420 21379
= 21666 1
+ 1 21377
+ 5 21379
= 21669 8
refl 21668
law 21671
subst 21670 21377 21100 21386 21672
+ 1 21379
= 21666 21674
refl 21665
law 21676
subst 21675 52 1 18009 21677
subst 21667 21668 21629 21673 21678
spec 18014 21295 18015
subst 21664 21665 21629 21679 21680
refl 21661
law 21682
subst 21663 21656 21629 21681 21683
+ 1 21658
= 21659 21685
= 21621 1
+ 11484 21418
+ 11484 21420
= 21689 1
+ 51 21418
+ 51 21420
= 21692 236
refl 21691
law 21694
subst 21693 21418 21295 21447 21695
= 21689 21451
refl 21688
law 21698
subst 21697 11484 51 11485 21699
subst 21690 21691 21565 21696 21700
spec 19975 21295 19976
subst 21687 21688 21565 21701 21702
refl 21657
law 21704
subst 21686 21618 21565 21703 21705
subst 21660 21661 21630 21684 21706
spec 5308 21565 21474
subst 21628 21657 21630 21707 21708
subst 21628 21630 21572 21655 21709
refl 21625
law 21711
subst 21627 21619 21572 21710 21712
+ 1 21622
= 21623 21714
refl 21620
law 21716
subst 21715 21618 21565 21703 21717
subst 21624 21625 21573 21713 21718
* 21567 1
+ 55 5306
= 21720 21721
spec 5309 236 5310
spec 21722 21565 21723
subst 21570 21620 21573 21719 21724
subst 21570 21573 21107 21617 21725
* 198 1
s 21727
* 21564 21728
* 21567 21097
= 21730 21720
= 21097 1
+ 21295 51
+ 21299 51
= 21734 1
+ 51 6934
+ 1 21736
spec 19325 6934 19327
+ 6934 51
+ 1 21739
+ 483 51
+ 5 21741
= 21742 8
= 21162 21499
spec 15 6934 2325
spec 21744 51 21745
refl 21740
law 21747
subst 21743 21739 21736 21746 21748
spec 21335 51 21336
subst 21735 21740 21737 21749 21750
subst 21735 21737 21565 21738 21751
s 21295
= 1 21734
+ 21295 0
s 21755
+ 21299 0
s 21757
= 21758 198
add0 21295
law 21760
refl 21756
law 21762
subst 21759 21755 21295 21761 21763
addS 21295 0
law 21765
subst 21735 21756 21753 21764 21766
refl 21733
law 21768
subst 21754 21733 21753 21767 21769
= 21097 198
= 21096 1
* 236 1
* 5305 5
= 21774 1
+ 55 6934
+ 340 483
= 21777 21499
refl 21776
law 21779
subst 21778 55 1 7164 21780
spec 5308 1 21474
subst 21775 21776 21295 21781 21782
= 21096 64
refl 21727
law 21785
subst 21784 198 236 11033 21786
subst 21772 21773 21295 21783 21787
refl 21728
law 21789
subst 21771 21727 21295 21788 21790
subst 21732 21753 21733 21770 21791
subst 21732 21733 21565 21752 21792
refl 21729
law 21794
subst 21731 21728 21565 21793 21795
* 1 21097
= 21098 21797
s 198
= 14887 1
+ 236 51
+ 5305 51
= 21802 1
+ 51 8657
+ 51 11014
= 21805 236
refl 21804
law 21807
subst 21806 8657 236 11013 21808
spec 19848 51 20402
subst 21803 21804 21564 21809 21810
s 236
= 1 21802
+ 236 0
s 21814
+ 5305 0
s 21816
= 21817 198
add0 236
law 21819
refl 21815
law 21821
subst 21818 21814 236 21820 21822
addS 236 0
law 21824
subst 21803 21815 21812 21823 21825
refl 21801
law 21827
subst 21813 21801 21812 21826 21828
= 14887 198
refl 21799
law 21831
subst 21830 198 236 11033 21832
subst 21800 21812 21801 21829 21833
subst 21800 21801 21564 21811 21834
* 21799 21728
refl 21836
law 21837
subst 21798 21799 21564 21835 21838
subst 21099 21729 21566 21796 21839
subst 21099 21566 21107 21726 21840
subst 21099 21107 21110 21563 21841
subst 21094 198 5 21095 21842
mp 21088 21089 21843
intro 21844
mp 21085 2325 21845
intro 21846
gen 21847
mp 201 21079 21848
intro 21849
dne 21850
intro 21851
gen 21852
mp 491 21077 21853
intro 21854
imp 471 89
all 21856
= 16579 17
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
imp 747 21862
imp 21863 89
imp 21864 89
all 21865
imp 21866 89
* 198 5
spec 265 21868 2325
spec 21867 17 21869
imp 755 89
all 21871
imp 21872 89
spec 21871 1 2325
imp 16586 755
* 520 1
+ 21876 5
= 21877 643
imp 21878 89
all 21879
imp 21880 89
imp 21881 89
imp 14366 21882
imp 21883 89
imp 21884 14375
all 21885
= 464 650
imp 21887 89
all 21888
imp 21889 89
imp 21890 89
imp 364 21891
imp 21892 89
= 650 366
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
imp 364 21898
imp 21899 89
imp 21893 21900
all 21901
all 21902
spec 475 117 2325
spec 21903 17 21904
spec 21886 5 21905
spec 21875 1 21906
mp 471 21907 2325
mp 373 21874 21908
intro 21909
mp 21873 2325 21910
intro 21911
gen 21912
mp 21857 21870 21913
intro 21914
dne 21915
gen 21916
gen 21917
gen 21918
mp 482 21855 21919
intro 21920
mp 470 2325 16725
intro 21922
dne 21923
mp 364 2325 21924
mp 468 2325 2325
intro 21926
intro 21927
mp 470 2325 21928
intro 21929
dne 21930
spec 599 1 2325
= 1 16738
subst 21933 464 132 2325 16746
subst 10231 464 366 16747 21934
mp 367 21932 21935
intro 21936
mp 601 2325 21937
intro 21938
gen 21939
mp 467 21931 21940
intro 21941
dne 21942
mp 370 21925 21943
intro 21944
intro 21945
gen 21946
gen 21947
gen 21948
gen 21949
mp 476 21921 21950
intro 21951
= 8 248
imp 21953 89
all 21954
imp 21955 89
imp 21956 448
imp 240 21957
all 21958
imp 21959 452
imp 21960 89
imp 21961 89
imp 240 21962
imp 21963 89
imp 21964 89
all 21965
imp 21966 89
imp 460 21967
all 21968
imp 221 89
all 21970
imp 21971 89
imp 21972 448
imp 240 21973
all 21974
imp 21975 205
imp 21976 89
imp 21977 89
imp 240 21978
imp 21979 89
imp 21980 89
all 21981
imp 21982 89
ind 460
= 59 173
imp 21985 89
all 21986
imp 21987 89
imp 21972 21988
imp 240 21989
all 21990
imp 107 89
imp 21991 21992
imp 21993 89
imp 21994 89
imp 246 21995
imp 21996 89
spec 21981 198 2325
mp 246 2325 20350
= 236 0
imp 22000 89
all 22001
imp 22002 89
spec 186 0 2325
spec 10182 1 10183
spec 10181 0 22005
mp 240 22006 2325
mp 21972 22007 2325
mp 22003 22004 22008
intro 22009
dne 22010
intro 22011
intro 22012
gen 22013
mp 21991 2325 22014
mp 107 22015 16561
intro 22016
mp 21994 21999 22017
intro 22018
mp 21997 21998 22019
intro 22020
mp 21983 21984 22021
= 8 692
imp 22023 89
all 22024
imp 22025 89
imp 22026 448
imp 240 22027
all 22028
imp 766 89
imp 22029 22030
imp 22031 89
imp 22032 89
imp 240 22033
imp 22034 89
imp 22035 89
all 22036
imp 22037 89
* 5 173
= 236 22039
imp 22040 89
all 22041
imp 22042 89
* 17 248
= 59 22044
imp 22045 89
all 22046
imp 22047 89
imp 21956 22048
imp 240 22049
all 22050
= 118 22039
imp 22052 89
all 22053
imp 22054 89
imp 22055 89
imp 22051 22056
imp 22057 89
imp 22058 89
imp 22043 22059
imp 22060 89
spec 22036 21541 2325
spec 417 1 2325
spec 416 6 22063
mp 240 22064 2325
spec 246 5 2325
mp 13670 22065 22066
mp 22043 2325 22067
= 1 173
imp 22069 89
= 70 117
imp 22071 89
all 22072
imp 22073 89
= 70 153
imp 22075 89
all 22076
imp 22077 89
imp 22074 22078
spec 429 1 2325
spec 428 5 22080
spec 22079 173 22081
imp 507 555
imp 240 22083
spec 22084 1 2325
mp 240 22085 2325
spec 431 17 8359
spec 214 173 17284
mp 21956 22088 2325
mp 22070 22089 2325
mp 252 22087 22090
mp 444 22086 22091
mp 448 22082 22092
mp 22048 2325 22093
intro 22094
= 64 22039
spec 22046 5 2325
= 8382 22044
subst 7832 1 173 2325 7852
* 1 248
= 253 22100
spec 66 173 2325
spec 22101 5 22102
subst 22098 173 1 22099 22103
mp 22096 22097 22104
intro 22105
mp 22048 2325 22106
intro 22107
mp 22070 22095 22108
intro 22109
dne 22110
intro 22111
intro 22112
gen 22113
mp 22051 2325 22114
= 8 22039
imp 22116 89
all 22117
imp 22118 89
spec 15714 1 15715
spec 17440 21541 22120
mp 126 22121 2325
spec 439 1 2325
spec 438 6 22123
mp 13670 22124 22066
mp 22119 22122 22125
mp 22055 22115 22126
intro 22127
mp 22058 22068 22128
intro 22129
mp 22061 22062 22130
intro 22131
intro 22132
mp 126 2325 2325
intro 22134
intro 22135
mp 453 2325 22136
intro 22137
dne 22138
mp 126 22133 22139
intro 22140
mp 451 2325 2325
intro 22142
intro 22143
mp 453 2325 22144
intro 22145
dne 22146
mp 451 22141 22147
intro 22148
mp 454 2325 2325
intro 22150
intro 22151
mp 456 2325 22152
intro 22153
dne 22154
mp 454 22149 22155
intro 22156
mp 456 2325 15870
intro 22158
dne 22159
mp 240 22157 22160
intro 22161
mp 457 22162 2325
mp 22038 2325 22163
intro 22164
gen 22165
mp 459 2325 22166
intro 22167
dne 22168
intro 22169
gen 22170
mp 21969 22022 22171
gen 22172
mp 462 21952 22173
intro 22174
+ 5230 1
= 22176 69
imp 22177 89
all 22178
imp 22179 89
= 25 5230
imp 22181 89
all 22182
imp 22183 89
= 118 5232
imp 22185 89
all 22186
imp 22187 89
+ 5232 1
= 22189 5
imp 22190 89
all 22191
imp 22192 89
imp 22193 126
imp 22188 22194
spec 17441 8420 17442
spec 22195 59 22196
= 5 8420
spec 17291 8420 17292
= 1 5230
refl 8420
law 22201
subst 22200 8420 5 8425 22202
mp 22198 22199 22203
mp 22184 22197 22204
= 22189 153
imp 22206 89
all 22207
imp 22208 89
imp 240 22209
imp 19504 22210
= 152 1001
imp 22212 89
all 22213
imp 22214 89
imp 113 22215
imp 17490 22216
all 22217
spec 8986 5 8987
spec 22218 51 22219
spec 22211 1 22220
mp 15901 22221 15903
mp 240 22222 2325
mp 22180 22205 22223
intro 22224
gen 22225
gen 22226
mp 440 22175 22227
intro 22228
+ 8125 1
= 22230 11014
imp 22231 89
all 22232
imp 22233 89
= 12697 18
imp 22235 89
all 22236
imp 22237 89
imp 22238 17438
all 22239
spec 171 5 2325
spec 22240 1 22241
spec 169 51 22242
= 174 11014
imp 22244 89
all 22245
imp 22246 89
= 22230 173
imp 22248 89
all 22249
imp 22250 89
+ 8130 1
= 22252 248
imp 22253 89
all 22254
imp 22255 89
= 22252 5
imp 22257 89
all 22258
imp 22259 89
imp 10390 22260
imp 22256 22261
+ 8827 1
= 22263 17
imp 22264 89
all 22265
imp 22266 89
= 22263 5
imp 22268 89
all 22269
imp 22270 89
imp 113 22271
imp 22267 22272
all 22273
spec 130 11014 2325
spec 22274 6 22275
spec 22262 8657 22276
= 11014 6
imp 20382 22260
spec 115 11014 2325
spec 22279 6 22280
refl 6
law 22282
subst 22069 6 5305 20395 22283
subst 20382 5305 6 22284 20380
mp 22278 22281 22285
mp 22251 22277 22286
= 7 11014
imp 22288 89
all 22289
imp 22290 89
imp 191 10390
imp 10239 22292
spec 13150 198 13151
spec 22293 8657 22294
mp 178 22295 2325
= 198 8657
imp 11011 191
spec 115 198 2325
spec 22298 8657 22299
subst 11015 8657 236 11013 11031
subst 11011 236 8657 22301 11033
mp 22297 22300 22302
mp 22291 22296 22303
mp 22247 22287 22304
mp 22234 22243 22305
intro 22306
gen 22307
gen 22308
mp 433 22229 22309
intro 22310
= 1003 492
imp 22312 89
all 22313
imp 22314 89
* 117 64
= 22316 69
spec 22313 64 2325
* 132 12026
= 22319 1
* 292 5
* 1001 17
= 22322 8382
refl 22321
law 22324
subst 22323 292 17 2325 22325
= 1 22322
spec 11974 5 12596
subst 22327 22321 22316 22328 22325
subst 22320 22321 69 22326 22329
mp 22317 22318 22330
intro 22331
mp 22315 2325 22332
intro 22333
gen 22334
mp 421 2325 22335
intro 22336
dne 22337
intro 22338
gen 22339
gen 22340
gen 22341
mp 430 22311 22342
intro 22343
+ 11484 1
= 22345 69
imp 22346 89
all 22347
imp 22348 89
= 236 11484
imp 22350 89
all 22351
imp 22352 89
= 22345 5
imp 22354 89
all 22355
imp 22356 89
imp 22357 240
imp 22353 22358
spec 10182 11484 10183
spec 22359 59 22360
= 51 11484
= 51 1
imp 22363 240
spec 115 51 2325
spec 22364 11484 22365
= 1 11484
refl 11484
law 22368
subst 22367 11484 51 11485 22369
mp 22362 22366 22370
mp 22353 22361 22371
= 22345 153
imp 22373 89
all 22374
imp 22375 89
imp 240 22376
imp 291 22377
= 17501 1001
imp 22379 89
all 22380
imp 22381 89
imp 113 22382
imp 503 22383
all 22384
spec 17516 5 17517
spec 22385 51 22386
spec 22378 1 22387
mp 316 22388 2325
mp 240 22389 2325
mp 22349 22372 22390
intro 22391
intro 22392
gen 22393
gen 22394
mp 418 22344 22395
intro 22396
= 51 347
imp 22398 89
all 22399
imp 22400 89
imp 22401 89
imp 345 22402
imp 22403 89
= 51 366
imp 22405 89
all 22406
imp 22407 89
imp 22408 89
imp 364 22409
imp 22410 89
s 12579
+ 22412 1
= 22413 380
imp 22414 89
all 22415
imp 22416 89
+ 385 12579
= 51 22418
imp 22419 89
all 22420
imp 22421 89
imp 22422 89
imp 22417 22423
imp 22424 89
imp 22411 22425
imp 358 22426
all 22427
all 22428
imp 22404 89
imp 22429 22430
imp 22431 89
imp 22432 89
imp 22404 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
spec 407 51 2325
s 11484
= 339 22440
imp 22441 89
all 22442
imp 22443 89
* 1 22440
+ 22445 51
= 51 22446
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
imp 22444 22451
imp 22452 89
* 173 51
s 22454
= 7 22455
imp 22456 89
all 22457
imp 22458 89
* 1 22455
+ 22460 5
= 51 22461
imp 22462 89
all 22463
imp 22464 89
imp 22465 89
imp 22459 22466
imp 22467 89
* 378 51
s 22469
= 8363 22470
imp 22471 89
all 22472
imp 22473 89
* 1 22470
+ 22475 8361
= 51 22476
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
imp 22474 22481
imp 22482 89
imp 22468 22483
imp 358 22484
all 22485
all 22486
imp 22453 89
imp 22487 22488
imp 22489 89
imp 22490 89
imp 22453 22491
imp 22492 89
spec 22436 51 2325
+ 338 0
= 22495 22440
spec 22442 0 2325
= 22495 1
= 1 22440
= 22440 1
= 22440 198
refl 22440
law 22502
subst 22501 11484 51 11485 22503
subst 22500 338 5226 5275 22504
subst 22499 22440 5226 22505 22503
+ 5226 0
add0 5226
law 22508
= 22495 11017
refl 22495
law 22511
subst 22510 338 5226 5275 22512
subst 22498 22507 5226 22509 22513
subst 22498 5226 22440 22506 22514
mp 22496 22497 22515
intro 22516
mp 22444 2325 22517
* 0 22440
+ 22519 51
= 51 22520
spec 22448 0 2325
= 1 22520
= 22520 1
+ 0 51
spec 3 51 2325
= 22520 8657
= 22519 1
* 0 5226
spec 49 5226 2325
= 22519 48
refl 22519
law 22532
subst 22531 22440 5226 22505 22533
subst 22528 22529 0 22530 22534
refl 22520
law 22536
subst 22527 22519 0 22535 22537
subst 22524 22525 51 22526 22538
subst 22523 22520 51 22539 22537
mp 22521 22522 22540
intro 22541
mp 22450 22518 22542
intro 22543
mp 22453 2325 22544
mp 22487 2325 15965
mp 22453 22546 22544
intro 22547
mp 22490 22545 22548
intro 22549
mp 22493 22494 22550
intro 22551
mp 22438 22439 22552
intro 22553
gen 22554
mp 410 22397 22555
intro 22556
imp 304 89
all 22558
imp 22559 89
imp 9817 89
all 22561
imp 22562 89
spec 22561 1 2325
imp 1034 9817
imp 1536 9850
all 22566
imp 9022 9877
all 22568
all 22569
spec 308 117 2325
spec 22570 17 22571
spec 22567 5 22572
spec 22565 1 22573
mp 275 22574 2325
mp 304 22564 22575
intro 22576
mp 22563 2325 22577
intro 22578
gen 22579
mp 277 2325 22580
intro 22581
dne 22582
mp 22560 2325 22583
intro 22584
gen 22585
mp 280 13574 22586
intro 22587
dne 22588
mp 335 2325 22589
intro 22590
= 5 5
imp 196 22592
+ 59 17
= 22594 17
imp 22595 89
all 22596
imp 22597 89
imp 22598 89
imp 191 22599
imp 22600 89
imp 240 22601
imp 22602 89
imp 22593 22603
imp 22604 89
spec 333 5 2325
intro 8040
mp 22593 2325 22607
mp 22602 22608 13652
intro 22609
mp 22605 22606 22610
intro 22611
mp 335 2325 22612
intro 22613
mp 197 22591 22614
intro 22615
dne 22616
gen 22617
gen 22618
mp 337 22557 22619
intro 22620
mp 287 2325 13690
mp 270 2325 13683
spec 295 5 2325
mp 274 2325 9905
intro 22625
dne 22626
mp 272 22624 22627
intro 22628
mp 297 22623 22629
intro 22630
intro 22631
mp 301 22622 22632
intro 22633
intro 22634
gen 22635
gen 22636
gen 22637
gen 22638
mp 309 22621 22639
intro 22640
imp 13583 89
all 22642
imp 22643 89
= 271 374
imp 22645 89
imp 270 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
= 7 173
imp 22655 89
all 22656
imp 22657 89
+ 10255 5
= 22659 132
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
imp 22658 22664
imp 22665 89
imp 22666 89
all 22667
spec 265 1 2325
spec 264 17 22669
+ 5172 1
= 22671 374
imp 22672 89
imp 19482 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
all 22679
imp 22680 89
+ 699 1
= 22682 643
imp 22683 89
imp 19569 22684
imp 22685 89
imp 22686 89
all 22687
imp 22688 89
imp 22689 89
all 22690
imp 22691 89
spec 22690 1 2325
imp 717 22661
imp 22694 89
spec 22676 5 2325
mp 22660 16942 2325
intro 22697
mp 22695 22696 22698
intro 22699
mp 22678 22693 22700
intro 22701
mp 22692 2325 22702
intro 22703
gen 22704
mp 22662 2325 22705
intro 22706
dne 22707
intro 22708
mp 22663 2325 2325
intro 22710
intro 22711
mp 22665 2325 22712
intro 22713
dne 22714
mp 22663 22709 22715
intro 22716
mp 22658 2325 2325
intro 22718
intro 22719
mp 22665 2325 22720
intro 22721
dne 22722
mp 22658 22717 22723
intro 22724
mp 22666 22725 2325
mp 22681 2325 22726
intro 22727
gen 22728
mp 22668 22670 22729
intro 22730
dne 22731
subst 22654 198 5 21095 22732
mp 22644 2325 22733
intro 22734
gen 22735
mp 201 21079 22736
intro 22737
dne 22738
intro 22739
gen 22740
gen 22741
mp 284 22641 22742
intro 22743
= 254 173
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
imp 252 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 264 22754
all 22755
= 22659 0
imp 22757 89
all 22758
imp 22759 89
imp 22760 89
imp 22658 22761
imp 22762 89
imp 22763 89
all 22764
imp 22765 89
ind 264
+ 58 0
= 22768 0
imp 22769 89
all 22770
imp 22771 89
imp 22772 89
imp 246 22773
imp 22774 89
spec 22764 0 2325
* 198 0
+ 22777 0
= 22778 0
spec 22770 0 2325
* 6 0
+ 22781 0
= 22782 1
mul0 198
law 22784
add0 22777
law 22786
subst 22783 22777 0 22785 22787
mp 22779 22780 22788
intro 22789
mp 22772 21999 22790
intro 22791
mp 22775 22776 22792
intro 22793
mp 22766 22767 22794
+ 702 5
= 22796 248
imp 22797 89
all 22798
imp 22799 89
imp 22800 89
imp 19482 22801
imp 22802 89
imp 22803 89
all 22804
imp 22805 89
mp 258 2325 2325
intro 22807
intro 22808
mp 260 2325 22809
intro 22810
dne 22811
+ 16776 5
= 22813 692
imp 22814 89
all 22815
imp 22816 89
imp 22817 89
imp 19569 22818
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
= 6 248
imp 22824 89
= 14587 692
imp 22826 89
all 22827
imp 22828 89
+ 702 173
= 22830 248
imp 22831 89
all 22832
imp 22833 89
imp 22834 89
imp 22829 22835
imp 22836 89
spec 22821 6 2325
imp 20379 89
= 14592 5
imp 22840 89
all 22841
imp 22842 89
imp 22839 22843
imp 10390 22844
spec 215 6 2325
spec 22845 248 22846
mp 15909 22847 2325
mp 22825 22848 2325
mp 22829 2325 22849
+ 253 6
= 22851 173
spec 22832 1 2325
+ 699 173
= 22854 1
s 254
s 16768
= 22857 198
refl 22856
law 22859
subst 22858 254 17 2325 22860
addS 253 5
law 22862
subst 22855 22856 173 22861 22863
mp 22852 22853 22864
intro 22865
mp 22834 22850 22866
intro 22867
mp 22837 22838 22868
intro 22869
mp 22823 2325 22870
intro 22871
+ 702 0
= 22873 248
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
imp 10173 22878
imp 22879 89
spec 22821 0 2325
spec 246 117 2325
mp 10173 2325 22882
* 248 198
+ 22884 0
= 22885 173
spec 22875 198 2325
+ 17189 0
= 22888 1
+ 253 248
= 17035 1
+ 64 1
+ 64 173
= 22892 22893
= 1 692
subst 22069 6 248 2325 22283
refl 248
law 22897
subst 22895 248 6 22896 22898
+ 58 6
refl 22900
law 22901
subst 22894 6 248 22899 22902
subst 22891 22851 173 22864 22903
mulS 248 1
law 22905
add0 22884
law 22907
subst 22889 22884 22890 22906 22908
subst 22889 22890 173 22904 22909
mp 22886 22887 22910
intro 22911
mp 22877 22883 22912
intro 22913
mp 22880 22881 22914
intro 22915
mp 22823 2325 22916
intro 22917
mp 22825 22872 22918
intro 22919
dne 22920
mp 22823 2325 22921
intro 22922
gen 22923
mp 257 22812 22924
intro 22925
dne 22926
intro 22927
mp 260 2325 16926
intro 22929
dne 22930
mp 252 22928 22931
mp 22806 2325 22932
intro 22933
gen 22934
mp 263 2325 22935
intro 22936
dne 22937
intro 22938
gen 22939
mp 22756 22795 22940
gen 22941
mp 266 22744 22942
intro 22943
gen 13676
mp 247 22944 22945
intro 22946
spec 203 1 2325
mp 197 22948 13650
intro 22949
gen 22950
mp 242 22947 22951
intro 22952
imp 122 89
= 226 225
= 225 5204
imp 22956 1630
imp 8956 22957
= 5204 226
imp 22959 1537
imp 17438 22960
all 22961
spec 231 5 2325
spec 22962 17 22963
spec 22958 1 22964
imp 22030 507
spec 211 17 2325
spec 22966 5 22967
mp 22954 22968 2325
mp 518 22965 22969
* 117 6
= 1 22971
refl 225
law 22973
subst 22972 225 226 2325 22974
mp 22955 22970 22975
subst 311 5 17 22976 8040
mp 37 2325 22977
intro 22978
= 5204 225
imp 22980 10729
imp 137 22981
= 5203 226
imp 22983 10000
imp 15711 22984
all 22985
spec 231 17 2325
spec 22986 5 22987
spec 22982 1 22988
mp 122 22989 2325
mp 227 22990 2325
mp 37 2325 22991
intro 22992
mp 22954 22979 22993
intro 22994
dne 22995
intro 22996
gen 22997
gen 22998
gen 22999
mp 235 22953 23000
intro 23001
= 21541 0
= 132 133
= 1 8830
refl 8135
law 23006
subst 23005 8135 117 8834 23007
subst 23004 0 1 8549 23008
subst 9274 118 17 2325 23009
intro 23010
= 22892 0
= 18570 0
imp 23013 196
spec 223 64 2325
spec 23014 1 23015
+ 12026 5
= 23017 1
= 1 22039
mulS 1 5
law 23020
refl 21541
law 23022
subst 23019 21541 22892 23021 23023
subst 23018 21541 0 2325 23024
mp 23012 23016 23025
mp 196 23011 23026
intro 23027
+ 22971 21541
+ 22971 0
= 23029 23030
+ 1 22039
= 23032 11017
= 22039 0
imp 23033 23034
+ 1 22044
= 23036 13
= 22044 5
imp 23037 23038
all 23039
spec 46 21541 2325
spec 23040 0 23041
spec 23035 22971 23042
+ 8073 22039
= 23044 1
* 118 6
* 12696 173
= 23047 1
* 117 173
= 23049 1
+ 8073 0
= 1 23051
add0 22971
law 23053
refl 23030
law 23055
subst 23052 23030 22971 23054 23056
= 1 8073
refl 22971
law 23059
subst 23058 22971 10979 2325 23060
subst 23050 22971 23030 23057 23061
* 1 173
= 23047 23063
refl 23046
law 23065
subst 23064 118 17 2325 23066
subst 23048 10979 23030 23062 23067
+ 8361 117
+ 64 23069
+ 1 23070
= 1 23047
* 8126 5305
+ 5 132
* 23074 8080
= 23075 1
+ 1 64
+ 23077 23069
+ 20624 1
+ 5 18570
= 23079 23080
spec 22 64 17908
spec 23081 23069 23082
* 1 5305
* 117 5305
+ 23084 23085
* 5 8080
+ 23087 8081
= 23088 1
+ 23077 23085
+ 20624 8081
= 23091 23079
= 8081 1
+ 117 8361
spec 8824 8361 8825
+ 5232 153
= 8091 1
+ 117 153
= 8095 133
refl 23098
law 23100
subst 23099 153 8361 8661 23101
= 8091 8809
refl 23096
law 23104
subst 23103 5232 117 5697 23105
subst 23097 23098 23094 23102 23106
spec 5709 5 5715
subst 23093 23096 23094 23107 23108
subst 23093 23094 23069 23095 23109
refl 23090
law 23111
subst 23092 23085 23069 23110 23112
+ 1 8081
= 23088 23114
= 23087 1
+ 52 64
+ 8420 12026
+ 1 12026
= 23118 23119
refl 23117
law 23121
subst 23120 52 1 18009 23122
spec 18014 5 18015
subst 23116 23117 23077 23123 23124
refl 23086
law 23126
subst 23115 23084 23077 23125 23127
subst 23089 23090 23078 23113 23128
* 23074 1
+ 59 1003
= 23130 23131
spec 79 117 18025
spec 23132 5305 23133
subst 23076 23086 23078 23129 23134
subst 23076 23078 23071 23083 23135
* 8126 6
* 23074 173
= 23138 23130
refl 23137
law 23140
subst 23139 6 5305 20395 23141
spec 8824 1 8825
subst 23064 118 8126 23143 23066
subst 23048 23137 23073 23142 23144
subst 23048 23073 23071 23136 23145
subst 23072 23046 23071 23146 23066
+ 23069 23077
+ 8076 20624
= 23149 1
+ 64 117
+ 1 23151
+ 8361 23152
+ 12026 132
+ 5 23154
+ 1292 23155
= 23156 1
+ 8361 23151
+ 1 23158
+ 1292 23154
+ 5 23160
= 23161 8
+ 1292 18570
+ 12026 8652
= 23163 23164
spec 20799 64 20800
spec 23165 117 23166
refl 23159
law 23168
subst 23162 23158 23070 23167 23169
spec 20799 1 20800
spec 19836 23151 23171
subst 23157 23159 23071 23170 23172
+ 117 23077
+ 8361 23174
+ 132 20624
+ 1292 23176
= 23177 8652
= 23176 1
+ 117 64
+ 1 23180
+ 132 12026
+ 5 23182
= 23183 8
spec 8824 64 8825
refl 23181
law 23186
subst 23184 23180 23151 23185 23187
spec 12680 64 18342
subst 23179 23181 23152 23188 23189
refl 23175
law 23191
subst 23178 23174 23152 23190 23192
+ 8076 1
+ 1292 133
= 23194 23195
+ 928 5
+ 23197 1
= 23198 20796
all 23199
spec 23 8361 2325
spec 23200 117 23201
spec 23196 23077 23202
subst 23150 23175 23153 23193 23203
subst 23150 23153 23071 23173 23204
+ 23069 21541
+ 8076 22039
= 23207 23194
= 22039 1
= 22039 59
subst 23210 6 5305 20395 23023
subst 23209 23084 23077 23125 23211
refl 23206
law 23213
subst 23208 21541 23077 23212 23214
= 23044 23032
= 8073 1
= 8073 1003
subst 23218 6 5305 20395 23060
subst 23217 23085 23069 23110 23219
refl 23029
law 23221
subst 23216 22971 23069 23220 23222
subst 23045 23206 23148 23215 23223
subst 23045 23148 23071 23205 23224
subst 23045 23071 23046 23147 23225
subst 23045 23046 23030 23068 23226
mp 23031 23043 23227
mp 23003 23028 23228
mp 10729 2325 23229
intro 23230
gen 23231
mp 121 2325 23232
intro 23233
dne 23234
intro 23235
intro 23236
gen 23237
gen 23238
gen 23239
mp 232 23002 23240
intro 23241
+ 5 198
= 23243 0
= 198 0
imp 23244 23245
imp 222 23246
all 23247
= 11017 0
imp 23249 13630
ind 222
mp 23250 23251 13645
= 9 0
nz 8
law 23254
s 18
= 23256 1
+ 17 6
= 1 23258
addS 5 1
law 23260
refl 23243
law 23262
subst 23259 23243 9 23261 23263
subst 23257 23243 0 2325 23264
mp 23253 23255 23265
intro 23266
dne 23267
intro 23268
intro 23269
gen 23270
mp 23248 23252 23271
gen 23272
mp 224 23242 23273
intro 23274
spec 13150 1 13151
spec 19459 5 23276
spec 14868 1 14869
mp 113 23278 2325
mp 192 23279 2325
mp 191 23277 23280
mp 209 23281 2325
mp 15946 15947 23282
intro 23283
dne 23284
intro 23285
intro 23286
gen 23287
gen 23288
mp 220 23275 23289
intro 23290
mp 197 22948 2325
spec 1745 1 2325
+ 692 5
= 23294 1
= 1 138
refl 140
law 23297
subst 23296 140 17 2325 23298
subst 286 17 140 23299 10739
= 23294 133
+ 51 8126
+ 117 198
+ 132 6
= 1 23304
= 23304 1
+ 132 5305
= 23307 1
+ 51 12696
= 23309 236
refl 12676
law 23311
subst 23310 118 8126 23143 23312
+ 132 236
+ 51 133
= 23314 23315
spec 18334 51 18335
spec 23316 1 23317
subst 23308 12676 23302 23313 23318
= 23304 133
refl 23303
law 23321
subst 23320 198 236 11033 23322
subst 23306 12675 23302 23319 23323
subst 23305 23303 23302 23324 23322
+ 8082 1
+ 8797 5
= 23327 1
+ 8797 1
= 23329 23315
spec 19849 117 19850
spec 23330 1 23331
subst 23328 12676 23302 23313 23332
= 23294 13
refl 796
law 23335
subst 23334 248 8082 8844 23336
subst 23295 23326 23302 23333 23337
subst 23295 23302 23303 23325 23338
subst 23301 198 5 21095 23339
subst 23295 140 17 23300 23340
mp 1736 23293 23341
intro 23342
mp 1747 2325 23343
intro 23344
gen 23345
mp 201 23292 23346
intro 23347
dne 23348
mp 1739 2325 23349
intro 23350
= 117 118
subst 23352 0 1 8549 12463
subst 9977 25 5 2325 23353
mp 37 2325 23354
intro 23355
dne 23356
mp 1739 2325 23357
intro 23358
mp 197 23351 23359
intro 23360
dne 23361
mp 1739 2325 23362
intro 23363
gen 23364
mp 112 2325 23365
intro 23366
dne 23367
intro 23368
intro 23369
gen 23370
gen 23371
mp 216 23291 23372
intro 23373
imp 191 89
= 8 173
imp 23376 89
all 23377
imp 23378 89
imp 23375 23379
all 23380
imp 211 23381
all 23382
imp 102 89
imp 23384 21972
all 23385
ind 211
mp 102 2325 8526
intro 23388
dne 23389
intro 23390
gen 23391
mp 23386 23387 23392
= 25 248
imp 23394 89
all 23395
imp 23396 89
spec 180 1 2325
spec 179 17 23398
spec 22966 1 2325
imp 766 10205
spec 180 17 2325
spec 23401 1 23402
mp 126 23403 2325
subst 10177 198 5 21095 23404
mp 1739 2325 23405
intro 23406
mp 452 23400 23407
mp 444 23399 23408
subst 22026 198 5 21095 23409
mp 23397 2325 23410
intro 23411
gen 23412
mp 201 23292 23413
intro 23414
dne 23415
mp 23379 2325 23416
intro 23417
spec 102 6 2325
subst 21956 0 1 8549 23419
mp 23379 2325 23420
intro 23421
mp 197 23418 23422
intro 23423
dne 23424
intro 23425
gen 23426
intro 23427
gen 23428
mp 23383 23393 23429
mp 212 23374 23430
intro 23431
imp 23245 89
= 6 198
imp 23434 89
all 23435
imp 23436 89
imp 23433 23437
imp 203 23438
all 23439
imp 13630 89
= 0 198
imp 23442 89
all 23443
imp 23444 89
imp 23441 23445
ind 203
mp 13630 2325 6588
intro 23448
dne 23449
intro 23450
mp 23446 23447 23451
= 198 198
spec 23435 1 2325
refl 198
law 23455
mp 23453 23454 23456
intro 23457
intro 23458
intro 23459
gen 23460
mp 23440 23452 23461
mp 204 23432 23462
intro 23463
mp 191 23277 2325
spec 115 1 2325
spec 114 5 23466
subst 311 5 1 2325 8040
mp 7832 23467 23468
mp 209 23465 23469
mp 15946 15947 23470
intro 23471
intro 23472
gen 23473
gen 23474
mp 195 23464 23475
intro 23476
nz 1
law 23478
= 23243 11019
+ 1 6
= 23481 11017
= 6 0
imp 23482 23483
+ 1 173
= 23485 13
= 173 5
imp 23486 23487
all 23488
spec 46 198 2325
spec 23489 0 23490
spec 23484 5 23491
= 23258 1
= 1 8133
refl 11019
law 23495
subst 23494 11019 5 20385 23496
subst 20364 5 11019 23497 2325
+ 17 5305
= 23499 1
+ 17 236
= 23501 20373
spec 18183 51 18184
spec 23502 1 23503
subst 23500 19324 20361 20371 23504
= 23258 25
subst 23506 198 236 11033 23263
subst 23493 19323 20361 23505 23507
subst 23493 20361 7 20400 23508
subst 23493 7 11019 23498 23509
mp 23480 23492 23510
mp 23245 23479 23511
mp 89 2325 23512
intro 23513
gen 23514
mp 184 2325 23515
intro 23516
dne 23517
intro 23518
gen 23519
mp 187 23477 23520
intro 23521
spec 10237 1 2325
+ 248 5
= 23524 198
= 1 140
refl 25
law 23527
subst 23526 25 5 2325 23528
subst 311 5 25 23529 8040
= 23524 1
+ 51 42
s 25
s 140
= 1 23534
= 23534 1
+ 42 51
+ 13853 51
= 23538 1
+ 1 8080
spec 19325 17 19327
+ 1 8125
+ 5 8130
= 23543 8
refl 23542
law 23545
subst 23544 8125 8080 8129 23546
+ 13853 1
= 23548 18181
spec 22 17 17908
spec 23549 51 23550
subst 23539 23542 23540 23547 23551
subst 23539 23540 23532 23541 23552
s 42
= 1 23538
+ 42 0
s 23556
+ 13853 0
s 23558
= 23559 198
add0 42
law 23561
refl 23557
law 23563
subst 23560 23556 42 23562 23564
addS 42 0
law 23566
subst 23539 23557 23554 23565 23567
refl 23537
law 23569
subst 23555 23537 23554 23568 23570
= 23534 198
refl 23533
law 23573
subst 23572 25 42 13888 23574
subst 23536 23554 23537 23571 23575
subst 23536 23537 23532 23553 23576
subst 23535 23533 23532 23577 23574
+ 8082 5
= 23579 1
+ 51 140
= 23581 236
refl 20373
law 23583
subst 23582 25 42 13888 23584
= 23326 12676
spec 19849 17 19850
spec 23586 1 23587
subst 23580 20373 23532 23585 23588
= 23524 13
refl 174
law 23591
subst 23590 173 8080 8149 23592
subst 23531 20372 23532 23589 23593
subst 23531 23532 23533 23578 23594
subst 23525 25 5 23530 23595
mp 175 23523 23596
intro 23597
mp 10239 2325 23598
intro 23599
gen 23600
mp 112 2325 23601
intro 23602
dne 23603
intro 23604
gen 23605
gen 23606
mp 181 23522 23607
intro 23608
spec 135 1 2325
+ 118 5
= 23611 18
= 12697 118
= 12696 117
imp 23613 23614
= 15414 8
= 15413 5
imp 23616 23617
all 23618
spec 40 118 2325
spec 23619 17 23620
spec 23615 5 23621
+ 12696 17
= 23623 1
+ 1 13853
+ 138 5
= 1 23626
= 23626 1
+ 12638 5
= 23629 1
+ 5 8126
spec 32 117 18199
+ 17 12696
= 23633 25
refl 18181
law 23635
subst 23634 118 8126 23143 23636
+ 12638 1
+ 17 133
= 23638 23639
spec 17867 117 17868
spec 23640 1 23641
subst 23630 18181 23631 23637 23642
subst 23630 23631 23625 23632 23643
= 23626 13
refl 164
law 23646
subst 23645 140 13853 14173 23647
subst 23628 23548 23625 23644 23648
subst 23627 164 23625 23649 23647
+ 8126 5
+ 23074 17
= 23652 1
+ 1 140
+ 5 138
= 23655 8
refl 23654
law 23657
subst 23656 140 13853 14173 23658
+ 23074 1
= 23660 12679
spec 22 117 17908
spec 23661 5 23662
subst 23653 23654 23625 23659 23663
= 23623 42
refl 23611
law 23666
subst 23665 118 8126 23143 23667
subst 23624 23651 23625 23664 23668
subst 23624 23625 164 23650 23669
subst 23624 164 18 2325 23670
mp 23612 23622 23671
mp 119 23610 23672
intro 23673
mp 137 2325 23674
intro 23675
gen 23676
mp 167 2325 23677
intro 23678
dne 23679
intro 23680
gen 23681
gen 23682
gen 23683
mp 172 23609 23684
intro 23685
= 8738 151
imp 23687 89
all 23688
imp 23689 89
= 8750 1239
imp 23691 89
all 23692
imp 23693 89
+ 8361 1003
+ 1239 23695
= 23696 151
spec 23692 23695 2325
+ 1292 64
+ 1782 23699
= 23700 1189
= 1 17758
refl 610
law 23703
subst 23702 610 132 2325 23704
subst 9837 132 610 23705 10358
* 17758 5
+ 1292 23707
+ 1782 23708
* 17758 1
= 23709 23710
= 1 12696
refl 118
law 23713
subst 23712 118 17 2325 23714
subst 286 17 118 23715 10739
= 23709 1
+ 8361 928
+ 7952 23718
+ 64 23719
* 610 118
* 17758 12696
= 1 23722
= 23722 1
+ 5 374
* 23725 8126
+ 17 643
* 23727 23074
= 23728 1
+ 64 8361
+ 7952 928
+ 23730 23731
+ 12026 1292
+ 1068 11849
+ 23733 23734
= 23735 1
+ 8361 23731
+ 64 23737
+ 1292 23734
+ 12026 23739
= 23740 18570
+ 1292 11985
+ 1068 8652
= 23742 23743
spec 20799 7952 20800
spec 23744 928 23745
refl 23738
law 23747
subst 23741 23737 23719 23746 23748
+ 23733 1
= 23750 23164
spec 18676 8361 18677
spec 23751 23731 23752
subst 23736 23738 23720 23749 23753
* 5 8126
* 374 8126
+ 23755 23756
* 17 23074
* 643 23074
+ 23758 23759
= 23760 1
+ 23730 23756
+ 23733 23759
= 23763 23750
= 23759 1
+ 970 1239
+ 1308 1782
= 23767 1
+ 7952 1239
+ 1068 1782
= 23770 11985
spec 11901 117 11902
refl 23769
law 23773
subst 23771 1239 928 23772 23774
+ 1 1782
= 23767 23776
refl 23766
law 23778
subst 23777 970 7952 11917 23779
subst 23768 23769 23731 23775 23780
* 650 8
+ 1818 1820
= 23782 23783
all 23784
spec 74 374 2325
spec 23785 1 23786
spec 8116 117 23787
subst 23765 23766 23731 23781 23788
refl 23762
law 23790
subst 23764 23756 23731 23789 23791
+ 1 23759
= 23760 23793
= 23758 1
+ 59 8361
+ 69 1292
= 23797 8653
refl 23796
law 23799
subst 23798 59 64 10997 23800
spec 8441 1 8442
spec 72 117 23802
subst 23795 23796 23730 23801 23803
refl 23757
law 23805
subst 23794 23755 23730 23804 23806
subst 23761 23762 23732 23792 23807
* 23727 1
+ 70 1310
= 23809 23810
* 140 1
+ 292 59
= 23812 23813
all 23814
spec 80 5 2325
spec 23815 374 23816
spec 23811 8126 23817
subst 23729 23757 23732 23808 23818
subst 23729 23732 23720 23754 23819
* 23725 118
* 23727 12696
= 23822 23809
refl 23821
law 23824
subst 23823 118 8126 23143 23825
* 1 12696
= 23722 23827
spec 13957 5 13958
refl 23721
law 23830
subst 23828 610 23725 23829 23831
subst 23724 23821 23726 23826 23832
subst 23724 23726 23720 23820 23833
subst 23723 23721 23720 23834 23831
+ 7952 8361
+ 64 23836
+ 928 23837
+ 1068 1292
+ 12026 23839
+ 11849 23840
= 23841 1
+ 928 23836
+ 64 23843
+ 11849 23839
+ 12026 23845
= 23846 18570
= 23845 1
+ 928 8361
+ 7952 23849
+ 11849 1292
+ 1068 23851
= 23852 11985
+ 11849 1
+ 1 11849
= 23854 23855
spec 15 928 2325
spec 23856 8361 23857
refl 23850
law 23859
subst 23853 23849 23718 23858 23860
+ 11849 11985
+ 1068 23854
= 23862 23863
+ 14336 8
+ 14336 1
+ 5 23866
= 23865 23867
all 23868
spec 34 928 2325
spec 23869 7952 23870
spec 23864 8361 23871
subst 23848 23850 23719 23861 23872
refl 23844
law 23874
subst 23847 23843 23719 23873 23875
+ 11849 18570
+ 12026 23854
= 23877 23878
spec 23869 64 23870
spec 23879 23836 23880
subst 23842 23844 23720 23876 23881
* 610 1
+ 8361 23883
+ 928 23884
+ 11849 23708
= 23886 23854
= 23708 1
+ 64 7952
+ 8361 23889
+ 12026 1068
+ 1292 23891
= 23892 1
+ 8361 7952
+ 64 23894
+ 1292 1068
+ 12026 23896
= 23897 18570
spec 8654 7952 8655
refl 23895
law 23900
subst 23898 23894 23836 23899 23901
spec 23165 7952 23166
subst 23893 23895 23837 23902 23903
= 23708 8652
= 23707 1
* 23725 1
* 23727 5
= 23908 1
+ 59 970
+ 69 1308
= 23911 1
+ 64 970
+ 12026 1308
= 23914 18570
refl 23913
law 23916
subst 23915 970 7952 11917 23917
= 23911 18406
refl 23910
law 23920
subst 23919 59 64 10997 23921
subst 23912 23913 23889 23918 23922
spec 23811 1 23817
subst 23909 23910 23889 23923 23924
= 23707 64
refl 23883
law 23927
subst 23926 610 23725 23829 23928
subst 23906 23907 23889 23925 23929
refl 23884
law 23931
subst 23905 23883 23889 23930 23932
subst 23888 23890 23837 23904 23933
refl 23885
law 23935
subst 23887 23884 23837 23934 23936
+ 1 23708
= 23709 23938
+ 1239 23884
refl 23940
law 23941
subst 23939 1239 928 23772 23942
subst 23717 23885 23838 23937 23943
subst 23717 23838 23720 23882 23944
subst 23717 23720 23721 23835 23945
subst 23711 118 17 23716 23946
subst 23701 610 132 23706 23947
mp 23697 23698 23948
intro 23949
mp 23694 2325 23950
intro 23951
gen 23952
mp 121 2325 23953
intro 23954
dne 23955
mp 23690 2325 23956
intro 23957
gen 23958
mp 136 2325 23959
intro 23960
dne 23961
intro 23962
intro 23963
gen 23964
gen 23965
gen 23966
gen 23967
mp 163 23686 23968
intro 23969
+ 12635 1
= 23971 138
imp 23972 89
all 23973
imp 23974 89
+ 1242 1
= 23976 12635
imp 23977 89
all 23978
imp 23979 89
+ 12635 8
= 23981 138
spec 23978 8 2325
+ 1242 18
= 23984 8126
+ 17758 1
= 23984 23986
= 23984 1
+ 5 12671
+ 1 23989
+ 610 118
+ 17758 12696
= 1 23992
= 23992 1
+ 23725 8126
+ 23727 23074
= 23996 1
+ 1 12671
+ 5 23998
spec 32 12671 18199
+ 374 8126
+ 5 24001
+ 643 23074
+ 17 24003
= 24004 25
= 24003 1
+ 1 12635
+ 5 1242
= 24008 8
spec 13957 117 13958
refl 24007
law 24011
subst 24009 12635 12671 24010 24012
+ 650 8
+ 5 13132
= 24014 24015
all 24016
spec 34 374 2325
spec 24017 1 24018
spec 12658 117 24019
subst 24006 24007 23998 24013 24020
refl 24002
law 24022
subst 24005 24001 23998 24021 24023
+ 23727 1
+ 17 10222
= 24025 24026
spec 17867 374 17868
spec 24027 8126 24028
subst 23997 24002 23999 24024 24029
subst 23997 23999 23990 24000 24030
+ 23725 118
+ 23727 12696
= 24033 24025
refl 24032
law 24035
subst 24034 118 8126 23143 24036
+ 1 12696
= 23992 24038
refl 23991
law 24040
subst 24039 610 23725 23829 24041
subst 23994 24032 23995 24037 24042
subst 23994 23995 23990 24031 24043
subst 23993 23991 23990 24044 24041
+ 12671 13
+ 132 643
+ 24047 17917
= 24048 1
+ 1 23725
+ 117 24050
+ 5 23727
+ 132 24052
= 24053 1
+ 117 23725
+ 1 24055
+ 132 23727
+ 5 24057
= 24058 8
+ 132 25
= 24060 23639
spec 18334 5 18335
spec 24061 374 24062
refl 24056
law 24064
subst 24059 24055 23989 24063 24065
spec 12680 23725 18342
subst 24054 24056 23990 24066 24067
+ 374 13
+ 117 24069
+ 643 17917
+ 132 24071
= 24072 133
= 24071 1
+ 1 610
+ 5 17758
= 24076 8
refl 24075
law 24078
subst 24077 610 23725 23829 24079
spec 12658 5 24019
subst 24074 24075 24050 24080 24081
refl 24070
law 24083
subst 24073 24069 24050 24082 24084
+ 24047 1
+ 132 10222
= 24086 24087
+ 610 1
= 24089 18331
all 24090
spec 23 117 2325
spec 24091 374 24092
spec 24088 13 24093
subst 24049 24070 24051 24085 24094
subst 24049 24051 23990 24068 24095
+ 12671 8
+ 24047 18
= 24098 24086
refl 24097
law 24100
subst 24099 8 13 18141 24101
+ 1 18
= 23984 24103
refl 23981
law 24105
subst 24104 12635 12671 24010 24106
subst 23988 24097 24046 24102 24107
subst 23988 24046 23990 24096 24108
subst 23988 23990 23991 24045 24109
subst 23987 118 17 23716 24110
subst 23985 610 132 23706 24111
mp 23982 23983 24112
intro 24113
mp 23980 2325 24114
intro 24115
gen 24116
mp 121 2325 24117
intro 24118
dne 24119
mp 23975 2325 24120
intro 24121
gen 24122
mp 136 2325 24123
intro 24124
dne 24125
intro 24126
intro 24127
gen 24128
gen 24129
gen 24130
gen 24131
mp 150 23970 24132
intro 24133
= 12678 17
spec 8975 8 2325
+ 374 18
= 24137 1
= 24137 13
= 1 15413
subst 24140 12696 117 2325 15547
subst 5199 117 12696 24141 5727
+ 1 23074
+ 15413 5
= 1 24144
= 24144 1
+ 15718 5
= 24147 1
+ 5 8823
spec 32 132 18199
+ 17 610
= 24151 25
spec 8088 1 8089
refl 12679
law 24154
subst 24152 133 8823 24153 24155
+ 15718 1
+ 17 8086
= 24157 24158
spec 17867 132 17868
spec 24159 1 24160
subst 24148 12679 24149 24156 24161
subst 24148 24149 24143 24150 24162
= 24144 13
spec 8088 5 8089
refl 12697
law 24166
subst 24164 12696 23074 24165 24167
subst 24146 23660 24143 24163 24168
subst 24145 12697 24143 24169 24167
+ 132 13
+ 374 17917
= 24172 1
+ 5 15413
= 24174 8
refl 24038
law 24176
subst 24175 12696 23074 24165 24177
spec 12659 1 12660
spec 18333 5 24179
subst 24173 24038 24143 24178 24180
= 24137 8086
refl 12678
law 24183
subst 24182 8 13 18141 24184
subst 24138 24171 24143 24181 24185
subst 24138 24143 12697 24170 24186
subst 24139 12696 117 24142 24187
subst 24138 118 17 23716 24188
mp 24135 24136 24189
intro 24190
mp 8977 2325 24191
intro 24192
gen 24193
mp 121 2325 24194
intro 24195
dne 24196
mp 17438 2325 24197
intro 24198
gen 24199
mp 121 2325 24200
intro 24201
dne 24202
intro 24203
intro 24204
gen 24205
gen 24206
gen 24207
mp 131 24134 24208
intro 24209
= 11019 1
spec 111 0 2325
= 8133 1
subst 24213 5 1 2325 20385
mp 24211 24212 24214
intro 24215
intro 24216
gen 24217
gen 24218
mp 116 24210 24219
intro 24220
= 8657 198
spec 105 51 2325
= 1 6
subst 24224 198 236 11033 23456
subst 11016 236 198 24225 11013
mp 24222 24223 24226
intro 24227
gen 24228
mp 108 24221 24229
intro 24230
spec 100 1 2325
mp 3 24232 9919
intro 24233
gen 24234
mp 103 24231 24235
intro 24236
= 11017 1
spec 95 0 2325
mp 24238 24239 11023
intro 24240
gen 24241
mp 98 24237 24242
intro 24243
spec 90 51 2325
mp 53 24245 18009
intro 24246
gen 24247
mp 93 24244 24248
intro 24249
* 69 198
* 17 226
= 24251 24252
imp 84 24253
all 24254
* 59 0
* 5 10918
= 24256 24257
ind 84
* 69 0
= 24260 1
= 7881 70
refl 10919
law 24263
subst 24262 0 10918 10925 24264
= 1 7881
mul0 5
law 24267
subst 24266 10919 0 24268 24264
subst 5975 10919 24257 24265 24269
mul0 59
law 24271
subst 24261 0 24257 24270 24272
mp 24258 24259 24273
* 492 6
= 24275 1
+ 82 69
* 492 5
+ 24278 492
= 24279 1
+ 83 69
+ 21019 492
= 24282 1
* 17 10975
* 117 10976
= 24285 292
mulS 5 1
law 24287
subst 10980 226 10975 24288 11035
refl 24284
law 24290
subst 24286 10975 226 24289 24291
= 1 24285
* 117 271
+ 21019 292
= 24294 24295
spec 5254 59 5255
spec 24296 5 24297
subst 24293 24284 24281 24298 24291
subst 24283 24284 24252 24292 24299
= 24279 20174
refl 24277
law 24302
subst 24301 82 83 2325 24303
subst 24280 24281 24252 24300 24304
mulS 69 1
law 24306
subst 24276 24277 24252 24305 24307
intro 24308
gen 24309
mp 24255 24274 24310
gen 24311
gen 24312
mp 87 24250 24313
intro 24314
+ 117 17
* 24316 5
= 24317 1
* 1 18
* 5 24316
= 24320 1
+ 8382 64
+ 8361 12026
= 24323 1
+ 70 64
+ 153 12026
= 24326 13576
spec 66 1 2325
spec 65 5 24328
refl 24325
law 24330
subst 24327 64 59 24329 24331
= 24323 23119
spec 65 17 24328
refl 24322
law 24335
subst 24333 8382 70 24334 24336
subst 24324 24325 77 24332 24337
* 5 118
+ 8361 59
= 24339 24340
spec 73 17 18001
spec 24341 5 24342
subst 24321 24322 77 24338 24343
* 24316 1
* 1 24316
= 24345 24346
spec 66 18 2325
spec 24347 1 24348
subst 24318 24319 77 24344 24349
gen 24350
gen 24351
gen 24352
mp 81 24315 24353
intro 24354
* 17 23243
+ 69 225
= 24356 24357
imp 72 24358
all 24359
* 5 11017
+ 59 10919
= 24361 24362
ind 72
* 17 11019
= 24365 1
= 69 1
+ 59 0
+ 69 0
= 24369 271
refl 24368
law 24371
subst 24370 0 10919 24269 24372
= 1 24369
add0 59
law 24375
subst 24374 24368 59 24376 24372
subst 24367 24368 24362 24373 24377
= 24365 70
refl 24361
law 24380
subst 24379 11017 1 11023 24381
subst 24366 59 24362 24378 24382
mp 24363 24364 24383
* 117 23258
= 24385 1
* 17 9
* 117 23256
= 24388 1
+ 68 17
* 117 18
+ 24391 117
= 24392 1
+ 71 17
+ 492 153
+ 24395 117
= 24396 1
+ 70 17
+ 69 24398
+ 153 117
+ 492 24400
= 24401 1030
mulS 17 1
law 24403
subst 22972 225 24398 24404 22974
refl 24399
law 24406
subst 24402 24398 225 24405 24407
+ 24395 1
+ 492 13576
= 24409 24410
+ 9981 1
+ 1522 8
= 24412 24413
all 24414
spec 23 69 2325
spec 24415 70 24416
spec 24411 17 24417
subst 24397 24399 24357 24408 24418
= 24392 8126
refl 24390
law 24421
subst 24420 68 71 2325 24422
subst 24393 24394 24357 24419 24423
mulS 17 8
law 24425
subst 24389 24390 24357 24424 24426
= 24385 292
refl 24356
law 24429
subst 24428 23243 9 23261 24430
subst 24386 24387 24357 24427 24431
intro 24432
gen 24433
mp 24360 24384 24434
gen 24435
gen 24436
mp 75 24355 24437
intro 24438
= 226 21868
imp 65 24440
all 24441
= 10918 48
ind 65
= 10919 1
= 1 9922
spec 49 1 2325
refl 48
law 24448
subst 24446 48 0 24447 24449
subst 24445 0 48 24450 10922
mp 24443 24444 24451
* 6 17
= 1 24453
spec 62 1 2325
spec 61 5 24455
refl 21868
law 24457
subst 24454 21868 10978 24456 24458
subst 11039 59 64 2325 11041
subst 10977 10978 21868 24459 24460
subst 10981 10975 21868 24461 24288
intro 24462
gen 24463
mp 24442 24452 24464
gen 24465
mp 67 24439 24466
intro 24467
* 6 198
+ 226 198
= 24469 24470
imp 61 24471
all 24472
+ 10918 0
= 22777 24474
ind 61
= 22781 1
+ 10919 0
= 1 24478
add0 10918
law 24480
refl 24474
law 24482
subst 24479 24474 10918 24481 24483
subst 5975 10918 24474 24484 10925
subst 24477 0 24474 24485 22785
mp 24475 24476 24486
* 173 6
= 24488 1
+ 10252 173
= 24490 1
+ 60 6
+ 69 5
+ 24493 173
= 24494 1
+ 60 5
s 24496
+ 24493 17
s 24498
= 24499 1
+ 10975 1
s 24501
+ 10976 5
s 24503
= 24504 1
+ 10975 198
+ 10976 6
= 24507 23481
refl 24506
law 24509
subst 24508 10975 226 24289 24510
= 1 24507
addS 10975 1
law 24513
subst 24512 24506 24502 24514 24510
subst 24505 24506 24470 24511 24515
= 24499 198
+ 24493 1
+ 271 5
= 24518 24519
+ 580 1
+ 1030 5
= 24521 24522
all 24523
spec 29 59 2325
spec 24524 1 24525
spec 24520 5 24526
refl 24497
law 24528
subst 24517 24496 24501 24527 24529
subst 24500 24502 24470 24516 24530
addS 60 5
law 24532
subst 24495 24497 24470 24531 24533
= 24490 23485
subst 24535 58 60 2325 22902
subst 24491 24492 24470 24534 24536
mulS 6 1
law 24538
subst 24489 22900 24470 24537 24539
intro 24540
gen 24541
mp 24473 24487 24542
gen 24543
mp 63 24468 24544
intro 24545
* 51 198
= 24547 198
imp 56 24548
all 24549
* 51 0
= 24551 0
ind 56
mul0 51
law 24554
mp 24552 24553 24555
* 51 6
= 24557 1
+ 55 51
+ 340 51
= 24560 1
+ 55 0
s 24562
+ 340 0
s 24564
= 24565 1
s 55
= 341 198
refl 24567
law 24569
subst 24568 55 1 2325 24570
= 24565 198
add0 55
law 24573
refl 24563
law 24575
subst 24572 24562 55 24574 24576
subst 24566 24567 198 24571 24577
addS 55 0
law 24579
subst 24561 24563 198 24578 24580
mulS 51 1
law 24582
subst 24558 24559 198 24581 24583
intro 24584
gen 24585
mp 24550 24556 24586
mp 57 24546 24587
intro 24588
= 8420 1
+ 10918 1
+ 10919 5
= 24592 1
= 24592 13
refl 24591
law 24595
subst 24594 10918 0 10922 24596
subst 24593 2 1 9919 24597
mulS 1 0
law 24599
subst 24590 24591 1 24598 24600
gen 24601
mp 54 24589 24602
intro 24603
* 0 198
= 24605 0
imp 49 24606
all 24607
* 0 0
= 24609 0
ind 49
mul0 0
law 24612
mp 24610 24611 24613
* 0 6
= 24615 1
+ 48 0
+ 9922 0
= 24618 1
add0 48
law 24620
subst 24619 48 0 2325 24621
mulS 0 1
law 24623
subst 24616 24617 0 24622 24624
intro 24625
gen 24626
mp 24608 24614 24627
mp 50 24604 24628
intro 24629
= 118 25
imp 24631 10729
= 133 8
imp 24633 10000
all 24634
spec 40 17 2325
spec 24635 5 24636
spec 24632 1 24637
= 140 1
= 13853 1
spec 14 5 11012
subst 24640 13 8 24641 2325
subst 24639 42 8 24642 13888
mp 36 24638 24643
intro 24644
gen 24645
gen 24646
gen 24647
mp 47 24630 24648
intro 24649
+ 17 198
= 24651 23243
imp 24652 37
imp 38 24653
all 24654
= 11019 11017
imp 24656 109
ind 38
subst 24213 11017 1 11023 2325
subst 1538 11019 1 24659 23497
intro 24660
mp 24657 24658 24661
= 23533 9
inj 25 8
law 24664
+ 117 6
= 24666 1
subst 24667 23243 9 23261 2325
= 1 24666
addS 17 1
law 24670
refl 24651
law 24672
subst 24669 24651 23533 24671 24673
subst 23536 24651 9 24668 24674
mp 24663 24665 24675
mp 36 2325 24676
intro 24677
intro 24678
gen 24679
mp 24655 24662 24680
gen 24681
gen 24682
mp 41 24650 24683
intro 24684
+ 117 18
= 24686 1
+ 24316 5
= 24688 1
+ 17917 1
+ 17 117
+ 24691 1
= 24692 18597
spec 17867 17 17868
spec 24693 1 24694
= 24688 13
spec 8127 5 8128
refl 19
law 24698
subst 24696 18 17917 24697 24699
subst 24689 24690 31 24695 24700
= 1 24688
+ 24316 1
= 24703 18596
spec 12699 5 12700
spec 24704 1 24705
subst 24702 19 20 24706 24699
subst 24687 19 31 24701 24707
gen 24708
gen 24709
gen 24710
mp 35 24685 24711
intro 24712
+ 17 13
+ 140 17
= 1 24715
spec 12699 1 12700
spec 17866 5 24717
refl 26
law 24719
subst 24716 26 24714 24718 24720
= 24686 118
refl 20
law 24723
subst 24722 8 13 18141 24724
subst 24687 24714 26 24721 24725
subst 24689 20 26 24726 24706
gen 24727
gen 24728
gen 24729
mp 30 24713 24730
intro 24731
+ 18 198
+ 17 23243
= 24733 24734
imp 21 24735
all 24736
+ 8 0
+ 5 11017
= 24738 24739
ind 21
+ 18 0
= 24742 1
= 18 25
= 1 11019
refl 11017
law 24746
subst 24745 11017 1 11023 24747
refl 8
law 24749
subst 24744 1 11017 24748 24750
add0 8
law 24752
subst 24743 8 24739 24751 24753
mp 24740 24741 24754
+ 24316 6
= 24756 1
s 19
s 24688
= 24759 1
s 20
s 24686
= 24762 1
+ 17 9
+ 117 23256
= 24765 118
refl 24764
law 24767
subst 24766 9 23243 23264 24768
= 1 24765
addS 17 8
law 24771
subst 24770 24764 24761 24772 24768
subst 24763 24764 24734 24769 24773
= 24759 198
refl 24758
law 24776
subst 24775 19 20 2325 24777
subst 24760 24761 24734 24774 24778
addS 18 1
law 24780
subst 24757 24758 24734 24779 24781
intro 24782
gen 24783
mp 24737 24755 24784
gen 24785
gen 24786
mp 24 24732 24787
intro 24788
= 23243 20356
imp 14 24790
all 24791
= 11017 2
ind 14
+ 0 5
= 1 24795
refl 2
law 24797
subst 24796 2 1 9919 24798
subst 24211 1 2 24799 11023
mp 24793 24794 24800
s 13
= 1 20359
spec 11 1 2325
spec 10 5 24804
subst 24803 20356 24802 24805 20406
= 23256 198
refl 9
law 24808
subst 24807 8 13 2325 24809
subst 23257 24802 20356 24806 24810
subst 23493 9 20356 24811 23261
intro 24812
gen 24813
mp 24792 24801 24814
gen 24815
mp 16 24789 24816
intro 24817
+ 6 198
s 23243
= 24819 24820
imp 10 24821
all 24822
+ 198 0
= 24824 11018
ind 10
+ 6 0
= 24827 1
subst 23434 1 11017 24748 23456
add0 198
law 24830
subst 24828 198 11018 24829 24831
mp 24825 24826 24832
+ 173 6
= 24834 1
s 7
s 20362
= 24837 1
s 9
s 23256
= 24840 198
refl 24839
law 24842
subst 24841 9 23243 23264 24843
= 24837 198
refl 24836
law 24846
subst 24845 7 9 2325 24847
subst 24838 24839 24820 24844 24848
addS 6 1
law 24850
subst 24835 24836 24820 24849 24851
intro 24852
gen 24853
mp 24823 24833 24854
gen 24855
mp 12 24818 24856
intro 24857
+ 0 198
= 24859 198
imp 3 24860
all 24861
+ 0 0
= 24863 0
ind 3
add0 0
law 24866
mp 24864 24865 24867
+ 0 6
= 24869 1
s 2
s 24795
= 24872 198
refl 24871
law 24874
subst 24873 2 1 2325 24875
addS 0 1
law 24877
subst 24870 24871 198 24876 24878
intro 24879
gen 24880
mp 24862 24868 24881
mp 4 24858 24882"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n3 * n7) = n6) → False)) → False)) → ((((∀ n7 : Nat, (((n3 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (n0 * n1)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (n0 * n1)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n4 * n4) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n0 * n1)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n0 * n1)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n5 * n5) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))) → False)) → False) → False)) → False) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = (n4 + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + ((n0 * n1) * n8)) = (n5 + ((n0 * n1) * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + ((n0 * n1) * n6)) = (n5 + ((n0 * n1) * n7))) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ (∀ n6 : Nat, (((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))))))) → (∃ n7 : Nat, ((n3 * n7) = n6))) ∧ ((∃ n7 : Nat, ((n3 * n7) = n6)) → (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = ((Nat.succ 0) + ((n0 * n1) * n9))))))))))) → ((((∃ n6 : Nat, (((Nat.succ n4) + n6) = (n0 * n1))) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (n0 * n1))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((n4 * n4) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))) → False)) → ((((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n0 * n1))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n0 * n1))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((n5 * n5) + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + ((n0 * n1) * n6)) = ((Nat.succ 0) + ((n0 * n1) * n7))))) → False)) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = (n4 + ((n0 * n1) * n9)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + ((n0 * n1) * n8)) = (n5 + ((n0 * n1) * n9)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + ((n0 * n1) * n6)) = (n5 + ((n0 * n1) * n7)))))))))))))))) :=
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
