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
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
* 6 2
v n5
= 82 83
imp 84 10
all 85
imp 86 10
= 82 4
imp 88 10
all 89
imp 90 10
z
s 92
= 2 93
imp 91 94
imp 87 95
all 96
+ 93 2
* 93 6
s 99
= 98 100
imp 101 10
all 102
imp 103 10
* 2 100
+ 105 92
= 14 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 104 111
imp 112 10
= 25 40
imp 114 10
all 115
imp 116 10
v n9
= 82 118
imp 119 10
all 120
imp 121 10
= 82 0
imp 123 10
all 124
imp 125 10
imp 126 94
imp 122 127
all 128
s 31
+ 130 2
s 24
* 132 0
s 133
= 131 134
imp 135 10
all 136
imp 137 10
* 2 134
+ 139 31
= 4 140
imp 141 10
all 142
imp 143 10
imp 144 10
imp 138 145
imp 146 10
imp 129 147
imp 129 10
= 32 134
imp 150 10
all 151
imp 152 10
+ 139 6
= 4 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 153 159
imp 160 10
imp 149 161
imp 162 10
imp 148 163
imp 164 10
imp 64 165
imp 117 166
all 167
all 168
+ 5 2
s 26
* 171 6
s 172
= 170 173
imp 174 10
all 175
imp 176 10
* 2 173
+ 178 4
= 14 179
imp 180 10
all 181
imp 182 10
imp 183 10
imp 177 184
imp 185 10
imp 186 10
imp 169 187
imp 188 10
imp 189 10
imp 113 190
imp 191 10
imp 192 10
all 193
imp 194 10
imp 195 10
all 196
imp 197 10
s 93
+ 199 2
= 200 100
imp 201 10
all 202
imp 203 10
+ 105 93
= 14 205
imp 206 10
all 207
imp 208 10
imp 209 10
imp 204 210
imp 211 10
* 6 33
s 213
+ 214 2
= 215 134
imp 216 10
all 217
imp 218 10
+ 139 213
= 4 220
imp 221 10
all 222
imp 223 10
imp 224 10
imp 219 225
imp 226 10
imp 64 227
imp 30 228
all 229
all 230
imp 23 10
imp 231 232
imp 233 10
imp 234 10
imp 212 235
imp 236 10
imp 237 10
all 238
imp 239 10
imp 240 10
all 241
imp 242 10
* 83 6
+ 14 244
* 83 2
+ 93 246
= 245 247
imp 248 10
all 249
imp 250 10
imp 251 10
all 252
imp 253 10
imp 243 254
imp 198 255
imp 97 256
all 257
all 258
all 259
all 260
* 40 6
+ 4 262
* 40 2
+ 93 264
= 263 265
imp 266 10
all 267
imp 268 10
imp 269 10
all 270
imp 271 10
= 25 118
imp 273 10
all 274
imp 275 10
v n10
* 6 277
s 278
+ 279 2
= 280 134
imp 281 10
all 282
imp 283 10
+ 139 278
= 4 285
imp 286 10
all 287
imp 288 10
imp 289 10
imp 284 290
imp 291 10
imp 64 292
imp 276 293
all 294
all 295
s 83
+ 297 2
s 33
* 299 6
s 300
= 298 301
imp 302 10
all 303
imp 304 10
* 2 301
+ 306 83
= 14 307
imp 308 10
all 309
imp 310 10
imp 311 10
imp 305 312
imp 313 10
imp 314 10
imp 296 315
imp 316 10
imp 317 10
imp 212 318
imp 319 10
imp 320 10
all 321
imp 322 10
imp 323 10
all 324
imp 325 10
imp 117 293
all 327
all 328
imp 329 187
imp 330 10
imp 331 10
imp 212 332
imp 333 10
imp 334 10
all 335
imp 336 10
imp 337 10
all 338
imp 339 10
+ 40 118
= 25 341
imp 342 10
all 343
imp 344 10
imp 345 293
all 346
all 347
+ 26 33
s 349
* 350 6
s 351
= 3 352
imp 353 10
all 354
imp 355 10
* 2 352
+ 357 0
= 14 358
imp 359 10
all 360
imp 361 10
imp 362 10
imp 356 363
imp 364 10
imp 365 10
imp 348 366
imp 367 10
imp 368 10
imp 212 369
imp 370 10
imp 371 10
all 372
imp 373 10
imp 374 10
all 375
imp 376 10
+ 14 262
+ 0 264
= 378 379
imp 380 10
all 381
imp 382 10
imp 383 10
all 384
imp 385 10
imp 377 386
imp 340 387
imp 326 388
imp 272 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
* 33 6
+ 0 398
* 33 2
+ 93 400
= 399 401
imp 402 10
all 403
imp 404 10
imp 405 10
all 406
imp 407 10
* 6 118
s 409
+ 410 2
= 411 134
imp 412 10
all 413
imp 414 10
+ 139 409
= 4 416
imp 417 10
all 418
imp 419 10
imp 420 10
imp 415 421
imp 422 10
imp 64 423
imp 117 424
all 425
all 426
imp 427 187
imp 428 10
imp 429 10
imp 212 430
imp 431 10
imp 432 10
all 433
imp 434 10
imp 435 10
all 436
imp 437 10
= 25 33
imp 439 10
all 440
imp 441 10
imp 442 424
all 443
all 444
* 297 6
s 446
= 3 447
imp 448 10
all 449
imp 450 10
* 2 447
+ 452 0
= 14 453
imp 454 10
all 455
imp 456 10
imp 457 10
imp 451 458
imp 459 10
imp 460 10
imp 445 461
imp 462 10
imp 463 10
imp 212 464
imp 465 10
imp 466 10
all 467
imp 468 10
imp 469 10
all 470
imp 471 10
* 26 277
+ 118 473
= 25 474
imp 475 10
all 476
imp 477 10
v n11
* 6 479
s 480
+ 481 2
= 482 134
imp 483 10
all 484
imp 485 10
+ 139 480
= 4 487
imp 488 10
all 489
imp 490 10
imp 491 10
imp 486 492
imp 493 10
imp 64 494
imp 478 495
all 496
all 497
* 4 40
+ 33 499
s 500
* 501 6
s 502
= 3 503
imp 504 10
all 505
imp 506 10
* 2 503
+ 508 0
= 14 509
imp 510 10
all 511
imp 512 10
imp 513 10
imp 507 514
imp 515 10
imp 516 10
imp 498 517
imp 518 10
imp 519 10
imp 212 520
imp 521 10
imp 522 10
all 523
imp 524 10
imp 525 10
all 526
imp 527 10
* 118 6
+ 14 529
* 118 2
+ 4 531
= 530 532
imp 533 10
all 534
imp 535 10
imp 536 10
all 537
imp 538 10
imp 528 539
all 540
all 541
imp 472 542
imp 438 543
imp 408 544
all 545
all 546
all 547
all 548
all 549
all 550
= 82 40
imp 552 10
all 553
imp 554 10
imp 555 94
imp 122 556
all 557
v n12
= 25 559
imp 560 10
all 561
imp 562 10
v n13
= 82 564
imp 565 10
all 566
imp 567 10
imp 568 127
all 569
imp 570 147
imp 570 10
imp 572 161
imp 573 10
imp 571 574
imp 575 10
imp 64 576
imp 563 577
all 578
all 579
s 40
+ 581 2
s 277
* 583 6
s 584
= 582 585
imp 586 10
all 587
imp 588 10
* 2 585
+ 590 40
= 14 591
imp 592 10
all 593
imp 594 10
imp 595 10
imp 589 596
imp 597 10
imp 598 10
imp 580 599
imp 600 10
imp 601 10
imp 113 602
imp 603 10
imp 604 10
all 605
imp 606 10
imp 607 10
all 608
imp 609 10
= 83 92
= 0 4
imp 611 612
= 98 26
imp 614 10
all 615
imp 616 10
= 170 26
imp 618 10
all 619
imp 620 10
* 26 2
+ 622 4
= 623 83
imp 624 10
all 625
imp 626 10
imp 627 10
imp 621 628
imp 629 10
imp 617 630
imp 631 10
imp 613 632
imp 633 10
= 25 277
imp 635 10
all 636
imp 637 10
imp 638 495
all 639
all 640
* 581 6
s 642
= 298 643
imp 644 10
all 645
imp 646 10
* 2 643
+ 648 83
= 14 649
imp 650 10
all 651
imp 652 10
imp 653 10
imp 647 654
imp 655 10
imp 656 10
imp 641 657
imp 658 10
imp 659 10
imp 212 660
imp 661 10
imp 662 10
all 663
imp 664 10
imp 665 10
all 666
imp 667 10
imp 276 495
all 669
all 670
= 170 301
imp 672 10
all 673
imp 674 10
+ 306 4
= 14 676
imp 677 10
all 678
imp 679 10
imp 680 10
imp 675 681
imp 682 10
imp 683 10
imp 671 684
imp 685 10
imp 686 10
imp 212 687
imp 688 10
imp 689 10
all 690
imp 691 10
imp 692 10
all 693
imp 694 10
imp 117 495
all 696
all 697
= 3 173
imp 699 10
all 700
imp 701 10
+ 178 0
= 14 703
imp 704 10
all 705
imp 706 10
imp 707 10
imp 702 708
imp 709 10
imp 710 10
imp 698 711
imp 712 10
imp 713 10
imp 212 714
imp 715 10
imp 716 10
all 717
imp 718 10
imp 719 10
all 720
imp 721 10
+ 0 529
+ 14 531
= 723 724
imp 725 10
all 726
imp 727 10
imp 728 10
all 729
imp 730 10
imp 722 731
imp 695 732
imp 668 733
imp 634 734
imp 610 735
imp 558 736
all 737
all 738
all 739
all 740
all 741
all 742
all 743
all 744
imp 745 10
imp 551 746
imp 747 10
imp 748 10
imp 397 749
imp 750 10
imp 751 10
imp 261 752
imp 753 10
imp 754 10
imp 81 755
imp 756 10
= 98 6
imp 758 10
all 759
imp 760 10
imp 254 10
imp 243 762
imp 763 10
imp 764 10
all 765
imp 766 10
imp 30 424
all 768
all 769
imp 770 232
imp 771 10
imp 772 10
imp 212 773
imp 774 10
imp 775 10
all 776
imp 777 10
imp 778 10
all 779
imp 780 10
+ 14 398
= 782 401
imp 783 10
all 784
imp 785 10
imp 786 10
all 787
imp 788 10
imp 789 10
imp 781 790
imp 791 10
imp 792 10
all 793
imp 794 10
* 14 2
= 796 6
imp 797 10
all 798
imp 799 10
imp 795 800
imp 800 795
imp 802 10
imp 801 803
imp 804 10
all 805
imp 806 10
imp 761 807
imp 808 10
imp 809 10
all 810
imp 811 10
imp 767 812
imp 761 813
all 814
all 815
all 816
= 98 14
imp 818 10
all 819
imp 820 10
imp 30 293
all 822
all 823
imp 824 232
imp 825 10
imp 826 10
imp 212 827
imp 828 10
imp 829 10
all 830
imp 831 10
imp 832 10
all 833
imp 834 10
= 378 265
imp 836 10
all 837
imp 838 10
imp 839 10
all 840
imp 841 10
imp 842 10
imp 835 843
imp 844 10
imp 845 10
all 846
imp 847 10
* 0 2
= 849 6
imp 850 10
all 851
imp 852 10
imp 848 853
imp 853 848
imp 855 10
imp 854 856
imp 857 10
all 858
imp 859 10
imp 821 860
imp 861 10
imp 781 843
imp 863 10
imp 864 10
all 865
imp 866 10
imp 867 800
imp 800 867
imp 869 10
imp 868 870
imp 871 10
all 872
imp 873 10
imp 761 874
imp 875 10
= 82 14
imp 877 10
all 878
imp 879 10
imp 880 94
imp 126 881
all 882
* 14 6
= 98 884
imp 885 10
all 886
imp 887 10
* 277 118
* 6 889
s 890
+ 891 2
= 892 134
imp 893 10
all 894
imp 895 10
+ 139 890
= 4 897
imp 898 10
all 899
imp 900 10
imp 901 10
imp 896 902
imp 903 10
imp 64 904
imp 30 905
all 906
all 907
imp 908 232
imp 909 10
imp 910 10
imp 212 911
imp 912 10
imp 913 10
all 914
imp 915 10
imp 916 10
all 917
imp 918 10
imp 919 843
imp 920 10
imp 921 10
all 922
imp 923 10
* 0 14
* 925 2
= 926 6
imp 927 10
all 928
imp 929 10
imp 924 930
imp 930 924
imp 932 10
imp 931 933
imp 934 10
all 935
imp 936 10
imp 888 937
imp 938 10
imp 883 939
imp 876 940
imp 862 941
all 942
all 943
all 944
all 945
all 946
* 6 40
s 948
+ 949 2
= 950 134
imp 951 10
all 952
imp 953 10
+ 139 948
= 4 955
imp 956 10
all 957
imp 958 10
imp 959 10
imp 954 960
imp 961 10
imp 64 962
imp 442 963
all 964
all 965
= 170 447
imp 967 10
all 968
imp 969 10
+ 452 4
= 14 971
imp 972 10
all 973
imp 974 10
imp 975 10
imp 970 976
imp 977 10
imp 978 10
imp 966 979
imp 980 10
imp 981 10
imp 212 982
imp 983 10
imp 984 10
all 985
imp 986 10
imp 987 10
all 988
imp 989 10
imp 243 790
imp 991 10
imp 992 10
all 993
imp 994 10
* 40 26
= 25 996
imp 997 10
all 998
imp 999 10
imp 1000 424
all 1001
all 1002
* 26 4
s 1004
* 1005 6
s 1006
= 3 1007
imp 1008 10
all 1009
imp 1010 10
* 2 1007
+ 1012 0
= 14 1013
imp 1014 10
all 1015
imp 1016 10
imp 1017 10
imp 1011 1018
imp 1019 10
imp 1020 10
imp 1003 1021
imp 1022 10
imp 1023 10
imp 212 1024
imp 1025 10
imp 1026 10
all 1027
imp 1028 10
imp 1029 10
all 1030
imp 1031 10
imp 1032 790
imp 1033 10
imp 1034 10
all 1035
imp 1036 10
imp 995 1037
imp 1037 995
imp 1039 10
imp 1038 1040
imp 1041 10
imp 990 1042
all 1043
all 1044
all 1045
all 1046
all 1047
= 200 6
imp 1049 10
all 1050
imp 1051 10
imp 94 10
= 2 6
imp 1053 1054
imp 880 1055
all 1056
imp 1057 10
imp 1052 1058
imp 1059 10
imp 966 461
imp 1061 10
imp 1062 10
imp 212 1063
imp 1064 10
imp 1065 10
all 1066
imp 1067 10
imp 1068 10
all 1069
imp 1070 10
+ 6 2
= 1072 4
imp 1073 10
all 1074
imp 1075 10
= 0 2
imp 835 1077
all 1078
imp 1079 10
imp 1076 1080
imp 1081 10
imp 1082 10
all 1083
imp 1084 10
imp 800 1085
imp 1071 1086
all 1087
all 1088
all 1089
imp 1060 1090
all 1091
= 200 83
imp 1093 10
all 1094
imp 1095 10
= 82 26
imp 1097 10
all 1098
imp 1099 10
= 2 83
imp 1053 1101
imp 1100 1102
all 1103
imp 1104 10
imp 1096 1105
imp 1106 10
= 25 581
imp 1108 10
all 1109
imp 1110 10
imp 1111 424
all 1112
all 1113
s 171
* 1115 6
s 1116
= 298 1117
imp 1118 10
all 1119
imp 1120 10
* 2 1117
+ 1122 83
= 14 1123
imp 1124 10
all 1125
imp 1126 10
imp 1127 10
imp 1121 1128
imp 1129 10
imp 1130 10
imp 1114 1131
imp 1132 10
imp 1133 10
imp 212 1134
imp 1135 10
imp 1136 10
all 1137
imp 1138 10
imp 1139 10
all 1140
imp 1141 10
= 2 14
imp 1143 10
imp 1144 880
imp 126 1145
imp 438 1146
imp 1142 1147
imp 1107 1148
all 1149
all 1150
all 1151
all 1152
all 1153
imp 445 979
imp 1155 10
imp 1156 10
imp 212 1157
imp 1158 10
imp 1159 10
all 1160
imp 1161 10
imp 1162 10
all 1163
imp 1164 10
= 0 82
= 246 6
imp 1167 10
all 1168
imp 1169 10
imp 1170 10
imp 1171 10
imp 1166 1172
imp 1173 10
imp 1174 10
imp 1165 1175
imp 1176 10
imp 1177 10
all 1178
imp 1179 10
imp 1180 10
all 1181
imp 1182 10
imp 1183 10
all 1184
imp 1185 10
imp 761 1186
all 1187
imp 1060 1188
all 1189
imp 1190 10
imp 1154 1191
imp 1192 10
imp 1193 10
imp 1092 1194
imp 1195 10
imp 1196 10
imp 1048 1197
imp 1198 10
imp 1199 10
imp 947 1200
imp 1201 10
imp 1202 10
imp 817 1203
imp 1204 10
= 98 0
imp 1206 10
all 1207
imp 1208 10
= 25 0
imp 1210 10
all 1211
imp 1212 10
= 32 0
imp 1214 10
all 1215
imp 1216 10
* 4 6
+ 925 1218
* 4 2
+ 93 1220
= 1219 1221
imp 1222 10
all 1223
imp 1224 10
imp 1225 10
all 1226
imp 1227 10
imp 1228 10
imp 1217 1229
imp 1230 10
imp 1231 10
imp 1213 1232
imp 1233 10
imp 1234 812
imp 1209 1235
all 1236
all 1237
all 1238
imp 1205 1239
imp 757 1240"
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
+ 51 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 184 0
imp 247 89
all 248
imp 249 89
* 183 127
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 142 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
v n6
= 59 266
imp 267 89
all 268
imp 269 89
= 59 127
imp 271 89
all 272
imp 273 89
= 1 51
imp 274 275
imp 270 276
all 277
s 6
+ 279 1
s 183
* 281 127
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 6
= 142 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 278 296
imp 278 89
= 7 283
imp 299 89
all 300
imp 301 89
+ 288 5
= 142 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 302 308
imp 309 89
imp 298 310
imp 311 89
imp 297 312
imp 313 89
imp 265 314
imp 250 315
all 316
all 317
imp 246 89
imp 318 319
imp 320 89
imp 321 89
imp 246 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
all 330
= 231 6
imp 332 89
all 333
imp 334 89
all 335
= 231 17
imp 337 89
all 338
imp 339 89
= 231 5
imp 341 89
all 342
imp 343 89
= 231 69
imp 345 89
all 346
imp 347 89
imp 344 348
imp 340 349
all 350
all 351
* 127 1
= 353 17
imp 354 89
all 355
imp 356 89
= 353 69
imp 358 89
all 359
imp 360 89
imp 357 361
all 362
all 363
all 364
imp 188 123
all 366
all 367
= 25 69
imp 369 89
all 370
imp 371 89
imp 344 372
all 373
all 374
= 8 127
imp 376 89
all 377
imp 378 89
= 59 17
imp 380 89
all 381
imp 382 89
imp 379 383
imp 344 384
all 385
imp 136 89
imp 386 387
imp 388 89
imp 389 89
imp 344 390
imp 391 89
imp 392 89
all 393
imp 394 89
all 395
all 396
s 127
= 7 398
imp 399 89
all 400
imp 401 89
* 398 1
+ 403 5
= 404 17
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 411 89
all 412
imp 413 89
all 414
all 415
* 252 1
+ 417 5
= 418 142
imp 419 89
all 420
imp 421 89
imp 422 89
imp 256 423
imp 424 89
imp 425 265
all 426
all 427
all 428
all 429
imp 265 89
all 431
imp 432 89
all 433
all 434
all 435
imp 344 212
all 437
* 5 5
* 5 439
s 440
= 58 441
imp 442 89
all 443
imp 444 89
imp 344 445
all 446
* 127 17
* 448 59
* 163 70
= 449 450
all 451
all 452
all 453
all 454
= 231 142
imp 456 89
all 457
imp 458 89
= 8 142
imp 460 89
all 461
imp 462 89
v n5
= 59 464
imp 465 89
all 466
imp 467 89
imp 463 468
imp 344 469
all 470
= 25 127
imp 472 89
all 473
imp 474 89
= 7 17
imp 476 89
all 477
imp 478 89
* 183 464
s 480
* 481 5
* 398 464
s 483
* 484 1
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 479 493
imp 475 494
imp 471 495
imp 459 496
all 497
all 498
all 499
all 500
s 70
* 5 502
+ 503 1
* 17 504
s 505
s 69
* 507 502
= 506 508
all 509
all 510
all 511
imp 219 274
imp 344 513
all 514
= 7 127
imp 516 89
all 517
imp 518 89
* 6 142
s 520
* 521 1
* 398 142
s 523
* 524 17
s 525
= 522 526
imp 527 89
all 528
imp 529 89
imp 519 530
all 531
imp 532 89
all 533
imp 534 89
imp 515 535
imp 340 536
all 537
all 538
s 403
+ 448 5
* 540 541
+ 17 542
* 1 541
+ 544 17
* 545 398
+ 546 5
= 543 547
all 548
all 549
all 550
all 551
= 184 524
imp 553 89
all 554
imp 555 89
* 1 524
+ 557 17
= 464 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 556 563
imp 564 89
* 524 1
= 566 5
imp 567 89
all 568
imp 569 89
+ 464 5
= 571 558
imp 572 89
all 573
imp 574 89
imp 575 89
imp 556 576
imp 577 89
imp 570 578
imp 565 579
all 580
all 581
all 582
all 583
all 584
= 231 127
imp 586 89
all 587
imp 588 89
= 59 142
imp 590 89
all 591
imp 592 89
imp 379 593
imp 344 594
all 595
= 5 558
imp 597 89
all 598
imp 599 89
imp 600 89
imp 556 601
imp 602 89
= 184 464
imp 604 89
all 605
imp 606 89
* 183 266
s 608
= 7 609
imp 610 89
all 611
imp 612 89
v n7
* 1 609
+ 615 5
= 614 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 613 621
imp 622 89
= 127 616
imp 624 89
all 625
imp 626 89
imp 627 89
imp 613 628
imp 629 89
imp 623 630
imp 607 631
all 632
all 633
imp 634 89
imp 603 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 379 640
imp 596 641
imp 589 642
all 643
all 644
all 645
all 646
imp 265 463
all 648
all 649
all 650
all 651
imp 215 479
all 653
all 654
s 142
+ 656 1
s 464
= 657 658
imp 659 89
all 660
imp 661 89
* 656 5
+ 663 127
= 664 464
* 656 1
+ 666 17
= 667 464
imp 668 219
imp 665 669
imp 662 670
all 671
all 672
all 673
all 674
all 675
all 676
= 184 398
imp 678 89
all 679
imp 680 89
+ 403 17
= 682 142
imp 683 89
all 684
imp 685 89
imp 686 89
imp 681 687
imp 688 89
= 404 142
imp 690 89
all 691
imp 692 89
imp 693 89
imp 402 694
imp 695 89
imp 696 119
imp 689 697
all 698
all 699
all 700
all 701
imp 265 425
all 703
all 704
all 705
all 706
= 7 524
imp 708 89
all 709
imp 710 89
+ 557 5
= 464 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 711 717
imp 718 89
imp 719 119
imp 565 720
all 721
all 722
all 723
all 724
all 725
= 143 5
imp 727 89
all 728
imp 729 89
* 183 142
s 731
= 7 732
imp 733 89
all 734
imp 735 89
* 1 732
+ 737 5
= 127 738
imp 739 89
all 740
imp 741 89
imp 742 89
imp 736 743
imp 744 89
imp 623 745
imp 607 746
all 747
all 748
imp 749 89
all 750
imp 751 89
imp 730 752
imp 386 753
imp 344 754
all 755
all 756
all 757
all 758
+ 398 1
s 663
= 760 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 127
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
= 184 266
imp 775 89
all 776
imp 777 89
* 183 614
s 779
= 7 780
imp 781 89
all 782
imp 783 89
v n8
* 1 780
+ 786 5
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
imp 794 265
imp 778 795
all 796
all 797
imp 798 89
imp 774 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
all 807
all 808
all 809
all 810
* 183 785
s 812
= 7 813
imp 814 89
all 815
imp 816 89
v n9
* 1 813
+ 819 5
= 818 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 817 825
imp 826 89
imp 827 623
imp 607 828
all 829
all 830
= 184 127
imp 832 89
all 833
imp 834 89
= 464 738
imp 836 89
all 837
imp 838 89
imp 839 89
imp 736 840
imp 841 89
imp 842 623
imp 835 843
imp 831 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
= 59 785
imp 853 89
all 854
imp 855 89
imp 856 276
all 857
imp 858 296
imp 858 89
imp 860 310
imp 861 89
imp 859 862
imp 863 89
imp 265 864
imp 778 865
all 866
all 867
imp 774 89
imp 868 869
imp 870 89
imp 871 89
imp 246 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 593 276
all 881
imp 882 89
s 266
= 184 884
imp 885 89
all 886
imp 887 89
imp 888 865
all 889
all 890
s 656
* 892 5
s 893
= 760 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 127
= 17 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
imp 907 89
imp 891 908
imp 909 89
imp 910 89
imp 246 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 883 919
imp 880 920
all 921
all 922
all 923
s 398
+ 925 1
= 926 894
imp 927 89
all 928
imp 929 89
+ 899 398
= 17 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 938 89
imp 891 939
imp 940 89
imp 941 89
imp 246 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 882 950
imp 880 951
all 952
all 953
all 954
imp 880 89
all 956
imp 957 89
all 958
all 959
= 59 614
imp 961 89
all 962
imp 963 89
imp 964 276
all 965
imp 966 296
imp 966 89
imp 968 310
imp 969 89
imp 967 970
imp 971 89
imp 265 972
imp 778 973
all 974
all 975
imp 976 869
imp 977 89
imp 978 89
imp 246 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
all 990
s 51
+ 992 1
= 993 233
imp 994 89
all 995
imp 996 89
+ 238 51
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
* 5 464
s 1006
+ 1007 1
= 1008 283
imp 1009 89
all 1010
imp 1011 89
+ 288 1006
= 142 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1012 1018
imp 1019 89
imp 265 1020
imp 250 1021
all 1022
all 1023
imp 1005 89
imp 1024 1025
imp 1026 89
imp 1027 89
imp 1005 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
all 1036
* 5 614
s 1038
+ 1039 1
= 1040 283
imp 1041 89
all 1042
imp 1043 89
+ 288 1038
= 142 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1044 1050
imp 1051 89
imp 265 1052
imp 778 1053
all 1054
all 1055
imp 1056 869
imp 1057 89
imp 1058 89
imp 1005 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 888 1053
all 1068
all 1069
* 127 464
s 1071
+ 1072 1
= 1073 894
imp 1074 89
all 1075
imp 1076 89
+ 899 1071
= 17 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1077 1083
imp 1084 89
imp 1085 89
imp 1070 1086
imp 1087 89
imp 1088 89
imp 1005 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1067 1097
all 1098
all 1099
all 1100
imp 1067 89
all 1102
imp 1103 89
all 1104
all 1105
imp 593 275
imp 468 1107
all 1108
= 184 785
imp 1110 89
all 1111
imp 1112 89
= 59 818
imp 1114 89
all 1115
imp 1116 89
imp 1117 276
all 1118
imp 1119 296
imp 1119 89
imp 1121 310
imp 1122 89
imp 1120 1123
imp 1124 89
imp 265 1125
imp 1113 1126
all 1127
all 1128
* 884 5
s 1130
= 657 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 142
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1129 1145
imp 1146 89
imp 1147 89
imp 246 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
* 464 5
+ 17 1157
* 464 1
+ 51 1159
= 1158 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1067 1167
imp 1156 1168
imp 1109 1169
all 1170
all 1171
all 1172
all 1173
* 785 5
+ 142 1175
* 785 1
+ 51 1177
= 1176 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
= 184 818
imp 1186 89
all 1187
imp 1188 89
v n10
* 5 1190
s 1191
+ 1192 1
= 1193 283
imp 1194 89
all 1195
imp 1196 89
+ 288 1191
= 142 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1197 1203
imp 1204 89
imp 265 1205
imp 1189 1206
all 1207
all 1208
+ 658 1
s 614
* 1211 5
s 1212
= 1210 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 464
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
imp 1226 89
imp 1209 1227
imp 1228 89
imp 1229 89
imp 1005 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1113 1206
all 1239
all 1240
imp 1241 1145
imp 1242 89
imp 1243 89
imp 1005 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
+ 785 818
= 184 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 1206
all 1258
all 1259
+ 266 614
s 1261
* 1262 5
s 1263
= 760 1264
imp 1265 89
all 1266
imp 1267 89
* 1 1264
+ 1269 127
= 17 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1268 1275
imp 1276 89
imp 1277 89
imp 1260 1278
imp 1279 89
imp 1280 89
imp 1005 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
+ 17 1175
+ 127 1177
= 1290 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1289 1298
imp 1252 1299
imp 1238 1300
imp 1185 1301
all 1302
all 1303
all 1304
all 1305
all 1306
all 1307
all 1308
* 614 5
+ 127 1310
* 614 1
+ 51 1312
= 1311 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
* 5 818
s 1321
+ 1322 1
= 1323 283
imp 1324 89
all 1325
imp 1326 89
+ 288 1321
= 142 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 265 1335
imp 1113 1336
all 1337
all 1338
imp 1339 1145
imp 1340 89
imp 1341 89
imp 1005 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
= 184 614
imp 1351 89
all 1352
imp 1353 89
imp 1354 1336
all 1355
all 1356
* 658 5
s 1358
= 760 1359
imp 1360 89
all 1361
imp 1362 89
* 1 1359
+ 1364 127
= 17 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1363 1370
imp 1371 89
imp 1372 89
imp 1357 1373
imp 1374 89
imp 1375 89
imp 1005 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
* 266 1190
+ 818 1385
= 184 1386
imp 1387 89
all 1388
imp 1389 89
v n11
* 5 1391
s 1392
+ 1393 1
= 1394 283
imp 1395 89
all 1396
imp 1397 89
+ 288 1392
= 142 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1398 1404
imp 1405 89
imp 265 1406
imp 1390 1407
all 1408
all 1409
* 142 785
+ 614 1411
s 1412
* 1413 5
s 1414
= 760 1415
imp 1416 89
all 1417
imp 1418 89
* 1 1415
+ 1420 127
= 17 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1419 1426
imp 1427 89
imp 1428 89
imp 1410 1429
imp 1430 89
imp 1431 89
imp 1005 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
* 818 5
+ 17 1441
* 818 1
+ 142 1443
= 1442 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1440 1451
all 1452
all 1453
imp 1384 1454
imp 1350 1455
imp 1320 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
imp 856 275
imp 1117 1464
all 1465
v n12
= 184 1467
imp 1468 89
all 1469
imp 1470 89
v n13
= 59 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 276
all 1477
imp 1478 296
imp 1478 89
imp 1480 310
imp 1481 89
imp 1479 1482
imp 1483 89
imp 265 1484
imp 1471 1485
all 1486
all 1487
s 785
+ 1489 1
s 1190
* 1491 5
s 1492
= 1490 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 785
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1488 1507
imp 1508 89
imp 1509 89
imp 246 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
= 464 0
= 127 142
imp 1519 1520
= 231 266
imp 1522 89
all 1523
imp 1524 89
= 657 266
imp 1526 89
all 1527
imp 1528 89
* 266 1
+ 1530 142
= 1531 464
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
imp 1525 1538
imp 1539 89
imp 1521 1540
imp 1541 89
= 184 1190
imp 1543 89
all 1544
imp 1545 89
imp 1546 1407
all 1547
all 1548
* 1489 5
s 1550
= 1210 1551
imp 1552 89
all 1553
imp 1554 89
* 1 1551
+ 1556 464
= 17 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1555 1562
imp 1563 89
imp 1564 89
imp 1549 1565
imp 1566 89
imp 1567 89
imp 1005 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1189 1407
all 1577
all 1578
= 657 1213
imp 1580 89
all 1581
imp 1582 89
+ 1218 142
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1583 1589
imp 1590 89
imp 1591 89
imp 1579 1592
imp 1593 89
imp 1594 89
imp 1005 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1113 1407
all 1604
all 1605
= 760 1131
imp 1607 89
all 1608
imp 1609 89
+ 1136 127
= 17 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1610 1616
imp 1617 89
imp 1618 89
imp 1606 1619
imp 1620 89
imp 1621 89
imp 1005 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
+ 127 1441
+ 17 1443
= 1631 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1630 1639
imp 1603 1640
imp 1576 1641
imp 1542 1642
imp 1518 1643
imp 1466 1644
all 1645
all 1646
all 1647
all 1648
all 1649
all 1650
all 1651
all 1652
imp 1653 89
imp 1463 1654
imp 1655 89
imp 1656 89
imp 1309 1657
imp 1658 89
imp 1659 89
imp 1174 1660
imp 1661 89
imp 1662 89
imp 811 1663
imp 1664 89
imp 1167 89
imp 1067 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 778 1336
all 1672
all 1673
imp 1674 869
imp 1675 89
imp 1676 89
imp 1005 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 17 1310
= 1686 1313
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1685 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
= 70 5
imp 1700 89
all 1701
imp 1702 89
imp 1699 1703
imp 1703 1699
imp 1705 89
imp 1704 1706
imp 1707 89
all 1708
imp 1709 89
imp 344 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1671 1715
imp 344 1716
all 1717
all 1718
all 1719
imp 778 1206
all 1721
all 1722
imp 1723 869
imp 1724 89
imp 1725 89
imp 1005 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
= 1290 1178
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1734 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
= 353 5
imp 1748 89
all 1749
imp 1750 89
imp 1747 1751
imp 1751 1747
imp 1753 89
imp 1752 1754
imp 1755 89
all 1756
imp 1757 89
imp 340 1758
imp 1759 89
imp 1685 1742
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 1703
imp 1703 1765
imp 1767 89
imp 1766 1768
imp 1769 89
all 1770
imp 1771 89
imp 344 1772
imp 1773 89
imp 383 275
imp 274 1775
all 1776
* 1190 818
* 5 1778
s 1779
+ 1780 1
= 1781 283
imp 1782 89
all 1783
imp 1784 89
+ 288 1779
= 142 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1785 1791
imp 1792 89
imp 265 1793
imp 778 1794
all 1795
all 1796
imp 1797 869
imp 1798 89
imp 1799 89
imp 1005 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 1742
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
* 448 1
= 1814 5
imp 1815 89
all 1816
imp 1817 89
imp 1813 1818
imp 1818 1813
imp 1820 89
imp 1819 1821
imp 1822 89
all 1823
imp 1824 89
imp 348 1825
imp 1826 89
imp 1777 1827
imp 1774 1828
imp 1760 1829
all 1830
all 1831
all 1832
all 1833
all 1834
* 5 785
s 1836
+ 1837 1
= 1838 283
imp 1839 89
all 1840
imp 1841 89
+ 288 1836
= 142 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1842 1848
imp 1849 89
imp 265 1850
imp 1354 1851
all 1852
all 1853
= 657 1359
imp 1855 89
all 1856
imp 1857 89
+ 1364 142
= 17 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1858 1864
imp 1865 89
imp 1866 89
imp 1854 1867
imp 1868 89
imp 1869 89
imp 1005 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1067 1694
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
* 785 266
= 184 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 1336
all 1889
all 1890
* 266 142
s 1892
* 1893 5
s 1894
= 760 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 127
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
imp 1908 89
imp 1891 1909
imp 1910 89
imp 1911 89
imp 1005 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 1694
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1883 1925
imp 1925 1883
imp 1927 89
imp 1926 1928
imp 1929 89
imp 1878 1930
all 1931
all 1932
all 1933
all 1934
all 1935
= 993 5
imp 1937 89
all 1938
imp 1939 89
imp 275 89
= 1 5
imp 1941 1942
imp 383 1943
all 1944
imp 1945 89
imp 1940 1946
imp 1947 89
imp 1854 1373
imp 1949 89
imp 1950 89
imp 1005 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
= 127 1
imp 1734 1960
all 1961
imp 1962 89
imp 463 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1703 1968
imp 1959 1969
all 1970
all 1971
all 1972
imp 1948 1973
all 1974
= 993 464
imp 1976 89
all 1977
imp 1978 89
= 1 464
imp 1941 1980
imp 270 1981
all 1982
imp 1983 89
imp 1979 1984
imp 1985 89
= 184 1489
imp 1987 89
all 1988
imp 1989 89
imp 1990 1336
all 1991
all 1992
s 884
* 1994 5
s 1995
= 1210 1996
imp 1997 89
all 1998
imp 1999 89
* 1 1996
+ 2001 464
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2000 2007
imp 2008 89
imp 2009 89
imp 1993 2010
imp 2011 89
imp 2012 89
imp 1005 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
= 1 17
imp 2022 89
imp 2023 383
imp 274 2024
imp 1350 2025
imp 2021 2026
imp 1986 2027
all 2028
all 2029
all 2030
all 2031
all 2032
imp 1357 1867
imp 2034 89
imp 2035 89
imp 1005 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
= 127 59
= 1159 5
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2050 89
imp 2045 2051
imp 2052 89
imp 2053 89
imp 2044 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 344 2065
all 2066
imp 1948 2067
all 2068
imp 2069 89
imp 2033 2070
imp 2071 89
imp 2072 89
imp 1975 2073
imp 2074 89
imp 2075 89
imp 1936 2076
imp 2077 89
imp 2078 89
imp 1835 2079
imp 2080 89
imp 2081 89
imp 1720 2082
imp 2083 89
imp 2084 1717
imp 1665 2085
all 2086
all 2087
all 2088
imp 250 973
all 2090
all 2091
= 760 233
imp 2093 89
all 2094
imp 2095 89
+ 238 127
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2096 2102
imp 2103 89
imp 2104 89
imp 2092 2105
imp 2106 89
imp 2107 89
imp 246 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 206
all 2117
all 2118
imp 1354 1126
all 2120
all 2121
imp 2122 1373
imp 2123 89
imp 2124 89
imp 246 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 1109 209
imp 1109 89
imp 2135 119
imp 2136 89
imp 2134 2137
imp 2138 89
imp 2139 89
imp 2133 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 919 2145
all 2146
all 2147
all 2148
imp 2122 1867
imp 2150 89
imp 2151 89
imp 246 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2133 119
imp 2160 2161
all 2162
all 2163
all 2164
all 2165
= 184 1211
imp 2167 89
all 2168
imp 2169 89
imp 2170 1126
all 2171
all 2172
s 658
* 2174 5
s 2175
= 760 2176
imp 2177 89
all 2178
imp 2179 89
* 1 2176
+ 2181 127
= 17 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2180 2187
imp 2188 89
imp 2189 89
imp 2173 2190
imp 2191 89
imp 2192 89
imp 246 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
= 1 6
imp 1109 2202
imp 2135 1942
imp 2204 89
imp 2203 2205
imp 2206 89
imp 2201 2207
imp 2160 2208
all 2209
all 2210
all 2211
all 2212
+ 785 266
= 184 2214
imp 2215 89
all 2216
imp 2217 89
= 59 1190
imp 2219 89
all 2220
imp 2221 89
imp 2222 276
all 2223
imp 2224 296
imp 2224 89
imp 2226 310
imp 2227 89
imp 2225 2228
imp 2229 89
imp 265 2230
imp 2218 2231
all 2232
all 2233
+ 266 142
s 2235
* 2236 5
s 2237
= 760 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 127
= 17 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
imp 2251 89
imp 2234 2252
imp 2253 89
imp 2254 89
imp 246 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
+ 127 17
= 8 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 136 2269
imp 2270 89
imp 2263 2271
all 2272
all 2273
imp 880 2274
all 2275
all 2276
all 2277
imp 1113 2231
all 2279
all 2280
imp 2281 1145
imp 2282 89
imp 2283 89
imp 246 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 1354 2231
all 2293
all 2294
imp 2295 1373
imp 2296 89
imp 2297 89
imp 246 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 123
imp 2292 2307
imp 147 2308
all 2309
all 2310
all 2311
all 2312
all 2313
imp 207 123
imp 1703 2315
all 2316
all 2317
= 48 5
imp 2319 89
all 2320
imp 2321 89
imp 2322 206
all 2323
imp 383 119
imp 1703 2325
all 2326
all 2327
= 59 51
imp 2329 89
all 2330
imp 2331 89
imp 2332 275
all 2333
imp 383 2333
all 2335
imp 89 89
imp 2336 2337
imp 2337 2336
imp 2339 89
imp 2338 2340
imp 2341 89
all 2342
imp 2332 1775
all 2344
imp 2345 2337
imp 2337 2345
imp 2347 89
imp 2346 2348
imp 2349 89
all 2350
= 184 51
imp 2352 89
all 2353
imp 2354 89
imp 2332 276
all 2356
imp 2357 296
imp 2357 89
imp 2359 310
imp 2360 89
imp 2358 2361
imp 2362 89
imp 265 2363
imp 2355 2364
all 2365
all 2366
* 992 5
s 2368
= 760 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 127
= 17 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
imp 2382 89
imp 2367 2383
imp 2384 89
imp 2385 89
imp 246 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 275
all 2395
imp 987 344
imp 340 2397
all 2398
all 2399
imp 2084 1170
imp 1665 2401
all 2402
all 2403
all 2404
all 2405
imp 383 276
all 2407
imp 1777 2408
all 2409
all 2410
= 8 0
imp 2412 89
all 2413
imp 2414 89
imp 2415 206
all 2416
= 353 18
imp 2418 89
all 2419
imp 2420 89
imp 2421 1751
imp 357 2422
all 2423
all 2424
all 2425
imp 2421 357
imp 1751 2427
all 2428
all 2429
all 2430
+ 17 163
+ 0 353
= 2432 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 1703
all 2441
all 2442
+ 142 1157
+ 127 1159
= 2444 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
+ 127 1157
+ 17 1159
= 2453 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
= 2444 2454
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2461 2468
imp 2452 2469
all 2470
all 2471
all 2472
all 2473
* 142 5
+ 127 2475
* 142 1
+ 17 2477
= 2476 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
+ 17 2475
+ 127 2477
= 2486 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2485 2494
all 2495
all 2496
all 2497
= 2477 127
imp 2499 89
all 2500
imp 2501 89
imp 2485 2461
imp 2502 2503
all 2504
all 2505
all 2506
all 2507
imp 1703 2440
all 2509
all 2510
* 127 142
+ 2512 69
+ 51 70
= 2513 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 1777
all 2522
all 2523
all 2524
+ 448 2475
+ 51 2477
= 2526 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 519 2535
imp 2536 89
imp 2537 89
imp 835 2538
imp 2539 89
imp 2540 1715
imp 589 2541
imp 2084 2542
imp 1665 2543
all 2544
all 2545
all 2546
= 760 142
imp 2548 89
all 2549
imp 2550 89
= 7 142
imp 2552 89
all 2553
imp 2554 89
+ 161 1157
= 2556 1160
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2555 2564
imp 2565 89
imp 2566 89
imp 2551 2567
imp 2568 89
imp 1747 1703
imp 1703 1747
imp 2571 89
imp 2570 2572
imp 2573 89
all 2574
imp 2575 89
imp 344 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2569 2581
imp 459 2582
imp 2084 2583
imp 1665 2584
= 231 464
imp 2586 89
all 2587
imp 2588 89
= 7 464
imp 2590 89
all 2591
imp 2592 89
* 266 5
+ 448 2594
+ 51 1530
= 2595 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2593 2604
imp 2605 89
imp 2606 89
imp 607 2607
imp 2608 89
+ 51 1443
= 1442 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 1685 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 1703
imp 1703 2623
imp 2625 89
imp 2624 2626
imp 2627 89
all 2628
imp 2629 89
imp 344 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2609 2635
imp 2589 2636
imp 2084 2637
imp 1665 2638
all 2639
hyp
spec 2546 17 2641
spec 2640 5 2642
spec 2585 1 2643
mp 1665 2644 2641
mp 2084 2645 2641
gen 2646
gen 2647
gen 2648
intro 2649
intro 2650
intro 2651
imp 1129 1619
imp 2653 89
imp 2654 89
imp 246 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
spec 990 17 2641
imp 778 1851
all 2667
all 2668
imp 2669 869
imp 2670 89
imp 2671 89
imp 1005 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 1685 89
all 2683
imp 2684 89
spec 1105 17 2641
spec 2685 1 2686
imp 778 1407
all 2688
all 2689
imp 2690 869
imp 2691 89
imp 2692 89
imp 1005 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 2618
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 1703
imp 1703 2706
imp 2708 89
imp 2707 2709
imp 2710 89
all 2711
imp 2712 89
imp 344 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 1384 1694
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
* 5 1467
s 2724
+ 2725 1
= 2726 283
imp 2727 89
all 2728
imp 2729 89
+ 288 2724
= 142 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2730 2736
imp 2737 89
imp 265 2738
imp 778 2739
all 2740
all 2741
imp 2742 869
imp 2743 89
imp 2744 89
imp 1005 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
* 1190 5
+ 17 2754
* 1190 1
+ 51 2756
= 2755 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2753 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 1703
imp 1703 2770
imp 2772 89
imp 2771 2773
imp 2774 89
all 2775
imp 2776 89
imp 344 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 1747 2782
imp 344 2783
imp 2084 2784
imp 1665 2785
imp 1067 2618
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
* 1391 5
+ 17 2792
* 1391 1
+ 51 2794
= 2793 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 1685 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 1703
imp 1703 2808
imp 2810 89
imp 2809 2811
imp 2812 89
all 2813
imp 2814 89
imp 344 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2791 2820
imp 344 2821
imp 2084 2822
imp 1665 2823
all 2824
spec 2088 142 2641
spec 2825 127 2826
spec 2786 5 2827
mp 1665 2828 2641
mp 2084 2829 2641
imp 1189 2231
all 2831
all 2832
imp 2833 1592
imp 2834 89
imp 2835 89
imp 246 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
= 59 1391
imp 2845 89
all 2846
imp 2847 89
imp 2848 276
all 2849
imp 2850 296
imp 2850 89
imp 2852 310
imp 2853 89
imp 2851 2854
imp 2855 89
imp 265 2856
imp 1546 2857
all 2858
all 2859
= 760 1551
imp 2861 89
all 2862
imp 2863 89
+ 1556 127
= 17 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2864 2870
imp 2871 89
imp 2872 89
imp 2860 2873
imp 2874 89
imp 2875 89
imp 246 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 344
imp 1525 2885
spec 2399 142 2641
spec 2886 5 2887
mp 2589 2888 2641
mp 2844 2889 2641
mp 340 2830 2890
+ 17 2594
= 2892 2596
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2680 2900
imp 2901 89
spec 2721 1 2641
mp 2680 2641 2641
imp 468 275
imp 270 2905
all 2906
imp 270 275
imp 964 2908
all 2909
imp 2860 1565
imp 2911 89
imp 2912 89
imp 246 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 1384 1693
imp 2921 2922
imp 2910 2923
imp 2084 2924
imp 1665 2925
imp 964 275
imp 856 2927
all 2928
= 184 1391
imp 2930 89
all 2931
imp 2932 89
= 59 1467
imp 2934 89
all 2935
imp 2936 89
imp 2937 276
all 2938
imp 2939 296
imp 2939 89
imp 2941 310
imp 2942 89
imp 2940 2943
imp 2944 89
imp 265 2945
imp 2933 2946
all 2947
all 2948
s 818
* 2950 5
s 2951
= 657 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 142
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
imp 2965 89
imp 2949 2966
imp 2967 89
imp 2968 89
imp 246 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 1734 1741
imp 2977 2978
imp 2929 2979
imp 2084 2980
imp 1665 2981
all 2982
imp 1117 1107
all 2984
= 657 1493
imp 2986 89
all 2987
imp 2988 89
+ 1498 142
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
imp 2997 89
imp 1488 2998
imp 2999 89
imp 3000 89
imp 246 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 1067 2617
imp 3009 3010
imp 2985 3011
imp 2084 3012
imp 1665 3013
all 3014
all 3015
spec 2405 142 2641
spec 3016 127 3017
spec 2983 5 3018
spec 2926 1 3019
mp 1665 3020 2641
mp 2084 3021 2641
imp 468 2908
all 3023
imp 270 1775
all 3025
imp 383 2908
all 3027
imp 3026 3028
spec 2410 127 2641
spec 3029 142 3030
* 464 142
+ 3032 2594
= 3033 2596
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
* 266 464
+ 3041 69
= 3042 2514
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 3026
* 127 266
+ 3051 69
= 3052 2514
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 1777
all 3060
spec 2524 17 2641
spec 3061 127 3062
spec 3050 142 3063
= 760 464
imp 3065 89
all 3066
imp 3067 89
imp 3040 89
imp 3068 3069
= 657 464
imp 3071 89
all 3072
imp 3073 89
imp 3070 89
imp 3075 89
imp 3074 3076
mp 3075 2641 2641
intro 3078
intro 3079
mp 3077 2641 3080
intro 3081
dne 3082
mp 3040 2641 2641
intro 3084
intro 3085
mp 3070 3083 3086
intro 3087
dne 3088
mp 3040 3064 3089
mp 3024 3031 3090
mp 2907 3022 3091
mp 2844 3092 2641
mp 2680 3093 2641
mp 2899 2904 3094
intro 3095
mp 2902 2903 3096
intro 3097
mp 2723 2891 3098
mp 2718 2641 3099
intro 3100
gen 3101
mp 2682 2687 3102
intro 3103
dne 3104
mp 2581 2641 3105
intro 3106
gen 3107
mp 2665 2666 3108
intro 3109
dne 3110
intro 3111
intro 3112
intro 3113
intro 3114
gen 3115
gen 3116
gen 3117
mp 2547 2652 3118
intro 3119
spec 2333 1 2641
+ 51 69
+ 0 70
= 3122 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
spec 2442 1 2641
spec 2441 51 3131
* 142 464
+ 3133 69
= 3134 3123
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
+ 3133 70
= 3122 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
+ 51 163
* 464 266
+ 3151 353
= 3150 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
+ 3151 163
+ 17 353
= 3160 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
= 3150 3161
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3168 3175
imp 3159 3176
+ 51 2475
= 3178 2487
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
= 3178 2478
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 2485 3192
imp 3185 3193
all 3194
* 17 127
spec 2473 1 2641
spec 2472 51 3197
spec 3195 3196 3198
spec 3177 0 3199
= 3134 2514
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
= 2432 3152
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3168 3214
spec 2497 1 2641
spec 2496 3196 3216
spec 3215 51 3217
+ 3133 163
+ 51 353
= 3219 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
= 70 127
imp 3228 89
all 3229
imp 3230 89
+ 3151 2475
= 3232 2478
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 3168
imp 3231 3240
= 353 142
imp 3242 89
all 3243
imp 3244 89
imp 2461 2485
imp 3245 3246
all 3247
spec 2507 1 2641
spec 2506 5 3249
spec 3248 3196 3250
spec 3241 51 3251
mp 383 3252 2641
mp 3227 3253 2641
mp 3207 3218 3254
mp 3149 3200 3255
= 59 2512
imp 3257 89
all 3258
imp 3259 89
spec 2510 1 2641
spec 2509 3196 3261
= 70 142
imp 3263 89
all 3264
imp 3265 89
= 70 2475
imp 3267 89
all 3268
imp 3269 89
imp 3266 3270
spec 364 1 2641
spec 363 17 3272
spec 3271 127 3273
mp 274 3274 2641
mp 3260 3262 3275
mp 3141 3256 3276
mp 3130 3132 3277
mp 2332 3121 3278
intro 3279
intro 3280
gen 3281
intro 3282
gen 3283
gen 3284
gen 3285
mp 2525 3120 3286
intro 3287
+ 0 2477
= 2476 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
* 127 0
+ 17 3297
= 3298 2433
imp 3299 89
all 3300
imp 3301 89
spec 3294 0 2641
* 17 0
+ 5 3304
= 3305 3123
spec 3300 1 2641
= 3298 1
= 17 1
= 163 1
* 1 17
+ 0 163
= 1 3312
= 3312 1
+ 0 3311
spec 3 3311 2641
= 3312 2
* 1 127
= 353 3318
spec 66 17 2641
spec 3319 1 3320
refl 3123
law 3322
subst 3317 70 3311 3321 3323
subst 3314 3315 3311 3316 3324
subst 3313 3123 3311 3325 3323
subst 3310 3311 3123 3326 3321
= 1 163
refl 70
law 3329
subst 3328 70 5 2641 3330
subst 3309 70 3123 3327 3331
+ 5 0
add0 5
law 3334
= 3298 25
mul0 17
law 3337
refl 3305
law 3339
subst 3336 3304 0 3338 3340
subst 3308 3333 5 3335 3341
subst 3308 5 3123 3332 3342
mp 3306 3307 3343
intro 3344
mp 3302 3303 3345
intro 3346
mp 3296 2641 3347
intro 3348
gen 3349
mp 1702 2641 3350
intro 3351
dne 3352
intro 3353
gen 3354
gen 3355
mp 2511 3288 3356
intro 3357
+ 142 2594
+ 127 1530
= 3359 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
+ 464 1310
+ 142 1312
= 3368 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
+ 266 1175
+ 464 1177
= 3377 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
* 614 448
+ 464 3386
= 3387 3369
imp 3388 89
all 3389
imp 3390 89
spec 3383 69 2641
* 266 69
+ 142 3393
* 266 70
+ 127 3395
= 3394 3396
spec 3389 70 2641
= 3387 1
* 266 17
* 3400 5
+ 142 3401
* 614 127
* 3403 17
+ 464 3404
= 3405 1
+ 464 3400
= 3407 1
= 3359 1
* 3400 1
+ 127 3410
* 3403 5
+ 142 3412
= 3413 1
* 17 266
* 1 3415
+ 3416 127
* 614 163
+ 142 3418
= 1 3419
= 3419 1
+ 127 3416
+ 1 142
= 143 3423
spec 15 127 2641
spec 3424 3416 3425
= 3419 143
= 3418 1
* 266 3311
* 5 127
* 614 3430
= 3431 1
* 1 3400
* 5 3403
= 3434 59
* 1 614
= 1312 3436
spec 66 266 2641
spec 3437 17 3438
refl 3433
law 3440
subst 3435 3400 3415 3439 3441
* 1 266
* 3443 17
* 1038 1
* 5 1312
= 3445 3446
spec 86 1 2641
spec 85 266 3448
spec 3447 17 3449
* 1530 17
* 1310 127
= 3452 3318
spec 3437 1 3438
refl 3451
law 3455
subst 3453 1530 3443 3454 3456
= 1 3452
* 1310 1
* 614 59
= 3459 3460
* 1175 1
* 785 59
= 3462 3463
all 3464
spec 86 266 2641
spec 3465 1 3466
spec 3461 17 3467
subst 3458 3451 3429 3468 3456
subst 3432 3451 3444 3457 3469
subst 3432 3444 3433 3450 3470
subst 3432 3433 3416 3442 3471
= 3418 1312
refl 3395
law 3474
subst 3473 70 3311 3321 3475
subst 3428 3429 3416 3472 3476
refl 3396
law 3478
subst 3427 3395 3416 3477 3479
subst 3421 3422 3417 3426 3480
subst 3420 3396 3417 3481 3479
= 3413 143
= 3412 1
* 3415 1
* 127 614
* 3486 5
= 3487 1
* 17 3443
* 127 1038
= 3490 1
* 3311 266
* 3430 1
* 5 353
= 3493 3494
spec 85 17 3448
spec 3495 266 3496
* 70 266
* 163 614
= 3499 3436
refl 3498
law 3501
subst 3500 70 3311 3321 3502
= 1 3499
* 163 1
* 127 59
= 3505 3506
* 2475 1
* 142 59
= 3508 3509
all 3510
spec 86 17 2641
spec 3511 1 3512
spec 3507 266 3513
subst 3504 3498 3489 3514 3502
subst 3491 3498 3492 3503 3515
subst 3491 3492 3416 3497 3516
* 17 1530
* 127 1310
= 3519 353
refl 3518
law 3521
subst 3520 1530 3443 3454 3522
* 3486 1
* 127 1312
= 3524 3525
spec 3511 266 3512
spec 3526 1 3527
subst 3488 3518 3489 3523 3528
subst 3488 3489 3416 3517 3529
= 3412 64
refl 3410
law 3532
subst 3531 3400 3415 3439 3533
subst 3484 3485 3416 3530 3534
refl 3411
law 3536
subst 3483 3410 3416 3535 3537
subst 3414 3422 3417 3426 3538
subst 3414 3417 3396 3482 3539
+ 142 64
= 3359 3541
= 1 3403
refl 3400
law 3544
subst 3543 3400 464 2641 3545
refl 2445
law 3547
subst 3542 464 3400 3546 3548
subst 3409 3411 3396 3540 3549
subst 3408 2445 3396 3550 2641
+ 464 3311
= 3405 3552
refl 3402
law 3554
subst 3553 3400 464 2641 3555
subst 3406 2444 3396 3551 3556
* 5 3415
+ 3558 142
= 1 3405
+ 142 3558
+ 464 1
+ 1 464
= 3562 3563
spec 15 142 2641
spec 3564 3558 3565
= 3405 3562
= 3404 1
* 3415 5
* 3486 17
= 3570 1
* 5 266
* 17 3572
* 17 614
* 127 3574
= 3575 1
* 5 17
* 3577 266
* 3196 1
* 17 353
= 3579 3580
all 3507
spec 86 5 2641
spec 3582 17 3583
spec 3581 266 3584
* 69 266
* 448 614
= 3587 3436
spec 3319 5 3320
refl 3586
law 3590
subst 3588 69 3577 3589 3591
= 1 3587
* 127 70
= 1814 3594
spec 3511 5 3512
spec 3595 266 3596
subst 3593 3586 3573 3597 3591
subst 3576 3586 3578 3592 3598
subst 3576 3578 3558 3585 3599
* 17 2594
* 614 17
* 127 3602
= 3603 353
spec 3437 5 3438
refl 3601
law 3606
subst 3604 2594 3572 3605 3607
spec 3526 5 3527
subst 3571 3601 3573 3608 3609
subst 3571 3573 3558 3600 3610
= 3404 3311
refl 3401
law 3613
subst 3612 3400 3415 3439 3614
subst 3568 3569 3558 3611 3615
subst 3567 3401 3558 3616 3555
subst 3406 3561 3559 3566 3617
subst 3560 3402 3559 3618 3555
= 3387 3562
= 3386 1
* 266 3577
* 614 3196
= 3623 1
* 5 3400
* 17 3403
= 3626 70
refl 3625
law 3628
subst 3627 3400 3415 3439 3629
* 3572 17
* 3574 1
* 17 1312
= 3632 3633
spec 3582 266 3583
spec 3634 17 3635
* 2594 17
* 3602 127
= 3638 3318
refl 3637
law 3640
subst 3639 2594 3572 3605 3641
= 1 3638
* 3602 1
* 614 70
= 3644 3645
spec 3465 5 3466
spec 3646 17 3647
subst 3643 3637 3622 3648 3641
subst 3624 3637 3631 3642 3649
subst 3624 3631 3625 3636 3650
subst 3624 3625 3558 3630 3651
= 3386 1312
refl 3393
law 3654
subst 3653 69 3577 3589 3655
subst 3621 3622 3558 3652 3656
refl 3394
law 3658
subst 3620 3393 3558 3657 3659
subst 3399 3561 3559 3566 3660
subst 3399 3559 3402 3619 3661
subst 3399 3402 3396 3557 3662
mp 3397 3398 3663
intro 3664
mp 3391 3392 3665
intro 3666
mp 3385 2641 3667
intro 3668
gen 3669
mp 2448 2641 3670
intro 3671
dne 3672
mp 3376 2641 3673
intro 3674
gen 3675
mp 2451 2641 3676
intro 3677
dne 3678
mp 3367 2641 3679
intro 3680
gen 3681
mp 2501 2641 3682
intro 3683
dne 3684
intro 3685
intro 3686
gen 3687
gen 3688
gen 3689
gen 3690
mp 2508 3358 3691
intro 3692
+ 142 1159
= 2453 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
+ 464 1530
= 3359 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
spec 3707 1 2641
= 2478 2476
spec 3696 5 2641
* 464 17
+ 142 3713
= 1 3714
refl 2476
law 3716
subst 3715 2476 2478 2641 3717
mp 3711 3712 3718
intro 3719
mp 3698 3710 3720
intro 3721
mp 3709 2641 3722
intro 3723
gen 3724
mp 2481 2641 3725
intro 3726
dne 3727
mp 3701 2641 3728
intro 3729
gen 3730
mp 2484 2641 3731
intro 3732
dne 3733
intro 3734
gen 3735
gen 3736
gen 3737
mp 2498 3693 3738
intro 3739
+ 464 2594
= 3741 3360
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
+ 266 1310
= 3749 3369
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
+ 614 1175
= 3757 3378
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
+ 785 1441
+ 266 1443
= 3765 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
* 785 148
+ 614 3774
= 3775 3378
imp 3776 89
all 3777
imp 3778 89
spec 3771 150 2641
* 614 150
+ 266 3781
* 614 25
+ 142 3783
= 3782 3784
spec 3777 25 2641
= 3775 1
+ 266 3403
+ 3788 1310
* 785 142
+ 614 3790
* 785 17
+ 3791 3792
= 3793 1
+ 464 3602
+ 3795 1310
* 785 127
+ 266 3797
+ 3798 3792
= 3799 1
+ 3368 3602
+ 266 3792
+ 3802 3797
= 3803 1
+ 3369 3602
+ 464 1175
+ 3806 3797
= 3807 1
+ 3574 142
+ 3436 3809
* 785 150
+ 464 3811
= 1 3812
= 3812 1
+ 3436 3574
+ 142 3815
* 127 785
+ 1836 3817
+ 464 3818
= 3819 1
+ 142 3574
+ 3436 3821
+ 464 3817
+ 1836 3823
+ 1836 1
= 3824 3825
spec 3564 3574 3565
refl 3822
law 3828
subst 3826 3821 3809 3827 3829
+ 464 3825
+ 1836 3562
= 3831 3832
+ 266 8
+ 266 1
+ 5 3835
= 3834 3836
all 3837
spec 34 142 2641
spec 3838 3436 3839
spec 3833 3574 3840
subst 3820 3822 3810 3830 3841
= 3812 3562
= 3811 1
* 614 42
+ 5 127
* 785 3846
= 3847 1
+ 1312 3602
+ 1175 3797
= 3850 1
+ 3436 3602
+ 1836 3797
= 3853 3825
* 1 785
= 1177 3855
spec 66 614 2641
spec 3856 17 3857
refl 3852
law 3859
subst 3854 3602 3574 3858 3860
+ 1 3797
= 3850 3862
spec 3856 1 3857
refl 3849
law 3865
subst 3863 1312 3436 3864 3866
subst 3851 3852 3815 3861 3867
* 785 8
+ 1175 1177
= 3869 3870
* 818 8
+ 1441 1443
= 3872 3873
all 3874
spec 74 614 2641
spec 3875 1 3876
spec 3871 17 3877
subst 3848 3849 3815 3868 3878
= 3811 1177
+ 1 127
= 128 3881
spec 15 17 2641
spec 3882 1 3883
refl 3783
law 3885
subst 3880 25 42 3884 3886
subst 3844 3845 3815 3879 3887
refl 3784
law 3889
subst 3843 3783 3815 3888 3890
subst 3814 3816 3810 3842 3891
subst 3813 3784 3810 3892 3890
+ 3436 142
+ 3894 3574
+ 1836 464
+ 3896 3817
= 3897 1
+ 3896 1
= 3899 3832
* 17 818
+ 3901 5
+ 3902 1
+ 3901 8
= 3903 3904
all 3905
spec 23 3436 2641
spec 3906 142 3907
spec 3900 3574 3908
subst 3898 3822 3810 3830 3909
+ 3894 3602
+ 3896 3797
= 3912 3899
refl 3911
law 3914
subst 3913 3602 3574 3858 3915
= 3807 3862
= 3806 1
+ 142 3436
spec 3564 3436 3565
= 3806 3562
refl 3369
law 3922
subst 3921 1312 3436 3864 3923
subst 3918 3919 3894 3920 3924
refl 3805
law 3926
subst 3917 3369 3894 3925 3927
subst 3808 3911 3895 3916 3928
subst 3808 3895 3810 3910 3929
subst 3808 3810 3784 3893 3930
= 3803 3862
refl 3801
law 3933
subst 3932 3368 3369 2641 3934
subst 3804 3805 3784 3931 3935
+ 3574 464
+ 1038 3937
= 1 3803
+ 1038 464
+ 3940 3574
* 17 785
+ 3942 266
+ 3943 3817
= 3944 1
+ 464 3574
+ 1038 3946
+ 266 3817
+ 3942 3948
+ 3942 1
= 3949 3950
+ 1 266
= 3835 3952
spec 15 464 2641
spec 3953 3574 3954
refl 3947
law 3956
subst 3951 3946 3937 3955 3957
+ 3943 1
+ 3942 3835
= 3959 3960
* 127 818
+ 3962 5
+ 3963 1
+ 3962 8
= 3964 3965
all 3966
spec 23 1038 2641
spec 3967 464 3968
spec 3961 3574 3969
subst 3945 3947 3938 3958 3970
+ 3940 3602
+ 3943 3797
= 3973 3959
refl 3972
law 3975
subst 3974 3602 3574 3858 3976
= 3802 1
+ 464 1038
spec 3953 1038 3954
= 3802 3835
spec 3856 5 3857
refl 3368
law 3983
subst 3981 1310 1038 3982 3984
subst 3978 3979 3940 3980 3985
subst 3932 3368 3940 3986 3934
subst 3804 3972 3941 3977 3987
subst 3804 3941 3938 3971 3988
subst 3939 3801 3938 3989 3934
+ 3937 1038
+ 3817 266
+ 3992 3942
= 3993 1
+ 3574 3940
+ 3817 3950
+ 3817 1
+ 3942 3997
= 3996 3998
* 142 818
+ 4000 8
+ 4000 1
+ 5 4002
= 4001 4003
all 4004
spec 34 3574 2641
spec 4005 1038 4006
spec 3999 464 4007
+ 3574 3979
+ 266 3942
+ 3817 4010
= 4011 3997
refl 4009
law 4013
subst 4012 3979 3940 3980 4014
+ 3992 1
+ 3817 3835
= 4016 4017
+ 4000 5
+ 4019 1
= 4020 4001
all 4021
spec 23 3574 2641
spec 4022 464 4023
spec 4018 1038 4024
subst 3994 4009 3995 4015 4025
subst 3994 3995 3938 4008 4026
+ 3937 1310
+ 3992 3792
= 4029 4016
refl 4028
law 4031
subst 4030 1310 1038 3982 4032
+ 1 3792
= 3799 4034
= 3798 1
= 3798 3835
refl 3795
law 4038
subst 4037 3602 3574 3858 4039
subst 4036 3946 3937 3955 4040
refl 3796
law 4042
subst 4035 3795 3937 4041 4043
subst 3800 4028 3991 4033 4044
subst 3800 3991 3938 4027 4045
subst 3800 3938 3801 3990 4046
subst 3800 3801 3784 3936 4047
= 3793 4034
refl 3789
law 4050
subst 4049 3788 3795 2641 4051
subst 3794 3796 3784 4048 4052
+ 3486 266
+ 1038 4054
= 1 3793
+ 4054 1038
+ 1411 614
+ 4058 3942
= 4059 1
+ 1038 266
+ 3486 4061
+ 1411 3950
+ 1411 1
+ 3942 4064
= 4063 4065
* 464 818
+ 4067 8
+ 4067 1
+ 5 4069
= 4068 4070
all 4071
spec 34 3486 2641
spec 4072 1038 4073
spec 4066 266 4074
+ 266 1038
+ 3486 4076
+ 614 3942
+ 1411 4078
= 4079 4064
+ 614 1
+ 1 614
= 4081 4082
spec 15 266 2641
spec 4083 1038 4084
refl 4077
law 4086
subst 4080 4076 4061 4085 4087
+ 4058 1
+ 1411 4081
= 4089 4090
+ 4067 5
+ 4092 1
= 4093 4068
all 4094
spec 23 3486 2641
spec 4095 266 4096
spec 4091 1038 4097
subst 4060 4077 4062 4088 4098
subst 4060 4062 4055 4075 4099
+ 4054 1310
+ 4058 3792
= 4102 4089
refl 4101
law 4104
subst 4103 1310 1038 3982 4105
= 3791 1
+ 266 3486
spec 4083 3486 4084
= 3791 4081
spec 3856 127 3857
refl 3788
law 4112
subst 4110 3403 3486 4111 4113
subst 4107 4108 4054 4109 4114
subst 4049 3788 4054 4115 4051
subst 3794 4101 4057 4106 4116
subst 3794 4057 4055 4100 4117
subst 4056 3789 4055 4118 4051
+ 1038 3486
+ 266 4120
+ 3942 1411
+ 614 4122
= 4123 1
+ 1038 4108
+ 3942 1412
= 4126 3950
refl 4125
law 4128
subst 4127 4108 4054 4109 4129
+ 614 3950
+ 3942 4081
= 4131 4132
+ 785 8
+ 785 1
+ 5 4135
= 4134 4136
all 4137
spec 34 266 2641
spec 4138 1038 4139
spec 4133 3486 4140
subst 4124 4125 4055 4130 4141
= 3775 4081
= 3774 1
* 614 3846
+ 17 142
* 785 4146
= 4147 1
+ 1310 3403
+ 3792 3790
= 4150 1
+ 1038 3403
+ 3942 3790
= 4153 3950
refl 4152
law 4155
subst 4154 3403 3486 4111 4156
+ 1 3790
= 4150 4158
refl 4149
law 4160
subst 4159 1310 1038 3982 4161
subst 4151 4152 4120 4157 4162
* 785 25
+ 3792 1177
= 4164 4165
spec 3875 5 3876
spec 4166 127 4167
subst 4148 4149 4120 4163 4168
= 3774 1177
spec 3424 5 3425
refl 3781
law 4172
subst 4170 150 3846 4171 4173
subst 4144 4145 4120 4169 4174
refl 3782
law 4176
subst 4143 3781 4120 4175 4177
subst 3787 4121 4055 4142 4178
subst 3787 4055 3789 4119 4179
subst 3787 3789 3784 4053 4180
mp 3785 3786 4181
intro 4182
mp 3779 3780 4183
intro 4184
mp 3773 2641 4185
intro 4186
gen 4187
mp 3372 2641 4188
intro 4189
dne 4190
mp 3764 2641 4191
intro 4192
gen 4193
mp 3375 2641 4194
intro 4195
dne 4196
mp 3756 2641 4197
intro 4198
gen 4199
mp 2448 2641 4200
intro 4201
dne 4202
mp 3748 2641 4203
intro 4204
gen 4205
mp 2451 2641 4206
intro 4207
dne 4208
intro 4209
intro 4210
gen 4211
gen 4212
gen 4213
gen 4214
mp 2474 3740 4215
intro 4216
+ 127 161
= 2477 4218
imp 4219 89
all 4220
imp 4221 89
= 2477 161
imp 4223 89
all 4224
imp 4225 89
+ 142 5
= 1159 4227
imp 4228 89
all 4229
imp 4230 89
= 1159 142
imp 4232 89
all 4233
imp 4234 89
imp 4231 4235
imp 2049 4236
= 1530 5
imp 4238 89
all 4239
imp 4240 89
= 1530 18
imp 4242 89
all 4243
imp 4244 89
= 1530 17
imp 4246 89
all 4247
imp 4248 89
imp 4245 4249
imp 4241 4250
all 4251
spec 2430 127 2641
spec 4252 17 4253
spec 4237 163 4254
= 163 163
spec 4224 5 2641
refl 163
law 4258
mp 4256 4257 4259
intro 4260
mp 4226 4255 4261
= 353 2432
spec 4220 1 2641
= 2475 1
= 1 4218
refl 2432
law 4267
subst 4266 2432 2433 2641 4268
+ 0 2475
= 1 4270
= 4270 1
+ 0 3318
spec 3 3318 2641
= 4270 2
* 1 142
= 2477 4276
spec 66 127 2641
spec 4277 1 4278
refl 2433
law 4280
subst 4275 353 3318 4279 4281
subst 4272 4273 3318 4274 4282
subst 4271 2433 3318 4283 4281
subst 4265 3318 2433 4284 4279
subst 4265 2433 2432 4269 4285
mp 4263 4264 4286
intro 4287
mp 4222 4262 4288
mp 2502 2641 4289
intro 4290
gen 4291
mp 2436 2641 4292
intro 4293
dne 4294
mp 357 2641 4295
intro 4296
gen 4297
mp 2439 2641 4298
intro 4299
dne 4300
intro 4301
gen 4302
gen 4303
mp 2443 4217 4304
intro 4305
+ 5 17
= 353 4307
imp 4308 89
all 4309
imp 4310 89
= 2477 17
imp 4312 89
all 4313
imp 4314 89
= 2477 18
imp 4316 89
all 4317
imp 4318 89
= 2477 5
imp 4320 89
all 4321
imp 4322 89
imp 4319 4323
imp 4315 4324
= 1159 17
imp 4326 89
all 4327
imp 4328 89
= 1159 18
imp 4330 89
all 4331
imp 4332 89
imp 4333 2049
imp 4329 4334
all 4335
spec 2425 17 2641
spec 4336 1 4337
spec 4325 5 4338
mp 1751 4339 2641
= 25 42
spec 15 5 2641
spec 4341 1 4342
subst 4323 8 13 4343 2641
mp 4311 4340 4344
intro 4345
intro 4346
gen 4347
gen 4348
gen 4349
mp 2431 4306 4350
intro 4351
= 2477 2264
imp 4353 89
all 4354
= 1159 127
imp 4356 89
all 4357
imp 4358 89
+ 142 127
+ 4360 1
= 4361 142
imp 4362 89
all 4363
imp 4364 89
= 17 0
= 1 127
refl 17
law 4368
subst 4367 17 0 2641 4369
spec 102 142 2641
subst 4241 0 17 4370 4371
intro 4372
= 128 0
imp 4374 89
all 4375
imp 4376 89
spec 2416 17 2641
+ 127 142
+ 4379 1
+ 0 142
= 4380 4381
imp 4382 89
all 4383
imp 4384 89
+ 4227 1
+ 0 5
= 4386 4387
imp 4388 89
all 4389
imp 4390 89
= 143 0
imp 4392 89
all 4393
imp 4394 89
imp 4391 4395
+ 571 1
= 4397 18
imp 4398 89
all 4399
imp 4400 89
= 3562 17
imp 4402 89
all 4403
imp 4404 89
imp 4401 4405
all 4406
spec 181 17 2641
spec 4407 0 4408
spec 4396 127 4409
= 4361 4381
imp 4411 89
all 4412
imp 4413 89
= 4380 4360
imp 4415 89
all 4416
imp 4417 89
+ 142 464
+ 4419 1
+ 464 142
= 4420 4421
imp 4422 89
all 4423
imp 4424 89
+ 4421 1
= 4426 5
imp 4427 89
all 4428
imp 4429 89
= 4420 5
imp 4431 89
all 4432
imp 4433 89
imp 4430 4434
imp 4425 4435
+ 0 127
+ 464 266
+ 4438 1
= 4439 17
imp 4440 89
all 4441
imp 4442 89
= 4439 5
imp 4444 89
all 4445
imp 4446 89
imp 123 4447
imp 4443 4448
all 4449
+ 17 127
spec 140 4451 2641
spec 4450 2264 4452
spec 4436 4437 4453
= 4451 2264
= 4379 1
imp 4456 4434
spec 125 4451 2641
spec 4457 2264 4458
= 1 4360
spec 3424 17 3425
refl 2264
law 4462
subst 4460 2264 4451 4461 4463
mp 4455 4459 4464
mp 4418 4454 4465
= 143 4381
imp 4467 89
all 4468
imp 4469 89
= 4426 464
imp 4471 89
all 4472
imp 4473 89
= 3562 5
imp 4475 89
all 4476
imp 4477 89
imp 4478 4430
imp 4474 4479
+ 266 464
+ 4481 1
= 4482 17
imp 4483 89
all 4484
imp 4485 89
= 4482 5
imp 4487 89
all 4488
imp 4489 89
imp 123 4490
imp 4486 4491
all 4492
spec 140 2264 2641
spec 4493 127 4494
spec 4480 4437 4495
mp 4365 4496 2641
= 127 4437
= 142 1
imp 4499 4478
spec 125 127 2641
spec 4500 4437 4501
= 1 4381
spec 3 127 2641
refl 4437
law 4505
subst 4503 4437 127 4504 4506
mp 4498 4502 4507
mp 4470 4497 4508
mp 4414 4466 4509
mp 4385 4410 4510
mp 4377 4378 4511
mp 4366 4373 4512
intro 4513
+ 1157 1
= 4515 142
imp 4516 89
all 4517
imp 4518 89
= 4361 1157
imp 4520 89
all 4521
imp 4522 89
= 4426 3400
imp 4524 89
all 4525
imp 4526 89
+ 3400 1
= 4528 5
imp 4529 89
all 4530
imp 4531 89
imp 4532 4430
imp 4527 4533
spec 4493 2477 4494
spec 4534 127 4535
= 2264 2477
= 4360 1
imp 4538 4430
spec 125 2264 2641
spec 4539 2477 4540
= 1 1157
refl 2477
law 4543
subst 4542 2477 2264 2641 4544
mp 4537 4541 4545
mp 4523 4536 4546
+ 3713 1
= 4548 142
imp 4549 89
all 4550
imp 4551 89
= 4515 3713
imp 4553 89
all 4554
imp 4555 89
* 266 127
= 4528 4557
imp 4558 89
all 4559
imp 4560 89
+ 4557 1
= 4562 5
imp 4563 89
all 4564
imp 4565 89
imp 4566 4532
imp 4561 4567
+ 3403 1
= 4569 17
imp 4570 89
all 4571
imp 4572 89
= 4569 5
imp 4574 89
all 4575
imp 4576 89
imp 123 4577
imp 4573 4578
all 4579
spec 140 2477 2641
spec 4580 2475 4581
spec 4568 127 4582
= 3562 464
imp 4584 89
all 4585
imp 4586 89
= 3835 266
imp 4588 89
all 4589
imp 4590 89
= 4528 2594
imp 4592 89
all 4593
imp 4594 89
imp 123 4595
imp 4591 4596
= 4081 614
imp 4598 89
all 4599
imp 4600 89
+ 3602 1
= 4602 1310
imp 4603 89
all 4604
imp 4605 89
imp 123 4606
imp 4601 4607
all 4608
= 4135 127
imp 4610 89
all 4611
imp 4612 89
+ 3792 1
= 4614 163
imp 4615 89
all 4616
imp 4617 89
imp 123 4618
imp 4613 4619
all 4620
all 4621
spec 172 142 2641
spec 4622 142 4623
spec 4609 1 4624
spec 4597 5 4625
spec 107 142 2641
mp 4587 4626 4627
imp 387 379
spec 221 5 2641
spec 4629 1 4630
mp 215 4631 2641
mp 219 4628 4632
mp 4556 4583 4633
= 2475 127
= 3713 1
imp 4636 4566
spec 125 2475 2641
spec 4637 127 4638
mp 4635 4639 2641
mp 4552 4634 4640
mp 4519 4547 4641
mp 4365 4514 4642
mp 4359 2641 4643
intro 4644
= 1530 142
imp 4646 89
all 4647
imp 4648 89
spec 4647 1 2641
= 3694 4360
+ 1 2594
= 4652 3423
= 2594 142
imp 4653 4654
+ 1 3602
= 4656 13
= 3602 5
imp 4657 4658
all 4659
spec 46 1159 2641
spec 4660 127 4661
spec 4655 142 4662
= 3741 1
+ 3713 1159
+ 4557 2594
= 4666 1
* 464 25
* 266 150
= 4669 1
= 4669 1530
refl 4668
law 4672
subst 4671 25 5 2641 4673
subst 4670 1157 4360 2641 4674
= 1 4669
* 266 128
+ 4557 1530
= 4677 4678
* 614 8
+ 1310 1312
= 4680 4681
all 4682
spec 74 464 2641
spec 4683 17 4684
spec 4679 1 4685
subst 4676 4668 4665 4686 4673
subst 4667 4668 4360 4675 4687
= 3741 4652
= 1 4557
refl 3713
law 4691
subst 4690 3713 142 2641 4692
refl 3694
law 4694
subst 4689 142 3713 4693 4695
subst 4664 4665 4360 4688 4696
mp 4651 4663 4697
mp 4356 4650 4698
intro 4699
mp 4649 2641 4700
intro 4701
gen 4702
mp 122 2641 4703
intro 4704
dne 4705
mp 4359 2641 4706
intro 4707
mp 215 4645 4708
intro 4709
dne 4710
mp 4359 2641 4711
intro 4712
gen 4713
mp 4355 2641 4714
intro 4715
dne 4716
mp 4315 2641 4717
intro 4718
gen 4719
mp 356 2641 4720
intro 4721
dne 4722
intro 4723
intro 4724
gen 4725
gen 4726
gen 4727
mp 2426 4352 4728
intro 4729
spec 229 1 2641
spec 228 0 4731
mp 2415 4732 2641
spec 112 1 2641
mp 112 4733 4734
intro 4735
gen 4736
mp 2417 4730 4737
intro 4738
spec 881 1 2641
mp 274 4740 2641
mp 383 4741 2641
intro 4742
intro 4743
gen 4744
intro 4745
gen 4746
gen 4747
mp 2411 4739 4748
intro 4749
imp 2833 1227
imp 4751 89
imp 4752 89
imp 246 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 1959 2899
imp 4761 4762
imp 2907 4763
= 657 1551
imp 4765 89
all 4766
imp 4767 89
+ 1556 142
= 17 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4768 4774
imp 4775 89
imp 4776 89
imp 2860 4777
imp 4778 89
imp 4779 89
imp 246 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 1685 1693
imp 4788 4789
imp 2910 4790
all 4791
imp 856 1107
all 4793
imp 1067 1741
imp 2977 4795
imp 4794 4796
all 4797
all 4798
mp 1662 2641 2641
intro 4800
intro 4801
mp 1664 2641 4802
intro 4803
dne 4804
mp 1174 2641 2641
intro 4806
intro 4807
mp 1661 4805 4808
intro 4809
dne 4810
spec 1173 127 4811
spec 4799 17 4812
spec 4792 5 4813
spec 4764 1 4814
intro 4815
intro 4816
gen 4817
gen 4818
gen 4819
gen 4820
mp 2406 4750 4821
intro 4822
= 5 51
imp 4824 89
= 993 17
imp 4826 89
all 4827
imp 4828 89
= 184 992
imp 4830 89
all 4831
imp 4832 89
imp 4833 973
all 4834
all 4835
s 992
* 4837 5
s 4838
= 993 4839
imp 4840 89
all 4841
imp 4842 89
* 1 4839
+ 4844 51
= 17 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4843 4850
imp 4851 89
imp 4852 89
imp 4836 4853
imp 4854 89
imp 4855 89
imp 246 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
= 993 127
imp 4865 89
all 4866
imp 4867 89
imp 4833 865
all 4869
all 4870
imp 4871 4853
imp 4872 89
imp 4873 89
imp 246 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 1354 865
all 4883
all 4884
imp 4885 1373
imp 4886 89
imp 4887 89
imp 246 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 344
imp 4882 4897
imp 4868 4898
= 993 142
imp 4900 89
all 4901
imp 4902 89
imp 4833 1126
all 4904
all 4905
= 657 4839
imp 4907 89
all 4908
imp 4909 89
+ 4844 142
= 17 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4910 4916
imp 4917 89
imp 4918 89
imp 4906 4919
imp 4920 89
imp 4921 89
imp 246 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 2663 123
imp 4930 4931
imp 4903 4932
all 4933
imp 4833 2231
all 4935
all 4936
imp 4937 4919
imp 4938 89
imp 4939 89
imp 246 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 2307
imp 4868 4949
all 4950
all 4951
imp 1113 2857
all 4953
all 4954
imp 4955 1145
imp 4956 89
imp 4957 89
imp 246 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 1354 2857
all 4967
all 4968
imp 4969 1373
imp 4970 89
imp 4971 89
imp 246 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 123
imp 4966 4981
imp 147 4982
all 4983
all 4984
all 4985
spec 2313 5 2641
spec 4986 992 4987
spec 4952 5 4988
spec 4934 51 4989
spec 4899 1 4990
mp 4829 4991 2641
imp 274 2333
all 4993
imp 2355 973
all 4995
all 4996
= 231 2369
imp 4998 89
all 4999
imp 5000 89
+ 2374 0
= 17 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5001 5007
imp 5008 89
imp 5009 89
imp 4997 5010
imp 5011 89
imp 5012 89
imp 246 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 2355 865
all 5022
all 5023
imp 5024 2383
imp 5025 89
imp 5026 89
imp 246 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 593 2333
all 5036
= 926 4839
imp 5038 89
all 5039
imp 5040 89
+ 4844 398
= 17 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
imp 4871 5050
imp 5051 89
imp 5052 89
imp 246 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5037 5061
imp 5035 5062
imp 778 1126
all 5064
all 5065
imp 5066 869
imp 5067 89
imp 5068 89
imp 246 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 468 276
all 5078
imp 888 1126
all 5080
all 5081
imp 5082 939
imp 5083 89
imp 5084 89
imp 246 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5079 5093
imp 5077 5094
all 5095
spec 954 5 2641
spec 5096 51 5097
spec 5063 0 5098
imp 102 275
imp 274 5100
all 5101
imp 5102 89
imp 2092 319
imp 5104 89
imp 5105 89
imp 246 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 250 865
all 5115
all 5116
imp 5117 2105
imp 5118 89
imp 5119 89
imp 246 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 593 5100
all 5129
imp 5130 89
imp 5131 5035
imp 5128 5132
imp 5079 89
imp 5082 908
imp 5135 89
imp 5136 89
imp 246 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5134 5145
imp 5077 5146
all 5147
spec 923 5 2641
spec 5148 0 5149
spec 5133 0 5150
spec 330 5 2641
mp 5114 5151 5152
= 51 5
= 51 1
imp 5155 89
imp 1940 5156
spec 204 51 2641
spec 5157 5 5158
mp 4829 5159 2641
refl 5
law 5161
subst 2022 5 51 2641 5162
mp 5154 5160 5163
intro 5164
= 70 0
imp 5166 89
all 5167
imp 5168 89
= 70 17
imp 5170 89
all 5171
imp 5172 89
spec 5101 5 2641
spec 92 5 2641
mp 5173 5174 5175
spec 102 5 2641
mp 5169 5176 5177
mp 4824 5165 5178
intro 5179
mp 5103 5153 5180
mp 5021 5099 5181
imp 4994 2337
imp 2337 4994
imp 5184 89
imp 5183 5185
spec 2342 5 2641
mp 5184 2641 2641
intro 5188
intro 5189
mp 5186 5187 5190
intro 5191
dne 5192
intro 2641
mp 2337 5193 5194
mp 4994 5182 5195
mp 4864 4992 5196
mp 987 5197 2641
intro 5198
imp 5154 89
imp 5156 1940
imp 344 5201
spec 225 51 2641
spec 5202 5 5203
mp 340 5204 2641
refl 51
law 5206
subst 275 51 5 2641 5207
mp 4824 2641 5208
intro 5209
mp 5200 5205 5210
mp 4829 5199 5211
mp 344 2641 5212
intro 5213
imp 5155 344
spec 125 51 2641
spec 5215 1 5216
spec 2395 1 2641
imp 607 315
all 5219
all 5220
* 398 5
s 5222
= 657 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 142
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
imp 5236 89
imp 5221 5237
imp 5238 89
imp 5239 89
imp 246 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
subst 5248 5 51 2641 2641
mp 2394 5218 5249
refl 1
law 5251
subst 1942 1 51 5250 5252
mp 5155 5217 5253
mp 344 2641 5254
intro 5255
mp 4825 5214 5256
intro 5257
dne 5258
intro 5259
intro 5260
gen 5261
gen 5262
mp 2400 4823 5263
intro 5264
= 993 2369
imp 5266 89
all 5267
imp 5268 89
+ 2374 51
= 17 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 5269 5275
imp 5276 89
imp 5277 89
imp 2367 5278
imp 5279 89
imp 5280 89
imp 246 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
= 657 2369
imp 5290 89
all 5291
imp 5292 89
+ 2374 142
= 17 5294
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 5293 5299
imp 5300 89
imp 5301 89
imp 2367 5302
imp 5303 89
imp 5304 89
imp 246 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 2394 119
imp 5313 5314
all 5315
imp 1354 2364
all 5317
all 5318
imp 5319 1867
imp 5320 89
imp 5321 89
imp 246 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5319 1373
imp 5331 89
imp 5332 89
imp 246 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 119
imp 5330 5342
all 5343
all 5344
spec 2165 51 2641
spec 5345 51 5346
spec 5316 1 5347
spec 5315 51 5348
mp 2394 5349 2641
imp 2332 5100
all 5351
imp 250 2364
all 5353
all 5354
imp 5355 319
imp 5356 89
imp 5357 89
imp 246 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5355 2105
imp 5367 89
imp 5368 89
imp 246 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
= 926 2369
imp 5378 89
all 5379
imp 5380 89
+ 2374 398
= 17 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5381 5387
imp 5388 89
imp 5389 89
imp 2367 5390
imp 5391 89
imp 5392 89
imp 246 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5352 5401
imp 5377 5402
imp 778 2364
all 5404
all 5405
imp 5406 869
imp 5407 89
imp 5408 89
imp 246 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 888 2364
all 5418
all 5419
imp 5420 939
imp 5421 89
imp 5422 89
imp 246 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 2357 5431
imp 5417 5432
all 5433
spec 954 51 2641
spec 5434 0 5435
spec 5403 0 5436
spec 330 51 2641
mp 5366 5437 5438
imp 5352 2337
imp 2337 5352
imp 5441 89
imp 5440 5442
spec 2350 0 2641
mp 5441 2641 2641
intro 5445
intro 5446
mp 5443 5444 5447
intro 5448
dne 5449
mp 2337 5450 5194
mp 5352 5439 5451
mp 5289 5350 5452
intro 5453
gen 5454
mp 2396 5265 5455
intro 5456
intro 5194
mp 2346 2641 5458
mp 2332 3121 2641
intro 5460
intro 5461
gen 5462
intro 5463
mp 2347 5459 5464
intro 5465
gen 5466
mp 2351 5457 5467
intro 5468
mp 2338 2641 5458
mp 2339 5470 5464
intro 5471
gen 5472
mp 2343 5469 5473
intro 5474
spec 2327 1 2641
spec 2326 51 5476
mp 2332 5477 2641
spec 97 1 2641
mp 97 5478 5479
intro 5480
gen 5481
mp 2334 5475 5482
intro 5483
= 5 0
imp 5485 89
imp 379 3309
imp 136 5487
spec 229 5 2641
spec 5488 1 5489
imp 207 136
imp 1751 5491
spec 2317 5 2641
spec 5492 1 5493
mp 1703 5494 2641
mp 207 5495 2641
mp 123 5490 5496
spec 2317 1 2641
spec 2316 5 5498
mp 383 5499 2641
mp 5486 5500 2641
mp 219 5497 5501
mp 119 2641 5502
intro 5503
subst 2022 5 0 2641 5162
subst 119 0 5 5505 2641
intro 5506
= 48 17
imp 5508 89
all 5509
imp 5510 89
spec 2323 5 2641
subst 274 1 0 2641 2641
mp 5511 5512 5513
mp 5485 5507 5514
subst 1942 1 5 5515 5252
mp 119 2641 5516
intro 5517
mp 207 5504 5518
intro 5519
dne 5520
mp 119 2641 5521
intro 5522
subst 1942 1 0 2641 5252
subst 3309 0 1 5524 2641
intro 5525
spec 2323 1 2641
subst 383 5 0 2641 2641
mp 2322 5527 5528
mp 206 5526 5529
mp 119 2641 5530
intro 5531
mp 5486 5523 5532
intro 5533
dne 5534
intro 5535
intro 5536
gen 5537
gen 5538
mp 2328 5484 5539
intro 5540
spec 49 1 2641
* 0 5
= 1 5543
refl 48
law 5545
subst 5544 48 5 2641 5546
subst 3309 48 0 5542 5547
mp 5485 2641 5548
intro 5549
gen 5550
mp 2321 2641 5551
intro 5552
dne 5553
intro 5554
gen 5555
mp 2324 5541 5556
intro 5557
+ 163 1
= 5559 17
imp 5560 89
all 5561
imp 5562 89
= 128 163
imp 5564 89
all 5565
imp 5566 89
= 143 161
imp 5568 89
all 5569
imp 5570 89
= 162 5
imp 5572 89
all 5573
imp 5574 89
imp 5575 730
imp 5571 5576
imp 123 4478
imp 4405 5578
all 5579
spec 140 17 2641
spec 5580 70 5581
spec 5577 5 5582
= 143 2475
imp 5584 89
all 5585
imp 5586 89
imp 344 5587
spec 374 17 2641
spec 5588 1 5589
= 0 1
imp 5591 89
imp 5592 344
imp 112 5593
spec 225 0 2641
spec 5594 1 5595
mp 112 5596 4734
refl 0
law 5598
subst 206 0 1 2641 5599
mp 206 2641 5600
intro 5601
mp 5592 5597 5602
mp 344 5590 5603
mp 5567 5583 5604
imp 3310 5575
spec 125 70 2641
spec 5606 5 5607
mp 1700 5608 2641
mp 5563 5605 5609
intro 5610
= 163 353
subst 5612 1 0 2641 3330
subst 3310 3304 0 3338 5613
subst 3309 70 0 5614 3331
mp 5485 2641 5615
intro 5616
mp 207 5611 5617
mp 132 2641 5618
intro 5619
gen 5620
mp 1702 2641 5621
intro 5622
dne 5623
intro 5624
intro 5625
gen 5626
gen 5627
mp 2318 5558 5628
intro 5629
= 25 150
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 132 5635
+ 818 464
= 184 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 2857
all 5642
all 5643
+ 614 127
s 5645
* 5646 5
s 5647
= 657 5648
imp 5649 89
all 5650
imp 5651 89
* 1 5648
+ 5653 142
= 17 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5652 5659
imp 5660 89
imp 5661 89
imp 5644 5662
imp 5663 89
imp 5664 89
imp 246 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
+ 1190 266
= 184 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 2946
all 5679
all 5680
+ 785 142
s 5682
* 5683 5
s 5684
= 760 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 127
= 17 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
imp 5698 89
imp 5681 5699
imp 5700 89
imp 5701 89
imp 246 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
= 8 148
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 730 5715
imp 5716 89
imp 5710 5717
+ 1391 266
= 184 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 1485
all 5724
all 5725
+ 818 142
s 5727
* 5728 5
s 5729
= 760 5730
imp 5731 89
all 5732
imp 5733 89
* 1 5730
+ 5735 127
= 17 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5734 5741
imp 5742 89
imp 5743 89
imp 5726 5744
imp 5745 89
imp 5746 89
imp 246 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
+ 464 17
= 8 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 4478 5761
imp 5762 89
imp 5755 5763
all 5764
imp 1189 2857
all 5766
all 5767
imp 5768 1227
imp 5769 89
imp 5770 89
imp 246 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 1546 2946
all 5780
all 5781
imp 5782 2873
imp 5783 89
imp 5784 89
imp 246 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
+ 1467 266
= 184 5794
imp 5795 89
all 5796
imp 5797 89
v n14
= 59 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 276
all 5804
imp 5805 296
imp 5805 89
imp 5807 310
imp 5808 89
imp 5806 5809
imp 5810 89
imp 265 5811
imp 5798 5812
all 5813
all 5814
+ 1190 142
s 5816
* 5817 5
s 5818
= 760 5819
imp 5820 89
all 5821
imp 5822 89
* 1 5819
+ 5824 127
= 17 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5823 5830
imp 5831 89
imp 5832 89
imp 5815 5833
imp 5834 89
imp 5835 89
imp 246 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 2271
all 5845
all 5846
imp 5793 5847
imp 778 1485
all 5849
all 5850
imp 5851 869
imp 5852 89
imp 5853 89
imp 246 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
v n15
= 59 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 276
all 5868
imp 5869 296
imp 5869 89
imp 5871 310
imp 5872 89
imp 5870 5873
imp 5874 89
imp 265 5875
imp 2218 5876
all 5877
all 5878
imp 5879 2252
imp 5880 89
imp 5881 89
imp 246 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 2271
all 5891
all 5892
imp 5862 5893
all 5894
spec 2277 464 2641
spec 5895 142 5896
spec 5848 17 5897
mp 5779 5898 2641
spec 5765 1 5899
spec 5718 5 5900
imp 607 2946
all 5902
all 5903
= 1210 5223
imp 5905 89
all 5906
imp 5907 89
+ 5228 464
= 17 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 5908 5914
imp 5915 89
imp 5916 89
imp 5904 5917
imp 5918 89
imp 5919 89
imp 246 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
= 1 571
refl 143
law 5930
subst 5929 143 127 2641 5931
subst 5928 127 143 5932 2641
mp 5673 5901 5933
mp 132 2641 2641
intro 5935
intro 5936
mp 5636 5934 5937
intro 5938
dne 5939
mp 132 2641 5940
intro 5941
gen 5942
mp 146 2641 5943
intro 5944
dne 5945
intro 5946
intro 5947
intro 5948
gen 5949
gen 5950
gen 5951
gen 5952
gen 5953
mp 2314 5630 5954
intro 5955
+ 785 884
= 184 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 2231
all 5962
all 5963
+ 266 656
s 5965
* 5966 5
s 5967
= 760 5968
imp 5969 89
all 5970
imp 5971 89
* 1 5968
+ 5973 127
= 17 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5972 5979
imp 5980 89
imp 5981 89
imp 5964 5982
imp 5983 89
imp 5984 89
imp 246 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
+ 127 183
= 8 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 136 5999
imp 6000 89
imp 5993 6001
all 6002
imp 2273 6003
all 6004
+ 614 0
= 184 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 1126
all 6011
all 6012
+ 464 0
s 6014
* 6015 5
s 6016
= 760 6017
imp 6018 89
all 6019
imp 6020 89
* 1 6017
+ 6022 127
= 17 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6021 6028
imp 6029 89
imp 6030 89
imp 6013 6031
imp 6032 89
imp 6033 89
imp 246 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
+ 17 0
= 8 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 123 6048
imp 6049 89
imp 6042 6050
all 6051
ind 2273
imp 3309 136
spec 125 5 2641
spec 6054 1 6055
= 1210 1131
imp 6057 89
all 6058
imp 6059 89
+ 1136 464
= 17 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6060 6066
imp 6067 89
imp 6068 89
imp 2281 6069
imp 6070 89
imp 6071 89
imp 246 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 2281 1619
imp 6081 89
imp 6082 89
imp 246 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 3309
imp 6080 6092
imp 5768 1592
imp 6094 89
imp 6095 89
imp 246 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
= 760 1213
imp 6105 89
all 6106
imp 6107 89
+ 1218 127
= 17 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6108 6114
imp 6115 89
imp 6116 89
imp 5768 6117
imp 6118 89
imp 6119 89
imp 246 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 119
imp 6104 6129
all 6130
imp 1354 2946
all 6132
all 6133
imp 6134 1867
imp 6135 89
imp 6136 89
imp 246 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6134 1373
imp 6146 89
imp 6147 89
imp 246 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 119
imp 6145 6157
all 6158
all 6159
spec 2165 127 2641
spec 6160 17 6161
spec 6131 5 6162
spec 6093 1 6163
mp 2160 6164 2641
imp 607 2231
all 6166
all 6167
imp 6168 5237
imp 6169 89
imp 6170 89
imp 246 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
add0 17
law 6180
subst 6179 6043 17 6181 2641
mp 2133 6165 6182
mp 119 6056 6183
mp 123 2641 6184
= 1 3333
spec 125 1 2641
spec 124 3333 6187
= 1 6043
refl 3333
law 6190
subst 6189 3333 5 3335 6191
subst 2022 5 1 6183 5162
subst 119 5 3333 6192 6193
mp 6186 6188 6194
mp 6047 6185 6195
intro 6196
intro 6197
gen 6198
mp 6052 6053 6199
+ 818 614
= 184 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 2857
all 6206
all 6207
+ 614 464
s 6209
* 6210 5
s 6211
= 760 6212
imp 6213 89
all 6214
imp 6215 89
* 1 6212
+ 6217 127
= 17 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6216 6223
imp 6224 89
imp 6225 89
imp 6208 6226
imp 6227 89
imp 6228 89
imp 246 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 778 2946
all 6240
all 6241
imp 6242 869
imp 6243 89
imp 6244 89
imp 246 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
spec 959 142 2641
spec 6256 150 6257
= 143 17
imp 6259 89
all 6260
imp 6261 89
+ 142 398
= 25 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6262 6268
imp 6269 89
= 8 4360
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 730 6275
imp 6276 89
= 59 2235
imp 6278 89
all 6279
imp 6280 89
imp 6281 275
imp 964 6282
all 6283
imp 6284 89
+ 464 656
= 8 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 4478 6291
imp 6292 89
imp 6284 209
imp 6285 119
imp 6295 89
imp 6294 6296
s 6201
= 184 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 2857
all 6303
all 6304
s 6210
* 6306 5
s 6307
= 657 6308
imp 6309 89
all 6310
imp 6311 89
* 1 6308
+ 6313 142
= 17 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6312 6319
imp 6320 89
imp 6321 89
imp 6305 6322
imp 6323 89
imp 6324 89
imp 246 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
+ 1190 785
= 184 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 2946
all 6339
all 6340
s 2214
* 6342 5
s 6343
= 657 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 142
= 17 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
imp 6357 89
imp 6341 6358
imp 6359 89
imp 6360 89
imp 246 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
s 6334
= 184 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 2946
all 6375
all 6376
s 6342
* 6378 5
s 6379
= 760 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 127
= 17 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
imp 6393 89
imp 6377 6394
imp 6395 89
imp 6396 89
imp 246 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
= 59 6209
imp 6406 89
all 6407
imp 6408 89
imp 6409 275
imp 856 6410
all 6411
imp 6412 2202
imp 6412 89
imp 6414 1942
imp 6415 89
imp 6413 6416
imp 6417 89
imp 6405 6418
imp 6369 6419
+ 1391 818
= 184 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 1485
all 6426
all 6427
* 6298 5
s 6429
= 657 6430
imp 6431 89
all 6432
imp 6433 89
* 1 6430
+ 6435 142
= 17 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6434 6441
imp 6442 89
imp 6443 89
imp 6428 6444
imp 6445 89
imp 6446 89
imp 246 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
s 6421
= 184 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 1485
all 6461
all 6462
s 6298
* 6464 5
s 6465
= 760 6466
imp 6467 89
all 6468
imp 6469 89
* 1 6466
+ 6471 127
= 17 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6470 6477
imp 6478 89
imp 6479 89
imp 6463 6480
imp 6481 89
imp 6482 89
imp 246 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
= 59 2214
imp 6492 89
all 6493
imp 6494 89
imp 6495 275
imp 1117 6496
all 6497
imp 6498 2202
imp 6498 89
imp 6500 1942
imp 6501 89
imp 6499 6502
imp 6503 89
imp 6491 6504
imp 6455 6505
all 6506
imp 1354 5812
all 6508
all 6509
imp 6510 1867
imp 6511 89
imp 6512 89
imp 246 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 2170 5812
all 6522
all 6523
imp 6524 2190
imp 6525 89
imp 6526 89
imp 246 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 2222 1107
all 6536
imp 6537 2202
imp 6537 89
imp 6539 1942
imp 6540 89
imp 6538 6541
imp 6542 89
imp 6535 6543
imp 6521 6544
all 6545
all 6546
spec 2212 464 2641
spec 6547 148 6548
spec 6507 1 6549
spec 6420 5 6550
mp 6237 6551 2641
+ 142 183
s 148
+ 464 398
= 6555 1
+ 51 4146
+ 464 127
s 6558
= 1 6559
= 6559 1
+ 4146 51
+ 127 464
+ 6563 51
= 6564 1
+ 51 142
+ 17 6566
+ 127 231
+ 51 128
= 6568 6569
+ 142 8
+ 5 143
= 6571 6572
all 6573
spec 34 17 2641
spec 6574 51 6575
spec 6570 142 6576
+ 142 51
+ 17 6578
+ 464 51
+ 127 6580
= 6581 128
spec 3564 51 3565
refl 6579
law 6584
subst 6582 6578 6566 6583 6585
+ 6563 1
+ 127 3562
= 6587 6588
= 4386 6571
all 6590
spec 23 17 2641
spec 6591 142 6592
spec 6589 51 6593
subst 6565 6579 6567 6586 6594
subst 6565 6567 6557 6577 6595
s 4146
= 1 6564
+ 4146 0
s 6599
+ 6563 0
s 6601
= 6602 208
add0 4146
law 6604
refl 6600
law 6606
subst 6603 6599 4146 6605 6607
addS 4146 0
law 6609
subst 6565 6600 6597 6608 6610
refl 6562
law 6612
subst 6598 6562 6597 6611 6613
= 6559 208
spec 3564 17 3565
refl 6554
law 6617
subst 6615 148 4146 6616 6618
subst 6561 6597 6562 6614 6619
subst 6561 6562 6557 6596 6620
subst 6560 6554 6557 6621 6618
+ 51 17
+ 142 6623
+ 51 127
+ 464 6625
= 6626 1
+ 51 148
+ 51 6558
= 6629 231
refl 6628
law 6631
subst 6630 148 4146 6616 6632
+ 464 231
+ 51 3562
= 6634 6635
spec 3838 51 3839
spec 6636 17 6637
subst 6627 6628 6557 6633 6638
= 6555 3562
= 398 1
+ 17 51
spec 3882 51 3883
+ 127 51
= 1 6644
= 6644 1
s 6043
+ 127 0
s 6648
= 6649 208
refl 6647
law 6651
subst 6650 6043 17 6181 6652
addS 17 0
law 6654
subst 6646 6647 183 6653 6655
refl 6642
law 6657
subst 6645 6642 183 6656 6658
subst 6641 6642 6623 6643 6659
refl 6553
law 6661
subst 6640 183 6623 6660 6662
subst 6556 6624 6557 6639 6663
subst 6556 6557 6554 6622 6664
subst 5928 6553 6554 6665 2641
mp 6333 6552 6666
mp 6295 2641 2641
intro 6668
intro 6669
mp 6297 6667 6670
intro 6671
dne 6672
mp 6285 6673 2641
subst 2022 5 1 6674 5162
= 8 6263
imp 6676 89
all 6677
imp 6678 89
mp 730 2641 2641
= 4361 6263
imp 6681 89
all 6682
imp 6683 89
= 25 4421
imp 6685 89
all 6686
imp 6687 89
imp 4430 123
imp 6688 6689
spec 140 1 2641
spec 139 2264 6691
spec 6690 5994 6692
mp 6274 6693 2641
= 128 398
imp 6695 89
all 6696
imp 6697 89
= 143 142
imp 6699 89
all 6700
imp 6701 89
= 4426 571
imp 6703 89
all 6704
imp 6705 89
imp 730 6706
imp 4587 6707
+ 266 17
+ 6709 1
+ 266 5
= 6710 6711
imp 6712 89
all 6713
imp 6714 89
imp 123 6715
imp 4591 6716
all 6717
= 4081 127
imp 6719 89
all 6720
imp 6721 89
+ 614 17
+ 6723 1
= 6724 150
imp 6725 89
all 6726
imp 6727 89
imp 123 6728
imp 6722 6729
all 6730
all 6731
spec 159 127 2641
spec 6732 127 6733
spec 6718 17 6734
spec 6708 183 6735
spec 107 127 2641
mp 6702 6736 6737
spec 117 17 2641
mp 6698 6738 6739
mp 6684 6694 6740
mp 6679 6680 6741
intro 6742
subst 6293 1 5 6675 6743
mp 6270 2641 6744
intro 6745
mp 6294 2641 2641
intro 6747
intro 6748
mp 6297 6667 6749
intro 6750
dne 6751
mp 6284 6752 2641
subst 2022 5 208 6753 5162
= 7 6263
imp 6755 89
all 6756
imp 6757 89
= 143 6
imp 6759 89
all 6760
imp 6761 89
= 3835 17
imp 6763 89
all 6764
imp 6765 89
= 3835 5
imp 6767 89
all 6768
imp 6769 89
imp 123 6770
imp 6766 6771
all 6772
spec 140 127 2641
spec 6773 1 6774
spec 5579 208 6775
mp 730 6776 2641
spec 117 1 2641
mp 117 6777 6778
mp 6762 2641 6779
= 7 6
imp 6781 89
all 6782
imp 6783 89
= 184 183
imp 6785 89
all 6786
imp 6787 89
imp 201 201
imp 6788 6789
= 760 17
imp 6791 89
all 6792
imp 6793 89
= 760 5
imp 6795 89
all 6796
imp 6797 89
imp 123 6798
imp 6794 6799
all 6800
spec 140 208 2641
spec 6801 208 6802
spec 6790 5994 6803
= 208 208
= 6 1
imp 6806 201
spec 125 208 2641
spec 6807 208 6808
refl 208
law 6810
mp 6805 6809 6811
mp 6784 6804 6812
s 4360
+ 6814 1
= 6815 6263
imp 6816 89
all 6817
imp 6818 89
= 7 6814
imp 6820 89
all 6821
imp 6822 89
s 4421
= 184 6824
imp 6825 89
all 6826
imp 6827 89
+ 6824 1
= 6829 5
imp 6830 89
all 6831
imp 6832 89
imp 6833 201
imp 6828 6834
s 2264
spec 6801 6836 6802
spec 6835 5994 6837
spec 190 1 2641
spec 189 2264 6839
mp 6274 6840 2641
mp 6823 6838 6841
= 6836 5994
= 6814 1
imp 6844 6833
spec 125 6836 2641
spec 6845 5994 6846
+ 51 4451
= 1 6263
= 6263 1
+ 127 6623
+ 142 6625
= 6852 1
+ 51 2264
+ 51 4360
= 6855 231
refl 6854
law 6857
subst 6856 2264 4451 4461 6858
+ 142 231
+ 51 143
= 6860 6861
+ 464 8
+ 5 3562
= 6863 6864
all 6865
spec 34 127 2641
spec 6866 51 6867
spec 6862 17 6868
subst 6853 6854 6848 6859 6869
= 6263 143
refl 5994
law 6872
subst 6871 183 6623 6660 6873
subst 6850 6851 6848 6870 6874
subst 6849 5994 6848 6875 6873
+ 4451 51
+ 4379 51
= 6878 1
+ 17 6625
spec 6570 127 6576
+ 17 6644
+ 127 6578
= 6883 128
spec 3424 51 3425
refl 6882
law 6886
subst 6884 6644 6625 6885 6887
+ 127 143
= 4380 6889
spec 6591 127 6592
spec 6890 51 6891
subst 6879 6882 6880 6888 6892
subst 6879 6880 6848 6881 6893
s 4451
= 1 6878
+ 4451 0
s 6897
+ 4379 0
s 6899
= 6900 208
add0 4451
law 6902
refl 6898
law 6904
subst 6901 6897 4451 6903 6905
addS 4451 0
law 6907
subst 6879 6898 6895 6906 6908
refl 6877
law 6910
subst 6896 6877 6895 6909 6911
= 6814 208
refl 6836
law 6914
subst 6913 2264 4451 4461 6915
subst 6844 6895 6877 6912 6916
subst 6844 6877 6848 6894 6917
subst 6844 6848 5994 6876 6918
mp 6843 6847 6919
mp 6819 6842 6920
mp 6758 6813 6921
mp 6758 6780 6922
intro 6923
subst 6293 208 5 6754 6924
mp 6270 2641 6925
intro 6926
mp 6285 6746 6927
intro 6928
dne 6929
intro 6930
mp 6274 2641 2641
intro 6932
intro 6933
mp 6276 2641 6934
intro 6935
dne 6936
mp 6274 6931 6937
intro 6938
intro 6680
intro 6940
mp 6276 2641 6941
intro 6942
dne 6943
mp 730 6939 6944
intro 6945
= 760 6344
imp 6947 89
all 6948
imp 6949 89
+ 6349 127
= 17 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6950 6956
imp 6957 89
imp 6958 89
imp 6341 6959
imp 6960 89
imp 6961 89
imp 246 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
= 8 4421
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 4478 6975
imp 6976 89
imp 6970 6977
spec 6978 1 2641
mp 6237 6979 2641
mp 6277 6946 6980
mp 6270 2641 6981
intro 6982
gen 6983
mp 6239 6258 6984
intro 6985
dne 6986
intro 6987
gen 6988
intro 6989
gen 6990
mp 6005 6200 6991
intro 6992
gen 6993
gen 6994
gen 6995
mp 2278 5956 6996
intro 6997
+ 892 1
= 6999 2176
imp 7000 89
all 7001
imp 7002 89
+ 2181 656
= 17 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7003 7009
imp 7010 89
imp 7011 89
imp 2173 7012
imp 7013 89
imp 7014 89
imp 246 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 1990 2231
all 7024
all 7025
= 657 1996
imp 7027 89
all 7028
imp 7029 89
+ 2001 142
= 17 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7030 7036
imp 7037 89
imp 7038 89
imp 7026 7039
imp 7040 89
imp 7041 89
imp 246 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
= 760 1996
imp 7051 89
all 7052
imp 7053 89
+ 2001 127
= 17 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
imp 7062 89
imp 7026 7063
imp 7064 89
imp 7065 89
imp 246 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 119
imp 7050 7075
= 184 2950
imp 7077 89
all 7078
imp 7079 89
imp 7080 2857
all 7081
all 7082
s 1211
* 7084 5
s 7085
= 657 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 142
= 17 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
imp 7099 89
imp 7083 7100
imp 7101 89
imp 7102 89
imp 246 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
= 760 7086
imp 7112 89
all 7113
imp 7114 89
+ 7091 127
= 17 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7115 7121
imp 7122 89
imp 7123 89
imp 7083 7124
imp 7125 89
imp 7126 89
imp 246 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 119
imp 7111 7136
all 7137
spec 6160 183 6161
spec 7138 1 7139
spec 7076 6 7140
mp 2201 7141 2641
= 926 1996
imp 7143 89
all 7144
imp 7145 89
+ 2001 398
= 17 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7146 7152
imp 7153 89
imp 7154 89
imp 7026 7155
imp 7156 89
imp 7157 89
imp 246 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 2907 7166
imp 6091 7167
imp 778 2857
all 7169
all 7170
imp 7171 869
imp 7172 89
imp 7173 89
imp 246 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 888 2857
all 7183
all 7184
imp 7185 939
imp 7186 89
imp 7187 89
imp 246 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 966 7196
imp 7182 7197
all 7198
spec 954 127 2641
spec 7199 17 7200
spec 7168 5 7201
mp 2160 7202 2641
mp 1109 7203 2641
mp 7023 7142 7204
intro 7205
mp 2203 2641 7206
= 657 2176
imp 7208 89
all 7209
imp 7210 89
+ 2181 142
= 17 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7211 7217
imp 7218 89
imp 7219 89
imp 2173 7220
imp 7221 89
imp 7222 89
imp 246 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
spec 7076 5 7140
mp 2201 7232 2641
imp 2907 89
imp 7234 7074
imp 6091 7235
imp 7185 908
imp 7237 89
imp 7238 89
imp 246 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 968 7247
imp 7182 7248
all 7249
spec 923 127 2641
spec 7250 17 7251
spec 7236 5 7252
mp 2160 7253 2641
mp 2135 7254 2641
mp 7231 7233 7255
intro 7256
mp 2204 7207 7257
intro 7258
intro 7259
intro 7260
gen 7261
gen 7262
gen 7263
gen 7264
mp 2213 6998 7265
intro 7266
imp 2201 119
imp 7231 7268
all 7269
all 7270
imp 2164 7271
all 7272
= 657 233
imp 7274 89
all 7275
imp 7276 89
+ 238 142
= 17 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 89
imp 5117 7286
imp 7287 89
imp 7288 89
imp 246 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 5128 119
imp 7297 7298
all 7299
all 7300
ind 2164
imp 250 1126
all 7303
all 7304
imp 7305 2105
imp 7306 89
imp 7307 89
imp 246 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 206
spec 2118 17 2641
spec 7317 1 7318
mp 5128 7319 2641
subst 1942 1 0 7320 5252
spec 7317 5 7318
mp 7297 7322 2641
subst 3309 0 1 7321 7323
intro 7324
intro 7325
gen 7326
gen 7327
mp 7301 7302 7328
= 17 208
imp 2907 7330
imp 7234 3309
imp 7332 89
imp 7331 7333
imp 7334 89
imp 7335 89
imp 6091 7336
imp 7337 89
imp 7338 89
all 7339
imp 2910 209
imp 2910 89
imp 7342 119
imp 7343 89
imp 7341 7344
imp 7345 89
imp 7346 89
imp 6128 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7074 7352
imp 4794 209
imp 4794 89
imp 7355 119
imp 7356 89
imp 7354 7357
imp 7358 89
imp 7359 89
imp 6156 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7247 7365
all 7366
spec 2148 127 2641
spec 7367 17 7368
spec 7353 5 7369
mp 7231 7370 2641
imp 2910 7330
imp 7342 3309
imp 7373 89
imp 7372 7374
imp 7375 89
imp 7376 89
imp 6128 7377
imp 7378 89
imp 7379 89
all 7380
imp 2929 209
imp 2929 89
imp 7383 119
imp 7384 89
imp 7382 7385
imp 7386 89
imp 7387 89
imp 5793 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7135 7393
imp 888 2946
all 7395
all 7396
imp 7397 908
imp 7398 89
imp 7399 89
imp 246 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 1354 1485
all 7409
all 7410
imp 7411 1373
imp 7412 89
imp 7413 89
imp 246 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 2985 209
imp 2985 89
imp 7424 119
imp 7425 89
imp 7423 7426
imp 7427 89
imp 7428 89
imp 7422 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7408 7434
all 7435
spec 2148 142 2641
spec 7436 127 7437
spec 7394 5 7438
mp 7050 7439 2641
= 127 17
mp 7373 2641 2641
intro 7442
intro 7443
mp 7375 2641 7444
intro 7445
dne 7446
mp 7342 7447 2641
subst 4367 17 1 7448 4369
imp 5782 1565
imp 7450 89
imp 7451 89
imp 246 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 5793 3309
imp 7460 7461
imp 2933 1485
all 7463
all 7464
imp 7465 2966
imp 7466 89
imp 7467 89
imp 246 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
= 760 2952
imp 7477 89
all 7478
imp 7479 89
+ 2957 127
= 17 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7480 7486
imp 7487 89
imp 7488 89
imp 7465 7489
imp 7490 89
imp 7491 89
imp 246 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 119
imp 7476 7501
all 7502
spec 7503 5 2641
spec 7462 1 7504
mp 6104 7505 2641
mp 6128 7506 2641
subst 3309 1 17 7449 7507
= 127 6
imp 2910 7509
= 127 5
imp 7342 7511
imp 7512 89
imp 7510 7513
mp 7512 2641 2641
intro 7515
intro 7516
mp 7514 2641 7517
intro 7518
dne 7519
mp 7342 7520 2641
subst 4499 5 17 7508 7521
mp 7441 2641 7522
intro 7523
= 183 1
mp 7372 2641 2641
intro 7526
intro 7527
mp 7375 2641 7528
intro 7529
dne 7530
mp 2910 7531 2641
subst 4367 17 208 7532 4369
= 183 208
refl 6
law 7535
subst 7534 5 1 7507 7536
subst 7525 208 17 7533 7537
mp 7510 2641 2641
intro 7539
intro 7540
mp 7514 2641 7541
intro 7542
dne 7543
mp 2910 7544 2641
subst 4499 6 17 7538 7545
mp 7441 2641 7546
intro 7547
mp 7342 7524 7548
intro 7549
dne 7550
intro 7551
mp 7376 2641 2641
intro 7553
intro 7554
mp 7378 2641 7555
intro 7556
dne 7557
mp 7376 7552 7558
intro 7559
mp 6128 2641 2641
intro 7561
intro 7562
mp 7378 2641 7563
intro 7564
dne 7565
mp 6128 7560 7566
intro 7567
mp 7379 7568 2641
mp 7441 2641 7569
intro 7570
gen 7571
mp 7381 7440 7572
intro 7573
dne 7574
intro 7575
mp 7335 2641 2641
intro 7577
intro 7578
mp 7337 2641 7579
intro 7580
dne 7581
mp 7335 7576 7582
intro 7583
mp 6091 2641 2641
intro 7585
intro 7586
mp 7337 2641 7587
intro 7588
dne 7589
mp 6091 7584 7590
intro 7591
mp 7338 7592 2641
mp 37 2641 7593
intro 7594
gen 7595
mp 7340 7371 7596
intro 7597
dne 7598
intro 7599
intro 7600
gen 7601
gen 7602
intro 7603
gen 7604
mp 7273 7329 7605
gen 7606
mp 2166 7267 7607
intro 7608
imp 7340 89
= 127 208
imp 2910 7611
imp 7342 1960
imp 7613 89
imp 7612 7614
imp 7615 89
imp 7616 89
imp 6128 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
* 658 17
s 7623
= 7 7624
imp 7625 89
all 7626
imp 7627 89
* 1 7624
+ 7629 5
= 127 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7628 7635
imp 7636 89
imp 7637 89
all 7638
= 464 258
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 256 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
all 7649
spec 435 5 2641
spec 7650 1 7651
spec 433 127 7652
= 142 208
imp 2929 7654
imp 7383 4499
imp 7656 89
imp 7655 7657
imp 7658 89
imp 7659 89
imp 5793 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
spec 7663 1 2641
= 142 239
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 237 7671
imp 7672 89
= 266 258
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 256 7678
imp 7679 89
= 266 289
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 287 7685
imp 7686 89
imp 2224 7687
= 266 303
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 302 7693
imp 7694 89
imp 2226 7695
imp 7696 89
imp 7688 7697
imp 7698 89
imp 7680 7699
imp 1113 7700
all 7701
all 7702
= 184 1131
imp 7704 89
all 7705
imp 7706 89
+ 1136 17
= 142 7708
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 7707 7713
imp 7714 89
imp 7715 89
imp 7703 7716
imp 7717 89
imp 7718 89
imp 7673 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
spec 6126 17 2641
* 51 17
s 7726
= 231 7727
imp 7728 89
all 7729
imp 7730 89
* 1 7727
+ 7732 0
= 127 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 7731 7738
imp 7739 89
* 281 142
s 7741
= 280 7742
imp 7743 89
all 7744
imp 7745 89
* 1 7742
+ 7747 6
= 464 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 7746 7753
imp 7754 89
imp 1119 7755
= 7 7742
imp 7757 89
all 7758
imp 7759 89
+ 7747 5
= 464 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 7760 7766
imp 7767 89
imp 1121 7768
imp 7769 89
imp 7756 7770
imp 7771 89
imp 842 7772
imp 1354 7773
all 7774
all 7775
imp 7776 7638
imp 7777 89
imp 7778 89
imp 7740 7779
imp 7780 89
spec 7722 5 2641
mp 7740 2641 2641
= 760 1489
imp 7784 89
all 7785
imp 7786 89
= 7 484
imp 7788 89
all 7789
imp 7790 89
* 1 484
+ 7792 5
= 266 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7791 7798
imp 7799 89
* 925 464
s 7801
= 280 7802
imp 7803 89
all 7804
imp 7805 89
* 1 7802
+ 7807 6
= 266 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 7806 7813
imp 7814 89
imp 6537 7815
= 7 7802
imp 7817 89
all 7818
imp 7819 89
+ 7807 5
= 266 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7820 7826
imp 7827 89
imp 6539 7828
imp 7829 89
imp 7816 7830
imp 7831 89
imp 7800 7832
imp 7787 7833
* 281 266
s 7835
= 280 7836
imp 7837 89
all 7838
imp 7839 89
* 1 7836
+ 7841 6
= 614 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7840 7847
imp 7848 89
imp 2850 7849
= 7 7836
imp 7851 89
all 7852
imp 7853 89
+ 7841 5
= 614 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7854 7860
imp 7861 89
imp 2852 7862
imp 7863 89
imp 7850 7864
imp 7865 89
imp 623 7866
imp 7080 7867
all 7868
spec 7869 5 2641
spec 7834 1 7870
= 4081 1211
imp 7872 89
all 7873
imp 7874 89
= 760 785
imp 7876 89
all 7877
imp 7878 89
= 4135 5
imp 7880 89
all 7881
imp 7882 89
imp 7883 6798
imp 7879 7884
= 657 17
imp 7886 89
all 7887
imp 7888 89
= 657 5
imp 7890 89
all 7891
imp 7892 89
imp 123 7893
imp 7889 7894
all 7895
spec 140 6 2641
spec 7896 266 7897
spec 7885 884 7898
mp 1354 7899 2641
spec 117 266 2641
mp 7875 7900 7901
mp 2170 7871 7902
mp 842 7903 2641
intro 7904
intro 7905
gen 7906
gen 7907
mp 7776 2641 7908
mp 7637 7909 2641
intro 7910
mp 7778 7783 7911
intro 7912
mp 7781 7782 7913
intro 7914
mp 7724 7725 7915
intro 7916
mp 6128 2641 7917
* 2174 17
s 7919
= 280 7920
imp 7921 89
all 7922
imp 7923 89
* 1 7920
+ 7925 6
= 127 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7924 7931
imp 7932 89
= 657 7920
imp 7934 89
all 7935
imp 7936 89
+ 7925 142
= 127 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7937 7943
imp 7944 89
* 1994 127
s 7946
= 1210 7947
imp 7948 89
all 7949
imp 7950 89
* 1 7947
+ 7952 464
= 142 7953
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 7951 7958
imp 7959 89
= 7 7947
imp 7961 89
all 7962
imp 7963 89
+ 7952 5
= 142 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7964 7970
imp 7971 89
imp 7972 4499
imp 7960 7973
* 7084 142
s 7975
= 184 7976
imp 7977 89
all 7978
imp 7979 89
* 1 7976
+ 7981 17
= 464 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7980 7987
imp 7988 89
= 7 7976
imp 7990 89
all 7991
imp 7992 89
+ 7981 5
= 464 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7993 7999
imp 8000 89
imp 8001 119
imp 7989 8002
all 8003
= 184 484
imp 8005 89
all 8006
imp 8007 89
+ 7792 17
= 266 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8008 8014
imp 8015 89
imp 7800 119
imp 8016 8017
all 8018
all 8019
= 614 558
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 556 8025
imp 8026 89
= 614 712
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 711 8032
imp 8033 89
imp 8034 119
imp 8027 8035
all 8036
all 8037
all 8038
spec 725 17 2641
spec 8039 5 8040
spec 8020 656 8041
spec 8004 127 8042
spec 7974 208 8043
mp 7945 8044 2641
imp 2910 7933
= 7 7920
imp 8047 89
all 8048
imp 8049 89
+ 7925 5
= 127 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 8050 8056
imp 8057 89
imp 7342 8058
imp 8059 89
imp 8046 8060
= 1210 658
imp 8062 89
all 8063
imp 8064 89
+ 884 1
= 8066 884
imp 8067 89
all 8068
imp 8069 89
* 884 127
s 8071
= 7 8072
imp 8073 89
all 8074
imp 8075 89
* 1 8072
+ 8077 5
= 142 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8076 8083
imp 8084 89
= 280 7947
imp 8086 89
all 8087
imp 8088 89
+ 7952 6
= 142 8090
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 8089 8095
imp 8096 89
imp 2929 8097
imp 7383 7972
imp 8099 89
imp 8098 8100
imp 8101 89
imp 8085 8102
imp 8070 8103
imp 2170 7773
all 8105
spec 8106 142 2641
spec 8104 1 8107
spec 107 656 2641
mp 8065 8108 8109
mp 7637 8110 2641
mp 8046 2641 2641
intro 8112
intro 8113
mp 8061 8111 8114
intro 8115
dne 8116
mp 2910 8117 2641
mp 7933 8045 8118
intro 8119
mp 7612 2641 8120
spec 7974 1 8043
mp 7945 8122 2641
mp 8059 2641 2641
intro 8124
intro 8125
mp 8061 8111 8126
intro 8127
dne 8128
mp 7342 8129 2641
mp 8058 8123 8130
intro 8131
mp 7613 8121 8132
intro 8133
mp 7616 7918 8134
intro 8135
mp 7619 7666 8136
intro 8137
mp 7665 2641 8138
intro 8139
gen 8140
mp 7639 7653 8141
intro 8142
dne 8143
intro 8144
mp 907 2641 2641
intro 8146
intro 8147
mp 909 2641 8148
intro 8149
dne 8150
mp 907 8145 8151
intro 8152
mp 891 2641 2641
intro 8154
intro 8155
mp 909 2641 8156
intro 8157
dne 8158
mp 891 8153 8159
intro 8160
mp 910 2641 2641
intro 8162
intro 8163
mp 912 2641 8164
intro 8165
dne 8166
mp 910 8161 8167
intro 8168
mp 246 2641 2641
intro 8170
intro 8171
mp 912 2641 8172
intro 8173
dne 8174
mp 246 8169 8175
intro 8176
mp 913 8177 2641
mp 7622 2641 8178
intro 8179
gen 8180
mp 915 2641 8181
intro 8182
dne 8183
mp 7610 2641 8184
intro 8185
gen 8186
mp 918 2641 8187
intro 8188
dne 8189
intro 8190
gen 8191
gen 8192
gen 8193
mp 2149 7609 8194
intro 8195
= 657 7727
imp 8197 89
all 8198
imp 8199 89
+ 7732 142
= 127 8201
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 8200 8206
imp 8207 89
= 7 7727
imp 8209 89
all 8210
imp 8211 89
+ 7732 5
= 127 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8212 8218
imp 8219 89
imp 8220 1960
imp 8208 8221
* 51 127
s 8223
= 184 8224
imp 8225 89
all 8226
imp 8227 89
* 1 8224
+ 8229 17
= 142 8230
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 8228 8235
imp 8236 89
= 7 8224
imp 8238 89
all 8239
imp 8240 89
+ 8229 5
= 142 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8241 8247
imp 8248 89
imp 8249 119
imp 8237 8250
all 8251
= 266 558
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 556 8257
imp 8258 89
= 266 712
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 711 8264
imp 8265 89
imp 8266 119
imp 8259 8267
all 8268
all 8269
all 8270
spec 725 5 2641
spec 8271 1 8272
spec 723 0 8273
spec 8252 17 8274
spec 8222 0 8275
mp 2104 8276 2641
mp 246 8277 2641
intro 8278
mp 2104 2641 2641
intro 8280
intro 8281
mp 2106 2641 8282
intro 8283
dne 8284
mp 2104 8279 8285
intro 8286
mp 2092 2641 2641
intro 8288
intro 8289
mp 2106 2641 8290
intro 8291
dne 8292
mp 2092 8287 8293
intro 8294
mp 2107 2641 2641
intro 8296
intro 8297
mp 2109 2641 8298
intro 8299
dne 8300
mp 2107 8295 8301
intro 8302
mp 2109 2641 8172
intro 8304
dne 8305
mp 246 8303 8306
intro 8307
mp 2110 8308 2641
mp 4366 2641 8309
intro 8310
gen 8311
mp 2112 2641 8312
intro 8313
dne 8314
mp 5485 2641 8315
intro 8316
gen 8317
mp 2115 2641 8318
intro 8319
dne 8320
intro 8321
gen 8322
gen 8323
mp 2119 8196 8324
intro 8325
imp 2902 89
all 8327
imp 8328 89
imp 8329 2581
imp 344 8330
imp 1883 2635
imp 344 8332
all 8333
mp 1720 2641 2641
intro 8335
intro 8336
mp 2083 2641 8337
intro 8338
dne 8339
spec 1719 17 8340
spec 8334 5 8341
spec 8331 1 8342
intro 8343
intro 8344
gen 8345
gen 8346
gen 8347
mp 2089 8326 8348
intro 8349
imp 1070 908
imp 8351 89
imp 8352 89
imp 1005 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 1104 8364
all 8365
s 3572
+ 8367 1
= 8368 283
imp 8369 89
all 8370
imp 8371 89
+ 288 3572
= 142 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 8372 8378
imp 8379 89
imp 265 8380
imp 250 8381
all 8382
all 8383
imp 8384 2105
imp 8385 89
imp 8386 89
imp 1005 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
ind 1104
spec 8396 51 2641
spec 1036 1 2641
mp 1036 8400 8401
intro 8402
mp 8398 8399 8403
imp 2170 1851
all 8405
all 8406
imp 8407 2190
imp 8408 89
imp 8409 89
imp 1005 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
spec 8419 3311 2641
s 3051
+ 8423 1
= 8424 2176
imp 8425 89
all 8426
imp 8427 89
+ 2181 3051
= 17 8429
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 8428 8434
imp 8435 89
imp 8436 89
imp 8407 8437
imp 8438 89
imp 8439 89
imp 1005 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 1959 8448
imp 888 1336
all 8450
all 8451
s 3486
+ 8453 1
= 8454 894
imp 8455 89
all 8456
imp 8457 89
+ 899 3486
= 17 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8458 8464
imp 8465 89
imp 8466 89
imp 8452 8467
imp 8468 89
imp 8469 89
imp 1005 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 1685 8478
all 8479
spec 1100 17 2641
spec 8480 5 8481
spec 8449 1 8482
mp 1067 8483 2641
mp 1097 8422 8484
intro 8485
mp 8421 2641 8486
intro 8487
gen 8488
mp 1103 2641 8489
intro 8490
dne 8491
intro 8492
gen 8493
mp 8366 8404 8494
gen 8495
mp 1106 8350 8496
intro 8497
* 142 266
s 8499
+ 8500 1
= 8501 2176
imp 8502 89
all 8503
imp 8504 89
+ 2181 8499
= 17 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8505 8511
imp 8512 89
imp 8513 89
imp 8407 8514
imp 8515 89
imp 8516 89
imp 1005 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
* 464 614
s 8526
+ 8527 1
= 8528 1996
imp 8529 89
all 8530
imp 8531 89
+ 2001 8526
= 17 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 8532 8538
imp 8539 89
imp 8540 89
imp 1993 8541
imp 8542 89
imp 8543 89
imp 1005 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
= 7 481
imp 8553 89
all 8554
imp 8555 89
* 1 481
+ 8557 5
= 266 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8556 8563
imp 8564 89
imp 8565 265
imp 1990 8566
all 8567
all 8568
imp 8569 89
imp 8540 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 623 265
imp 7080 8578
all 8579
all 8580
imp 8581 89
imp 7123 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
* 17 142
= 818 787
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 784 8596
imp 8597 89
imp 8598 265
imp 778 8599
all 8600
all 8601
imp 8602 89
imp 774 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
all 8611
all 8612
spec 810 5 2641
spec 8613 1 8614
spec 808 398 8615
spec 8590 8591 8616
imp 7080 1206
all 8618
all 8619
* 266 785
s 8621
+ 8622 1
= 8623 7086
imp 8624 89
all 8625
imp 8626 89
+ 7091 8621
= 17 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 8627 8633
imp 8634 89
imp 8635 89
imp 8620 8636
imp 8637 89
imp 8638 89
imp 1005 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
= 184 1491
imp 8648 89
all 8649
imp 8650 89
imp 8651 1407
all 8652
all 8653
* 614 818
s 8655
+ 8656 1
s 1489
* 8658 5
s 8659
= 8657 8660
imp 8661 89
all 8662
imp 8663 89
* 1 8660
+ 8665 8655
= 17 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 8664 8671
imp 8672 89
imp 8673 89
imp 8654 8674
imp 8675 89
imp 8676 89
imp 1005 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
= 127 998
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 997 8690
imp 8691 89
= 464 1198
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 1197 8697
imp 8698 89
imp 7646 8699
imp 7080 8700
all 8701
all 8702
= 127 8628
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8627 8708
imp 8709 89
imp 8710 89
imp 8703 8711
imp 8712 89
imp 8713 89
imp 8692 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
spec 8683 5 2641
spec 8717 1 2641
= 993 8224
imp 8722 89
all 8723
imp 8724 89
+ 8229 51
= 142 8726
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8725 8731
imp 8732 89
= 231 884
imp 8734 89
all 8735
imp 8736 89
= 231 1211
imp 8738 89
all 8739
imp 8740 89
* 51 142
s 8742
= 7 8743
imp 8744 89
all 8745
imp 8746 89
* 1 8743
+ 8748 5
= 464 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8747 8754
imp 8755 89
imp 8756 8220
imp 8741 8757
spec 8568 0 2641
spec 8758 51 8759
spec 335 464 2641
mp 8737 8760 8761
mp 8733 8762 2641
mp 1005 2641 8763
= 5 614
imp 8765 89
* 281 464
s 8767
= 1323 8768
imp 8769 89
all 8770
imp 8771 89
* 1 8768
+ 8773 1321
= 266 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8772 8779
imp 8780 89
+ 281 1
= 8782 1489
imp 8783 89
all 8784
imp 8785 89
= 926 2950
imp 8787 89
all 8788
imp 8789 89
* 925 266
s 8791
= 7 8792
imp 8793 89
all 8794
imp 8795 89
* 1 8792
+ 8797 5
= 614 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8796 8803
imp 8804 89
* 925 142
s 8806
= 7 8807
imp 8808 89
all 8809
imp 8810 89
* 1 8807
+ 8812 5
= 464 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8811 8818
imp 8819 89
imp 8805 8820
imp 8790 8821
imp 794 8565
imp 8651 8823
all 8824
spec 8825 6 2641
spec 8822 3855 8826
= 926 6
imp 8828 89
all 8829
imp 8830 89
imp 6798 8831
spec 190 6 2641
spec 8832 614 8833
mp 1113 8834 2641
mp 8786 8827 8835
= 760 818
imp 8837 89
all 8838
imp 8839 89
* 398 266
s 8841
= 7 8842
imp 8843 89
all 8844
imp 8845 89
* 1 8842
+ 8847 5
= 614 8848
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 8846 8853
imp 8854 89
= 1193 8792
imp 8856 89
all 8857
imp 8858 89
+ 8797 1191
= 614 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8859 8865
imp 8866 89
imp 8855 8867
imp 8840 8868
* 281 614
s 8870
= 1394 8871
imp 8872 89
all 8873
imp 8874 89
* 1 8871
+ 8876 1392
= 785 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8875 8882
imp 8883 89
imp 794 8884
imp 1546 8885
all 8886
spec 8887 5 2641
spec 8869 1 8888
mp 1113 8889 2641
all 8825
s 1391
= 184 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 828
all 8897
all 8898
= 760 2950
imp 8900 89
all 8901
imp 8902 89
imp 719 8855
imp 8903 8904
imp 8899 8905
s 1467
= 184 8907
imp 8908 89
all 8909
imp 8910 89
* 183 818
s 8912
= 7 8913
imp 8914 89
all 8915
imp 8916 89
* 1 8913
+ 8918 5
= 1190 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8917 8924
imp 8925 89
imp 8926 794
imp 8911 8927
all 8928
all 8929
imp 8565 794
imp 8651 8931
imp 8930 8932
all 8933
* 183 1190
s 8935
= 7 8936
imp 8937 89
all 8938
imp 8939 89
* 1 8936
+ 8941 5
= 1391 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8940 8947
imp 8948 89
imp 8949 827
imp 607 8950
all 8951
all 8952
imp 623 827
imp 835 8954
imp 8953 8955
all 8956
all 8957
* 183 1391
s 8959
= 7 8960
imp 8961 89
all 8962
imp 8963 89
* 1 8960
+ 8965 5
= 1467 8966
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 8964 8971
imp 8972 89
= 1190 616
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 613 8978
imp 8979 89
imp 8973 8980
imp 607 8981
all 8982
all 8983
= 785 738
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 736 8989
imp 8990 89
imp 8991 8926
imp 835 8992
imp 8984 8993
all 8994
all 8995
all 8996
* 183 1467
s 8998
= 7 8999
imp 9000 89
all 9001
imp 9002 89
* 1 8999
+ 9004 5
= 1472 9005
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9003 9010
imp 9011 89
imp 9012 623
imp 607 9013
all 9014
all 9015
imp 842 8949
imp 835 9017
imp 9016 9018
all 9019
all 9020
all 9021
all 9022
= 5799 820
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 817 9028
imp 9029 89
imp 9030 623
imp 607 9031
all 9032
all 9033
= 1467 616
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 613 9039
imp 9040 89
imp 842 9041
imp 835 9042
imp 9034 9043
all 9044
all 9045
all 9046
all 9047
all 9048
spec 851 464 2641
spec 9049 142 9050
spec 9023 127 9051
spec 8997 17 9052
spec 8958 1211 9053
spec 8934 5 9054
spec 8906 1 9055
mp 8891 9056 2641
mp 1990 9057 2641
mp 265 9058 2641
mp 8565 8890 9059
mp 8781 8836 9060
intro 9061
= 25 785
imp 9063 89
all 9064
imp 9065 89
imp 3309 89
imp 9067 6798
imp 136 9068
spec 225 5 2641
spec 9069 614 9070
= 760 6
imp 9072 89
all 9073
imp 9074 89
imp 9075 136
spec 367 5 2641
spec 9076 614 9077
mp 1990 9078 2641
mp 9066 9071 9079
mp 8766 9080 2641
mp 1113 9062 9081
mp 1335 2641 9082
intro 9083
* 17 1190
s 9085
+ 9086 1
* 279 142
s 9088
= 9087 9089
imp 9090 89
all 9091
imp 9092 89
* 1 9089
+ 9094 9085
= 464 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9093 9100
imp 9101 89
subst 2022 5 614 2641 5162
s 2950
* 9104 142
s 9105
= 1193 9106
imp 9107 89
all 9108
imp 9109 89
* 1 9106
+ 9111 1191
= 464 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 9110 9117
imp 9118 89
* 1489 127
s 9120
= 7 9121
imp 9122 89
all 9123
imp 9124 89
* 1 9121
+ 9126 5
= 142 9127
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 9125 9132
imp 9133 89
+ 1211 1
= 9135 9121
imp 9136 89
all 9137
imp 9138 89
+ 9126 614
= 142 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9139 9145
imp 9146 89
* 2950 142
s 9148
= 1490 9149
imp 9150 89
all 9151
imp 9152 89
* 1 9149
+ 9154 785
= 464 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 9153 9160
imp 9161 89
= 7 9149
imp 9163 89
all 9164
imp 9165 89
+ 9154 5
= 464 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9166 9172
imp 9173 89
= 614 1
imp 9174 9175
imp 9162 9176
* 1491 464
s 9178
= 184 9179
imp 9180 89
all 9181
imp 9182 89
* 1 9179
+ 9184 17
= 266 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9183 9190
imp 9191 89
= 7 9179
imp 9193 89
all 9194
imp 9195 89
+ 9184 5
= 266 9197
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 9196 9202
imp 9203 89
imp 9204 119
imp 9192 9205
all 9206
= 184 8842
imp 9208 89
all 9209
imp 9210 89
+ 8847 17
= 614 9212
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 9211 9217
imp 9218 89
imp 8855 119
imp 9219 9220
all 9221
all 9222
= 785 558
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 556 9228
imp 9229 89
= 785 712
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 711 9235
imp 9236 89
imp 9237 119
imp 9230 9238
all 9239
all 9240
all 9241
spec 725 127 2641
spec 9242 17 9243
spec 9223 614 9244
spec 9207 266 9245
spec 9177 1 9246
* 1489 464
s 9248
= 9135 9249
imp 9250 89
all 9251
imp 9252 89
* 1 9249
+ 9254 614
= 266 9255
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
imp 9253 9260
imp 9261 89
= 1490 1489
imp 9263 89
all 9264
imp 9265 89
+ 2950 1
= 9267 2950
imp 9268 89
all 9269
imp 9270 89
* 2950 266
s 9272
= 7 9273
imp 9274 89
all 9275
imp 9276 89
* 1 9273
+ 9278 5
= 614 9279
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9277 9284
imp 9285 89
imp 9286 9174
imp 9271 9287
spec 8825 614 2641
spec 9288 266 9289
spec 107 1211 2641
mp 9266 9290 9291
mp 9262 9292 2641
mp 9147 9247 9293
= 184 521
imp 9295 89
all 9296
imp 9297 89
* 1 521
+ 9299 17
= 464 9300
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 9298 9305
imp 9306 89
subst 9307 5 614 2641 2641
mp 9134 9294 9308
subst 9119 266 1 9309 2641
subst 9102 614 5 9103 9310
mp 1335 2641 9311
intro 9312
mp 8766 9084 9313
intro 9314
dne 9315
intro 9316
intro 9317
gen 9318
gen 9319
mp 1993 2641 9320
mp 8540 9321 2641
intro 9322
mp 8543 8764 9323
intro 9324
mp 8546 8721 9325
intro 9326
mp 8719 8720 9327
intro 9328
intro 9329
mp 8569 2641 2641
intro 9331
intro 9332
mp 8571 2641 9333
intro 9334
dne 9335
mp 8569 9330 9336
intro 9337
mp 8540 2641 2641
intro 9339
intro 9340
mp 8571 2641 9341
intro 9342
dne 9343
mp 8540 9338 9344
intro 9345
mp 8572 9346 2641
mp 8685 2641 9347
intro 9348
gen 9349
mp 8574 2641 9350
intro 9351
dne 9352
mp 8647 2641 9353
intro 9354
gen 9355
mp 8577 8617 9356
intro 9357
dne 9358
intro 9359
mp 774 2641 2641
intro 9361
intro 9362
mp 1057 2641 9363
intro 9364
dne 9365
mp 774 9360 9366
intro 9367
mp 1056 2641 2641
intro 9369
intro 9370
mp 1057 2641 9371
intro 9372
dne 9373
mp 1056 9368 9374
intro 9375
mp 1058 2641 2641
intro 9377
intro 9378
mp 1060 2641 9379
intro 9380
dne 9381
mp 1058 9376 9382
intro 9383
mp 1005 2641 2641
intro 9385
intro 9386
mp 1060 2641 9387
intro 9388
dne 9389
mp 1005 9384 9390
intro 9391
mp 1061 9392 2641
mp 8552 2641 9393
intro 9394
gen 9395
mp 1063 2641 9396
intro 9397
dne 9398
mp 8525 2641 9399
intro 9400
gen 9401
mp 1066 2641 9402
intro 9403
dne 9404
intro 9405
gen 9406
gen 9407
gen 9408
mp 1101 8498 9409
intro 9410
= 51 998
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 997 9416
imp 9417 89
= 51 258
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 256 9423
imp 9424 89
* 5 142
s 9426
+ 9427 1
= 9428 283
imp 9429 89
all 9430
imp 9431 89
+ 288 9426
= 51 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9432 9438
imp 9439 89
imp 9425 9440
imp 250 9441
all 9442
all 9443
imp 9418 89
imp 9444 9445
imp 9446 89
imp 9447 89
imp 9418 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
spec 1034 51 2641
* 51 51
s 9455
= 993 9456
imp 9457 89
all 9458
imp 9459 89
* 1 9456
+ 9461 51
= 51 9462
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 9460 9467
imp 9468 89
* 183 51
s 9470
= 7 9471
imp 9472 89
all 9473
imp 9474 89
* 1 9471
+ 9476 5
= 51 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 9475 9482
imp 9483 89
s 3430
+ 9485 1
* 281 51
s 9487
= 9486 9488
imp 9489 89
all 9490
imp 9491 89
* 1 9488
+ 9493 3430
= 51 9494
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
imp 9492 9499
imp 9500 89
imp 9484 9501
imp 250 9502
all 9503
all 9504
imp 9469 89
imp 9505 9506
imp 9507 89
imp 9508 89
imp 9469 9509
imp 9510 89
spec 9451 51 2641
+ 992 0
= 9513 9456
spec 9458 0 2641
= 9513 1
+ 51 51
= 1 9456
= 9456 1
= 1 9517
= 9517 1
+ 51 0
s 9522
= 9523 208
add0 51
law 9525
refl 9523
law 9527
subst 9524 9522 51 9526 9528
addS 51 0
law 9530
subst 9521 9523 992 9529 9531
refl 9517
law 9533
subst 9520 9517 992 9532 9534
= 9456 208
spec 56 51 2641
refl 9456
law 9538
subst 9536 9455 51 9537 9539
subst 9519 992 9517 9535 9540
subst 9518 9456 9517 9541 9539
+ 9517 0
add0 9517
law 9544
+ 1 0
= 9513 9546
refl 9513
law 9548
subst 9547 992 9517 9535 9549
subst 9516 9543 9517 9545 9550
subst 9516 9517 9456 9542 9551
mp 9514 9515 9552
intro 9553
mp 9460 2641 9554
* 0 9456
+ 9556 51
= 51 9557
spec 9464 0 2641
= 1 9557
= 9557 1
+ 0 51
spec 3 51 2641
+ 1 51
= 9557 9564
= 9556 1
* 0 9517
spec 49 9517 2641
= 9556 48
refl 9556
law 9570
subst 9569 9456 9517 9541 9571
subst 9566 9567 0 9568 9572
refl 9557
law 9574
subst 9565 9556 0 9573 9575
subst 9561 9562 51 9563 9576
subst 9560 9557 51 9577 9575
mp 9558 9559 9578
intro 9579
mp 9466 9555 9580
intro 9581
mp 9469 2641 9582
= 184 17
imp 9584 89
all 9585
imp 9586 89
spec 196 5 2641
= 2 17
imp 9589 89
all 9590
imp 9591 89
= 760 0
imp 9593 89
all 9594
imp 9595 89
imp 112 6798
imp 9596 9597
spec 7896 0 7897
spec 9598 5 9599
mp 250 9600 2641
spec 112 5 2641
mp 9592 9601 9602
mp 9587 9588 9603
intro 9604
dne 9605
intro 9606
intro 9607
gen 9608
gen 9609
mp 9505 2641 9610
mp 9469 9611 9582
intro 9612
mp 9508 9583 9613
intro 9614
mp 9511 9512 9615
intro 9616
mp 9453 9454 9617
intro 9618
gen 9619
mp 1037 9411 9620
intro 9621
spec 959 1 2641
spec 958 1 9623
gen 9624
mp 991 9622 9625
intro 9626
imp 919 89
all 9628
imp 9629 89
imp 958 9630
all 9631
imp 2116 89
all 9633
imp 9634 89
ind 958
spec 9633 0 2641
spec 330 1 2641
mp 330 9637 9638
intro 9639
mp 9635 9636 9640
imp 2201 89
all 9642
imp 9643 89
spec 9642 1 2641
imp 2135 2201
imp 2133 9646
imp 778 2231
all 9648
all 9649
imp 9650 869
imp 9651 89
imp 9652 89
imp 246 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 888 2231
all 9662
all 9663
imp 9664 908
imp 9665 89
imp 9666 89
imp 246 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 298 9675
imp 9661 9676
all 9677
spec 923 17 2641
spec 9678 5 9679
spec 9647 1 9680
mp 880 9681 2641
mp 883 9682 2641
mp 919 9645 9683
intro 9684
mp 9644 2641 9685
intro 9686
spec 9642 208 2641
= 926 2176
imp 9689 89
all 9690
imp 9691 89
+ 2181 398
= 17 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9692 9698
imp 9699 89
imp 9700 89
imp 2173 9701
imp 9702 89
imp 9703 89
imp 246 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 1109 9712
imp 2133 9713
imp 9664 939
imp 9715 89
imp 9716 89
imp 246 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 278 9725
imp 9661 9726
all 9727
spec 954 17 2641
spec 9728 5 9729
spec 9714 1 9730
mp 880 9731 2641
mp 882 9732 2641
mp 950 9688 9733
intro 9734
mp 9644 2641 9735
intro 9736
mp 883 9687 9737
intro 9738
dne 9739
mp 9644 2641 9740
intro 9741
gen 9742
mp 957 2641 9743
intro 9744
dne 9745
intro 9746
gen 9747
mp 9632 9641 9748
gen 9749
mp 960 9627 9750
intro 9751
+ 2174 1
= 9753 1996
imp 9754 89
all 9755
imp 9756 89
+ 2001 658
= 17 9758
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9757 9763
imp 9764 89
imp 9765 89
imp 7026 9766
imp 9767 89
imp 9768 89
imp 246 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9765 8570
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
spec 8590 183 8616
+ 1994 1
= 9786 7086
imp 9787 89
all 9788
imp 9789 89
+ 7091 884
= 17 9791
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
imp 9790 9796
imp 9797 89
imp 9798 89
imp 7083 9799
imp 9800 89
imp 9801 89
imp 246 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 8651 2946
all 9811
all 9812
+ 7084 1
= 9814 8660
imp 9815 89
all 9816
imp 9817 89
+ 8665 1211
= 17 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9818 9824
imp 9825 89
imp 9826 89
imp 9813 9827
imp 9828 89
imp 9829 89
imp 246 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 2929 9765
imp 7383 2009
imp 9840 89
imp 9839 9841
imp 9842 89
= 127 239
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 237 9848
imp 9849 89
= 464 289
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 287 9855
imp 9856 89
imp 2850 9857
= 464 303
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 302 9863
imp 9864 89
imp 2852 9865
imp 9866 89
imp 9858 9867
imp 9868 89
imp 7646 9869
imp 7080 9870
all 9871
all 9872
= 127 9791
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 9790 9878
imp 9879 89
imp 9880 89
imp 9873 9881
imp 9882 89
imp 9883 89
imp 9850 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
spec 9836 5 2641
spec 9887 1 2641
= 231 8224
imp 9892 89
all 9893
imp 9894 89
+ 8229 0
= 142 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9895 9901
imp 9902 89
spec 8758 0 8759
mp 8737 9904 8761
mp 9903 9905 2641
mp 246 2641 9906
= 280 8768
imp 9908 89
all 9909
imp 9910 89
+ 8773 6
= 266 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 9911 9917
imp 9918 89
spec 8822 208 8826
mp 8786 9920 8835
imp 2224 9919
= 7 8768
imp 9923 89
all 9924
imp 9925 89
+ 8773 5
= 266 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 9926 9932
imp 9933 89
imp 2226 9934
imp 9935 89
imp 9922 9936
imp 2848 1107
all 9938
= 280 8792
imp 9940 89
all 9941
imp 9942 89
+ 8797 6
= 614 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9943 9949
imp 9950 89
imp 9939 9951
imp 9939 89
imp 9953 8805
imp 9954 89
imp 9952 9955
imp 9956 89
imp 8855 9957
imp 8840 9958
= 280 8871
imp 9960 89
all 9961
imp 9962 89
+ 8876 6
= 785 9964
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 9963 9969
imp 9970 89
imp 2939 9971
= 7 8871
imp 9973 89
all 9974
imp 9975 89
+ 8876 5
= 785 9977
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 9976 9982
imp 9983 89
imp 2941 9984
imp 9985 89
imp 9972 9986
imp 9987 89
imp 794 9988
imp 1546 9989
all 9990
spec 9991 5 2641
spec 9959 1 9992
mp 1113 9993 2641
mp 8565 9994 9059
mp 9922 2641 2641
intro 9996
intro 9997
mp 9937 9995 9998
intro 9999
dne 10000
mp 2224 10001 2641
mp 9919 9921 10002
intro 10003
mp 2225 2641 10004
spec 8822 1 8826
mp 8786 10006 8835
mp 9935 2641 2641
intro 10008
intro 10009
mp 9937 9995 10010
intro 10011
dne 10012
mp 2226 10013 2641
mp 9934 10007 10014
intro 10015
mp 2227 10005 10016
intro 10017
intro 10018
mp 1113 10019 9081
mp 2230 2641 10020
intro 10021
imp 2848 1775
all 10023
= 8782 9089
imp 10025 89
all 10026
imp 10027 89
+ 9094 183
= 464 10029
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
imp 10028 10034
imp 10035 89
imp 10024 10036
imp 10024 89
= 184 9089
imp 10039 89
all 10040
imp 10041 89
+ 9094 17
= 464 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10042 10048
imp 10049 89
imp 10038 10050
imp 10051 89
imp 10037 10052
imp 10053 89
imp 2222 275
imp 2848 10055
all 10056
= 280 9106
imp 10058 89
all 10059
imp 10060 89
+ 9111 6
= 464 10062
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 10061 10067
imp 10068 89
imp 10057 10069
imp 10057 89
= 7 9106
imp 10072 89
all 10073
imp 10074 89
+ 9111 5
= 464 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10075 10081
imp 10082 89
imp 10071 10083
imp 10084 89
imp 10070 10085
imp 10086 89
subst 10087 266 1 9309 2641
subst 10054 614 5 9103 10088
mp 2230 2641 10089
intro 10090
mp 8766 10022 10091
intro 10092
dne 10093
intro 10094
intro 10095
gen 10096
gen 10097
mp 7026 2641 10098
mp 9765 10099 2641
intro 10100
mp 9768 9907 10101
intro 10102
mp 9771 9891 10103
intro 10104
mp 9889 9890 10105
intro 10106
intro 10107
mp 9839 2641 5194
mp 2929 2641 2641
intro 10110
dne 10111
intro 10112
mp 9840 10109 10113
intro 10114
mp 9843 10108 10115
intro 10116
mp 9778 2641 9333
intro 10118
dne 10119
mp 8569 10117 10120
intro 10121
mp 9765 2641 2641
intro 10123
intro 10124
mp 9778 2641 10125
intro 10126
dne 10127
mp 9765 10122 10128
intro 10129
mp 9779 10130 2641
mp 9838 2641 10131
intro 10132
gen 10133
mp 9781 2641 10134
intro 10135
dne 10136
mp 9810 2641 10137
intro 10138
gen 10139
mp 9784 9785 10140
intro 10141
dne 10142
intro 10143
mp 870 2641 9363
intro 10145
dne 10146
mp 774 10144 10147
intro 10148
mp 868 2641 2641
intro 10150
intro 10151
mp 870 2641 10152
intro 10153
dne 10154
mp 868 10149 10155
intro 10156
mp 871 2641 2641
intro 10158
intro 10159
mp 873 2641 10160
intro 10161
dne 10162
mp 871 10157 10163
intro 10164
mp 873 2641 8172
intro 10166
dne 10167
mp 246 10165 10168
intro 10169
mp 874 10170 2641
mp 9777 2641 10171
intro 10172
gen 10173
mp 876 2641 10174
intro 10175
dne 10176
mp 7023 2641 10177
intro 10178
gen 10179
mp 879 2641 10180
intro 10181
dne 10182
intro 10183
intro 10184
gen 10185
gen 10186
gen 10187
mp 955 9752 10188
intro 10189
imp 7026 2010
imp 10191 89
imp 10192 89
imp 246 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 2009 8570
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
spec 8590 17 8616
= 8066 7086
imp 10210 89
all 10211
imp 10212 89
+ 7091 266
= 17 10214
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
imp 10213 10219
imp 10220 89
imp 10221 89
imp 7083 10222
imp 10223 89
imp 10224 89
imp 246 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
= 9135 8660
imp 10234 89
all 10235
imp 10236 89
+ 8665 614
= 17 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10237 10243
imp 10244 89
imp 10245 89
imp 9813 10246
imp 10247 89
imp 10248 89
imp 246 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
= 127 10214
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 10213 10262
imp 10263 89
imp 10264 89
imp 9873 10265
imp 10266 89
imp 10267 89
imp 9850 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
spec 10255 5 2641
spec 10271 1 2641
mp 2009 10099 2641
intro 10276
mp 10192 9907 10277
intro 10278
mp 10195 10275 10279
intro 10280
mp 10273 10274 10281
intro 10282
intro 10283
mp 9839 2641 10113
mp 9840 10285 5194
intro 10286
mp 9843 10284 10287
intro 10288
mp 10202 2641 9333
intro 10290
dne 10291
mp 8569 10289 10292
intro 10293
mp 2009 2641 2641
intro 10295
intro 10296
mp 10202 2641 10297
intro 10298
dne 10299
mp 2009 10294 10300
intro 10301
mp 10203 10302 2641
mp 10257 2641 10303
intro 10304
gen 10305
mp 10205 2641 10306
intro 10307
dne 10308
mp 10233 2641 10309
intro 10310
gen 10311
mp 10208 10209 10312
intro 10313
dne 10314
intro 10315
mp 774 10316 10147
intro 10317
mp 868 10318 10155
intro 10319
mp 871 10320 10163
intro 10321
mp 246 10322 10168
intro 10323
mp 874 10324 2641
mp 10201 2641 10325
intro 10326
gen 10327
mp 876 2641 10328
intro 10329
dne 10330
mp 7231 2641 10331
intro 10332
gen 10333
mp 879 2641 10334
intro 10335
dne 10336
intro 10337
intro 10338
gen 10339
gen 10340
gen 10341
mp 924 10190 10342
intro 10343
* 398 614
s 10345
= 7 10346
imp 10347 89
all 10348
imp 10349 89
* 1 10346
+ 10351 5
= 785 10352
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 10350 10357
imp 10358 89
imp 10359 89
all 10360
imp 827 89
all 10362
imp 10363 89
= 1190 258
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 256 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
all 10374
spec 435 266 2641
spec 10375 464 10376
spec 10364 5 10377
= 184 10346
imp 10379 89
all 10380
imp 10381 89
+ 10351 17
= 785 10383
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 10382 10388
imp 10389 89
* 656 785
s 10391
= 7 10392
imp 10393 89
all 10394
imp 10395 89
* 1 10392
+ 10397 5
= 818 10398
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
imp 10396 10403
imp 10404 89
* 656 266
s 10406
= 184 10407
imp 10408 89
all 10409
imp 10410 89
* 1 10407
+ 10412 17
= 614 10413
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
imp 10411 10418
imp 10419 89
= 7 10407
imp 10421 89
all 10422
imp 10423 89
+ 10412 5
= 614 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 10424 10430
imp 10431 89
imp 10432 119
imp 10420 10433
* 658 614
s 10435
= 184 10436
imp 10437 89
all 10438
imp 10439 89
* 1 10436
+ 10441 17
= 785 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 10440 10447
imp 10448 89
= 7 10436
imp 10450 89
all 10451
imp 10452 89
+ 10441 5
= 785 10454
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
imp 10453 10459
imp 10460 89
imp 10461 119
imp 10449 10462
all 10463
* 398 785
s 10465
= 184 10466
imp 10467 89
all 10468
imp 10469 89
* 1 10466
+ 10471 17
= 818 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10470 10477
imp 10478 89
= 7 10466
imp 10480 89
all 10481
imp 10482 89
+ 10471 5
= 818 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 10483 10489
imp 10490 89
imp 10491 119
imp 10479 10492
all 10493
all 10494
= 1190 558
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 556 10500
imp 10501 89
= 1190 712
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
imp 711 10507
imp 10508 89
imp 10509 119
imp 10502 10510
all 10511
all 10512
all 10513
spec 725 464 2641
spec 10514 142 10515
spec 10495 17 10516
spec 10464 1 10517
spec 10434 5 10518
imp 10405 10432
imp 3074 10520
imp 778 8927
all 10522
spec 10523 17 2641
spec 10521 1 10524
mp 2551 10525 2641
mp 10359 10526 2641
mp 7800 10519 10527
mp 8016 10528 2641
subst 10405 1 5 10529 2641
mp 10390 2641 10530
intro 10531
gen 10532
mp 10361 10378 10533
intro 10534
dne 10535
intro 10536
intro 10537
intro 10538
gen 10539
gen 10540
gen 10541
gen 10542
gen 10543
gen 10544
gen 10545
mp 852 10344 10546
intro 10547
imp 463 383
imp 344 10549
all 10550
+ 5756 1
= 10552 5
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
imp 10551 10557
imp 10558 89
imp 10559 89
imp 344 10560
imp 10561 89
imp 10562 89
all 10563
+ 266 127
+ 10565 1
= 10566 5
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 386 10571
imp 10572 89
imp 10573 89
imp 344 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
spec 396 128 2641
spec 10579 5 10580
imp 827 265
imp 1354 10582
all 10583
all 10584
imp 10585 89
imp 1866 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 794 745
imp 778 10595
all 10596
all 10597
imp 10598 89
all 10599
= 8 464
imp 10601 89
all 10602
imp 10603 89
imp 10604 383
imp 344 10605
all 10606
imp 827 745
imp 1354 10608
all 10609
all 10610
imp 10611 89
all 10612
imp 10613 89
imp 6770 10614
imp 10607 10615
imp 344 10616
= 4081 5
imp 10618 89
all 10619
imp 10620 89
imp 8926 745
imp 607 10622
all 10623
all 10624
imp 10625 89
all 10626
imp 10627 89
imp 10621 10628
imp 386 10629
imp 344 10630
all 10631
= 1391 616
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 613 10637
imp 10638 89
imp 10639 745
imp 607 10640
all 10641
all 10642
imp 10643 89
all 10644
imp 10645 89
imp 7883 10646
imp 386 10647
imp 344 10648
all 10649
all 10650
spec 758 142 2641
spec 10651 127 10652
spec 10632 17 10653
spec 10617 1 10654
mp 344 10655 2641
mp 10551 10656 2641
= 3562 5756
imp 10658 89
all 10659
imp 10660 89
= 3835 10565
imp 10662 89
all 10663
imp 10664 89
imp 10570 6770
imp 10665 10666
= 4081 17
imp 10668 89
all 10669
imp 10670 89
imp 123 10621
imp 10671 10672
all 10673
spec 140 142 2641
spec 10674 4227 10675
spec 10667 1 10676
= 4227 4227
spec 10659 5 2641
refl 4227
law 10680
mp 10678 10679 10681
intro 10682
mp 10661 10677 10683
mp 10556 10684 2641
mp 4478 10657 10685
imp 8926 265
imp 1113 10687
all 10688
all 10689
imp 10690 89
imp 6068 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
* 658 127
s 10700
= 657 10701
imp 10702 89
all 10703
imp 10704 89
* 1 10701
+ 10706 142
= 5 10707
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 10705 10712
imp 10713 89
= 142 8558
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 8556 10719
imp 10720 89
= 127 8558
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 8556 10726
imp 10727 89
imp 10721 10728
imp 1354 10729
all 10730
all 10731
imp 10732 89
imp 10714 10733
imp 10734 89
imp 10735 89
all 10736
imp 10604 274
imp 344 10738
all 10739
= 8 266
imp 10741 89
all 10742
imp 10743 89
imp 10744 593
imp 344 10745
all 10746
* 884 142
s 10748
= 184 10749
imp 10750 89
all 10751
imp 10752 89
* 1 10749
+ 10754 17
= 5 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10753 10760
imp 10761 89
= 464 616
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 613 10767
imp 10768 89
imp 10769 630
imp 1113 10770
all 10771
all 10772
imp 10773 89
imp 10762 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 379 10779
imp 10747 10780
imp 589 10781
imp 379 468
imp 344 10783
all 10784
= 5 8009
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 8008 10790
imp 10791 89
= 266 787
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 784 10797
imp 10798 89
= 127 787
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 784 10804
imp 10805 89
imp 10799 10806
imp 607 10807
all 10808
all 10809
imp 10810 89
imp 10792 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 463 10816
imp 10785 10817
imp 459 10818
all 10819
spec 646 1 2641
spec 645 5 10821
spec 10820 127 10822
spec 10782 17 10823
mp 340 10824 2641
mp 10740 10825 2641
= 10566 17
imp 10827 89
all 10828
imp 10829 89
= 128 10565
imp 10831 89
all 10832
imp 10833 89
+ 614 142
= 143 10835
imp 10836 89
all 10837
imp 10838 89
+ 10835 1
= 10840 5
imp 10841 89
all 10842
imp 10843 89
imp 10844 730
imp 10839 10845
spec 5580 5756 5581
spec 10846 5 10847
+ 17 464
= 10849 5756
spec 10832 464 2641
spec 3882 464 3883
mp 10850 10851 10852
intro 10853
mp 10834 10848 10854
mp 10830 10855 2641
mp 132 10826 10856
= 8066 1213
imp 10858 89
all 10859
imp 10860 89
+ 1218 266
= 17 10862
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 10861 10867
imp 10868 89
imp 8949 265
imp 1189 10870
all 10871
all 10872
imp 10873 89
imp 10869 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
spec 10880 1 2641
imp 827 10728
imp 1354 10884
all 10885
all 10886
imp 10887 89
imp 10714 10888
imp 10889 89
spec 10694 17 2641
mp 10714 2641 2641
= 464 8848
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 8846 10897
imp 10898 89
= 142 8848
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
imp 8846 10904
imp 10905 89
imp 10899 10906
imp 7879 10907
= 464 787
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 784 10913
imp 10914 89
imp 10799 10915
imp 1189 10916
all 10917
spec 10918 5 2641
spec 10908 1 10919
mp 1354 10920 2641
* 398 818
s 10922
= 7 10923
imp 10924 89
all 10925
imp 10926 89
* 1 10923
+ 10928 5
= 1190 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10927 10934
imp 10935 89
imp 10936 10899
imp 7879 10937
imp 8949 10799
imp 1189 10939
all 10940
spec 10941 5 2641
spec 10938 1 10942
mp 1354 10943 2641
mp 827 10944 2641
mp 10721 10921 10945
intro 10946
intro 10947
gen 10948
gen 10949
mp 10887 10892 10950
intro 10951
mp 10890 10891 10952
intro 10953
mp 10696 10883 10954
intro 10955
intro 10956
mp 10732 2641 2641
intro 10958
intro 10959
mp 10734 2641 10960
intro 10961
dne 10962
mp 10732 10957 10963
intro 10964
intro 10892
intro 10966
mp 10734 2641 10967
intro 10968
dne 10969
mp 10714 10965 10970
intro 10971
mp 10735 10972 2641
mp 10882 2641 10973
intro 10974
gen 10975
mp 10737 10857 10976
intro 10977
dne 10978
mp 10699 2641 10979
intro 10980
gen 10981
mp 10600 10686 10982
intro 10983
dne 10984
intro 10985
mp 10556 2641 2641
intro 10987
intro 10988
mp 10558 2641 10989
intro 10990
dne 10991
mp 10556 10986 10992
intro 10993
mp 10551 2641 2641
intro 10995
intro 10996
mp 10558 2641 10997
intro 10998
dne 10999
mp 10551 10994 11000
intro 11001
mp 10559 2641 2641
intro 11003
intro 11004
mp 10561 2641 11005
intro 11006
dne 11007
mp 10559 11002 11008
intro 11009
mp 344 2641 2641
intro 11011
intro 11012
mp 10561 2641 11013
intro 11014
dne 11015
mp 344 11010 11016
intro 11017
mp 10562 11018 2641
mp 10594 2641 11019
intro 11020
gen 11021
mp 10564 10581 11022
intro 11023
dne 11024
gen 11025
gen 11026
gen 11027
gen 11028
mp 811 10548 11029
intro 11030
= 184 142
imp 11032 89
all 11033
imp 11034 89
imp 794 10728
imp 11035 11036
all 11037
all 11038
imp 11039 89
all 11040
imp 11041 89
imp 379 11042
all 11043
= 25 17
imp 11045 89
all 11046
imp 11047 89
spec 11043 5 2641
spec 107 5 2641
mp 11048 11049 11050
intro 11051
= 184 656
imp 11053 89
all 11054
imp 11055 89
imp 11056 11036
all 11057
all 11058
imp 11059 89
all 11060
imp 11061 89
imp 519 11062
imp 11043 11063
all 11064
imp 250 746
all 11066
all 11067
imp 11068 89
all 11069
imp 11070 89
imp 9592 11071
ind 11043
= 0 258
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 256 11078
imp 11079 89
imp 8565 11080
imp 250 11081
all 11082
all 11083
spec 11069 0 2641
mp 11084 11085 9610
intro 11086
intro 11087
mp 11072 11073 11088
mp 379 2641 2641
= 184 658
imp 11091 89
all 11092
imp 11093 89
imp 827 630
imp 11094 11095
all 11096
all 11097
imp 11098 89
all 11099
imp 11100 89
imp 8855 89
all 11102
imp 794 89
all 11104
imp 11105 89
= 818 258
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 256 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
all 11116
spec 435 464 2641
spec 11117 142 11118
spec 11106 5 11119
imp 8926 10806
imp 888 11121
all 11122
all 11123
imp 11124 89
all 11125
imp 11126 89
* 656 464
s 11128
= 184 11129
imp 11130 89
all 11131
imp 11132 89
* 1 11129
+ 11134 17
= 5 11135
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
imp 11133 11140
imp 11141 89
imp 10915 10806
imp 778 11143
all 11144
all 11145
imp 11146 89
imp 11142 11147
imp 11148 89
imp 11149 89
all 11150
imp 10604 270
imp 344 11152
all 11153
* 658 266
s 11155
= 184 11156
imp 11157 89
all 11158
imp 11159 89
* 1 11156
+ 11161 17
= 5 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11160 11167
imp 11168 89
= 266 820
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 817 11174
imp 11175 89
= 127 820
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 817 11181
imp 11182 89
imp 11176 11183
imp 1354 11184
all 11185
all 11186
imp 11187 89
imp 11169 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 10604 11193
imp 11154 11194
imp 2589 11195
imp 379 964
imp 344 11197
all 11198
= 5 10383
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 10382 11204
imp 11205 89
= 614 8919
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 8917 11211
imp 11212 89
= 127 8919
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 8917 11218
imp 11219 89
imp 11213 11220
imp 607 11221
all 11222
all 11223
imp 11224 89
imp 11206 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 10744 11230
imp 11199 11231
imp 1525 11232
all 11233
= 785 616
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 613 11239
imp 11240 89
imp 11241 630
imp 607 11242
all 11243
all 11244
imp 11245 89
imp 603 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 379 11251
imp 596 11252
imp 589 11253
all 11254
all 11255
spec 646 5 2641
spec 11256 127 11257
spec 11234 17 11258
spec 11196 1 11259
mp 459 11260 2641
= 8 614
imp 11262 89
all 11263
imp 11264 89
imp 11265 270
imp 344 11266
spec 11267 1 2641
mp 344 11268 2641
= 143 266
imp 11270 89
all 11271
imp 11272 89
= 25 464
imp 11274 89
all 11275
imp 11276 89
imp 4478 123
imp 11277 11278
spec 139 127 6691
spec 11279 464 11280
mp 463 11281 2641
mp 11273 11282 2641
mp 10744 11269 11283
intro 11284
intro 11285
gen 11286
mp 471 11261 11287
= 4081 142
imp 11289 89
all 11290
imp 11291 89
imp 7883 123
imp 9066 11293
spec 139 266 6691
spec 11294 127 11295
* 656 614
s 11297
= 7 11298
imp 11299 89
all 11300
imp 11301 89
* 1 11298
+ 11303 5
= 785 11304
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 11302 11309
imp 11310 89
= 8 785
imp 11312 89
all 11313
imp 11314 89
imp 11311 11315
= 8 818
imp 11317 89
all 11318
imp 11319 89
imp 827 11320
all 11321
= 8 1190
imp 11323 89
all 11324
imp 11325 89
imp 10371 11326
all 11327
all 11328
spec 651 266 2641
spec 11329 464 11330
spec 11322 17 11331
spec 11316 1 11332
mp 8855 11333 2641
mp 11265 11296 11334
mp 11292 11335 2641
mp 463 11288 11336
imp 8949 11183
imp 2170 11338
all 11339
all 11340
imp 11341 89
all 11342
imp 11343 89
spec 11342 1 2641
= 5 464
imp 11346 89
= 760 614
imp 11348 89
all 11349
imp 11350 89
= 266 10484
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 10483 11356
imp 11357 89
= 142 10484
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
imp 10483 11363
imp 11364 89
imp 11358 11365
imp 11351 11366
= 464 8919
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 8917 11372
imp 11373 89
imp 11213 11374
imp 1113 11375
all 11376
spec 11377 5 2641
spec 11367 1 11378
mp 778 11379 2641
* 398 1190
s 11381
= 7 11382
imp 11383 89
all 11384
imp 11385 89
* 1 11382
+ 11387 5
= 1391 11388
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 11386 11393
imp 11394 89
imp 11395 11358
imp 11351 11396
imp 8973 11213
imp 1113 11398
all 11399
spec 11400 5 2641
spec 11397 1 11401
mp 778 11402 2641
mp 8926 11403 2641
mp 10915 11380 11404
intro 11405
= 25 266
imp 11407 89
all 11408
imp 11409 89
spec 9069 464 9070
spec 9076 464 9077
mp 888 11412 2641
mp 11410 11411 11413
mp 11347 11414 2641
mp 778 11406 11415
mp 10806 2641 11416
intro 11417
* 6 785
s 11419
= 184 11420
imp 11421 89
all 11422
imp 11423 89
* 1 11420
+ 11425 17
= 142 11426
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 11424 11431
imp 11432 89
subst 2022 5 464 2641 5162
* 884 818
s 11435
= 7 11436
imp 11437 89
all 11438
imp 11439 89
* 1 11436
+ 11441 5
= 1190 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11440 11447
imp 11448 89
* 1211 785
s 11450
= 7 11451
imp 11452 89
all 11453
imp 11454 89
* 1 11451
+ 11456 5
= 142 11457
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
imp 11455 11462
imp 11463 89
= 657 11436
imp 11465 89
all 11466
imp 11467 89
+ 11441 142
= 1190 11469
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 11468 11474
imp 11475 89
* 1211 1190
s 11477
= 1210 11478
imp 11479 89
all 11480
imp 11481 89
* 1 11478
+ 11483 464
= 1391 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11482 11489
imp 11490 89
= 7 11478
imp 11492 89
all 11493
imp 11494 89
+ 11483 5
= 1391 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 11495 11501
imp 11502 89
imp 11503 4499
imp 11491 11504
* 1489 1391
s 11506
= 184 11507
imp 11508 89
all 11509
imp 11510 89
* 1 11507
+ 11512 17
= 1467 11513
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 11511 11518
imp 11519 89
= 7 11507
imp 11521 89
all 11522
imp 11523 89
+ 11512 5
= 1467 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11524 11530
imp 11531 89
imp 11532 119
imp 11520 11533
all 11534
* 398 1467
s 11536
= 184 11537
imp 11538 89
all 11539
imp 11540 89
* 1 11537
+ 11542 17
= 1472 11543
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
imp 11541 11548
imp 11549 89
= 7 11537
imp 11551 89
all 11552
imp 11553 89
+ 11542 5
= 1472 11555
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
imp 11554 11560
imp 11561 89
imp 11562 119
imp 11550 11563
all 11564
all 11565
= 5799 558
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
imp 556 11571
imp 11572 89
= 5799 712
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 711 11578
imp 11579 89
imp 11580 119
imp 11573 11581
all 11582
all 11583
all 11584
spec 725 818 2641
spec 11585 785 11586
spec 11566 464 11587
spec 11535 127 11588
spec 11505 1 11589
mp 11476 11590 2641
mp 11449 11591 2641
subst 11464 127 1 11592 2641
intro 11593
* 6 1190
s 11595
= 184 11596
imp 11597 89
all 11598
imp 11599 89
* 1 11596
+ 11601 17
= 1391 11602
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
imp 11600 11607
imp 11608 89
= 1 266
refl 464
law 11611
subst 11610 464 5 11434 11612
subst 11609 5 464 11613 2641
mp 11449 11594 11614
subst 11433 464 5 11434 11615
mp 10806 2641 11616
intro 11617
mp 11347 11418 11618
intro 11619
dne 11620
intro 11621
intro 11622
gen 11623
gen 11624
mp 11124 11345 11625
intro 11626
intro 11627
mp 11146 2641 2641
intro 11629
intro 11630
mp 11148 2641 11631
intro 11632
dne 11633
mp 11146 11628 11634
intro 11635
mp 11142 2641 2641
intro 11637
intro 11638
mp 11148 2641 11639
intro 11640
dne 11641
mp 11142 11636 11642
intro 11643
mp 11149 11644 2641
mp 11344 2641 11645
intro 11646
gen 11647
mp 11151 11337 11648
intro 11649
dne 11650
mp 11127 2641 11651
intro 11652
gen 11653
mp 11103 11120 11654
intro 11655
dne 11656
mp 11101 2641 11657
intro 11658
gen 11659
mp 11041 11090 11660
intro 11661
dne 11662
intro 11663
= 25 183
imp 11665 89
all 11666
imp 11667 89
imp 201 123
imp 11668 11669
spec 139 208 6691
spec 11670 17 11671
mp 117 11672 6778
mp 519 11673 2641
mp 379 11664 11674
intro 11675
intro 11676
gen 11677
mp 11065 11089 11678
mp 11044 11052 11679
intro 11680
intro 11681
intro 11682
gen 11683
gen 11684
gen 11685
gen 11686
mp 759 11031 11687
intro 11688
+ 566 5
= 11690 464
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 711 11695
imp 11696 89
+ 566 17
= 11698 464
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 556 11703
imp 11704 89
= 760 11129
imp 11706 89
all 11707
imp 11708 89
* 11129 1
+ 11710 127
= 11711 266
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 11709 11716
imp 11717 89
= 7 11129
imp 11719 89
all 11720
imp 11721 89
+ 11710 5
= 11723 266
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 11722 11728
imp 11729 89
imp 11730 3309
imp 11718 11731
* 11156 1
+ 11733 17
= 11734 614
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 11160 11739
imp 11740 89
= 7 11156
imp 11742 89
all 11743
imp 11744 89
+ 11733 5
= 11746 614
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
imp 11745 11751
imp 11752 89
imp 11753 119
imp 11741 11754
all 11755
= 682 785
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 681 11761
imp 11762 89
= 404 785
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
imp 402 11768
imp 11769 89
imp 11770 119
imp 11763 11771
all 11772
all 11773
spec 701 142 2641
spec 11774 251 11775
spec 11756 5 11776
spec 11732 1 11777
+ 11134 5
= 266 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 11722 11784
imp 11785 89
imp 11786 11730
* 609 1
+ 11788 5
= 11789 614
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 613 11794
imp 11795 89
imp 623 11796
all 11797
= 785 258
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
imp 256 11803
imp 11804 89
= 418 785
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 256 11810
imp 11811 89
imp 11805 11812
all 11813
all 11814
spec 706 142 2641
spec 11815 127 11816
spec 11798 17 11817
spec 11787 5 11818
mp 565 11819 2641
mp 11705 11778 11820
spec 11787 1 11818
mp 719 11822 2641
mp 11697 11821 11823
intro 11824
intro 11825
gen 11826
gen 11827
gen 11828
gen 11829
gen 11830
mp 726 11689 11831
intro 11832
mp 256 2641 2641
intro 11834
intro 11835
mp 264 2641 11836
intro 11837
dne 11838
mp 256 2641 11839
mp 262 2641 2641
intro 11841
intro 11842
mp 264 2641 11843
intro 11844
dne 11845
spec 11700 1 2641
* 524 5
+ 11848 17
= 11849 1
refl 142
law 11851
subst 1980 142 258 2641 11852
= 11849 42
= 566 557
spec 66 252 2641
spec 11855 1 11856
refl 418
law 11858
subst 11854 417 257 11857 11859
subst 11850 258 142 11853 11860
mp 419 11847 11861
intro 11862
mp 11702 2641 11863
intro 11864
gen 11865
mp 261 11846 11866
intro 11867
dne 11868
mp 422 11840 11869
intro 11870
intro 11871
gen 11872
gen 11873
gen 11874
gen 11875
mp 707 11833 11876
intro 11877
imp 668 89
all 11879
+ 663 17
= 664 11881
= 3423 3881
= 142 127
imp 11883 11884
= 3563 13
= 464 5
imp 11886 11887
all 11888
spec 46 127 2641
spec 11889 17 11890
spec 11885 663 11891
+ 7623 142
= 11893 1
= 266 1
* 658 1
+ 11896 127
+ 7623 127
= 11897 11898
= 760 658
imp 11900 89
all 11901
imp 11902 89
= 657 884
imp 11904 89
all 11905
imp 11906 89
+ 1358 127
= 11908 266
+ 11896 142
= 11910 266
imp 11911 219
imp 11909 11912
imp 11907 11913
= 1210 1211
imp 11915 89
all 11916
imp 11917 89
+ 1130 142
= 11919 614
* 884 1
+ 11921 464
= 11922 614
imp 11923 219
imp 11920 11924
imp 11918 11925
all 11926
= 8066 1489
imp 11928 89
all 11929
imp 11930 89
+ 1212 464
= 11932 785
* 1211 1
+ 11934 17
= 11935 785
imp 11936 219
imp 11933 11937
imp 11931 11938
all 11939
all 11940
= 657 2950
imp 11942 89
all 11943
imp 11944 89
+ 1550 127
= 11946 818
* 1489 1
+ 11948 17
= 11949 818
imp 11950 219
imp 11947 11951
imp 11945 11952
all 11953
all 11954
all 11955
= 664 1190
= 667 1190
imp 11958 219
imp 11957 11959
imp 662 11960
all 11961
all 11962
all 11963
all 11964
spec 676 464 2641
spec 11965 142 11966
spec 11956 17 11967
spec 11941 127 11968
spec 11927 1 11969
spec 11914 5 11970
mp 11903 11971 2641
mp 668 11972 2641
mp 665 11973 2641
mp 123 5490 11974
= 1210 884
imp 11976 89
all 11977
imp 11978 89
= 11893 266
= 11897 266
imp 11981 379
imp 11980 11982
imp 11979 11983
= 8066 1211
imp 11985 89
all 11986
imp 11987 89
+ 1130 464
= 11989 614
+ 11921 142
= 11991 614
imp 11992 219
imp 11990 11993
imp 11988 11994
all 11995
= 9135 1489
imp 11997 89
all 11998
imp 11999 89
+ 1212 266
= 12001 785
imp 12002 11937
imp 12000 12003
all 12004
all 12005
spec 11956 127 11967
spec 12006 17 12007
spec 11996 5 12008
spec 11984 1 12009
mp 662 12010 2641
mp 665 12011 2641
mp 668 12012 2641
mp 219 11975 12013
subst 2022 5 1 12014 5162
subst 1942 1 5 12015 5252
refl 11881
law 12017
subst 11899 5 1 12016 12018
= 1 11908
refl 667
law 12021
subst 12020 667 464 2641 12022
subst 11895 667 11881 12019 12023
subst 11894 464 11881 12024 2641
mp 11882 11892 12025
mp 7441 2641 12026
intro 12027
gen 12028
mp 11880 2641 12029
intro 12030
dne 12031
mp 37 2641 12032
intro 12033
gen 12034
mp 685 2641 12035
intro 12036
dne 12037
intro 12038
mp 693 2641 2641
intro 12040
intro 12041
mp 695 2641 12042
intro 12043
dne 12044
mp 693 12039 12045
intro 12046
mp 402 2641 2641
intro 12048
intro 12049
mp 695 2641 12050
intro 12051
dne 12052
mp 402 12047 12053
intro 12054
mp 696 12055 2641
intro 12056
mp 686 2641 2641
intro 12058
intro 12059
mp 688 2641 12060
intro 12061
dne 12062
mp 686 12057 12063
intro 12064
mp 681 2641 2641
intro 12066
intro 12067
mp 688 2641 12068
intro 12069
dne 12070
mp 681 12065 12071
intro 12072
mp 689 12073 2641
intro 12074
intro 12075
gen 12076
gen 12077
gen 12078
gen 12079
mp 702 11878 12080
intro 12081
s 11893
+ 12083 1
= 12084 11893
imp 12085 89
all 12086
imp 12087 89
spec 196 664 2641
+ 11908 1
= 12090 11893
imp 12091 89
all 12092
imp 12093 89
= 12084 11908
imp 12095 89
all 12096
imp 12097 89
+ 8071 464
s 12099
+ 12100 1
* 884 17
+ 12102 142
= 12101 12103
imp 12104 89
all 12105
imp 12106 89
+ 12103 1
= 12108 5
imp 12109 89
all 12110
imp 12111 89
= 12101 5
imp 12113 89
all 12114
imp 12115 89
imp 12112 12116
imp 12107 12117
* 1211 142
+ 12119 266
s 12120
+ 12121 1
= 12122 17
imp 12123 89
all 12124
imp 12125 89
= 12122 5
imp 12127 89
all 12128
imp 12129 89
imp 123 12130
imp 12126 12131
all 12132
s 664
spec 140 12134 2641
spec 12133 667 12135
spec 12118 664 12136
+ 7623 658
+ 12138 1
= 12139 11908
imp 12140 89
all 12141
imp 12142 89
= 12084 12138
imp 12144 89
all 12145
imp 12146 89
+ 8071 884
= 12101 12148
imp 12149 89
all 12150
imp 12151 89
+ 12148 1
= 12153 5
imp 12154 89
all 12155
imp 12156 89
imp 12157 12116
imp 12152 12158
+ 663 656
spec 12133 12160 12135
spec 12159 667 12161
+ 7623 656
+ 12163 1
= 12164 12138
imp 12165 89
all 12166
imp 12167 89
= 12084 12163
imp 12169 89
all 12170
imp 12171 89
+ 8071 658
= 12101 12173
imp 12174 89
all 12175
imp 12176 89
+ 12173 1
= 12178 5
imp 12179 89
all 12180
imp 12181 89
imp 12182 12116
imp 12177 12183
+ 663 398
spec 12133 12185 12135
spec 12184 12160 12186
= 12134 12185
= 12083 1
imp 12189 12116
spec 125 12134 2641
spec 12190 12185 12191
= 1 12163
addS 663 127
law 12194
refl 12185
law 12196
subst 12193 12185 12134 12195 12197
mp 12188 12192 12198
mp 12172 12187 12199
+ 7623 1
= 12201 7623
imp 12202 89
all 12203
imp 12204 89
+ 8071 1
= 12206 8071
imp 12207 89
all 12208
imp 12209 89
= 1210 5
imp 12211 89
all 12212
imp 12213 89
+ 8071 5
= 12178 12215
imp 12216 89
all 12217
imp 12218 89
imp 12214 12219
imp 12210 12220
+ 12119 1
= 12222 12119
imp 12223 89
all 12224
imp 12225 89
+ 12119 17
+ 12227 1
+ 12119 5
= 12228 12229
imp 12230 89
all 12231
imp 12232 89
imp 123 12233
imp 12226 12234
all 12235
+ 9248 1
= 12237 127
imp 12238 89
all 12239
imp 12240 89
+ 9248 17
+ 12242 1
= 12243 150
imp 12244 89
all 12245
imp 12246 89
imp 123 12247
imp 12241 12248
all 12249
all 12250
spec 159 663 2641
spec 12251 663 12252
spec 12236 398 12253
spec 12221 656 12254
spec 107 663 2641
mp 12205 12255 12256
mp 662 12257 2641
mp 12168 12200 12258
mp 12147 12162 12259
+ 1358 1
= 12261 11908
imp 12262 89
all 12263
imp 12264 89
= 12139 1358
imp 12266 89
all 12267
imp 12268 89
= 12153 12102
imp 12270 89
all 12271
imp 12272 89
+ 12102 1
= 12274 5
imp 12275 89
all 12276
imp 12277 89
imp 12278 12157
imp 12273 12279
+ 12119 1211
+ 12281 1
= 12282 17
imp 12283 89
all 12284
imp 12285 89
= 12282 5
imp 12287 89
all 12288
imp 12289 89
imp 123 12290
imp 12286 12291
all 12292
spec 140 12160 2641
spec 12293 666 12294
spec 12280 667 12295
* 658 183
+ 12297 1
= 12298 1358
imp 12299 89
all 12300
imp 12301 89
= 12139 12297
imp 12303 89
all 12304
imp 12305 89
* 884 398
= 12153 12307
imp 12308 89
all 12309
imp 12310 89
+ 12307 1
= 12312 5
imp 12313 89
all 12314
imp 12315 89
imp 12316 12157
imp 12311 12317
* 656 6
spec 12293 12319 12294
spec 12318 666 12320
= 12160 12319
= 12138 1
imp 12323 12157
spec 125 12160 2641
spec 12324 12319 12325
= 1 12297
mulS 656 5
law 12328
refl 12319
law 12330
subst 12327 12319 12160 12329 12331
mp 12322 12326 12332
mp 12306 12321 12333
= 12312 1130
imp 12335 89
all 12336
imp 12337 89
imp 6798 12338
imp 8070 12339
= 9135 1211
imp 12341 89
all 12342
imp 12343 89
* 1211 17
+ 12345 1
= 12346 1212
imp 12347 89
all 12348
imp 12349 89
imp 123 12350
imp 12344 12351
all 12352
= 1490 127
imp 12354 89
all 12355
imp 12356 89
* 1489 17
+ 12358 1
= 12359 163
imp 12360 89
all 12361
imp 12362 89
imp 123 12363
imp 12357 12364
all 12365
all 12366
spec 172 656 2641
spec 12367 656 12368
spec 12353 6 12369
spec 12340 1 12370
mp 8065 12371 8109
mp 201 12372 2641
mp 12302 12334 12373
mp 12269 12296 12374
= 667 667
spec 12263 17 2641
mp 12376 12377 12022
intro 12378
mp 12265 12375 12379
mp 12143 12260 12380
mp 12098 12137 12381
= 667 664
= 11908 1
imp 12384 12112
spec 125 667 2641
spec 12385 664 12386
= 1 11893
refl 664
law 12389
subst 12388 664 464 2641 12390
subst 12384 464 664 12391 2641
mp 12383 12387 12392
mp 12094 12382 12393
mp 12088 12089 12394
intro 12395
imp 219 89
spec 654 1 2641
spec 653 5 12398
mp 12397 12399 2641
mp 201 12396 12400
intro 12401
dne 12402
intro 12403
intro 12404
intro 12405
gen 12406
gen 12407
gen 12408
gen 12409
gen 12410
gen 12411
mp 677 12082 12412
intro 12413
imp 1942 89
spec 225 1 2641
spec 224 5 12416
mp 219 12417 4632
subst 1942 1 5 2641 5252
mp 119 6056 12419
mp 123 2641 12420
intro 12421
mp 12415 12418 12422
intro 12423
gen 12424
gen 12425
mp 655 12414 12426
intro 12427
+ 5 257
= 12429 142
spec 11275 257 2641
* 5 524
+ 17 12432
= 12433 1
spec 4341 257 4342
subst 12434 258 142 11853 12435
mp 12430 12431 12436
intro 12437
mp 11277 2641 12438
intro 12439
gen 12440
mp 261 11846 12441
intro 12442
dne 12443
intro 12444
gen 12445
gen 12446
gen 12447
gen 12448
mp 652 12428 12449
intro 12450
* 6 464
s 12452
* 12453 1
* 11129 17
s 12455
= 12454 12456
imp 12457 89
all 12458
imp 12459 89
imp 2555 12460
all 12461
imp 12462 89
all 12463
imp 219 468
imp 344 12465
all 12466
* 6 266
s 12468
* 12469 1
* 8842 17
s 12471
= 12470 12472
imp 12473 89
all 12474
imp 12475 89
imp 519 12476
all 12477
imp 12478 89
all 12479
imp 12480 89
imp 12467 12481
imp 459 12482
spec 538 17 2641
spec 12483 5 12484
mp 589 12485 2641
mp 596 12486 2641
+ 11134 127
= 5 12488
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 11709 12493
imp 12494 89
imp 794 10806
imp 778 12496
all 12497
all 12498
imp 12499 89
imp 12495 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
s 11848
* 523 464
+ 12507 17
* 12506 12508
+ 464 12509
= 12510 558
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 556 12515
imp 12516 89
* 11156 127
s 12518
* 11155 614
+ 12520 142
* 12519 12521
+ 614 12522
= 12523 616
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
imp 613 12528
imp 12529 89
imp 623 12530
imp 607 12531
all 12532
all 12533
imp 12534 89
imp 12517 12535
imp 12536 89
s 417
* 251 142
+ 12539 5
* 12538 12540
+ 142 12541
spec 12503 12542 2641
= 25 523
imp 12544 89
all 12545
imp 12546 89
imp 136 9075
spec 190 5 2641
spec 12548 251 12549
= 143 523
imp 12551 89
all 12552
imp 12553 89
= 25 142
imp 12555 89
all 12556
imp 12557 89
= 128 464
imp 12559 89
all 12560
imp 12561 89
imp 4478 136
imp 12562 12563
imp 123 730
imp 6262 12565
all 12566
spec 140 5 2641
spec 12567 127 12568
spec 12564 251 12569
mp 12558 12570 2641
+ 8742 1
= 12572 523
imp 12573 89
all 12574
imp 12575 89
= 143 8742
imp 12577 89
all 12578
imp 12579 89
* 51 464
= 3562 12581
imp 12582 89
all 12583
imp 12584 89
+ 12581 1
= 12586 5
imp 12587 89
all 12588
imp 12589 89
imp 12590 4478
imp 12585 12591
spec 6773 8223 6774
spec 12592 251 12593
= 127 8223
spec 4500 8223 4501
= 1 8742
spec 56 127 2641
refl 8223
law 12599
subst 12597 8223 127 12598 12600
mp 12595 12596 12601
mp 12580 12594 12602
= 231 398
imp 12604 89
all 12605
imp 12606 89
= 231 656
imp 12608 89
all 12609
imp 12610 89
= 12586 663
imp 12612 89
all 12613
imp 12614 89
imp 4478 12615
imp 12611 12616
= 231 658
imp 12618 89
all 12619
imp 12620 89
+ 7726 1
= 12622 1358
imp 12623 89
all 12624
imp 12625 89
imp 123 12626
imp 12621 12627
all 12628
= 12622 163
imp 12630 89
all 12631
imp 12632 89
imp 123 12633
imp 589 12634
all 12635
all 12636
spec 172 51 2641
spec 12637 183 12638
spec 12629 127 12639
spec 12617 127 12640
spec 335 17 2641
mp 12607 12641 12642
mp 6702 12643 6737
mp 12576 12603 12644
mp 12554 12571 12645
mp 12547 12550 12646
mp 556 2641 12647
* 1 12540
+ 12649 142
* 12650 252
+ 12651 5
= 12542 12652
spec 12512 12650 2641
s 566
* 12655 12508
+ 464 12656
* 1 12508
+ 12658 464
* 12659 524
+ 12660 17
= 12657 12661
s 11710
* 11128 266
+ 12664 5
* 12663 12665
+ 266 12666
* 1 12665
+ 12668 266
* 12669 11129
+ 12670 5
= 12667 12671
all 12672
s 11733
* 11155 17
+ 12675 5
* 12674 12676
+ 17 12677
* 1 12676
+ 12679 17
* 12680 11156
+ 12681 5
= 12678 12682
all 12683
all 12684
spec 551 251 2641
spec 12685 142 12686
spec 12673 5 12687
spec 12662 1 12688
mp 12653 12654 12689
intro 12690
mp 12514 12648 12691
intro 12692
mp 12517 2641 12693
= 11788 12522
imp 12695 89
all 12696
imp 12697 89
* 10346 1
= 12699 5
imp 12700 89
all 12701
imp 12702 89
+ 785 5
= 12704 10383
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
imp 10382 12709
imp 12710 89
imp 12703 12711
imp 10390 12712
+ 12664 127
* 12456 12714
= 184 10392
imp 12716 89
all 12717
imp 12718 89
+ 10397 17
= 818 12720
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
imp 12719 12725
imp 12726 89
* 10392 1
= 12728 5
imp 12729 89
all 12730
imp 12731 89
+ 818 5
= 12733 12720
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 12719 12738
imp 12739 89
imp 12732 12740
imp 12727 12741
all 12742
= 184 10923
imp 12744 89
all 12745
imp 12746 89
+ 10928 17
= 1190 12748
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
imp 12747 12753
imp 12754 89
* 10923 1
= 12756 5
imp 12757 89
all 12758
imp 12759 89
+ 1190 5
= 12761 12748
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 12747 12766
imp 12767 89
imp 12760 12768
imp 12755 12769
all 12770
all 12771
= 1391 558
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 556 12777
imp 12778 89
+ 1391 5
= 12780 558
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 556 12785
imp 12786 89
imp 570 12787
imp 12779 12788
all 12789
all 12790
all 12791
spec 584 266 2641
spec 12792 464 12793
spec 12772 5 12794
spec 12743 1 12795
spec 12713 12715 12796
mp 623 12797 2641
= 11788 12519
imp 12799 89
all 12800
imp 12801 89
* 884 614
s 12803
* 12804 142
s 12805
= 12699 12806
imp 12807 89
all 12808
imp 12809 89
* 12806 5
= 12699 12811
imp 12812 89
all 12813
imp 12814 89
imp 12810 12815
= 12728 17
imp 12817 89
all 12818
imp 12819 89
= 12728 69
imp 12821 89
all 12822
imp 12823 89
imp 12820 12824
all 12825
spec 364 12453 2641
spec 12826 12456 12827
spec 12816 12714 12828
= 7 266
imp 12830 89
all 12831
imp 12832 89
* 6 614
s 12834
* 12835 1
= 12836 12806
imp 12837 89
all 12838
imp 12839 89
imp 12833 12840
spec 12841 5 2641
mp 607 12842 2641
mp 12802 12829 12843
mp 12698 12798 12844
intro 12845
intro 12846
gen 12847
gen 12848
mp 12534 12694 12849
intro 12850
mp 12537 12543 12851
intro 12852
mp 12505 2641 12853
intro 12854
gen 12855
mp 12464 12487 12856
intro 12857
dne 12858
intro 12859
intro 12860
intro 12861
gen 12862
gen 12863
gen 12864
gen 12865
mp 647 12451 12866
intro 12867
mp 556 2641 2641
intro 12869
intro 12870
mp 564 2641 12871
intro 12872
dne 12873
mp 556 2641 12874
mp 562 2641 2641
intro 12876
intro 12877
mp 564 2641 12878
intro 12879
dne 12880
= 6709 12488
imp 12882 89
all 12883
imp 12884 89
= 11710 17
imp 12886 89
all 12887
+ 11161 142
= 5645 12889
imp 12890 89
all 12891
imp 12892 89
* 8 11129
+ 12894 127
= 6709 12895
spec 12891 8 2641
* 18 11156
+ 12898 142
= 3881 12899
* 5 11129
+ 12901 127
= 1 614
refl 266
law 12904
subst 12903 266 12902 2641 12905
* 17 11156
+ 12907 142
+ 12908 1
= 12909 12899
* 11156 5
= 1 12911
refl 11710
law 12913
subst 12912 11710 17 2641 12914
subst 4367 17 11710 12915 4369
+ 12908 12911
= 12917 1
* 1 3133
* 1 464
* 5 3133
+ 1006 127
+ 12921 12922
+ 5 12923
+ 12920 12924
+ 12919 12925
+ 1 12926
= 1 12899
= 12899 1
+ 12921 1006
+ 5 12930
+ 12920 12931
+ 12919 12932
+ 1 12933
+ 12934 127
* 5 3151
* 17 3151
+ 12937 3415
+ 17 12938
+ 3572 12939
+ 12936 12940
+ 5 12941
+ 12942 142
= 12943 1
+ 12933 127
+ 1 12945
+ 12941 142
+ 5 12947
= 12948 8
= 12947 1
+ 12932 127
+ 12919 12951
+ 12940 142
+ 12936 12953
+ 12936 1
= 12954 12955
= 12953 1
+ 12931 127
+ 12920 12958
+ 12939 142
+ 3572 12960
+ 3572 1
= 12961 12962
= 12960 1
+ 12930 127
+ 5 12965
+ 12938 142
+ 17 12967
= 12968 25
+ 12938 1
+ 3415 1
+ 12937 12971
= 12970 12972
* 266 614
* 127 12974
+ 12975 5
+ 12976 1
+ 12975 8
= 12977 12978
all 12979
spec 23 12921 2641
spec 12980 1006 12981
spec 12973 127 12982
refl 12966
law 12984
subst 12969 12965 12923 12983 12985
+ 12939 1
+ 17 12970
= 12987 12988
+ 127 8
= 174 12990
all 12991
spec 23 5 2641
spec 12992 12930 12993
spec 12989 127 12994
subst 12964 12966 12924 12986 12995
refl 12959
law 12997
subst 12963 12958 12924 12996 12998
+ 12940 1
+ 3572 12987
= 13000 13001
+ 3574 5
+ 13003 1
+ 3574 8
= 13004 13005
all 13006
spec 23 12920 2641
spec 13007 12931 13008
spec 13002 127 13009
subst 12957 12959 12925 12999 13010
refl 12952
law 13012
subst 12956 12951 12925 13011 13013
+ 12941 1
+ 12936 13000
= 13015 13016
* 17 12974
+ 13018 5
+ 13019 1
+ 13018 8
= 13020 13021
all 13022
spec 23 12919 2641
spec 13023 12932 13024
spec 13017 127 13025
subst 12950 12952 12926 13014 13026
refl 12946
law 13028
subst 12949 12945 12926 13027 13029
+ 12942 1
+ 5 13015
= 13031 13032
spec 23 1 2641
spec 22 12933 13034
spec 13033 127 13035
subst 12944 12946 12927 13030 13036
= 12899 3423
= 12898 1
+ 3133 464
+ 51 13040
* 13 13041
+ 3151 266
+ 51 13043
* 4307 13044
= 13045 1
+ 12919 12920
+ 1 13047
+ 13048 12931
+ 12936 3572
+ 5 13050
+ 13051 12939
= 13052 1
+ 13047 12931
+ 1 13054
+ 13050 12939
+ 5 13056
= 13057 8
+ 13050 1
+ 12936 12962
= 13059 13060
spec 13023 12920 13024
spec 13061 12931 13062
refl 13055
law 13064
subst 13058 13054 12933 13063 13065
+ 13051 1
+ 5 13059
= 13067 13068
spec 22 13047 13034
spec 13069 12931 13070
subst 13053 13055 12934 13066 13071
* 1 13041
* 5 13041
+ 13073 13074
* 5 13044
* 17 13044
+ 13076 13077
= 13078 1
+ 13048 13074
+ 13051 13077
= 13081 13067
= 13077 1
* 5 51
* 5 13040
+ 13084 13085
* 17 51
* 17 13043
+ 13087 13088
= 13089 1
+ 5 13085
+ 17 13088
= 13092 25
+ 3151 1
* 17 13094
+ 12937 70
= 13095 13096
* 127 8
+ 163 353
= 13098 13099
all 13100
spec 74 5 2641
spec 13101 3133 13102
spec 13097 464 13103
refl 13091
law 13105
subst 13093 13085 12930 13104 13106
+ 1 13088
= 13089 13108
spec 53 5 2641
refl 13086
law 13111
subst 13109 13084 5 13110 13112
subst 13090 13091 12931 13107 13113
* 17 231
+ 13087 70
= 13115 13116
spec 13101 51 13102
spec 13117 13040 13118
subst 13083 13086 12931 13114 13119
refl 13080
law 13121
subst 13082 13074 12931 13120 13122
+ 1 13077
= 13078 13124
= 13076 1
* 1 13040
+ 52 13127
* 5 13043
+ 13084 13129
= 13130 1
+ 1 13127
+ 5 13129
= 13133 8
* 5 13094
+ 12936 59
= 13135 13136
spec 74 1 2641
spec 73 3133 13138
spec 13137 464 13139
refl 13132
law 13141
subst 13134 13127 13047 13140 13142
+ 1 13129
= 13130 13144
spec 53 1 2641
refl 13128
law 13147
subst 13145 52 1 13146 13148
subst 13131 13132 13048 13143 13149
* 5 231
+ 13084 59
= 13151 13152
spec 73 51 13138
spec 13153 13040 13154
subst 13126 13128 13048 13150 13155
refl 13075
law 13157
subst 13125 13073 13048 13156 13158
subst 13079 13080 13049 13123 13159
* 4307 1
+ 59 70
= 13161 13162
spec 80 1 2641
spec 79 5 13164
spec 13163 13041 13165
subst 13046 13075 13049 13160 13166
subst 13046 13049 12934 13072 13167
* 13 11129
* 4307 11156
= 13170 13161
= 11156 1
+ 13040 51
+ 13043 51
= 13174 1
+ 51 464
+ 3133 13176
+ 3151 231
+ 51 13094
= 13178 13179
+ 12974 8
+ 12974 1
+ 5 13182
= 13181 13183
all 13184
spec 34 3133 2641
spec 13185 51 13186
spec 13180 464 13187
+ 3133 6580
+ 266 51
+ 3151 13190
= 13191 13094
spec 3953 51 3954
refl 13189
law 13194
subst 13192 6580 13176 13193 13195
+ 13043 1
+ 3151 3835
= 13197 13198
+ 12974 5
+ 13200 1
= 13201 13181
all 13202
spec 23 3133 2641
spec 13203 464 13204
spec 13199 51 13205
subst 13175 13189 13177 13196 13206
subst 13175 13177 13041 13188 13207
s 13040
= 1 13174
+ 13040 0
s 13211
+ 13043 0
s 13213
= 13214 208
add0 13040
law 13216
refl 13212
law 13218
subst 13215 13211 13040 13217 13219
addS 13040 0
law 13221
subst 13175 13212 13209 13220 13222
refl 13173
law 13224
subst 13210 13173 13209 13223 13225
= 11156 208
= 11155 1
* 6566 464
* 13176 266
= 13230 1
+ 464 3133
spec 3953 3133 3954
+ 12581 3133
* 51 266
+ 13235 3151
+ 1 3151
= 13236 13237
spec 56 464 2641
refl 13234
law 13240
subst 13238 12581 464 13239 13241
* 13176 1
+ 55 1159
= 13243 13244
+ 51 5
* 13246 1
+ 55 59
= 13247 13248
all 13249
spec 80 51 2641
spec 13250 142 13251
spec 13245 464 13252
subst 13231 13234 13232 13242 13253
subst 13231 13232 13040 13233 13254
= 11155 3443
= 658 1
= 1 6580
= 6580 1
+ 142 0
s 13260
= 6015 208
add0 142
law 13263
refl 13261
law 13265
subst 13262 13260 142 13264 13266
addS 142 0
law 13268
subst 13259 13261 656 13267 13269
refl 6578
law 13271
subst 13258 6578 656 13270 13272
subst 13257 6578 6566 6583 13273
refl 11128
law 13275
subst 13256 656 6566 13274 13276
subst 13228 13229 13040 13255 13277
refl 11129
law 13279
subst 13227 11128 13040 13278 13280
subst 13172 13209 13173 13226 13281
subst 13172 13173 13041 13208 13282
refl 13169
law 13284
subst 13171 11129 13041 13283 13285
= 12898 11161
refl 12894
law 13288
subst 13287 8 13 4343 13289
subst 13039 13169 13042 13286 13290
subst 13039 13042 12934 13168 13291
refl 12895
law 13293
subst 13038 12894 12934 13292 13294
subst 12929 12935 12927 13037 13295
subst 12928 12895 12927 13296 13294
+ 12924 13048
+ 3415 142
+ 12937 13299
+ 17 13300
+ 13301 13051
= 13302 1
+ 12920 12923
+ 12919 13304
+ 1 13305
+ 5 13306
+ 3572 13300
+ 12936 13308
+ 5 13309
+ 17 13310
= 13311 1
+ 5 13305
+ 1 13313
+ 17 13309
+ 5 13315
= 13316 8
= 13315 1
+ 5 13304
+ 12919 13319
+ 17 13308
+ 12936 13321
= 13322 12955
+ 17 12962
+ 3572 25
= 13324 13325
+ 5 128
= 12990 13327
all 13328
spec 34 5 2641
spec 13329 12920 13330
spec 13326 12923 13331
refl 13320
law 13333
subst 13323 13319 12925 13332 13334
+ 17 12955
+ 12936 25
= 13336 13337
spec 13329 12919 13330
spec 13338 13304 13339
subst 13318 13320 12926 13335 13340
refl 13314
law 13342
subst 13317 13313 12926 13341 13343
spec 13329 1 13330
spec 32 13305 13345
subst 13312 13314 12927 13344 13346
+ 12923 13048
+ 5 13348
+ 13300 13051
+ 17 13350
= 13351 25
= 13350 1
+ 12920 12922
+ 12919 13354
+ 1 13355
+ 12921 13356
+ 3572 13299
+ 12936 13358
+ 5 13359
+ 12937 13360
= 13361 1
+ 12921 13355
+ 1 13363
+ 12937 13359
+ 5 13365
= 13366 8
= 13365 1
+ 12921 13354
+ 12919 13369
+ 12937 13358
+ 12936 13371
= 13372 12955
+ 12937 12962
+ 12937 1
+ 3572 13375
= 13374 13376
+ 12975 1
+ 5 13378
= 12978 13379
all 13380
spec 34 12921 2641
spec 13381 12920 13382
spec 13377 12922 13383
refl 13370
law 13385
subst 13373 13369 13304 13384 13386
+ 12937 12955
+ 12936 13375
= 13388 13389
spec 13381 12919 13382
spec 13390 13354 13391
subst 13368 13370 13305 13387 13392
refl 13364
law 13394
subst 13367 13363 13305 13393 13395
+ 12937 8
+ 5 13375
= 13397 13398
spec 13381 1 13382
spec 13399 13355 13400
subst 13362 13364 13306 13396 13401
+ 12922 13048
+ 12921 13403
+ 13299 13051
+ 12937 13405
= 13406 13375
= 13405 1
+ 12920 127
+ 12919 13409
+ 1 13410
+ 1006 13411
+ 3572 142
+ 12936 13413
+ 5 13414
+ 3415 13415
= 13416 1
+ 1006 13410
+ 1 13418
+ 3415 13414
+ 5 13420
= 13421 8
= 13420 1
+ 1006 13409
+ 12919 13424
+ 3415 13413
+ 12936 13426
= 13427 12955
+ 3415 12962
+ 3572 12971
= 13429 13430
+ 3486 8
+ 3486 1
+ 5 13433
= 13432 13434
all 13435
spec 34 1006 2641
spec 13436 12920 13437
spec 13431 127 13438
refl 13425
law 13440
subst 13428 13424 13354 13439 13441
+ 3415 12955
+ 12936 12971
= 13443 13444
spec 13436 12919 13437
spec 13445 13409 13446
subst 13423 13425 13355 13442 13447
refl 13419
law 13449
subst 13422 13418 13355 13448 13450
+ 3415 8
+ 5 12971
= 13452 13453
spec 13436 1 13437
spec 13454 13410 13455
subst 13417 13419 13356 13451 13456
+ 127 13048
+ 1006 13458
+ 142 13051
+ 3415 13460
= 13461 12971
= 13460 1
+ 127 13047
+ 1 13464
+ 142 13050
+ 5 13466
= 13467 8
= 13466 1
+ 127 12920
+ 12919 13470
+ 142 3572
+ 12936 13472
= 13473 12955
spec 3424 12920 3425
refl 13471
law 13476
subst 13474 13470 13409 13475 13477
+ 142 12955
+ 12936 143
= 13479 13480
spec 6866 12919 6867
spec 13481 12920 13482
subst 13469 13471 13410 13478 13483
refl 13465
law 13485
subst 13468 13464 13410 13484 13486
spec 6866 1 6867
spec 6573 13047 13488
subst 13463 13465 13411 13487 13489
refl 13459
law 13491
subst 13462 13458 13411 13490 13492
+ 13299 1
+ 3415 143
= 13494 13495
+ 3486 5
+ 13497 1
= 13498 13432
all 13499
spec 23 1006 2641
spec 13500 127 13501
spec 13496 13048 13502
subst 13408 13459 13412 13493 13503
subst 13408 13412 13356 13457 13504
refl 13404
law 13506
subst 13407 13403 13356 13505 13507
+ 13300 1
+ 12937 13494
= 13509 13510
spec 12980 12922 12981
spec 13511 13048 13512
subst 13353 13404 13357 13508 13513
subst 13353 13357 13306 13402 13514
refl 13349
law 13516
subst 13352 13348 13306 13515 13517
+ 13301 1
+ 17 13509
= 13519 13520
spec 12992 12923 12993
spec 13521 13048 13522
subst 13303 13349 13307 13518 13523
subst 13303 13307 12927 13347 13524
+ 12924 11710
+ 13301 12911
= 13527 13519
= 12911 1
* 13041 1
* 13044 5
= 13531 1
* 13040 1
+ 55 13533
* 13043 5
+ 232 13535
= 13536 1
+ 1 13533
+ 5 13535
= 13539 8
= 13535 1
* 3133 1
+ 13542 1159
* 3151 5
+ 13544 2594
= 13545 1
+ 12919 1159
+ 12936 2594
= 13548 12955
= 1530 3443
spec 66 464 2641
spec 13550 1 13551
refl 13547
law 13553
subst 13549 1159 12920 13552 13554
= 13545 4652
= 13544 1
* 142 12920
* 464 3572
= 13559 1
* 4276 464
* 1006 1
* 5 1159
= 13562 13563
spec 85 142 3448
spec 13564 464 13565
* 2477 464
* 1157 266
= 13568 3443
= 1159 12920
spec 66 142 2641
spec 13570 1 13571
refl 13567
law 13573
subst 13569 2477 4276 13572 13574
= 1 13568
* 1157 1
* 464 59
= 13577 13578
* 2594 1
* 266 59
= 13580 13581
all 13582
spec 86 142 2641
spec 13583 1 13584
spec 13579 464 13585
subst 13576 13567 13558 13586 13574
subst 13560 13567 13561 13575 13587
subst 13560 13561 12919 13566 13588
* 142 1159
* 464 2594
= 13591 1159
refl 13590
law 13593
subst 13592 1159 12920 13552 13594
* 3151 1
* 464 1530
= 13596 13597
spec 13583 464 13584
spec 13598 1 13599
subst 13557 13590 13558 13595 13600
subst 13557 13558 12919 13589 13601
refl 13543
law 13603
subst 13556 13542 12919 13602 13604
subst 13546 13547 13047 13555 13605
* 13043 1
+ 13596 1530
= 13607 13608
* 13200 1
* 12974 1
+ 13611 59
= 13610 13612
all 13613
spec 80 3133 2641
spec 13614 464 13615
spec 13609 1 13616
subst 13541 13543 13047 13606 13617
refl 13538
law 13619
subst 13540 13533 13047 13618 13620
+ 1 13535
= 13536 13622
spec 56 1 2641
refl 13534
law 13625
subst 13623 55 1 13624 13626
subst 13537 13538 13048 13621 13627
* 13044 1
+ 55 13607
= 13629 13630
spec 13250 13040 13251
spec 13631 1 13632
subst 13532 13534 13048 13628 13633
= 12911 64
subst 13635 11129 13041 13283 12914
subst 13529 13530 13048 13634 13636
refl 13526
law 13638
subst 13528 11710 13048 13637 13639
+ 1 12911
= 12917 13641
= 12908 1
= 12908 3423
= 12907 1
= 12907 70
refl 12901
law 13647
subst 13646 11129 13041 13283 13648
subst 13645 13074 12931 13120 13649
refl 12902
law 13651
subst 13644 12901 12931 13650 13652
subst 13643 12958 12924 12996 13653
+ 12902 11710
refl 13655
law 13656
subst 13642 12902 12924 13654 13657
subst 12918 13526 13298 13640 13658
subst 12918 13298 12927 13525 13659
subst 12918 12927 12895 13297 13660
subst 12910 11710 17 12916 13661
subst 12900 12902 266 12906 13662
mp 12896 12897 13663
intro 13664
mp 12893 2641 13665
intro 13666
gen 13667
mp 12888 2641 13668
intro 13669
dne 13670
mp 12885 2641 13671
intro 13672
gen 13673
mp 561 12881 13674
intro 13675
dne 13676
mp 575 12875 13677
intro 13678
intro 13679
intro 13680
gen 13681
gen 13682
gen 13683
gen 13684
gen 13685
mp 585 12868 13686
intro 13687
* 142 127
+ 13689 17
* 761 13690
+ 127 13691
= 13692 1
* 1 3430
* 1 3196
* 127 127
* 17 13696
* 1 13697
+ 17 3196
+ 5 13699
+ 13698 13700
+ 13695 13701
+ 13694 13702
+ 64 13703
* 5 13690
+ 13705 127
* 13706 656
+ 13707 17
= 1 13708
= 13708 1
+ 13698 13699
+ 13695 13711
+ 13694 13712
+ 64 13713
+ 13714 5
* 5 8591
* 5 2512
* 142 142
* 127 13718
* 5 13719
+ 127 2512
+ 13720 13721
+ 13717 13722
+ 13716 13723
+ 3577 13724
+ 13725 17
= 13726 1
+ 13713 5
+ 64 13728
+ 13724 17
+ 3577 13730
+ 3577 1
= 13731 13732
= 13730 1
+ 13712 5
+ 13694 13735
+ 13723 17
+ 13716 13737
+ 13716 1
= 13738 13739
= 13737 1
+ 13711 5
+ 13695 13742
+ 13722 17
+ 13717 13744
+ 13717 1
= 13745 13746
= 13744 1
+ 13699 5
+ 13698 13749
+ 13721 17
+ 13720 13751
+ 13720 1
= 13752 13753
= 13751 1
+ 5 3196
+ 17 13756
+ 127 25
+ 17 128
= 13758 13759
spec 6574 5 6575
spec 13760 3196 13761
+ 3196 5
+ 17 13763
+ 2512 17
+ 127 13765
= 13766 128
+ 2512 1
+ 1 2512
= 13768 13769
spec 15 3196 2641
spec 13770 5 13771
refl 13764
law 13773
subst 13767 13763 13756 13772 13774
+ 13721 1
+ 127 13768
= 13776 13777
spec 6591 3196 6592
spec 13778 5 13779
subst 13755 13764 13757 13775 13780
subst 13755 13757 13700 13762 13781
refl 13750
law 13783
subst 13754 13749 13700 13782 13784
+ 13722 1
+ 13720 13776
= 13786 13787
* 464 464
* 142 13789
* 17 13790
+ 13791 5
+ 13792 1
+ 13791 8
= 13793 13794
all 13795
spec 23 13698 2641
spec 13796 13699 13797
spec 13788 5 13798
subst 13748 13750 13701 13785 13799
refl 13743
law 13801
subst 13747 13742 13701 13800 13802
+ 13723 1
+ 13717 13786
= 13804 13805
* 17 3133
+ 13807 5
+ 13808 1
+ 13807 8
= 13809 13810
all 13811
spec 23 13695 2641
spec 13812 13711 13813
spec 13806 5 13814
subst 13741 13743 13702 13803 13815
refl 13736
law 13817
subst 13740 13735 13702 13816 13818
+ 13724 1
+ 13716 13804
= 13820 13821
* 17 1071
+ 13823 5
+ 13824 1
+ 13823 8
= 13825 13826
all 13827
spec 23 13694 2641
spec 13828 13712 13829
spec 13822 5 13830
subst 13734 13736 13703 13819 13831
refl 13729
law 13833
subst 13733 13728 13703 13832 13834
+ 13725 1
+ 3577 13820
= 13836 13837
+ 13763 1
+ 3196 8
= 13839 13840
all 13841
spec 23 64 2641
spec 13842 13713 13843
spec 13838 5 13844
subst 13727 13729 13704 13835 13845
= 13708 42
= 13707 1
+ 13695 17
+ 64 13849
* 13850 6625
+ 13717 127
+ 3577 13852
* 13853 6566
= 13854 1
+ 64 13694
+ 13856 13712
+ 3577 13716
+ 13858 1
+ 3577 13739
= 13859 13860
spec 13842 13694 13843
spec 13861 13712 13862
* 64 6625
* 13849 6625
+ 13864 13865
* 3577 6566
* 13852 6566
+ 13867 13868
= 13869 1
+ 13856 13865
+ 13858 13868
= 13872 13859
= 13868 1
+ 13695 13698
+ 13875 13699
+ 13717 13720
+ 13877 1
+ 13717 13753
= 13878 13879
spec 13812 13698 13813
spec 13880 13699 13881
* 13695 6625
* 17 6625
+ 13883 13884
* 13717 6566
* 127 6566
+ 13886 13887
= 13888 1
+ 13875 13884
+ 13877 13887
= 13891 13878
= 13887 1
+ 13087 3196
* 127 51
+ 13895 2512
= 13896 13769
spec 53 17 2641
refl 13894
law 13899
subst 13897 13087 17 13898 13900
* 127 231
+ 13895 353
= 13902 13903
* 142 8
+ 2475 2477
= 13905 13906
all 13907
spec 74 17 2641
spec 13908 51 13909
spec 13904 127 13910
subst 13893 13894 13699 13901 13911
refl 13890
law 13913
subst 13892 13884 13699 13912 13914
+ 1 13887
= 13888 13916
= 13886 1
* 13695 51
* 13695 127
+ 13919 13920
* 13717 51
* 13717 142
+ 13922 13923
= 13924 1
+ 13695 13920
+ 13717 13923
= 13927 13746
= 13923 1
* 3196 127
* 1 13930
* 2512 142
* 5 13932
= 13933 59
* 2512 1
* 127 2477
= 13935 13936
spec 3511 127 3512
spec 13937 127 13938
refl 13931
law 13940
subst 13934 13930 13697 13939 13941
* 13717 1
* 5 13935
= 13943 13944
spec 85 3196 3448
spec 13945 127 13946
subst 13929 13931 13698 13942 13947
refl 13926
law 13949
subst 13928 13920 13698 13948 13950
+ 1 13923
= 13924 13952
spec 53 13695 2641
refl 13921
law 13955
subst 13953 13919 13695 13954 13956
subst 13925 13926 13875 13951 13957
* 13717 231
+ 13922 13943
= 13959 13960
* 13807 8
* 13807 5
* 13807 1
+ 13963 13964
= 13962 13965
all 13966
spec 74 13695 2641
spec 13967 51 13968
spec 13961 127 13969
subst 13918 13921 13875 13958 13970
refl 13885
law 13972
subst 13917 13883 13875 13971 13973
subst 13889 13890 13876 13915 13974
* 13852 1
+ 13943 353
= 13976 13977
* 13808 1
+ 13964 59
= 13979 13980
all 13981
spec 80 13695 2641
spec 13982 17 13983
spec 13978 6625 13984
subst 13874 13885 13876 13975 13985
subst 13874 13876 13712 13882 13986
refl 13871
law 13988
subst 13873 13865 13712 13987 13989
+ 1 13868
= 13869 13991
= 13867 1
* 64 51
* 64 127
+ 13994 13995
* 3577 51
* 3577 142
+ 13997 13998
= 13999 1
+ 64 13995
+ 3577 13998
= 14002 13732
* 3577 1
* 5 70
= 14004 14005
spec 85 5 3448
spec 14006 127 14007
refl 14001
law 14009
subst 14003 13995 13694 14008 14010
+ 1 13998
= 13999 14012
spec 53 64 2641
refl 13996
law 14015
subst 14013 13994 64 14014 14016
subst 14000 14001 13856 14011 14017
* 3577 231
+ 13997 14004
= 14019 14020
* 3196 8
* 3196 5
+ 14023 3579
= 14022 14024
all 14025
spec 74 64 2641
spec 14026 51 14027
spec 14021 127 14028
subst 13993 13996 13856 14018 14029
refl 13866
law 14031
subst 13992 13864 13856 14030 14032
subst 13870 13871 13857 13990 14033
* 13853 1
+ 14004 13976
= 14035 14036
* 13763 1
+ 3579 59
= 14038 14039
all 14040
spec 80 64 2641
spec 14041 13849 14042
spec 14037 6625 14043
subst 13855 13866 13857 14034 14044
subst 13855 13857 13714 13863 14045
* 13850 398
* 13853 656
= 14048 14035
= 656 1
= 1 6578
= 6578 1
= 13261 208
add0 127
law 14054
refl 6649
law 14056
subst 14053 6648 127 14055 14057
addS 127 0
law 14059
subst 14052 6649 398 14058 14060
refl 6644
law 14062
subst 14051 6644 398 14061 14063
subst 14050 6644 6625 6885 14064
refl 14047
law 14066
subst 14049 398 6625 14065 14067
* 1 656
= 13707 14069
= 13706 1
+ 64 13695
+ 14072 17
+ 3577 13717
+ 14074 1
+ 3577 13746
= 14075 14076
spec 13842 13695 13843
spec 14077 17 14078
= 13706 3881
= 13705 1
* 1 13756
* 5 25
+ 3577 59
= 14083 14084
spec 73 5 13138
spec 14085 3196 14086
= 13705 59
= 13690 1
= 13690 42
spec 4277 17 4278
refl 541
law 14092
subst 14090 448 3196 14091 14093
subst 14089 13763 13756 13772 14094
refl 544
law 14096
subst 14088 541 13756 14095 14097
subst 14081 14082 14072 14087 14098
refl 545
law 14100
subst 14080 544 14072 14099 14101
subst 14071 14073 13850 14079 14102
refl 546
law 14104
subst 14070 545 13850 14103 14105
subst 13848 14047 13851 14068 14106
subst 13848 13851 13714 14046 14107
refl 547
law 14109
subst 13847 546 13714 14108 14110
subst 13710 13715 13704 13846 14111
subst 13709 547 13704 14112 14110
+ 13698 13756
+ 13695 14114
+ 13694 14115
+ 64 14116
+ 17 14117
+ 17 2512
+ 13720 14119
+ 13717 14120
+ 13716 14121
+ 3577 14122
+ 127 14123
= 14124 1
+ 17 14116
+ 64 14126
+ 127 14122
+ 3577 14128
= 14129 13732
= 14128 1
+ 17 14115
+ 13694 14132
+ 127 14121
+ 13716 14134
= 14135 13739
= 14134 1
+ 17 14114
+ 13695 14138
+ 127 14120
+ 13717 14140
= 14141 13746
= 14140 1
+ 13698 13757
+ 127 14119
+ 13720 14145
= 14146 13753
refl 14144
law 14148
subst 14147 13757 13700 13762 14149
+ 127 13753
+ 13720 128
= 14151 14152
spec 6574 13698 6575
spec 14153 13756 14154
subst 14143 14144 13701 14150 14155
refl 14139
law 14157
subst 14142 14138 13701 14156 14158
+ 127 13746
+ 13717 128
= 14160 14161
spec 6574 13695 6575
spec 14162 14114 14163
subst 14137 14139 13702 14159 14164
refl 14133
law 14166
subst 14136 14132 13702 14165 14167
+ 127 13739
+ 13716 128
= 14169 14170
spec 6574 13694 6575
spec 14171 14115 14172
subst 14131 14133 13703 14168 14173
refl 14127
law 14175
subst 14130 14126 13703 14174 14176
+ 127 13732
+ 3577 128
= 14178 14179
spec 6574 64 6575
spec 14180 14116 14181
subst 14125 14127 13704 14177 14182
= 13692 128
= 13691 1
+ 1 3318
+ 51 14186
* 14187 13756
+ 5 9426
+ 51 14189
* 14190 14119
= 14191 1
+ 13694 13875
+ 64 14193
+ 13756 14194
+ 13716 13877
+ 3577 14196
+ 14119 14197
= 14198 1
+ 13698 3196
+ 13695 14200
+ 13694 14201
+ 64 14202
+ 5 14203
+ 13720 2512
+ 13717 14205
+ 13716 14206
+ 3577 14207
+ 17 14208
= 14209 1
+ 5 14202
+ 64 14211
+ 17 14207
+ 3577 14213
= 14214 13732
= 14213 1
+ 5 14201
+ 13694 14217
+ 17 14206
+ 13716 14219
= 14220 13739
= 14219 1
+ 5 14200
+ 13695 14223
+ 17 14205
+ 13717 14225
= 14226 13746
+ 17 13753
+ 13720 25
= 14228 14229
spec 13329 13698 13330
spec 14230 3196 14231
refl 14224
law 14233
subst 14227 14223 14114 14232 14234
+ 17 13746
+ 13717 25
= 14236 14237
spec 13329 13695 13330
spec 14238 14200 14239
subst 14222 14224 14115 14235 14240
refl 14218
law 14242
subst 14221 14217 14115 14241 14243
+ 17 13739
+ 13716 25
= 14245 14246
spec 13329 13694 13330
spec 14247 14201 14248
subst 14216 14218 14116 14244 14249
refl 14212
law 14251
subst 14215 14211 14116 14250 14252
+ 17 13732
+ 3577 25
= 14254 14255
spec 13329 64 13330
spec 14256 14202 14257
subst 14210 14212 14117 14253 14258
+ 3196 14194
+ 5 14260
+ 2512 14197
+ 17 14262
= 14263 25
= 14262 1
+ 3196 14193
+ 64 14266
+ 2512 14196
+ 3577 14268
= 14269 13732
= 14268 1
+ 3196 13875
+ 13694 14272
+ 2512 13877
+ 13716 14274
= 14275 13739
= 14274 1
+ 3196 13698
+ 13695 14278
+ 2512 13720
+ 13717 14280
= 14281 13746
spec 13770 13698 13771
refl 14279
law 14284
subst 14282 14278 14200 14283 14285
+ 2512 13746
+ 13717 13768
= 14287 14288
+ 3133 8
+ 3133 1
+ 5 14291
= 14290 14292
all 14293
spec 34 3196 2641
spec 14294 13695 14295
spec 14289 13698 14296
subst 14277 14279 14201 14286 14297
refl 14273
law 14299
subst 14276 14272 14201 14298 14300
+ 2512 13739
+ 13716 13768
= 14302 14303
spec 14294 13694 14295
spec 14304 13875 14305
subst 14271 14273 14202 14301 14306
refl 14267
law 14308
subst 14270 14266 14202 14307 14309
+ 2512 13732
+ 3577 13768
= 14311 14312
spec 14294 64 14295
spec 14313 14193 14314
subst 14265 14267 14203 14310 14315
refl 14261
law 14317
subst 14264 14260 14203 14316 14318
+ 14119 1
+ 17 13768
= 14320 14321
spec 12992 3196 12993
spec 14322 14194 14323
subst 14199 14261 14204 14319 14324
subst 14199 14204 14117 14259 14325
* 51 13756
* 14186 13756
+ 14327 14328
* 51 14119
* 14189 14119
+ 14330 14331
= 14332 1
+ 13756 14328
+ 14119 14331
= 14335 14320
= 14331 1
+ 13694 13698
+ 14072 14338
+ 13716 13720
+ 14074 14340
= 14341 1
+ 13695 14338
+ 64 14343
+ 13717 14340
+ 3577 14345
= 14346 13732
+ 13717 13739
+ 13716 13746
= 14348 14349
+ 13807 1
+ 5 14351
= 13810 14352
all 14353
spec 34 13695 2641
spec 14354 13694 14355
spec 14350 13698 14356
refl 14344
law 14358
subst 14347 14343 14193 14357 14359
spec 14077 14338 14078
subst 14342 14344 14194 14360 14361
* 3318 13756
+ 14082 14363
* 5 14119
* 9426 14119
+ 14365 14366
= 14367 1
+ 14072 14363
+ 14074 14366
= 14370 14075
= 14366 1
* 3318 5
* 3318 3196
+ 14373 14374
* 9426 17
* 9426 2512
+ 14376 14377
= 14378 1
+ 13694 14374
+ 13716 14377
= 14381 13739
= 14377 1
* 127 3196
* 1 14384
* 142 2512
* 5 14386
= 14387 59
= 14386 1
* 448 127
* 13689 142
= 14391 4276
refl 14390
law 14393
subst 14392 448 3196 14091 14394
= 1 14391
* 13689 1
* 142 353
= 14397 14398
all 13579
spec 86 127 2641
spec 14400 17 14401
spec 14399 127 14402
subst 14396 14390 14384 14403 14394
subst 14389 14390 13930 14395 14404
subst 14389 13930 13697 13939 14405
refl 14385
law 14407
subst 14388 14384 13697 14406 14408
* 9426 1
* 5 2477
= 14410 14411
spec 85 127 3448
spec 14412 3196 14413
subst 14383 14385 13698 14409 14414
refl 14380
law 14416
subst 14382 14374 13698 14415 14417
+ 1 14377
= 14378 14419
= 14376 1
* 1 163
* 5 161
= 14423 59
spec 4277 5 4278
refl 14422
law 14426
subst 14424 163 3430 14425 14427
spec 14412 5 14413
subst 14421 14422 13694 14428 14429
refl 14375
law 14431
subst 14420 14373 13694 14430 14432
subst 14379 14380 14338 14418 14433
* 9426 25
+ 14376 14410
= 14435 14436
* 17 464
* 14438 8
* 14438 5
* 14438 1
+ 14440 14441
= 14439 14442
all 14443
spec 74 3318 2641
spec 14444 5 14445
spec 14437 3196 14446
subst 14372 14375 14338 14434 14447
refl 14369
law 14449
subst 14371 14363 14338 14448 14450
+ 1 14366
= 14367 14452
refl 14364
law 14454
subst 14453 14082 14072 14087 14455
subst 14368 14369 14339 14451 14456
* 14189 1
+ 59 14410
= 14458 14459
spec 79 3318 13164
spec 14460 13756 14461
subst 14337 14364 14339 14457 14462
subst 14337 14339 14194 14362 14463
refl 14334
law 14465
subst 14336 14328 14194 14464 14466
+ 1 14331
= 14332 14468
= 14330 1
* 51 3196
+ 232 14471
* 51 2512
+ 7726 14473
= 14474 1
+ 5 14471
+ 17 14473
= 14477 25
spec 56 3196 2641
refl 14476
law 14480
subst 14478 14471 3196 14479 14481
+ 1 14473
= 14474 14483
spec 56 5 2641
refl 14472
law 14486
subst 14484 232 5 14485 14487
subst 14475 14476 13756 14482 14488
* 51 25
+ 7726 55
= 14490 14491
* 51 8
+ 232 55
= 14493 14494
all 14495
spec 74 51 2641
spec 14496 5 14497
spec 14492 3196 14498
subst 14470 14472 13756 14489 14499
refl 14329
law 14501
subst 14469 14327 13756 14500 14502
subst 14333 14334 14195 14467 14503
* 14190 1
+ 55 14458
= 14505 14506
spec 13250 14186 13251
spec 14507 13756 14508
subst 14192 14329 14195 14504 14509
subst 14192 14195 14117 14326 14510
* 14187 541
* 14190 13690
= 14513 14505
refl 14512
law 14515
subst 14514 541 13756 14095 14516
* 1 13690
= 13691 14518
= 761 1
+ 14186 51
+ 14189 51
= 14522 1
+ 51 3318
+ 1 14524
+ 5 231
+ 51 8
= 14526 14527
spec 34 1 2641
spec 33 51 14529
spec 14528 3318 14530
+ 3318 51
+ 1 14532
+ 9426 51
+ 5 14534
= 14535 8
+ 9426 1
+ 1 9426
= 14537 14538
spec 15 3318 2641
spec 14539 51 14540
refl 14533
law 14542
subst 14536 14532 14524 14541 14543
+ 14189 1
+ 5 14537
= 14545 14546
spec 22 3318 13034
spec 14547 51 14548
subst 14523 14533 14525 14544 14549
subst 14523 14525 14187 14531 14550
s 14186
= 1 14522
+ 14186 0
s 14554
+ 14189 0
s 14556
= 14557 208
add0 14186
law 14559
refl 14555
law 14561
subst 14558 14554 14186 14560 14562
addS 14186 0
law 14564
subst 14523 14555 14552 14563 14565
refl 14521
law 14567
subst 14553 14521 14552 14566 14568
= 761 208
= 663 1
* 6625 1
* 6566 5
= 14573 1
+ 55 353
+ 232 2475
= 14576 1
+ 1 353
+ 5 2475
= 14579 8
refl 14578
law 14581
subst 14580 353 3318 4279 14582
+ 1 2475
= 14576 14584
refl 14575
law 14586
subst 14585 55 1 13624 14587
subst 14577 14578 14186 14583 14588
* 6566 1
+ 55 2477
= 14590 14591
spec 13250 127 13251
spec 14592 1 14593
subst 14574 14575 14186 14589 14594
= 663 64
refl 403
law 14597
subst 14596 398 6625 14065 14598
subst 14571 14572 14186 14595 14599
refl 540
law 14601
subst 14570 403 14186 14600 14602
subst 14520 14552 14521 14569 14603
subst 14520 14521 14187 14551 14604
refl 542
law 14606
subst 14519 540 14187 14605 14607
subst 14185 14512 14188 14517 14608
subst 14185 14188 14117 14511 14609
refl 543
law 14611
subst 14184 542 14117 14610 14612
subst 13693 14118 13704 14183 14613
subst 13693 13704 547 14113 14614
gen 14615
gen 14616
gen 14617
gen 14618
mp 552 13688 14619
intro 14620
imp 519 12460
all 14622
imp 14623 89
all 14624
imp 14625 89
imp 219 14626
all 14627
spec 14627 1 2641
spec 107 1 2641
mp 107 14629 14630
intro 14631
imp 402 12460
all 14633
imp 14634 89
all 14635
imp 14636 89
imp 479 14637
imp 14627 14638
all 14639
= 7 0
imp 14641 89
all 14642
imp 14643 89
imp 14644 530
all 14645
imp 14646 89
all 14647
imp 14648 89
imp 112 14649
ind 14627
* 6 127
s 14652
* 14653 1
* 252 0
s 14655
= 14654 14656
imp 14657 89
all 14658
imp 14659 89
imp 14644 14660
all 14661
spec 14647 0 2641
spec 196 1 2641
imp 112 201
imp 250 14665
spec 6801 0 6802
spec 14666 1 14667
mp 14644 14668 2641
mp 112 14669 4734
mp 195 14664 14670
intro 14671
dne 14672
intro 14673
gen 14674
mp 14662 14663 14675
intro 14676
intro 14677
mp 14650 14651 14678
spec 11670 5 11671
mp 117 14680 6778
mp 479 14681 2641
mp 219 2641 14682
= 7 656
imp 14684 89
all 14685
imp 14686 89
* 11156 17
s 14688
= 12470 14689
imp 14690 89
all 14691
imp 14692 89
imp 14687 14693
all 14694
imp 14695 89
all 14696
imp 14697 89
* 484 5
= 14699 12663
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
all 14704
= 128 127
imp 14706 89
all 14707
imp 14708 89
* 609 5
= 14710 12674
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 2555 14717
imp 6702 14718
imp 11154 14719
imp 2589 14720
imp 10744 964
imp 344 14722
all 14723
* 780 5
s 12699
= 14725 14726
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 479 14733
imp 11277 14734
imp 14724 14735
imp 1525 14736
all 14737
= 231 614
imp 14739 89
all 14740
imp 14741 89
imp 463 856
imp 344 14743
all 14744
* 813 5
* 10466 1
s 14747
= 14746 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
all 14753
imp 14754 89
imp 479 14755
imp 475 14756
imp 14745 14757
imp 14742 14758
all 14759
all 14760
spec 500 127 2641
spec 14761 17 14762
spec 14738 17 14763
spec 14721 5 14764
mp 459 14765 2641
mp 471 14766 2641
spec 107 17 2641
mp 14709 14767 14768
mp 835 14769 2641
= 7 658
imp 14771 89
all 14772
imp 14773 89
* 12804 17
s 14775
= 12836 14776
imp 14777 89
all 14778
imp 14779 89
imp 14774 14780
all 14781
imp 14782 89
all 14783
imp 14784 89
= 7 884
imp 14786 89
all 14787
imp 14788 89
* 11420 1
* 11451 17
s 14791
= 14790 14792
imp 14793 89
all 14794
imp 14795 89
imp 14789 14796
all 14797
imp 14798 89
all 14799
imp 14800 89
* 142 14776
+ 14802 17
* 12804 14803
s 14804
= 12836 14805
imp 14806 89
all 14807
imp 14808 89
imp 14774 14809
all 14810
* 17 12663
+ 14812 1
spec 14799 14813 2641
* 813 1
= 14815 5
imp 14816 89
all 14817
imp 14818 89
s 12911
* 12519 14820
* 127 14820
+ 14822 5
* 11156 14823
s 14824
= 1 14805
* 12804 1
s 14827
* 142 14828
+ 14829 1
* 12804 14830
s 14831
* 12806 14828
= 14832 14833
* 11451 1
s 14835
* 5 14836
+ 14837 1
* 11451 14838
s 14839
* 11451 5
s 14841
* 14842 14836
= 14840 14843
all 14844
spec 511 11156 2641
spec 14845 127 14846
spec 14834 5 14847
refl 14825
law 14849
subst 14826 14825 14821 14848 14850
= 1 142
imp 14852 89
* 12806 14776
= 12836 14854
imp 14855 89
all 14856
imp 14857 89
* 11451 464
s 14859
= 14815 14860
imp 14861 89
all 14862
imp 14863 89
* 14860 5
= 14815 14865
imp 14866 89
all 14867
imp 14868 89
imp 14864 14869
= 12756 17
imp 14871 89
all 14872
imp 14873 89
= 12756 69
imp 14875 89
all 14876
imp 14877 89
imp 14874 14878
all 14879
* 208 266
s 14881
spec 364 14882 2641
spec 14880 12519 14883
spec 14870 14820 14884
= 14790 14860
imp 14886 89
all 14887
imp 14888 89
imp 12833 14889
spec 14890 1 2641
spec 224 142 12416
spec 367 1 2641
spec 366 142 14893
mp 14774 14894 2641
mp 10604 14892 14895
mp 14853 14896 2641
mp 2593 14891 14897
mp 12840 14885 14898
mp 14858 2641 14899
intro 14900
* 11451 127
s 14902
* 14860 14903
= 14790 14904
imp 14905 89
all 14906
imp 14907 89
subst 1942 1 142 2641 5252
* 884 785
s 14910
* 14911 1
= 14912 5
imp 14913 89
all 14914
imp 14915 89
* 14820 12519
= 1 14854
* 12806 1
* 1 12806
= 14919 14920
spec 66 12519 2641
spec 14921 14820 14922
refl 14821
law 14924
subst 14918 14821 14917 14923 14925
* 10436 1
= 14927 14776
imp 14928 89
all 14929
imp 14930 89
= 14912 14903
imp 14932 89
all 14933
imp 14934 89
* 14903 5
= 14912 14936
imp 14937 89
all 14938
imp 14939 89
imp 14935 14940
* 1211 818
s 14942
* 14943 1
= 14944 17
imp 14945 89
all 14946
imp 14947 89
= 14944 69
imp 14949 89
all 14950
imp 14951 89
imp 14948 14952
all 14953
spec 364 10407 2641
spec 14954 14820 14955
spec 14941 12519 14956
* 10407 17
= 14958 14820
spec 14929 17 2641
mp 14959 14960 2641
intro 14961
mp 14931 14957 14962
subst 14916 14917 14821 14926 14963
subst 14908 142 1 14909 14964
mp 14858 2641 14965
intro 14966
mp 14853 14901 14967
intro 14968
dne 14969
subst 14819 14821 14825 14851 14970
intro 14971
gen 14972
mp 14811 14814 14973
intro 14974
mp 14801 2641 14975
intro 14976
gen 14977
mp 14702 2641 14978
intro 14979
dne 14980
mp 14785 2641 14981
intro 14982
gen 14983
mp 14705 14770 14984
intro 14985
dne 14986
mp 14698 2641 14987
intro 14988
gen 14989
mp 14625 14683 14990
intro 14991
dne 14992
intro 14993
intro 14994
gen 14995
mp 14640 14679 14996
mp 14628 14632 14997
intro 14998
intro 14999
gen 15000
gen 15001
mp 539 14621 15002
intro 15003
s 163
* 17 15005
+ 15006 5
* 127 15007
s 15008
= 15009 1
* 17 17
* 5 15011
* 1 15012
+ 3311 3577
+ 15013 15014
+ 51 15015
s 448
* 15017 15005
= 1 15018
= 15018 1
+ 51 3577
+ 51 3311
* 15021 15022
+ 51 3196
+ 51 3430
* 15024 15025
= 15026 1
+ 15013 3577
+ 15022 15028
* 5 13697
+ 15030 3196
+ 15025 15031
= 15032 1
+ 3311 15028
+ 51 15034
+ 3430 15031
+ 51 15036
= 15037 231
+ 15030 1
+ 3430 15039
+ 3430 1
+ 15030 15041
= 15040 15042
+ 8591 8
+ 8591 1
+ 5 15045
= 15044 15046
all 15047
spec 34 3311 2641
spec 15048 15013 15049
spec 15043 3577 15050
refl 15035
law 15052
subst 15038 15034 15015 15051 15053
+ 15025 1
+ 51 15041
= 15055 15056
+ 13246 1
= 15058 14527
all 15059
spec 23 51 2641
spec 15060 3311 15061
spec 15057 15028 15062
subst 15033 15035 15016 15054 15063
* 51 15022
* 3577 15022
+ 15065 15066
* 51 15025
* 3196 15025
+ 15068 15069
= 15070 1
+ 15022 15066
+ 15025 15069
= 15073 15055
= 15069 1
+ 3577 15013
+ 3196 1
+ 1 3196
= 15077 15078
spec 15 3577 2641
spec 15079 15013 15080
* 3577 3311
+ 13997 15082
* 3196 51
* 3196 3430
+ 15084 15085
= 15086 1
+ 3577 15082
+ 3196 15085
= 15089 15077
= 15085 1
* 1 15011
* 5 15092
* 5 13696
* 17 15094
= 15095 1
* 64 15011
spec 14006 15011 14007
* 59 15011
* 69 13696
* 1 13696
= 15100 15101
= 70 3311
spec 66 5 2641
spec 15103 1 15104
refl 15099
law 15106
subst 15102 59 64 15105 15107
= 1 15100
spec 3582 1 3583
spec 84 15011 15110
subst 15109 15099 15093 15111 15107
subst 15096 15099 15097 15108 15112
subst 15096 15097 15013 15098 15113
* 17 3311
* 5 15115
* 127 3430
* 17 15117
= 15118 70
= 15117 1
* 3311 17
spec 3495 17 3496
* 70 17
* 163 127
= 15124 3318
refl 15123
law 15126
subst 15125 70 3311 3321 15127
= 1 15124
spec 3507 17 3513
subst 15129 15123 15115 15130 15127
subst 15120 15123 15121 15128 15131
subst 15120 15121 15092 15122 15132
refl 15116
law 15134
subst 15119 15115 15092 15133 15135
spec 3581 3311 3584
subst 15091 15116 15093 15136 15137
subst 15091 15093 15013 15114 15138
refl 15088
law 15140
subst 15090 15082 15013 15139 15141
+ 1 15085
= 15086 15143
spec 53 3577 2641
refl 15083
law 15146
subst 15144 13997 3577 15145 15147
subst 15087 15088 15076 15142 15148
* 3196 231
+ 15084 3579
= 15150 15151
* 2512 8
* 2512 5
+ 15154 13935
= 15153 15155
all 15156
spec 74 3577 2641
spec 15157 51 15158
spec 15152 3311 15159
subst 15075 15083 15076 15149 15160
subst 15075 15076 15028 15081 15161
refl 15072
law 15163
subst 15074 15066 15028 15162 15164
+ 1 15069
= 15070 15166
= 15068 1
* 51 3311
+ 9455 15169
* 51 3430
+ 9455 15171
= 15172 1
+ 51 15169
+ 51 15171
= 15175 231
spec 56 3311 2641
refl 15174
law 15178
subst 15176 15169 3311 15177 15179
+ 1 15171
= 15172 15181
refl 15170
law 15183
subst 15182 9455 51 9537 15184
subst 15173 15174 15022 15180 15185
* 51 231
+ 9455 55
= 15187 15188
spec 14496 51 14497
spec 15189 3311 15190
subst 15168 15170 15022 15186 15191
refl 15067
law 15193
subst 15167 15065 15022 15192 15194
subst 15071 15072 15029 15165 15195
* 15024 1
+ 55 3579
= 15197 15198
spec 13250 3577 13251
spec 15199 15022 15200
subst 15027 15067 15029 15196 15201
subst 15027 15029 15016 15064 15202
* 15021 502
* 15024 15005
= 15205 15197
= 15005 1
+ 3311 51
+ 1 3430
= 15041 15209
spec 15 3311 2641
spec 15210 51 15211
s 3311
+ 3430 51
= 1 15214
= 15214 1
+ 3311 0
s 15217
+ 3430 0
s 15219
= 15220 208
add0 3311
law 15222
refl 15218
law 15224
subst 15221 15217 3311 15223 15225
addS 3311 0
law 15227
subst 15216 15218 15213 15226 15228
refl 15208
law 15230
subst 15215 15208 15213 15229 15231
= 15005 208
refl 502
law 15234
subst 15233 70 3311 3321 15235
subst 15207 15213 15208 15232 15236
subst 15207 15208 15022 15212 15237
refl 15204
law 15239
subst 15206 502 15022 15238 15240
* 1 15005
= 15018 15242
= 15017 1
+ 3577 51
spec 15079 51 15080
s 3577
+ 3196 51
= 1 15248
= 15248 1
+ 3577 0
s 15251
+ 3196 0
s 15253
= 15254 208
add0 3577
law 15256
refl 15252
law 15258
subst 15255 15251 3577 15257 15259
addS 3577 0
law 15261
subst 15250 15252 15247 15260 15262
refl 15245
law 15264
subst 15249 15245 15247 15263 15265
= 15017 208
refl 507
law 15268
subst 15267 69 3577 3589 15269
subst 15244 15247 15245 15266 15270
subst 15244 15245 15021 15246 15271
refl 508
law 15273
subst 15243 507 15021 15272 15274
subst 15020 15204 15023 15241 15275
subst 15020 15023 15016 15203 15276
subst 15019 508 15016 15277 15274
+ 15015 51
+ 3430 3196
+ 15030 15280
+ 15281 51
= 15282 1
+ 51 15014
+ 15013 15284
+ 15030 231
+ 51 15039
= 15286 15287
* 17 13719
+ 15289 8
+ 15289 1
+ 5 15291
= 15290 15292
all 15293
spec 34 15013 2641
spec 15294 51 15295
spec 15288 15014 15296
+ 15014 51
+ 15013 15298
+ 15280 51
+ 15030 15300
= 15301 15039
= 15300 1
+ 3311 15021
+ 3430 231
= 15305 15056
spec 15048 51 15049
spec 15306 3577 15307
+ 3311 15245
+ 3430 15248
= 15310 15041
refl 15309
law 15312
subst 15311 15245 15021 15246 15313
+ 15280 1
+ 3430 15077
= 15315 15316
+ 8591 5
+ 15318 1
= 15319 15044
all 15320
spec 23 3311 2641
spec 15321 3577 15322
spec 15317 51 15323
subst 15303 15309 15304 15314 15324
subst 15303 15304 15284 15308 15325
refl 15299
law 15327
subst 15302 15298 15284 15326 15328
+ 15281 1
+ 15030 15315
= 15330 15331
+ 15289 5
+ 15333 1
= 15334 15290
all 15335
spec 23 15013 2641
spec 15336 15014 15337
spec 15332 51 15338
subst 15283 15299 15285 15329 15339
subst 15283 15285 15016 15297 15340
s 15015
= 1 15282
+ 15015 0
s 15344
+ 15281 0
s 15346
= 15347 208
add0 15015
law 15349
refl 15345
law 15351
subst 15348 15344 15015 15350 15352
addS 15015 0
law 15354
subst 15283 15345 15342 15353 15355
refl 15279
law 15357
subst 15343 15279 15342 15356 15358
= 15009 208
= 15008 1
* 1 3577
+ 15362 5
+ 1 15363
* 17 15364
* 5 3196
+ 15366 17
+ 5 15367
* 127 15368
= 15369 1
* 17 15363
+ 70 15371
* 127 15367
+ 163 15373
= 15374 1
+ 3311 15371
+ 3430 15373
= 15377 15041
= 15373 1
* 17 15362
+ 15380 69
* 127 15366
+ 15382 448
= 15383 1
+ 15013 69
+ 15030 448
= 15386 15039
refl 15385
law 15388
subst 15387 69 3577 3589 15389
+ 1 448
= 15383 15391
= 15382 1
* 17 3577
* 1 15394
* 5 14384
= 15396 59
= 14384 1
* 3577 17
spec 3581 17 3584
* 69 17
= 14390 3318
refl 15401
law 15403
subst 15402 69 3577 3589 15404
= 1 14390
spec 3595 17 3596
subst 15406 15401 15394 15407 15404
subst 15398 15401 15399 15405 15408
subst 15398 15399 15012 15400 15409
refl 15395
law 15411
subst 15397 15394 15012 15410 15412
* 3311 3577
spec 3495 3577 3496
* 70 3577
* 163 3196
= 15417 13695
refl 15416
law 15419
subst 15418 70 3311 3321 15420
= 1 15417
spec 3507 3577 3513
subst 15422 15416 15380 15423 15420
subst 15393 15416 15414 15421 15424
subst 15393 15414 15395 15415 15425
subst 15393 15395 15013 15413 15426
refl 15381
law 15428
subst 15392 15380 15013 15427 15429
subst 15384 15385 15028 15390 15430
+ 15366 1
* 127 15432
+ 15382 353
= 15433 15434
spec 13908 15362 13909
spec 15435 5 15436
subst 15379 15381 15028 15431 15437
refl 15376
law 15439
subst 15378 15371 15028 15438 15440
+ 1 15373
= 15374 15442
refl 15372
law 15444
subst 15443 70 3311 3321 15445
subst 15375 15376 15034 15441 15446
spec 13908 1 13909
spec 13100 15363 15448
subst 15370 15372 15034 15447 15449
subst 15370 15034 15015 15051 15450
= 15008 353
= 15007 1
+ 15363 1
+ 15367 5
= 15455 1
+ 15362 13
+ 15366 8
+ 5 15432
= 15458 15459
* 17 2512
+ 15461 8
+ 15461 1
+ 5 15463
= 15462 15464
all 15465
spec 34 15362 2641
spec 15466 1 15467
spec 15460 5 15468
+ 15362 8
+ 15366 18
= 15471 15432
refl 15470
law 15473
subst 15472 8 13 4343 15474
+ 15367 1
+ 15366 25
= 15476 15477
+ 15461 5
+ 15479 1
= 15480 15462
all 15481
spec 23 15362 2641
spec 15482 5 15483
spec 15478 1 15484
subst 15456 15470 15457 15475 15485
subst 15456 15457 15364 15469 15486
= 15007 13
= 15006 1
* 5 15022
* 17 15025
= 15491 1
+ 5 15362
spec 4341 15362 4342
* 5 3311
+ 13084 15495
* 17 3430
+ 13087 15497
= 15498 1
+ 5 15495
+ 17 15497
= 15501 25
= 15497 1
* 64 17
spec 14006 17 14007
* 59 17
* 69 127
= 15507 3318
refl 15506
law 15509
subst 15508 59 64 15105 15510
= 1 15507
spec 84 17 15110
subst 15512 15506 15495 15513 15510
subst 15503 15506 15504 15511 15514
subst 15503 15504 15362 15505 15515
refl 15500
law 15517
subst 15502 15495 15362 15516 15518
+ 1 15497
= 15498 15520
refl 15496
law 15522
subst 15521 13084 5 13110 15523
subst 15499 15500 15493 15519 15524
spec 13117 3311 13118
subst 15492 15496 15493 15525 15526
subst 15492 15493 15363 15494 15527
= 15006 70
refl 503
law 15530
subst 15529 502 15022 15238 15531
subst 15489 15490 15363 15528 15532
refl 504
law 15534
subst 15488 503 15363 15533 15535
subst 15453 15454 15364 15487 15536
refl 505
law 15538
subst 15452 504 15364 15537 15539
subst 15361 15365 15015 15451 15540
refl 506
law 15542
subst 15360 505 15015 15541 15543
subst 15010 15342 15279 15359 15544
subst 15010 15279 15016 15341 15545
subst 15010 15016 508 15278 15546
gen 15547
gen 15548
gen 15549
mp 512 15004 15550
intro 15551
* 8842 5
* 10407 1
s 15554
= 15553 15555
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
= 58 464
imp 15563 89
all 15564
spec 11153 208 2641
spec 335 1 2641
mp 335 15566 15567
= 128 142
imp 15569 89
all 15570
imp 15571 89
imp 730 201
imp 11035 15573
spec 6801 17 6802
spec 15574 127 15575
+ 208 5
= 15577 17
spec 517 5 2641
+ 6 17
= 15580 1
+ 51 13
+ 183 5
= 1 15583
= 15583 1
+ 6623 5
= 15586 1
+ 51 18
= 15588 231
refl 14527
law 15590
subst 15589 8 13 4343 15591
+ 6623 1
+ 51 25
= 15593 15594
spec 15060 5 15061
spec 15595 1 15596
subst 15587 14527 15582 15592 15597
= 15583 13
+ 5 51
spec 4341 51 4342
= 1 6642
= 6642 1
s 3333
= 6647 208
refl 15604
law 15606
subst 15605 3333 5 3335 15607
addS 5 0
law 15609
subst 15603 15604 6 15608 15610
refl 15600
law 15612
subst 15602 15600 6 15611 15613
subst 7525 15600 13246 15601 15614
refl 7
law 15616
subst 15599 6 13246 15615 15617
subst 15585 15058 15582 15598 15618
subst 15584 7 15582 15619 15617
+ 231 5
spec 15060 1 15061
spec 15059 5 15622
= 15580 42
spec 15 1 2641
spec 14 51 15625
= 1 15600
= 15600 1
s 9546
= 15604 208
add0 1
law 15631
refl 15629
law 15633
subst 15630 9546 1 15632 15634
addS 1 0
law 15636
subst 15628 15629 208 15635 15637
refl 9564
law 15639
subst 15627 9564 208 15638 15640
subst 6806 9564 231 15626 15641
refl 15577
law 15643
subst 15624 208 231 15642 15644
subst 15581 15621 15582 15623 15645
subst 15581 15582 7 15620 15646
subst 15581 7 17 2641 15647
mp 15578 15579 15648
intro 15649
mp 519 15576 15650
mp 15572 15651 2641
mp 2555 15568 15652
* 11298 5
s 14927
= 15654 15655
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
* 8842 1
* 8841 8841
* 8841 15664
s 15665
= 15663 15666
imp 15667 89
all 15668
= 231 8841
imp 15670 89
all 15671
imp 15672 89
spec 446 480 2641
= 231 663
imp 15675 89
all 15676
imp 15677 89
imp 344 15678
imp 12611 15679
spec 351 183 2641
spec 15680 464 15681
mp 12607 15682 12642
mp 1525 15683 2641
mp 15673 15674 15684
* 658 785
s 15686
* 15687 5
s 14912
= 15688 15689
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
* 656 17
* 656 11297
* 15697 15698
+ 15699 5
* 11298 15700
= 15701 15655
imp 15702 89
all 15703
imp 15704 89
* 398 8841
* 5222 15706
+ 15707 1
spec 15694 15708 2641
* 8842 15708
* 10407 15707
s 15711
= 15710 15712
spec 15703 15707 2641
= 15701 1
* 8842 15707
+ 15716 15663
* 11298 15699
+ 15718 15654
= 15719 1
+ 15716 15666
* 11297 11297
* 11297 15722
s 15723
+ 15718 15724
= 15725 1
* 608 15707
s 15727
+ 15716 15728
* 10345 15699
s 15730
+ 15718 15731
= 15732 1
+ 8842 608
* 15734 15707
s 15735
+ 11298 10345
* 15737 15699
s 15738
* 1 15699
s 15740
= 15739 15741
= 1 10436
= 10436 1
+ 398 183
* 15745 266
s 15746
+ 656 398
* 15748 614
s 15749
= 15750 1
+ 8841 608
s 15752
= 1 15737
+ 11298 1
+ 11297 1
s 15756
= 15755 15757
spec 11 8841 2641
spec 15758 608 15759
refl 15734
law 15761
subst 15754 15734 15753 15760 15762
= 15750 208
* 15748 1
+ 666 403
= 15765 15766
+ 658 5
* 15768 1
+ 11896 59
= 15769 15770
all 15771
spec 80 398 2641
spec 15772 183 15773
spec 15767 266 15774
refl 15747
law 15776
subst 15764 15746 15752 15775 15777
subst 15751 15753 15734 15763 15778
s 3436
= 10436 15780
+ 398 17
s 15782
= 1 15748
addS 398 17
law 15785
refl 15745
law 15787
subst 15784 15745 15783 15786 15788
= 658 208
+ 656 127
= 1 15791
refl 15782
law 15793
subst 15792 15782 142 2641 15794
refl 656
law 15796
subst 15790 142 15782 15795 15797
subst 13257 15783 15745 15789 15798
refl 10407
law 15800
subst 15781 656 15745 15799 15801
subst 15744 15747 15734 15779 15802
subst 15743 10407 15734 15803 15801
refl 15736
law 15805
subst 15742 15734 10407 15804 15806
+ 15716 15727
s 15808
+ 15718 15730
s 15810
= 15811 208
= 1 15738
* 15737 1
* 11298 1
* 10345 1
+ 15815 15816
= 15814 15817
+ 15687 5
* 15819 1
* 15687 1
+ 15821 59
= 15820 15822
all 15823
spec 80 8842 2641
spec 15824 608 15825
spec 15818 15707 15826
refl 15735
law 15828
subst 15813 15735 15808 15827 15829
refl 15809
law 15831
subst 15812 15808 15735 15830 15832
addS 15716 15727
law 15834
subst 15733 15809 15736 15833 15835
subst 15733 15736 15712 15807 15836
+ 15718 208
= 15725 15838
= 1 15730
= 15730 1
* 183 5222
* 266 15706
* 15842 15843
* 614 15698
* 1 15845
= 15846 15723
* 398 15697
= 1 15848
= 15848 1
* 183 5
* 398 15851
* 398 17
* 656 15853
= 15854 666
refl 15852
law 15856
subst 15855 15851 266 2641 15857
+ 15366 3430
+ 3577 15859
+ 5 15860
= 1 15854
= 15854 1
+ 5 3577
* 6625 15864
* 6566 13699
= 15866 1
+ 15864 15859
+ 13699 1
+ 17 15077
= 15869 15870
spec 12992 3577 12993
spec 15871 15859 15872
* 51 15864
* 127 15864
+ 15874 15875
* 51 13699
* 142 13699
+ 15877 15878
= 15879 1
+ 15864 15875
+ 13699 15878
= 15882 15869
= 15878 1
+ 3430 15366
+ 1 8591
= 15045 15886
spec 15 3430 2641
spec 15887 15366 15888
* 127 3577
+ 163 15890
* 142 3196
+ 161 15892
= 15893 1
+ 3430 15890
+ 8591 15892
= 15896 15045
= 15892 1
* 5 448
* 17 13689
= 15900 70
refl 15899
law 15902
subst 15901 448 3196 14091 15903
* 3430 17
* 8591 1
* 17 2477
= 15906 15907
spec 3582 127 3583
spec 15908 17 15909
* 163 17
* 161 127
= 15912 3318
refl 15911
law 15914
subst 15913 163 3430 14425 15915
= 1 15912
* 161 1
* 142 70
= 15918 15919
spec 14400 5 14401
spec 15920 17 15921
subst 15917 15911 15890 15922 15915
subst 15898 15911 15905 15916 15923
subst 15898 15905 15899 15910 15924
subst 15898 15899 15366 15904 15925
refl 15895
law 15927
subst 15897 15890 15366 15926 15928
+ 1 15892
= 15893 15930
refl 15891
law 15932
subst 15931 163 3430 14425 15933
subst 15894 15895 15885 15929 15934
* 142 25
+ 161 2477
= 15936 15937
* 464 8
+ 1157 1159
= 15939 15940
all 15941
spec 74 127 2641
spec 15942 5 15943
spec 15938 3577 15944
subst 15884 15891 15885 15935 15945
subst 15884 15885 15859 15889 15946
refl 15881
law 15948
subst 15883 15875 15859 15947 15949
+ 1 15878
= 15879 15951
= 15877 1
* 51 3577
+ 232 15954
+ 7726 14471
= 15956 1
+ 5 15954
+ 17 14471
= 15959 25
spec 56 3577 2641
refl 15958
law 15962
subst 15960 15954 3577 15961 15963
+ 1 14471
= 15956 15965
refl 15955
law 15967
subst 15966 232 5 14485 15968
subst 15957 15958 15864 15964 15969
spec 14492 3577 14498
subst 15953 15955 15864 15970 15971
refl 15876
law 15973
subst 15952 15874 15864 15972 15974
subst 15880 15881 15868 15950 15975
spec 14592 15864 14593
subst 15867 15876 15868 15976 15977
subst 15867 15868 15861 15873 15978
* 6625 15851
* 6566 15853
= 15981 14590
= 15853 1
* 6623 5
* 6625 17
= 15985 1
+ 232 69
+ 7726 448
= 15988 1
+ 5 69
+ 17 448
= 15991 25
refl 15990
law 15993
subst 15992 69 3577 3589 15994
= 15988 15391
refl 15987
law 15997
subst 15996 232 5 14485 15998
subst 15989 15990 15864 15995 15999
= 14572 14575
spec 13250 17 13251
spec 16001 5 16002
subst 15986 15987 15864 16000 16003
= 15853 3311
refl 15851
law 16006
subst 16005 183 6623 6660 16007
subst 15983 15984 15864 16004 16008
refl 15980
law 16010
subst 15982 15851 15864 16009 16011
* 1 15853
= 15854 16013
subst 16014 398 6625 14065 15857
subst 15863 15980 15865 16012 16015
subst 15863 15865 15861 15979 16016
subst 15862 15852 15861 16017 15857
+ 5 3430
* 6623 16019
+ 17 8591
* 6625 16021
= 16022 1
+ 3577 15366
+ 16019 16024
+ 3196 15461
+ 16021 16026
= 16027 1
+ 3430 16024
+ 5 16029
+ 8591 16026
+ 17 16031
= 16032 25
= 16031 1
+ 3577 15885
+ 8591 15461
+ 3196 16036
= 16037 15077
refl 16035
law 16039
subst 16038 15885 15859 15889 16040
+ 8591 15077
+ 3196 15045
= 16042 16043
+ 1071 8
+ 1071 1
+ 5 16046
= 16045 16047
all 16048
spec 34 3430 2641
spec 16049 3577 16050
spec 16044 15366 16051
subst 16034 16035 15860 16041 16052
refl 16030
law 16054
subst 16033 16029 15860 16053 16055
+ 16021 1
+ 17 15045
= 16057 16058
spec 12992 3430 12993
spec 16059 16024 16060
subst 16028 16030 15861 16056 16061
* 51 16019
* 17 16019
+ 16063 16064
* 51 16021
* 127 16021
+ 16066 16067
= 16068 1
+ 16019 16064
+ 16021 16067
= 16071 16057
= 16067 1
+ 69 15497
* 127 8591
+ 448 16075
= 16076 1
+ 3577 15497
+ 3196 16075
= 16079 15077
= 16075 1
* 3577 127
spec 3581 127 3584
* 448 142
= 16084 4276
refl 15507
law 16086
subst 16085 69 3577 3589 16087
= 1 16084
spec 3595 127 3596
subst 16089 15507 15497 16090 16087
subst 16081 15507 16082 16088 16091
subst 16081 16082 15366 16083 16092
refl 16078
law 16094
subst 16080 15497 15366 16093 16095
+ 1 16075
= 16076 16097
refl 16074
law 16099
subst 16098 69 3577 3589 16100
subst 16077 16078 16024 16096 16101
* 127 25
+ 448 353
= 16103 16104
spec 13908 5 13909
spec 16105 3430 16106
subst 16073 16074 16024 16102 16107
refl 16070
law 16109
subst 16072 16064 16024 16108 16110
+ 1 16067
= 16068 16112
= 16066 1
+ 232 15171
* 51 8591
+ 7726 16116
= 16117 1
+ 5 15171
+ 17 16116
= 16120 25
spec 56 3430 2641
refl 16119
law 16123
subst 16121 15171 3430 16122 16124
+ 1 16116
= 16117 16126
refl 16115
law 16128
subst 16127 232 5 14485 16129
subst 16118 16119 16019 16125 16130
spec 14492 3430 14498
subst 16114 16115 16019 16131 16132
refl 16065
law 16134
subst 16113 16063 16019 16133 16135
subst 16069 16070 16025 16111 16136
spec 16001 16019 16002
subst 16023 16065 16025 16137 16138
subst 16023 16025 15861 16062 16139
* 6623 5222
* 6625 15697
= 16142 14572
= 15697 1
* 6625 5
* 6566 17
= 16146 1
+ 232 163
+ 7726 161
= 16149 1
+ 5 163
+ 17 161
= 16152 25
refl 16151
law 16154
subst 16153 163 3430 14425 16155
+ 1 161
= 16149 16157
refl 16148
law 16159
subst 16158 232 5 14485 16160
subst 16150 16151 16019 16156 16161
spec 14592 5 14593
subst 16147 16148 16019 16162 16163
= 15697 3311
refl 5222
law 16166
subst 16165 398 6625 14065 16167
subst 16144 16145 16019 16164 16168
refl 16141
law 16170
subst 16143 5222 16019 16169 16171
* 1 15697
= 15848 16173
refl 15842
law 16175
subst 16174 183 6623 6660 16176
subst 15850 16141 16020 16172 16177
subst 15850 16020 15861 16140 16178
subst 15850 15861 15852 16018 16179
subst 15850 15852 8841 15858 16180
subst 15849 15842 8841 16181 16176
* 11297 1
= 16183 15723
= 1 15845
= 15845 1
* 266 398
* 16187 8841
* 614 656
* 16189 11297
* 1 11297
= 16190 16191
spec 3437 398 3438
refl 16188
law 16194
subst 16192 16187 8841 16193 16195
= 1 16190
* 16189 1
* 614 666
= 16198 16199
spec 3465 398 3466
spec 16200 8841 16201
subst 16197 16188 15843 16202 16195
subst 16186 16188 15664 16196 16203
refl 15843
law 16205
subst 16185 15843 15664 16204 16206
refl 15665
law 16208
subst 16184 15664 15843 16207 16209
subst 15847 8841 15842 16182 16210
* 15697 1
* 10345 16212
* 15848 1312
= 16213 16214
* 10391 59
* 663 1177
= 16216 16217
all 16218
* 7623 59
* 1358 70
= 16220 16221
all 16222
all 16223
spec 454 183 2641
spec 16224 266 16225
spec 16219 5222 16226
spec 16215 15706 16227
subst 15841 15844 15665 16211 16228
refl 15727
law 16230
subst 15840 15727 15665 16229 16231
refl 15721
law 16233
subst 15839 15665 15727 16232 16234
subst 15726 15729 15712 15837 16235
+ 15718 1
= 15719 16237
refl 15717
law 16239
subst 16238 15663 15666 2641 16240
subst 15720 15721 15712 16236 16241
+ 15699 1
* 11298 16243
+ 15718 15815
= 16244 16245
* 15687 8
+ 15688 15821
= 16247 16248
all 16249
spec 74 8842 2641
spec 16250 15707 16251
spec 16246 1 16252
subst 15715 15717 15712 16242 16253
mp 15713 15714 16254
intro 16255
mp 15705 15709 16256
intro 16257
mp 15696 2641 16258
intro 16259
gen 16260
mp 15669 15685 16261
intro 16262
dne 16263
mp 15662 2641 16264
intro 16265
gen 16266
mp 15565 15653 16267
intro 16268
dne 16269
mp 15562 2641 16270
intro 16271
gen 16272
mp 478 2641 16273
intro 16274
dne 16275
intro 16276
intro 16277
intro 16278
intro 16279
gen 16280
gen 16281
gen 16282
gen 16283
mp 501 15552 16284
intro 16285
* 13689 69
= 16287 1
* 127 83
* 127 69
* 142 16290
= 16291 1
* 127 14005
* 161 163
= 1 16294
spec 15920 70 15921
refl 450
law 16297
subst 16295 450 16293 16296 16298
= 16291 2477
= 16290 1
* 17 163
= 1 16302
= 16302 1
= 16302 70
refl 14005
law 16306
subst 16305 70 3311 3321 16307
subst 16304 15495 15362 15516 16308
subst 16303 14005 15362 16309 16307
* 17 64
= 15890 1
* 1 69
= 15899 59
refl 16313
law 16315
subst 16314 69 3577 3589 16316
* 3311 5
spec 3495 5 3496
* 70 5
= 15911 3311
refl 16320
law 16322
subst 16321 70 3311 3321 16323
= 1 15911
spec 3507 5 3513
subst 16325 16320 16311 16326 16323
subst 16312 16320 16318 16324 16327
subst 16312 16318 16313 16319 16328
subst 16312 16313 15362 16317 16329
= 16290 353
refl 83
law 16332
subst 16331 59 64 15105 16333
subst 16301 16311 15362 16330 16334
subst 16301 15362 14005 16310 16335
refl 16289
law 16337
subst 16300 83 14005 16336 16338
subst 16292 16293 450 16299 16339
spec 14399 59 14402
subst 16288 16289 450 16340 16341
gen 16342
gen 16343
gen 16344
gen 16345
mp 455 16286 16346
intro 16347
spec 437 1 2641
mp 344 16349 2641
* 183 1
* 17 15011
s 16352
= 16351 16353
imp 16354 89
all 16355
imp 16356 89
s 59
* 6 16358
= 16359 441
spec 16355 16358 2641
s 64
* 208 16362
* 1 1
* 1 16364
s 16365
= 16363 16366
subst 2022 5 208 2641 5162
* 6 5
s 16369
* 279 16370
= 16371 1
+ 16364 16365
+ 16364 16373
+ 16364 16374
+ 1 16375
+ 1 16376
+ 1 16377
+ 51 16378
+ 51 16379
* 208 208
* 208 16381
s 16382
* 6 6
* 6 16384
s 16385
= 1 16386
= 16386 1
+ 16379 51
+ 439 440
+ 439 16390
+ 439 16391
+ 5 16392
+ 5 16393
+ 5 16394
+ 51 16395
+ 16396 51
= 16397 1
+ 16378 51
+ 51 16399
+ 16395 51
+ 51 16401
= 16402 231
= 16401 1
+ 51 16377
+ 1 16405
spec 14528 16377 14530
+ 16377 51
+ 1 16408
+ 16394 51
+ 5 16410
= 16411 8
= 16410 1
+ 51 16376
+ 1 16414
spec 14528 16376 14530
+ 16376 51
+ 1 16417
+ 16393 51
+ 5 16419
= 16420 8
= 16419 1
+ 51 16375
+ 1 16423
spec 14528 16375 14530
+ 16375 51
+ 1 16426
+ 16392 51
+ 5 16428
= 16429 8
= 16428 1
+ 51 16374
+ 16364 16432
+ 439 231
+ 439 1
+ 51 16435
= 16434 16436
+ 15011 8
+ 15011 1
+ 5 16439
= 16438 16440
all 16441
spec 34 16364 2641
spec 16442 51 16443
spec 16437 16374 16444
+ 16374 51
+ 16364 16446
+ 16391 51
+ 439 16448
= 16449 16435
= 16448 1
+ 51 16373
+ 16364 16452
spec 16437 16373 16444
+ 16373 51
+ 16364 16455
+ 16390 51
+ 439 16457
= 16458 16435
= 16457 1
+ 51 16365
+ 16364 16461
spec 16437 16365 16444
+ 16365 51
+ 16364 16464
+ 440 51
+ 439 16466
= 16467 16435
+ 440 1
+ 1 440
= 16469 16470
spec 15 16365 2641
spec 16471 51 16472
refl 16465
law 16474
subst 16468 16464 16461 16473 16475
+ 16390 1
+ 439 16469
= 16477 16478
+ 15011 5
+ 16480 1
= 16481 16438
all 16482
spec 23 16364 2641
spec 16483 16365 16484
spec 16479 51 16485
subst 16460 16465 16462 16476 16486
subst 16460 16462 16452 16463 16487
refl 16456
law 16489
subst 16459 16455 16452 16488 16490
+ 16391 1
+ 439 16477
= 16492 16493
spec 16483 16373 16484
spec 16494 51 16495
subst 16451 16456 16453 16491 16496
subst 16451 16453 16432 16454 16497
refl 16447
law 16499
subst 16450 16446 16432 16498 16500
+ 16392 1
+ 439 16492
= 16502 16503
spec 16483 16374 16484
spec 16504 51 16505
subst 16431 16447 16433 16501 16506
subst 16431 16433 16423 16445 16507
refl 16427
law 16509
subst 16430 16426 16423 16508 16510
+ 16393 1
+ 5 16502
= 16512 16513
spec 22 16375 13034
spec 16514 51 16515
subst 16422 16427 16424 16511 16516
subst 16422 16424 16414 16425 16517
refl 16418
law 16519
subst 16421 16417 16414 16518 16520
+ 16394 1
+ 5 16512
= 16522 16523
spec 22 16376 13034
spec 16524 51 16525
subst 16413 16418 16415 16521 16526
subst 16413 16415 16405 16416 16527
refl 16409
law 16529
subst 16412 16408 16405 16528 16530
+ 16395 1
+ 5 16522
= 16532 16533
spec 22 16377 13034
spec 16534 51 16535
subst 16404 16409 16406 16531 16536
subst 16404 16406 16379 16407 16537
refl 16400
law 16539
subst 16403 16399 16379 16538 16540
+ 16396 1
+ 51 16532
= 16542 16543
spec 15060 16378 15061
spec 16544 51 16545
subst 16398 16400 16380 16541 16546
s 16379
= 1 16397
+ 16379 0
s 16550
+ 16396 0
s 16552
= 16553 208
add0 16379
law 16555
refl 16551
law 16557
subst 16554 16550 16379 16556 16558
addS 16379 0
law 16560
subst 16398 16551 16548 16559 16561
refl 16389
law 16563
subst 16549 16389 16548 16562 16564
= 16386 208
= 16385 1
+ 1 16364
+ 1 16568
+ 51 16569
* 231 16570
+ 5 439
+ 5 16572
+ 51 16573
* 13246 16574
= 16575 1
+ 1 16374
+ 16570 16577
+ 5 16391
+ 16574 16579
= 16580 1
+ 16569 16577
+ 51 16582
+ 16573 16579
+ 51 16584
= 16585 231
= 16584 1
+ 16568 16577
+ 1 16588
+ 16572 16579
+ 5 16590
= 16591 8
= 16590 1
+ 16364 16577
+ 1 16594
+ 439 16579
+ 5 16596
= 16597 8
+ 439 8
+ 5 16435
= 16599 16600
spec 16442 1 16443
spec 16601 16374 16602
refl 16595
law 16604
subst 16598 16594 16376 16603 16605
+ 16572 1
= 16607 16600
spec 22 16364 13034
spec 16608 16577 16609
subst 16593 16595 16377 16606 16610
refl 16589
law 16612
subst 16592 16588 16377 16611 16613
+ 16573 1
+ 5 16607
= 16615 16616
spec 22 16568 13034
spec 16617 16577 16618
subst 16587 16589 16378 16614 16619
refl 16583
law 16621
subst 16586 16582 16378 16620 16622
+ 16574 1
+ 51 16615
= 16624 16625
spec 15060 16569 15061
spec 16626 16577 16627
subst 16581 16583 16379 16623 16628
* 51 16570
* 1 16570
+ 16630 16631
* 51 16574
* 5 16574
+ 16633 16634
= 16635 1
+ 16570 16631
+ 16574 16634
= 16638 16624
= 16634 1
* 1 16569
+ 52 16641
* 5 16573
+ 13084 16643
= 16644 1
+ 1 16641
+ 5 16643
= 16647 8
= 16643 1
* 1 16568
+ 16364 16650
* 5 16572
+ 439 16652
= 16653 16435
* 5 8
+ 439 59
= 16655 16656
spec 73 1 13138
spec 16657 16364 16658
refl 16651
law 16660
subst 16654 16650 16373 16659 16661
spec 16657 16568 16658
subst 16649 16651 16374 16662 16663
refl 16646
law 16665
subst 16648 16641 16374 16664 16666
+ 1 16643
= 16644 16668
refl 16642
law 16670
subst 16669 52 1 13146 16671
subst 16645 16646 16577 16667 16672
spec 13153 16569 13154
subst 16640 16642 16577 16673 16674
refl 16637
law 16676
subst 16639 16631 16577 16675 16677
+ 1 16634
= 16635 16679
= 16633 1
* 51 16569
+ 9455 16682
* 51 16573
+ 9455 16684
= 16685 1
+ 51 16682
+ 51 16684
= 16688 231
= 16684 1
* 51 16568
+ 55 16691
* 51 16572
+ 232 16693
= 16694 1
+ 1 16691
+ 5 16693
= 16697 8
= 16693 1
* 51 16364
+ 55 16700
* 51 439
+ 232 16702
= 16703 1
+ 1 16700
+ 5 16702
= 16706 8
spec 56 16364 2641
refl 16705
law 16709
subst 16707 16700 16364 16708 16710
+ 1 16702
= 16703 16712
refl 16701
law 16714
subst 16713 55 1 13624 16715
subst 16704 16705 16568 16711 16716
spec 14496 1 14497
spec 14495 16364 16718
subst 16699 16701 16568 16717 16719
refl 16696
law 16721
subst 16698 16691 16568 16720 16722
+ 1 16693
= 16694 16724
refl 16692
law 16726
subst 16725 55 1 13624 16727
subst 16695 16696 16569 16723 16728
spec 14495 16568 16718
subst 16690 16692 16569 16729 16730
refl 16687
law 16732
subst 16689 16682 16569 16731 16733
+ 1 16684
= 16685 16735
refl 16683
law 16737
subst 16736 9455 51 9537 16738
subst 16686 16687 16570 16734 16739
spec 15189 16569 15190
subst 16681 16683 16570 16740 16741
refl 16632
law 16743
subst 16680 16630 16570 16742 16744
subst 16636 16637 16578 16678 16745
spec 13250 1 13251
spec 13249 16570 16747
subst 16576 16632 16578 16746 16748
subst 16576 16578 16379 16629 16749
* 231 16381
* 13246 16384
= 16752 13247
= 16384 1
* 231 231
* 13246 13246
= 16756 1
+ 231 16568
spec 15059 16568 15622
* 1 231
+ 15187 16760
* 51 13246
* 5 13246
+ 16762 16763
= 16764 1
+ 231 16760
+ 13246 16763
= 16767 15058
= 16763 1
+ 52 16364
+ 13084 439
+ 1 439
= 16771 16772
refl 16770
law 16774
subst 16773 52 1 13146 16775
spec 13153 1 13154
subst 16769 16770 16568 16776 16777
refl 16766
law 16779
subst 16768 16760 16568 16778 16780
+ 1 16763
= 16764 16782
= 16762 1
+ 9455 232
= 16785 1
+ 51 55
+ 51 232
= 16788 231
refl 16787
law 16790
subst 16789 55 1 13624 16791
+ 1 232
= 16785 16793
refl 15188
law 16795
subst 16794 9455 51 9537 16796
subst 16786 16787 231 16792 16797
spec 15189 1 15190
subst 16784 15188 231 16798 16799
refl 16761
law 16801
subst 16783 15187 231 16800 16802
subst 16765 16766 16758 16781 16803
spec 13249 231 16747
subst 16757 16761 16758 16804 16805
subst 16757 16758 16570 16759 16806
* 231 208
* 13246 6
= 16809 13247
refl 16808
law 16811
subst 16810 208 231 15642 16812
* 1 6
= 16384 16814
refl 16381
law 16816
subst 16815 208 231 15642 16817
subst 16754 16808 16755 16813 16818
subst 16754 16755 16570 16807 16819
refl 16751
law 16821
subst 16753 16381 16570 16820 16822
* 1 16384
= 16385 16824
refl 16382
law 16826
subst 16825 208 231 15642 16827
subst 16567 16751 16571 16823 16828
subst 16567 16571 16379 16750 16829
refl 16383
law 16831
subst 16566 16382 16379 16830 16832
subst 16388 16548 16389 16565 16833
subst 16388 16389 16380 16547 16834
subst 16387 16383 16380 16835 16832
+ 51 231
+ 51 16568
* 16837 16838
+ 51 13246
+ 51 16572
* 16840 16841
= 16842 1
+ 1 16577
+ 51 16844
+ 16838 16845
+ 5 16579
+ 51 16847
+ 16841 16848
= 16849 1
+ 16568 16845
+ 51 16851
+ 16572 16848
+ 51 16853
= 16854 231
= 16853 1
+ 16364 16845
+ 1 16857
+ 439 16848
+ 5 16859
= 16860 8
= 16859 1
+ 16364 16844
+ 51 16863
+ 439 16847
+ 51 16865
= 16866 231
= 16865 1
spec 16601 16577 16602
subst 16868 16595 16377 16606 16869
refl 16864
law 16871
subst 16867 16863 16377 16870 16872
spec 16437 16844 16444
subst 16862 16864 16405 16873 16874
refl 16858
law 16876
subst 16861 16857 16405 16875 16877
spec 16608 16845 16609
subst 16856 16858 16406 16878 16879
subst 16856 16406 16379 16407 16880
refl 16852
law 16882
subst 16855 16851 16379 16881 16883
+ 16841 1
+ 51 16607
= 16885 16886
spec 15060 16568 15061
spec 16887 16845 16888
subst 16850 16852 16380 16884 16889
* 51 16838
* 231 16838
+ 16891 16892
* 51 16841
* 13246 16841
+ 16894 16895
= 16896 1
+ 16838 16892
+ 16841 16895
= 16899 16885
= 16895 1
+ 1 16373
+ 16838 16902
+ 5 16390
+ 16841 16904
= 16905 1
+ 16568 16902
+ 51 16907
+ 16572 16904
+ 51 16909
= 16910 231
= 16909 1
+ 16364 16902
+ 1 16913
+ 439 16904
+ 5 16915
= 16916 8
spec 16601 16373 16602
refl 16914
law 16919
subst 16917 16913 16577 16918 16920
spec 16608 16902 16609
subst 16912 16914 16844 16921 16922
refl 16908
law 16924
subst 16911 16907 16844 16923 16925
spec 16887 16902 16888
subst 16906 16908 16845 16926 16927
* 1 16838
+ 16891 16929
* 5 16841
+ 16894 16931
= 16932 1
+ 16838 16929
+ 16841 16931
= 16935 16885
= 16931 1
+ 52 16650
+ 13084 16652
= 16939 1
+ 1 16650
+ 5 16652
= 16942 8
refl 16941
law 16944
subst 16943 16650 16373 16659 16945
+ 1 16652
= 16939 16947
refl 16938
law 16949
subst 16948 52 1 13146 16950
subst 16940 16941 16902 16946 16951
spec 13153 16568 13154
subst 16937 16938 16902 16952 16953
refl 16934
law 16955
subst 16936 16929 16902 16954 16956
+ 1 16931
= 16932 16958
= 16894 1
+ 9455 16691
+ 9455 16693
= 16962 1
+ 51 16691
+ 51 16693
= 16965 231
refl 16964
law 16967
subst 16966 16691 16568 16720 16968
= 16962 16724
refl 16961
law 16971
subst 16970 9455 51 9537 16972
subst 16963 16964 16838 16969 16973
spec 15189 16568 15190
subst 16960 16961 16838 16974 16975
refl 16930
law 16977
subst 16959 16891 16838 16976 16978
subst 16933 16934 16903 16957 16979
spec 13249 16838 16747
subst 16901 16930 16903 16980 16981
subst 16901 16903 16845 16928 16982
refl 16898
law 16984
subst 16900 16892 16845 16983 16985
+ 1 16895
= 16896 16987
refl 16893
law 16989
subst 16988 16891 16838 16976 16990
subst 16897 16898 16846 16986 16991
* 16840 1
+ 55 13247
= 16993 16994
spec 13250 231 13251
spec 16995 16838 16996
subst 16843 16893 16846 16992 16997
subst 16843 16846 16380 16890 16998
* 208 1
s 17000
* 16837 17001
* 16840 16370
= 17003 16993
= 16370 1
+ 16568 51
+ 16572 51
= 17007 1
+ 51 16364
+ 1 17009
spec 14528 16364 14530
+ 16364 51
+ 1 17012
+ 439 51
+ 5 17014
= 17015 8
= 16435 16772
spec 15 16364 2641
spec 17017 51 17018
refl 17013
law 17020
subst 17016 17012 17009 17019 17021
spec 16608 51 16609
subst 17008 17013 17010 17022 17023
subst 17008 17010 16838 17011 17024
s 16568
= 1 17007
+ 16568 0
s 17028
+ 16572 0
s 17030
= 17031 208
add0 16568
law 17033
refl 17029
law 17035
subst 17032 17028 16568 17034 17036
addS 16568 0
law 17038
subst 17008 17029 17026 17037 17039
refl 17006
law 17041
subst 17027 17006 17026 17040 17042
= 16370 208
= 16369 1
* 231 1
* 13246 5
= 17047 1
+ 55 16364
+ 232 439
= 17050 16772
refl 17049
law 17052
subst 17051 55 1 13624 17053
spec 13249 1 16747
subst 17048 17049 16568 17054 17055
= 16369 64
refl 17000
law 17058
subst 17057 208 231 15642 17059
subst 17045 17046 16568 17056 17060
refl 17001
law 17062
subst 17044 17000 16568 17061 17063
subst 17005 17026 17006 17043 17064
subst 17005 17006 16838 17025 17065
refl 17002
law 17067
subst 17004 17001 16838 17066 17068
* 1 16370
= 16371 17070
s 208
= 279 1
+ 231 51
+ 13246 51
= 17075 1
+ 51 9564
+ 51 15600
= 17078 231
refl 17077
law 17080
subst 17079 9564 231 15626 17081
spec 15059 51 15622
subst 17076 17077 16837 17082 17083
s 231
= 1 17075
+ 231 0
s 17087
+ 13246 0
s 17089
= 17090 208
add0 231
law 17092
refl 17088
law 17094
subst 17091 17087 231 17093 17095
addS 231 0
law 17097
subst 17076 17088 17085 17096 17098
refl 17074
law 17100
subst 17086 17074 17085 17099 17101
= 279 208
refl 17072
law 17104
subst 17103 208 231 15642 17105
subst 17073 17085 17074 17102 17106
subst 17073 17074 16837 17084 17107
* 17072 17001
refl 17109
law 17110
subst 17071 17072 16837 17108 17111
subst 16372 17002 16839 17069 17112
subst 16372 16839 16380 16999 17113
subst 16372 16380 16383 16836 17114
subst 16367 208 5 16368 17115
mp 16360 16361 17116
intro 17117
mp 16357 2641 17118
intro 17119
gen 17120
mp 211 16350 17121
intro 17122
dne 17123
intro 17124
gen 17125
mp 447 16348 17126
intro 17127
spec 213 1 2641
imp 344 5592
spec 204 0 2641
spec 17130 1 17131
mp 344 17132 2641
mp 5591 17133 5524
intro 17134
mp 207 17129 17135
intro 17136
gen 17137
mp 438 17128 17138
intro 17139
imp 425 89
all 17141
= 11690 17
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
imp 711 17147
imp 17148 89
imp 17149 89
all 17150
imp 17151 89
* 208 5
spec 415 17153 2641
spec 17152 17 17154
imp 719 89
all 17156
imp 17157 89
spec 17156 1 2641
imp 11697 719
* 481 1
+ 17161 5
= 17162 266
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
imp 8556 17167
imp 17168 89
imp 17169 8565
all 17170
= 418 614
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
imp 256 17176
imp 17177 89
= 614 258
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
imp 256 17183
imp 17184 89
imp 17178 17185
all 17186
all 17187
spec 429 127 2641
spec 17188 17 17189
spec 17171 5 17190
spec 17160 1 17191
mp 425 17192 2641
mp 265 17159 17193
intro 17194
mp 17158 2641 17195
intro 17196
gen 17197
mp 17142 17155 17198
intro 17199
dne 17200
gen 17201
gen 17202
gen 17203
mp 436 17140 17204
intro 17205
mp 424 2641 11836
intro 17207
dne 17208
mp 256 2641 17209
mp 422 2641 2641
intro 17211
intro 17212
mp 424 2641 17213
intro 17214
dne 17215
spec 560 1 2641
= 464 1
= 1 11849
subst 17219 418 142 2641 11859
subst 17218 418 258 11860 17220
mp 259 17217 17221
intro 17222
mp 562 2641 17223
intro 17224
gen 17225
mp 421 17216 17226
intro 17227
dne 17228
mp 262 17210 17229
intro 17230
intro 17231
gen 17232
gen 17233
gen 17234
gen 17235
mp 430 17206 17236
intro 17237
= 404 183
imp 17239 89
all 17240
imp 17241 89
imp 17242 89
imp 402 17243
imp 17244 89
imp 17245 89
all 17246
imp 17247 89
imp 414 17248
all 17249
= 7 183
imp 17251 89
all 17252
imp 17253 89
+ 16351 5
= 17255 0
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 17254 17260
imp 17261 89
imp 17262 89
all 17263
imp 17264 89
ind 414
+ 58 0
= 17267 0
imp 17268 89
all 17269
imp 17270 89
imp 17271 89
imp 335 17272
imp 17273 89
spec 17263 0 2641
mp 335 2641 15567
* 208 0
+ 17277 0
= 17278 0
spec 17269 0 2641
* 6 0
+ 17281 0
= 17282 1
mul0 208
law 17284
add0 17277
law 17286
subst 17283 17277 0 17285 17287
mp 17279 17280 17288
intro 17289
mp 17271 17276 17290
intro 17291
mp 17274 17275 17292
intro 17293
mp 17265 17266 17294
+ 666 5
= 17296 398
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 14687 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
mp 408 2641 2641
intro 17307
intro 17308
mp 410 2641 17309
intro 17310
dne 17311
+ 11896 5
= 17313 656
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
imp 14774 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
= 6 398
imp 17324 89
= 8782 656
imp 17326 89
all 17327
imp 17328 89
+ 666 183
= 17330 398
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
imp 17329 17335
imp 17336 89
spec 17321 6 2641
imp 7525 89
= 926 5
imp 17340 89
all 17341
imp 17342 89
imp 17339 17343
imp 6798 17344
spec 225 6 2641
spec 17345 398 17346
mp 11056 17347 2641
mp 17325 17348 2641
mp 17329 2641 17349
+ 403 6
= 17351 183
spec 17332 1 2641
+ 663 183
= 17354 1
s 404
s 11881
= 17357 208
refl 17356
law 17359
subst 17358 404 17 2641 17360
addS 403 5
law 17362
subst 17355 17356 183 17361 17363
mp 17352 17353 17364
intro 17365
mp 17334 17350 17366
intro 17367
mp 17337 17338 17368
intro 17369
mp 17323 2641 17370
intro 17371
+ 666 0
= 17373 398
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
imp 12611 17378
imp 17379 89
spec 17321 0 2641
spec 335 127 2641
mp 12611 2641 17382
* 398 208
+ 17384 0
= 17385 183
spec 17375 208 2641
+ 12319 0
= 17388 1
+ 403 398
= 12160 1
+ 64 1
+ 64 183
= 17392 17393
= 1 656
= 1 183
subst 17396 6 398 2641 7536
refl 398
law 17398
subst 17395 398 6 17397 17399
+ 58 6
refl 17401
law 17402
subst 17394 6 398 17400 17403
subst 17391 17351 183 17364 17404
mulS 398 1
law 17406
add0 17384
law 17408
subst 17389 17384 17390 17407 17409
subst 17389 17390 183 17405 17410
mp 17386 17387 17411
intro 17412
mp 17377 17383 17413
intro 17414
mp 17380 17381 17415
intro 17416
mp 17323 2641 17417
intro 17418
mp 17325 17372 17419
intro 17420
dne 17421
mp 17323 2641 17422
intro 17423
gen 17424
mp 407 17312 17425
intro 17426
dne 17427
intro 17428
mp 410 2641 12050
intro 17430
dne 17431
mp 402 17429 17432
mp 17306 2641 17433
intro 17434
gen 17435
mp 413 2641 17436
intro 17437
dne 17438
intro 17439
gen 17440
mp 17250 17295 17441
gen 17442
mp 416 17238 17443
intro 17444
= 8 398
imp 17446 89
all 17447
imp 17448 89
imp 17449 383
imp 344 17450
all 17451
imp 17452 387
imp 17453 89
imp 17454 89
imp 344 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 395 17460
all 17461
imp 2415 383
imp 344 17463
all 17464
imp 17465 215
imp 17466 89
imp 17467 89
imp 344 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
ind 395
= 59 183
imp 17475 89
all 17476
imp 17477 89
imp 2415 17478
imp 344 17479
all 17480
imp 117 89
imp 17481 17482
imp 17483 89
imp 17484 89
imp 335 17485
imp 17486 89
spec 17471 208 2641
= 231 0
imp 17489 89
all 17490
imp 17491 89
spec 196 0 2641
imp 123 344
imp 340 17494
all 17495
spec 140 51 2641
spec 17496 1 17497
spec 17495 0 17498
mp 344 17499 2641
mp 2415 17500 2641
mp 17492 17493 17501
intro 17502
dne 17503
intro 17504
intro 17505
gen 17506
mp 17481 2641 17507
mp 117 17508 6778
intro 17509
mp 17484 17276 17510
intro 17511
mp 17487 17488 17512
intro 17513
mp 17473 17474 17514
= 8 656
imp 17516 89
all 17517
imp 17518 89
imp 17519 383
imp 344 17520
all 17521
imp 730 89
imp 17522 17523
imp 17524 89
imp 17525 89
imp 344 17526
imp 17527 89
imp 17528 89
all 17529
imp 17530 89
* 5 183
= 231 17532
imp 17533 89
all 17534
imp 17535 89
* 17 398
= 59 17537
imp 17538 89
all 17539
imp 17540 89
imp 17449 17541
imp 344 17542
all 17543
= 128 17532
imp 17545 89
all 17546
imp 17547 89
imp 17548 89
imp 17544 17549
imp 17550 89
imp 17551 89
imp 17536 17552
imp 17553 89
spec 17529 16814 2641
= 231 183
imp 17556 89
all 17557
imp 17558 89
spec 351 1 2641
spec 350 6 17560
mp 344 17561 2641
spec 335 5 2641
mp 17559 17562 17563
mp 17536 2641 17564
imp 17396 89
= 70 163
imp 17567 89
all 17568
imp 17569 89
imp 3231 17570
spec 363 5 3272
spec 17571 183 17572
imp 463 274
imp 344 17574
spec 17575 1 2641
mp 344 17576 2641
spec 366 17 14893
spec 224 183 12416
mp 17449 17579 2641
mp 17566 17580 2641
mp 402 17578 17581
mp 379 17577 17582
mp 383 17573 17583
mp 17541 2641 17584
intro 17585
= 64 17532
spec 17539 5 2641
= 3311 17537
subst 1942 1 183 2641 5252
* 1 398
= 403 17591
spec 66 183 2641
spec 17592 5 17593
subst 17589 183 1 17590 17594
mp 17587 17588 17595
intro 17596
mp 17541 2641 17597
intro 17598
mp 17566 17586 17599
intro 17600
dne 17601
intro 17602
intro 17603
gen 17604
mp 17544 2641 17605
= 8 17532
imp 17607 89
all 17608
imp 17609 89
spec 5580 1 5581
spec 12566 16814 17611
mp 136 17612 2641
spec 374 1 2641
spec 373 6 17614
mp 17559 17615 17563
mp 17610 17613 17616
mp 17548 17606 17617
intro 17618
mp 17551 17565 17619
intro 17620
mp 17554 17555 17621
intro 17622
intro 17623
mp 136 2641 2641
intro 17625
intro 17626
mp 388 2641 17627
intro 17628
dne 17629
mp 136 17624 17630
intro 17631
mp 386 2641 2641
intro 17633
intro 17634
mp 388 2641 17635
intro 17636
dne 17637
mp 386 17632 17638
intro 17639
mp 389 2641 2641
intro 17641
intro 17642
mp 391 2641 17643
intro 17644
dne 17645
mp 389 17640 17646
intro 17647
mp 391 2641 11013
intro 17649
dne 17650
mp 344 17648 17651
intro 17652
mp 392 17653 2641
mp 17531 2641 17654
intro 17655
gen 17656
mp 394 2641 17657
intro 17658
dne 17659
intro 17660
gen 17661
mp 17462 17515 17662
gen 17663
mp 397 17445 17664
intro 17665
+ 13087 1
= 17667 69
imp 17668 89
all 17669
imp 17670 89
= 25 13087
imp 17672 89
all 17673
imp 17674 89
= 128 13895
imp 17676 89
all 17677
imp 17678 89
+ 13895 1
= 17680 5
imp 17681 89
all 17682
imp 17683 89
imp 17684 136
imp 17679 17685
spec 12567 13084 12568
spec 17686 59 17687
= 5 13084
spec 6054 13084 6055
= 1 13087
refl 13084
law 17692
subst 17691 13084 5 13110 17693
mp 17689 17690 17694
mp 17675 17688 17695
= 17680 163
imp 17697 89
all 17698
imp 17699 89
imp 344 17700
imp 14709 17701
= 162 2475
imp 17703 89
all 17704
imp 17705 89
imp 123 17706
imp 6702 17707
all 17708
= 3562 127
imp 17710 89
all 17711
imp 17712 89
= 4548 163
imp 17714 89
all 17715
imp 17716 89
imp 123 17717
imp 17713 17718
all 17719
all 17720
spec 172 5 2641
spec 17721 5 17722
spec 17709 51 17723
spec 17702 1 17724
mp 11048 17725 11050
mp 344 17726 2641
mp 17671 17696 17727
intro 17728
gen 17729
gen 17730
mp 375 17666 17731
intro 17732
+ 6642 1
= 17734 15600
imp 17735 89
all 17736
imp 17737 89
= 4386 18
imp 17739 89
all 17740
imp 17741 89
imp 17742 6262
all 17743
spec 181 5 2641
spec 17744 1 17745
spec 179 51 17746
= 184 15600
imp 17748 89
all 17749
imp 17750 89
= 17734 183
imp 17752 89
all 17753
imp 17754 89
+ 6644 1
= 17756 398
imp 17757 89
all 17758
imp 17759 89
= 17756 5
imp 17761 89
all 17762
imp 17763 89
imp 6798 17764
imp 17760 17765
+ 6578 1
= 17767 17
imp 17768 89
all 17769
imp 17770 89
= 17767 5
imp 17772 89
all 17773
imp 17774 89
imp 123 17775
imp 17771 17776
all 17777
spec 140 15600 2641
spec 17778 6 17779
spec 17766 9564 17780
= 15600 6
imp 15603 17764
spec 125 15600 2641
spec 17783 6 17784
subst 17396 6 13246 15615 7536
subst 15603 13246 6 17786 15601
mp 17782 17785 17787
mp 17755 17781 17788
= 7 15600
imp 17790 89
all 17791
imp 17792 89
= 760 183
imp 17794 89
all 17795
imp 17796 89
imp 201 6798
imp 17797 17798
spec 7896 208 7897
spec 17799 9564 17800
mp 188 17801 2641
= 208 9564
spec 6807 9564 6808
subst 15627 9564 231 15626 15640
subst 6806 231 9564 17805 15642
mp 17803 17804 17806
mp 17793 17802 17807
mp 17751 17789 17808
mp 17738 17747 17809
intro 17810
gen 17811
gen 17812
mp 368 17733 17813
intro 17814
= 2477 448
imp 17816 89
all 17817
imp 17818 89
* 127 64
= 17820 69
spec 17817 64 2641
* 142 3577
= 17823 1
* 353 5
* 2475 17
= 17826 3311
refl 17825
law 17828
subst 17827 353 17 2641 17829
= 1 17826
spec 14400 1 14401
spec 3510 5 17832
subst 17831 17825 17820 17833 17829
subst 17824 17825 69 17830 17834
mp 17821 17822 17835
intro 17836
mp 17819 2641 17837
intro 17838
gen 17839
mp 356 2641 17840
intro 17841
dne 17842
intro 17843
gen 17844
gen 17845
gen 17846
mp 365 17815 17847
intro 17848
+ 9455 1
= 17850 69
imp 17851 89
all 17852
imp 17853 89
= 231 9455
imp 17855 89
all 17856
imp 17857 89
= 17850 5
imp 17859 89
all 17860
imp 17861 89
imp 17862 344
imp 17858 17863
spec 17496 9455 17497
spec 17864 59 17865
= 51 9455
spec 5215 9455 5216
= 1 9455
refl 9455
law 17870
subst 17869 9455 51 9537 17871
mp 17867 17868 17872
mp 17858 17866 17873
= 17850 163
imp 17875 89
all 17876
imp 17877 89
imp 344 17878
imp 589 17879
= 12622 2475
imp 17881 89
all 17882
imp 17883 89
imp 123 17884
imp 459 17885
all 17886
spec 12637 5 12638
spec 17887 51 17888
spec 17880 1 17889
mp 340 17890 2641
mp 344 17891 2641
mp 17854 17874 17892
intro 17893
intro 17894
gen 17895
gen 17896
mp 352 17849 17897
intro 17898
imp 112 335
spec 190 0 2641
spec 17900 1 17901
mp 112 17902 4734
gen 17903
mp 336 17899 17904
intro 17905
= 0 239
imp 17907 89
all 17908
imp 17909 89
imp 17910 89
imp 237 17911
imp 17912 89
= 0 289
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
imp 287 17918
imp 17919 89
imp 5079 17920
= 0 303
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
imp 302 17926
imp 17927 89
imp 5134 17928
imp 17929 89
imp 17921 17930
imp 17931 89
imp 11080 17932
imp 250 17933
all 17934
all 17935
imp 17913 89
imp 17936 17937
imp 17938 89
imp 17939 89
imp 17913 17940
imp 17941 89
imp 17942 89
all 17943
imp 17944 89
spec 328 0 2641
* 51 0
s 17947
= 231 17948
imp 17949 89
all 17950
imp 17951 89
* 1 17948
+ 17953 0
= 0 17954
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
imp 17952 17959
imp 17960 89
* 183 0
s 17962
= 7 17963
imp 17964 89
all 17965
imp 17966 89
* 1 17963
+ 17968 5
= 0 17969
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
imp 17967 17974
imp 17975 89
* 281 0
s 17977
= 280 17978
imp 17979 89
all 17980
imp 17981 89
* 1 17978
+ 17983 6
= 0 17984
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
imp 17982 17989
imp 17990 89
imp 882 17991
= 7 17978
imp 17993 89
all 17994
imp 17995 89
+ 17983 5
= 0 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17996 18002
imp 18003 89
imp 883 18004
imp 18005 89
imp 17992 18006
imp 18007 89
imp 17976 18008
imp 250 18009
all 18010
all 18011
imp 17961 89
imp 18012 18013
imp 18014 89
imp 18015 89
imp 17961 18016
imp 18017 89
spec 17943 0 2641
= 9522 17948
spec 17950 0 2641
= 9522 1
= 1 17948
= 17948 208
mul0 51
law 18025
refl 17948
law 18027
subst 18024 17947 0 18026 18028
subst 18023 17948 51 18029 18028
subst 18022 51 17948 18030 9526
mp 18020 18021 18031
intro 18032
mp 17952 2641 18033
* 0 17948
+ 18035 0
= 0 18036
spec 17956 0 2641
= 1 18036
= 18036 1
+ 0 0
add0 0
law 18042
= 18036 9546
= 18035 1
* 0 51
spec 49 51 2641
= 18035 48
refl 18035
law 18049
subst 18048 17948 51 18029 18050
subst 18045 18046 0 18047 18051
refl 18036
law 18053
subst 18044 18035 0 18052 18054
subst 18040 18041 0 18043 18055
subst 18039 18036 0 18056 18054
mp 18037 18038 18057
intro 18058
mp 17958 18034 18059
intro 18060
mp 17961 2641 18061
mp 18012 2641 9610
mp 17961 18063 18061
intro 18064
mp 18015 18062 18065
intro 18066
mp 18018 18019 18067
intro 18068
mp 17945 17946 18069
intro 18070
gen 18071
mp 331 17906 18072
intro 18073
spec 7896 1 7897
spec 6800 5 18075
spec 9069 1 9070
mp 123 18077 2641
mp 202 18078 2641
mp 201 18076 18079
mp 219 18080 2641
mp 9587 9588 18081
intro 18082
dne 18083
intro 18084
intro 18085
gen 18086
gen 18087
mp 230 18074 18088
intro 18089
mp 207 17129 2641
= 657 127
imp 18092 89
all 18093
imp 18094 89
spec 18093 1 2641
+ 656 5
= 18097 1
= 1 148
refl 150
law 18100
subst 18099 150 17 2641 18101
subst 4367 17 150 18102 4369
= 18097 143
+ 51 3881
+ 127 208
+ 142 6
= 1 18107
= 18107 1
+ 142 13246
= 18110 1
+ 51 4227
= 18112 231
spec 3424 1 3425
refl 6569
law 18115
subst 18113 128 3881 18114 18116
spec 6862 1 6868
subst 18111 6569 18105 18117 18118
= 18107 143
refl 18106
law 18121
subst 18120 208 231 15642 18122
subst 18109 6568 18105 18119 18123
subst 18108 18106 18105 18124 18122
+ 6625 1
+ 6566 5
= 18127 1
+ 6566 1
= 18129 6861
spec 15060 127 15061
spec 18130 1 18131
subst 18128 6569 18105 18117 18132
= 18097 13
refl 760
law 18135
subst 18134 398 6625 14065 18136
subst 18098 18126 18105 18133 18137
subst 18098 18105 18106 18125 18138
subst 18104 208 5 16368 18139
subst 18098 150 17 18103 18140
mp 6791 18096 18141
intro 18142
mp 18095 2641 18143
intro 18144
gen 18145
mp 211 18091 18146
intro 18147
dne 18148
mp 6794 2641 18149
intro 18150
= 127 128
= 1 6648
refl 6043
law 18154
subst 18153 6043 17 6181 18155
subst 18152 0 1 5524 18156
subst 1960 25 5 2641 18157
mp 37 2641 18158
intro 18159
dne 18160
mp 6794 2641 18161
intro 18162
mp 207 18151 18163
intro 18164
dne 18165
mp 6794 2641 18166
intro 18167
gen 18168
mp 122 2641 18169
intro 18170
dne 18171
intro 18172
intro 18173
gen 18174
gen 18175
mp 226 18090 18176
intro 18177
imp 201 89
= 8 183
imp 18180 89
all 18181
imp 18182 89
imp 18179 18183
all 18184
imp 221 18185
all 18186
imp 112 89
imp 18188 2415
all 18189
ind 221
mp 112 2641 4734
intro 18192
dne 18193
intro 18194
gen 18195
mp 18190 18191 18196
= 25 398
imp 18198 89
all 18199
imp 18200 89
spec 189 17 6839
imp 17523 463
spec 18203 1 2641
= 657 6
imp 18205 89
all 18206
imp 18207 89
imp 730 18208
spec 190 17 2641
spec 18209 1 18210
mp 136 18211 2641
subst 7893 208 5 16368 18212
mp 6794 2641 18213
intro 18214
mp 387 18204 18215
mp 379 18202 18216
subst 17519 208 5 16368 18217
mp 18201 2641 18218
intro 18219
gen 18220
mp 211 18091 18221
intro 18222
dne 18223
mp 18183 2641 18224
intro 18225
spec 112 6 2641
subst 17449 0 1 5524 18227
mp 18183 2641 18228
intro 18229
mp 207 18226 18230
intro 18231
dne 18232
intro 18233
gen 18234
intro 18235
gen 18236
mp 18187 18197 18237
mp 222 18178 18238
intro 18239
= 208 0
imp 18241 89
= 6 208
imp 18243 89
all 18244
imp 18245 89
imp 18242 18246
imp 213 18247
all 18248
= 0 0
imp 18250 89
= 0 208
imp 18252 89
all 18253
imp 18254 89
imp 18251 18255
ind 213
mp 18250 2641 5599
intro 18258
dne 18259
intro 18260
mp 18256 18257 18261
spec 18244 1 2641
mp 6805 18263 6811
intro 18264
intro 18265
intro 18266
gen 18267
mp 18249 18262 18268
mp 214 18240 18269
intro 18270
mp 201 18076 2641
spec 124 5 6187
subst 2022 5 1 2641 5162
mp 1942 18273 18274
mp 219 18272 18275
mp 9587 9588 18276
intro 18277
intro 18278
gen 18279
gen 18280
mp 205 18271 18281
intro 18282
nz 1
law 18284
+ 5 208
= 18286 3333
+ 1 6
= 18288 9546
= 6 0
imp 18289 18290
+ 1 183
= 18292 13
= 183 5
imp 18293 18294
all 18295
spec 46 208 2641
spec 18296 0 18297
spec 18291 5 18298
+ 17 6
= 18300 1
subst 15585 5 3333 6192 2641
+ 17 13246
= 18303 1
+ 17 231
= 18305 15594
spec 13329 51 13330
spec 18306 1 18307
subst 18304 14527 15582 15592 18308
= 18300 25
refl 18286
law 18311
subst 18310 208 231 15642 18312
subst 18301 14526 15582 18309 18313
subst 18301 15582 7 15620 18314
subst 18301 7 3333 18302 18315
mp 18287 18299 18316
mp 18241 18285 18317
mp 89 2641 18318
intro 18319
gen 18320
mp 194 2641 18321
intro 18322
dne 18323
intro 18324
gen 18325
mp 197 18283 18326
intro 18327
spec 17795 1 2641
+ 398 5
= 18330 208
= 1 150
refl 25
law 18333
subst 18332 25 5 2641 18334
subst 2022 5 25 18335 5162
= 18330 1
+ 51 42
s 25
s 150
= 1 18340
= 18340 1
+ 42 51
+ 3846 51
= 18344 1
+ 1 6623
spec 14528 17 14530
+ 1 6642
+ 5 6644
= 18349 8
refl 18348
law 18351
subst 18350 6642 6623 6643 18352
+ 3846 1
= 18354 13327
spec 22 17 13034
spec 18355 51 18356
subst 18345 18348 18346 18353 18357
subst 18345 18346 18338 18347 18358
s 42
= 1 18344
+ 42 0
s 18362
+ 3846 0
s 18364
= 18365 208
add0 42
law 18367
refl 18363
law 18369
subst 18366 18362 42 18368 18370
addS 42 0
law 18372
subst 18345 18363 18360 18371 18373
refl 18343
law 18375
subst 18361 18343 18360 18374 18376
= 18340 208
refl 18339
law 18379
subst 18378 25 42 3884 18380
subst 18342 18360 18343 18377 18381
subst 18342 18343 18338 18359 18382
subst 18341 18339 18338 18383 18380
+ 6625 5
= 18385 1
+ 51 150
= 18387 231
refl 15594
law 18389
subst 18388 25 42 3884 18390
= 18126 6569
spec 15060 17 15061
spec 18392 1 18393
subst 18386 15594 18338 18391 18394
= 18330 13
refl 184
law 18397
subst 18396 183 6623 6660 18398
subst 18337 15593 18338 18395 18399
subst 18337 18338 18339 18384 18400
subst 18331 25 5 18336 18401
mp 185 18329 18402
intro 18403
mp 17797 2641 18404
intro 18405
gen 18406
mp 122 2641 18407
intro 18408
dne 18409
intro 18410
gen 18411
gen 18412
mp 191 18328 18413
intro 18414
spec 145 1 2641
+ 128 5
= 18417 18
= 4386 128
= 4227 127
imp 18419 18420
= 10552 8
= 5756 5
imp 18422 18423
all 18424
spec 40 128 2641
spec 18425 17 18426
spec 18421 5 18427
+ 4227 17
= 18429 1
+ 1 3846
+ 148 5
= 1 18432
= 18432 1
+ 4146 5
= 18435 1
+ 5 3881
spec 32 127 13345
+ 17 4227
= 18439 25
refl 13327
law 18441
subst 18440 128 3881 18114 18442
+ 4146 1
+ 17 143
= 18444 18445
spec 12992 127 12993
spec 18446 1 18447
subst 18436 13327 18437 18443 18448
subst 18436 18437 18431 18438 18449
= 18432 13
refl 174
law 18452
subst 18451 150 3846 4171 18453
subst 18434 18354 18431 18450 18454
subst 18433 174 18431 18455 18453
+ 3881 5
+ 5 142
+ 18458 17
= 18459 1
+ 1 150
+ 5 148
= 18462 8
refl 18461
law 18464
subst 18463 150 3846 4171 18465
+ 18458 1
= 18467 6572
spec 22 127 13034
spec 18468 5 18469
subst 18460 18461 18431 18466 18470
= 18429 42
refl 18417
law 18473
subst 18472 128 3881 18114 18474
subst 18430 18457 18431 18471 18475
subst 18430 18431 174 18456 18476
subst 18430 174 18 2641 18477
mp 18418 18428 18478
mp 129 18416 18479
intro 18480
mp 147 2641 18481
intro 18482
gen 18483
mp 177 2641 18484
intro 18485
dne 18486
intro 18487
gen 18488
gen 18489
gen 18490
mp 182 18415 18491
intro 18492
* 464 127
+ 18494 1
= 18495 161
imp 18496 89
all 18497
imp 18498 89
+ 1892 1
= 18500 18494
imp 18501 89
all 18502
imp 18503 89
+ 3430 2477
+ 18494 18505
= 18506 161
spec 18502 18505 2641
+ 8591 64
+ 1892 18509
= 18510 3318
= 1 6709
refl 571
law 18513
subst 18512 571 142 2641 18514
subst 1980 142 571 18515 11852
* 6709 5
+ 8591 18517
+ 1892 18518
* 6709 1
= 18519 18520
= 1 4227
refl 128
law 18523
subst 18522 128 17 2641 18524
subst 4367 17 128 18525 4369
= 18519 1
+ 3430 1071
+ 12920 18528
+ 64 18529
* 571 128
* 6709 4227
= 1 18532
= 18532 1
+ 5 464
* 18535 3881
+ 17 266
* 18537 18458
= 18538 1
+ 64 3430
+ 12920 1071
+ 18540 18541
+ 3577 8591
+ 3572 8499
+ 18543 18544
= 18545 1
+ 3430 18541
+ 64 18547
+ 8591 18544
+ 3577 18549
= 18550 13732
+ 8591 12962
+ 3572 15045
= 18552 18553
spec 16049 12920 16050
spec 18554 1071 18555
refl 18548
law 18557
subst 18551 18547 18529 18556 18558
+ 18543 1
+ 3577 15045
= 18560 18561
spec 13842 3430 13843
spec 18562 18541 18563
subst 18546 18548 18530 18559 18564
* 5 3881
* 464 3881
+ 18566 18567
* 17 18458
* 266 18458
+ 18569 18570
= 18571 1
+ 18540 18567
+ 18543 18570
= 18574 18560
= 18570 1
+ 1159 18494
+ 2594 1892
= 18578 1
+ 12920 18494
+ 3572 1892
= 18581 12962
spec 13550 127 13551
refl 18580
law 18584
subst 18582 18494 1071 18583 18585
+ 1 1892
= 18578 18587
refl 18577
law 18589
subst 18588 1159 12920 13552 18590
subst 18579 18580 18541 18586 18591
* 266 8
+ 2594 1530
= 18593 18594
spec 4683 1 4684
spec 18595 127 18596
subst 18576 18577 18541 18592 18597
refl 18573
law 18599
subst 18575 18567 18541 18598 18600
+ 1 18570
= 18571 18602
= 18569 1
+ 59 3430
+ 69 8591
= 18606 15886
refl 18605
law 18608
subst 18607 59 64 15105 18609
spec 13101 1 13102
spec 72 127 18611
subst 18604 18605 18540 18610 18612
refl 18568
law 18614
subst 18603 18566 18540 18613 18615
subst 18572 18573 18542 18601 18616
* 18537 1
+ 70 1530
= 18618 18619
* 150 1
+ 353 59
= 18621 18622
all 18623
spec 80 5 2641
spec 18624 464 18625
spec 18620 3881 18626
subst 18539 18568 18542 18617 18627
subst 18539 18542 18530 18565 18628
* 18535 128
* 18537 4227
= 18631 18618
refl 18630
law 18633
subst 18632 128 3881 18114 18634
* 1 4227
= 18532 18636
spec 3953 5 3954
refl 18531
law 18639
subst 18637 571 18535 18638 18640
subst 18534 18630 18536 18635 18641
subst 18534 18536 18530 18629 18642
subst 18533 18531 18530 18643 18640
+ 12920 3430
+ 64 18645
+ 1071 18646
+ 3572 8591
+ 3577 18648
+ 8499 18649
= 18650 1
+ 1071 18645
+ 64 18652
+ 8499 18648
+ 3577 18654
= 18655 13732
= 18654 1
+ 1071 3430
+ 12920 18658
+ 8499 8591
+ 3572 18660
= 18661 12962
+ 8499 1
+ 1 8499
= 18663 18664
spec 15 1071 2641
spec 18665 3430 18666
refl 18659
law 18668
subst 18662 18658 18528 18667 18669
+ 8499 12962
+ 3572 18663
= 18671 18672
+ 8526 8
+ 8526 1
+ 5 18675
= 18674 18676
all 18677
spec 34 1071 2641
spec 18678 12920 18679
spec 18673 3430 18680
subst 18657 18659 18529 18670 18681
refl 18653
law 18683
subst 18656 18652 18529 18682 18684
+ 8499 13732
+ 3577 18663
= 18686 18687
spec 18678 64 18679
spec 18688 18645 18689
subst 18651 18653 18530 18685 18690
* 571 1
+ 3430 18692
+ 1071 18693
+ 8499 18518
= 18695 18663
= 18518 1
+ 64 12920
+ 3430 18698
+ 3577 3572
+ 8591 18700
= 18701 1
+ 3430 12920
+ 64 18703
+ 8591 3572
+ 3577 18705
= 18706 13732
spec 15887 12920 15888
refl 18704
law 18709
subst 18707 18703 18645 18708 18710
+ 8591 13732
= 18712 18561
spec 16049 64 16050
spec 18713 12920 18714
subst 18702 18704 18646 18711 18715
= 18518 15045
= 18517 1
* 18535 1
* 18537 5
= 18720 1
+ 59 1159
+ 69 2594
= 18723 1
+ 64 1159
+ 3577 2594
= 18726 13732
refl 18725
law 18728
subst 18727 1159 12920 13552 18729
= 18723 4652
refl 18722
law 18732
subst 18731 59 64 15105 18733
subst 18724 18725 18698 18730 18734
spec 18620 1 18626
subst 18721 18722 18698 18735 18736
= 18517 64
refl 18692
law 18739
subst 18738 571 18535 18638 18740
subst 18718 18719 18698 18737 18741
refl 18693
law 18743
subst 18717 18692 18698 18742 18744
subst 18697 18699 18646 18716 18745
refl 18694
law 18747
subst 18696 18693 18646 18746 18748
+ 1 18518
= 18519 18750
+ 18494 18693
refl 18752
law 18753
subst 18751 18494 1071 18583 18754
subst 18527 18694 18647 18749 18755
subst 18527 18647 18530 18691 18756
subst 18527 18530 18531 18644 18757
subst 18521 128 17 18526 18758
subst 18511 571 142 18516 18759
mp 18507 18508 18760
intro 18761
mp 18504 2641 18762
intro 18763
gen 18764
mp 131 2641 18765
intro 18766
dne 18767
mp 18499 2641 18768
intro 18769
gen 18770
mp 146 2641 18771
intro 18772
dne 18773
intro 18774
intro 18775
gen 18776
gen 18777
gen 18778
gen 18779
mp 173 18493 18780
intro 18781
+ 6558 1
= 18783 148
imp 18784 89
all 18785
imp 18786 89
+ 2235 1
= 18788 6558
imp 18789 89
all 18790
imp 18791 89
+ 6558 8
= 18793 148
spec 18790 8 2641
+ 2235 18
= 18796 3881
= 18796 6710
= 18796 1
+ 5 6563
+ 1 18800
+ 571 128
+ 6709 4227
= 1 18803
= 18803 1
+ 18535 3881
+ 18537 18458
= 18807 1
+ 1 6563
+ 5 18809
spec 32 6563 13345
+ 464 3881
+ 5 18812
+ 266 18458
+ 17 18814
= 18815 25
= 18814 1
+ 1 6558
+ 5 2235
= 18819 8
spec 3953 127 3954
refl 18818
law 18822
subst 18820 6558 6563 18821 18823
+ 614 8
+ 5 4081
= 18825 18826
all 18827
spec 34 464 2641
spec 18828 1 18829
spec 3837 127 18830
subst 18817 18818 18809 18824 18831
refl 18813
law 18833
subst 18816 18812 18809 18832 18834
+ 18537 1
+ 17 3835
= 18836 18837
spec 12992 464 12993
spec 18838 3881 18839
subst 18808 18813 18810 18835 18840
subst 18808 18810 18801 18811 18841
+ 18535 128
+ 18537 4227
= 18844 18836
refl 18843
law 18846
subst 18845 128 3881 18114 18847
+ 1 4227
= 18803 18849
refl 18802
law 18851
subst 18850 571 18535 18638 18852
subst 18805 18843 18806 18848 18853
subst 18805 18806 18801 18842 18854
subst 18804 18802 18801 18855 18852
+ 6563 13
+ 142 266
+ 18858 4307
= 18859 1
+ 1 18535
+ 127 18861
+ 5 18537
+ 142 18863
= 18864 1
+ 127 18535
+ 1 18866
+ 142 18537
+ 5 18868
= 18869 8
+ 142 25
= 18871 18445
spec 6866 5 6867
spec 18872 464 18873
refl 18867
law 18875
subst 18870 18866 18800 18874 18876
spec 6573 18535 13488
subst 18865 18867 18801 18877 18878
+ 464 13
+ 127 18880
+ 266 4307
+ 142 18882
= 18883 143
= 18882 1
+ 1 571
+ 5 6709
= 18887 8
refl 18886
law 18889
subst 18888 571 18535 18638 18890
spec 3837 5 18830
subst 18885 18886 18861 18891 18892
refl 18881
law 18894
subst 18884 18880 18861 18893 18895
+ 18858 1
+ 142 3835
= 18897 18898
= 4397 6863
all 18900
spec 23 127 2641
spec 18901 464 18902
spec 18899 13 18903
subst 18860 18881 18862 18896 18904
subst 18860 18862 18801 18879 18905
+ 6563 8
+ 18858 18
= 18908 18897
refl 18907
law 18910
subst 18909 8 13 4343 18911
+ 1 18
= 18796 18913
refl 18793
law 18915
subst 18914 6558 6563 18821 18916
subst 18799 18907 18857 18912 18917
subst 18799 18857 18801 18906 18918
subst 18799 18801 18802 18856 18919
subst 18798 128 17 18526 18920
subst 18797 571 142 18516 18921
mp 18794 18795 18922
intro 18923
mp 18792 2641 18924
intro 18925
gen 18926
mp 131 2641 18927
intro 18928
dne 18929
mp 18787 2641 18930
intro 18931
gen 18932
mp 146 2641 18933
intro 18934
dne 18935
intro 18936
intro 18937
gen 18938
gen 18939
gen 18940
gen 18941
mp 160 18782 18942
intro 18943
= 6571 17
spec 17711 8 2641
+ 464 18
= 18947 1
= 18947 13
= 1 5756
subst 18950 4227 127 2641 10681
refl 127
law 18952
subst 14852 127 4227 18951 18953
+ 1 18458
+ 5756 5
= 1 18956
= 18956 1
+ 10849 5
= 18959 1
+ 5 3423
spec 32 142 13345
+ 17 571
= 18963 25
spec 3564 1 3565
refl 6572
law 18966
subst 18964 143 3423 18965 18967
+ 10849 1
+ 17 3562
= 18969 18970
spec 12992 142 12993
spec 18971 1 18972
subst 18960 6572 18961 18968 18973
subst 18960 18961 18955 18962 18974
= 18956 13
spec 3564 5 3565
refl 4386
law 18978
subst 18976 4227 18458 18977 18979
subst 18958 18467 18955 18975 18980
subst 18957 4386 18955 18981 18979
+ 142 13
+ 464 4307
= 18984 1
+ 5 5756
= 18986 8
refl 18849
law 18988
subst 18987 4227 18458 18977 18989
spec 3838 1 3839
spec 6865 5 18991
subst 18985 18849 18955 18990 18992
= 18947 3562
refl 6571
law 18995
subst 18994 8 13 4343 18996
subst 18948 18983 18955 18993 18997
subst 18948 18955 4386 18982 18998
subst 18949 4227 127 18954 18999
subst 18948 128 17 18526 19000
mp 18945 18946 19001
intro 19002
mp 17713 2641 19003
intro 19004
gen 19005
mp 131 2641 19006
intro 19007
dne 19008
mp 6262 2641 19009
intro 19010
gen 19011
mp 131 2641 19012
intro 19013
dne 19014
intro 19015
intro 19016
gen 19017
gen 19018
gen 19019
mp 141 18944 19020
intro 19021
= 3333 1
spec 121 0 2641
= 6043 1
subst 19025 5 1 2641 3335
mp 19023 19024 19026
intro 19027
intro 19028
gen 19029
gen 19030
mp 126 19022 19031
intro 19032
= 9564 208
spec 115 51 2641
subst 2202 208 231 15642 6811
subst 15628 231 208 19036 15626
mp 19034 19035 19037
intro 19038
gen 19039
mp 118 19033 19040
intro 19041
spec 110 1 2641
spec 3 1 2641
mp 3 19043 19044
intro 19045
gen 19046
mp 113 19042 19047
intro 19048
= 9546 1
spec 105 0 2641
mp 19050 19051 15632
intro 19052
gen 19053
mp 108 19049 19054
intro 19055
* 1 0
= 19057 0
spec 100 0 2641
mul0 1
law 19060
mp 19058 19059 19061
intro 19062
gen 19063
mp 103 19056 19064
intro 19065
spec 95 1 2641
mp 56 19067 13624
intro 19068
gen 19069
mp 98 19066 19070
intro 19071
spec 90 51 2641
mp 53 19073 13146
intro 19074
gen 19075
mp 93 19072 19076
intro 19077
* 69 208
* 5 208
* 17 19080
= 19079 19081
imp 84 19082
all 19083
* 59 0
* 5 19057
= 19085 19086
ind 84
* 69 0
= 19089 1
* 5 0
= 3304 70
= 1 19091
refl 19057
law 19094
subst 19093 19057 0 19061 19095
refl 19091
law 19097
subst 19092 0 19057 19096 19098
= 1 3304
mul0 5
law 19101
subst 19100 19091 0 19102 19098
subst 5591 19091 19086 19099 19103
mul0 59
law 19105
subst 19090 0 19086 19104 19106
mp 19087 19088 19107
* 448 6
= 19109 1
+ 82 69
* 448 5
+ 19112 448
= 19113 1
+ 83 69
+ 16290 448
= 19116 1
+ 59 5
* 17 19118
+ 69 17
* 127 19120
= 19121 353
* 17 6
= 1 19123
mulS 5 1
law 19125
refl 19080
law 19127
subst 19124 19080 19118 19126 19128
refl 19119
law 19130
subst 19122 19118 19080 19129 19131
= 1 19121
+ 69 1
* 127 19134
+ 16290 353
= 19135 19136
spec 13908 59 13909
spec 19137 5 19138
subst 19133 19119 19115 19139 19131
subst 19117 19119 19081 19132 19140
= 19113 15391
refl 19111
law 19143
subst 19142 82 83 2641 19144
subst 19114 19115 19081 19141 19145
mulS 69 1
law 19147
subst 19110 19111 19081 19146 19148
intro 19149
gen 19150
mp 19084 19108 19151
gen 19152
gen 19153
mp 87 19078 19154
intro 19155
* 2264 5
= 19157 1
* 1 18
* 5 2264
= 19160 1
+ 3311 64
+ 3430 3577
= 19163 1
+ 70 64
+ 163 3577
= 19166 5559
spec 66 1 2641
spec 65 5 19168
refl 19165
law 19170
subst 19167 64 59 19169 19171
+ 1 3577
= 19163 19173
spec 65 17 19168
refl 19162
law 19176
subst 19174 3311 70 19175 19177
subst 19164 19165 77 19172 19178
* 5 128
+ 3430 59
= 19180 19181
spec 73 17 13138
spec 19182 5 19183
subst 19161 19162 77 19179 19184
* 2264 1
* 1 2264
= 19186 19187
spec 66 18 2641
spec 19188 1 19189
subst 19158 19159 77 19185 19190
gen 19191
gen 19192
gen 19193
mp 81 19156 19194
intro 19195
* 17 18286
* 17 208
+ 69 19198
= 19197 19199
imp 72 19200
all 19201
* 5 9546
+ 59 19091
= 19203 19204
ind 72
* 17 3333
= 19207 1
= 69 1
+ 59 0
+ 69 0
= 19211 19134
refl 19210
law 19213
subst 19212 0 19091 19103 19214
= 1 19211
add0 59
law 19217
subst 19216 19210 59 19218 19214
subst 19209 19210 19204 19215 19219
= 19207 70
refl 19203
law 19222
subst 19221 9546 1 15632 19223
subst 19208 59 19204 19220 19224
mp 19205 19206 19225
* 127 18300
= 19227 1
* 17 9
s 18
* 127 19230
= 19231 1
+ 68 17
* 127 18
+ 19234 127
= 19235 1
+ 71 17
+ 448 163
+ 19238 127
= 19239 1
+ 70 17
+ 69 19241
+ 163 127
+ 448 19243
+ 448 1
= 19244 19245
* 127 6
= 1 19247
mulS 17 1
law 19249
refl 19198
law 19251
subst 19248 19198 19241 19250 19252
refl 19242
law 19254
subst 19246 19241 19198 19253 19255
+ 19238 1
+ 448 5559
= 19257 19258
+ 13689 5
+ 19260 1
+ 13689 8
= 19261 19262
all 19263
spec 23 69 2641
spec 19264 70 19265
spec 19259 17 19266
subst 19240 19242 19199 19256 19267
= 19235 3881
refl 19233
law 19270
subst 19269 68 71 2641 19271
subst 19236 19237 19199 19268 19272
mulS 17 8
law 19274
subst 19232 19233 19199 19273 19275
= 19227 353
addS 5 1
law 19278
refl 19197
law 19280
subst 19277 18286 9 19279 19281
subst 19228 19229 19199 19276 19282
intro 19283
gen 19284
mp 19202 19226 19285
gen 19286
gen 19287
mp 75 19196 19288
intro 19289
= 19080 17153
imp 65 19291
all 19292
= 19057 48
ind 65
= 19091 1
subst 5544 48 0 5542 5546
subst 19296 0 48 19297 19061
mp 19294 19295 19298
= 19123 1
= 19120 1
+ 64 5
* 6 17
= 1 19303
spec 62 1 2641
spec 61 5 19305
refl 17153
law 19307
subst 19304 17153 19302 19306 19308
= 19120 42
refl 19118
law 19311
subst 19310 59 64 2641 19312
subst 19301 19302 17153 19309 19313
subst 19300 19118 17153 19314 19126
intro 19315
gen 19316
mp 19293 19299 19317
gen 19318
mp 67 19290 19319
intro 19320
* 6 208
+ 19080 208
= 19322 19323
imp 61 19324
all 19325
+ 19057 0
= 17277 19327
ind 61
= 17281 1
+ 19091 0
= 1 19331
add0 19057
law 19333
refl 19327
law 19335
subst 19332 19327 19057 19334 19336
subst 5591 19057 19327 19337 19096
subst 19330 0 19327 19338 17285
mp 19328 19329 19339
* 183 6
= 19341 1
+ 15851 183
= 19343 1
+ 60 6
+ 69 5
+ 19346 183
= 19347 1
+ 60 5
s 19349
+ 19346 17
s 19351
= 19352 1
+ 19118 1
s 19354
+ 19120 5
s 19356
= 19357 1
+ 19118 208
+ 19120 6
= 19360 18288
refl 19359
law 19362
subst 19361 19118 19080 19129 19363
= 1 19360
addS 19118 1
law 19366
subst 19365 19359 19355 19367 19363
subst 19358 19359 19323 19364 19368
= 19352 208
+ 19346 1
+ 19134 5
= 19371 19372
+ 541 1
+ 19245 5
= 19374 19375
all 19376
spec 29 59 2641
spec 19377 1 19378
spec 19373 5 19379
refl 19350
law 19381
subst 19370 19349 19354 19380 19382
subst 19353 19355 19323 19369 19383
addS 60 5
law 19385
subst 19348 19350 19323 19384 19386
= 19343 18292
subst 19388 58 60 2641 17403
subst 19344 19345 19323 19387 19389
mulS 6 1
law 19391
subst 19342 17401 19323 19390 19392
intro 19393
gen 19394
mp 19326 19340 19395
gen 19396
mp 63 19321 19397
intro 19398
* 51 208
= 19400 208
imp 56 19401
all 19402
= 17947 0
ind 56
mp 19404 19405 18026
* 51 6
= 19407 1
+ 55 51
+ 232 51
= 19410 1
+ 55 0
s 19412
+ 232 0
s 19414
= 19415 1
s 55
= 233 208
refl 19417
law 19419
subst 19418 55 1 2641 19420
= 19415 208
add0 55
law 19423
refl 19413
law 19425
subst 19422 19412 55 19424 19426
subst 19416 19417 208 19421 19427
addS 55 0
law 19429
subst 19411 19413 208 19428 19430
mulS 51 1
law 19432
subst 19408 19409 208 19431 19433
intro 19434
gen 19435
mp 19403 19406 19436
mp 57 19399 19437
intro 19438
= 13084 1
+ 19057 1
+ 19091 5
= 19442 1
= 19442 13
refl 19441
law 19445
subst 19444 19057 0 19061 19446
subst 19443 2 1 19044 19447
mulS 1 0
law 19449
subst 19440 19441 1 19448 19450
gen 19451
mp 54 19439 19452
intro 19453
* 0 208
= 19455 0
imp 49 19456
all 19457
* 0 0
= 19459 0
ind 49
mul0 0
law 19462
mp 19460 19461 19463
* 0 6
= 19465 1
+ 48 0
+ 5543 0
= 19468 1
add0 48
law 19470
subst 19469 48 0 2641 19471
mulS 0 1
law 19473
subst 19466 19467 0 19472 19474
intro 19475
gen 19476
mp 19458 19464 19477
mp 50 19454 19478
intro 19479
= 128 25
imp 19481 7441
= 143 8
= 142 5
imp 19483 19484
all 19485
spec 40 17 2641
spec 19486 5 19487
spec 19482 1 19488
= 150 1
= 3846 1
spec 14 5 15625
subst 19491 13 8 19492 2641
subst 19490 42 8 19493 3884
mp 36 19489 19494
intro 19495
gen 19496
gen 19497
gen 19498
mp 47 19480 19499
intro 19500
+ 17 208
= 19502 18286
imp 19503 37
imp 38 19504
all 19505
= 3333 9546
imp 19507 119
ind 38
subst 19025 9546 1 15632 2641
subst 3309 3333 1 19510 6192
intro 19511
mp 19508 19509 19512
= 18339 9
inj 25 8
law 19515
+ 127 6
= 19517 1
subst 19518 18286 9 19279 2641
= 1 19517
addS 17 1
law 19521
refl 19502
law 19523
subst 19520 19502 18339 19522 19524
subst 18342 19502 9 19519 19525
mp 19514 19516 19526
mp 36 2641 19527
intro 19528
intro 19529
gen 19530
mp 19506 19513 19531
gen 19532
gen 19533
mp 41 19501 19534
intro 19535
+ 127 18
= 19537 1
+ 2264 5
= 19539 1
+ 4307 1
+ 4451 1
= 19542 13759
spec 12992 17 12993
spec 19543 1 19544
= 19539 13
spec 3882 5 3883
refl 19
law 19548
subst 19546 18 4307 19547 19549
subst 19540 19541 31 19545 19550
= 1 19539
+ 2264 1
= 19553 13758
spec 6591 5 6592
spec 19554 1 19555
subst 19552 19 20 19556 19549
subst 19538 19 31 19551 19557
gen 19558
gen 19559
gen 19560
mp 35 19536 19561
intro 19562
+ 17 13
+ 150 17
= 1 19565
spec 6591 1 6592
spec 12991 5 19567
refl 26
law 19569
subst 19566 26 19564 19568 19570
= 19537 128
refl 20
law 19573
subst 19572 8 13 4343 19574
subst 19538 19564 26 19571 19575
subst 19540 20 26 19576 19556
gen 19577
gen 19578
gen 19579
mp 30 19563 19580
intro 19581
+ 18 208
+ 17 18286
= 19583 19584
imp 21 19585
all 19586
+ 8 0
+ 5 9546
= 19588 19589
ind 21
+ 18 0
= 19592 1
= 18 25
refl 9546
law 19595
subst 6186 9546 1 15632 19596
refl 8
law 19598
subst 19594 1 9546 19597 19599
add0 8
law 19601
subst 19593 8 19589 19600 19602
mp 19590 19591 19603
+ 2264 6
= 19605 1
s 19
s 19539
= 19608 1
s 20
s 19537
= 19611 1
+ 17 9
+ 127 19230
= 19614 128
= 1 18300
subst 19616 18286 9 19279 18312
refl 19613
law 19618
subst 19615 9 18286 19617 19619
= 1 19614
addS 17 8
law 19622
subst 19621 19613 19610 19623 19619
subst 19612 19613 19584 19620 19624
= 19608 208
refl 19607
law 19627
subst 19626 19 20 2641 19628
subst 19609 19610 19584 19625 19629
addS 18 1
law 19631
subst 19606 19607 19584 19630 19632
intro 19633
gen 19634
mp 19587 19604 19635
gen 19636
gen 19637
mp 24 19582 19638
intro 19639
= 18286 15577
imp 14 19641
all 19642
= 9546 2
ind 14
= 1 4387
refl 2
law 19647
subst 19646 2 1 19044 19648
subst 19023 1 2 19649 15632
mp 19644 19645 19650
= 19230 1
s 13
= 1 15580
spec 11 1 2641
spec 10 5 19655
subst 19654 15577 19653 19656 15644
= 19230 208
refl 9
law 19659
subst 19658 8 13 2641 19660
subst 19652 19653 15577 19657 19661
subst 18301 9 15577 19662 19279
intro 19663
gen 19664
mp 19643 19651 19665
gen 19666
mp 16 19640 19667
intro 19668
+ 6 208
s 18286
= 19670 19671
imp 10 19672
all 19673
+ 208 0
= 19675 15629
ind 10
+ 6 0
= 19678 1
subst 18243 1 9546 19597 6811
add0 208
law 19681
subst 19679 208 15629 19680 19682
mp 19676 19677 19683
+ 183 6
= 19685 1
s 7
s 15583
= 19688 1
s 9
s 19230
= 19691 208
refl 19690
law 19693
subst 19692 9 18286 19617 19694
= 19688 208
refl 19687
law 19697
subst 19696 7 9 2641 19698
subst 19689 19690 19671 19695 19699
addS 6 1
law 19701
subst 19686 19687 19671 19700 19702
intro 19703
gen 19704
mp 19674 19684 19705
gen 19706
mp 12 19669 19707
intro 19708
+ 0 208
= 19710 208
imp 3 19711
all 19712
= 18041 0
ind 3
mp 19714 19715 18043
+ 0 6
= 19717 1
s 2
s 4387
= 19720 208
refl 19719
law 19722
subst 19721 2 1 2641 19723
addS 0 1
law 19725
subst 19718 19719 208 19724 19726
intro 19727
gen 19728
mp 19713 19716 19729
mp 4 19709 19730"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n3 + n2)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n3 + n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n3 + n2)) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n5 + (n0 * n8))) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n3 + (n6 * n2))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n0 * n8)) = (n5 + (n0 * n9))) → False)) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (n8 = (Nat.succ 0))))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n0) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11))) → False)) → False) → False)) → False)) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n0) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n4 = n3)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((n2 * n8) + n4) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n6 + (n0 * n8)) = (n7 + (n0 * n9))) → False)) → False) → False)) → False))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n3 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, (((n4 * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n3 * n4)) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, ((((n3 * n4) * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 * n4)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n5))) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = n2) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False))))))))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n1 = (n3 * n4)) → ((((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, ((n4 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n3 + n2))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n3 + n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n3 + n2)) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n5 + (n0 * n8)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n3 + (n6 * n2)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n0 * n8)) = (n5 + (n0 * n9))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n1)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n0)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11)))))) ∧ (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n0)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → False) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2)))))))) → ((((n2 = 0) → (n4 = n3)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n2)) ∧ (∃ n8 : Nat, (((n2 * n8) + n4) = n3))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n6 + (n0 * n8)) = (n7 + (n0 * n9))))))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((n3 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n3 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n3 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, ((n4 * n6) = n5))) ∧ ((∃ n6 : Nat, ((n4 * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n3 * n4))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))) → (∃ n6 : Nat, (((n3 * n4) * n6) = n5))) ∧ ((∃ n6 : Nat, (((n3 * n4) * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * (n1 * n2))) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * (n1 * n2)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 * n4))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n2 * n4)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 * n4)) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n3)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n3))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → ((∃ n4 : Nat, ((n2 * n4) = n3)) → (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → (n2 = n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = n2) → False) → (∃ n5 : Nat, ((n4 * n5) = n3)))))))))))) ∧ (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) ∧ ((n1 = (n3 * n4)) ∧ ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((n3 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n3 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))))))))))) :=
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
