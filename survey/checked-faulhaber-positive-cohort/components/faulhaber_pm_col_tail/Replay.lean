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
v n2
+ 0 1
v n5
= 2 3
z
s 5
v n0
+ 6 7
v n1
* 6 9
s 10
= 8 11
bot
imp 12 13
all 14
imp 15 13
* 7 11
+ 17 5
= 1 18
imp 19 13
all 20
imp 21 13
imp 22 13
imp 16 23
imp 24 13
v n4
s 26
+ 27 7
v n8
s 29
* 30 9
s 31
= 28 32
imp 33 13
all 34
imp 35 13
* 7 32
+ 37 26
= 1 38
imp 39 13
all 40
imp 41 13
imp 42 13
imp 36 43
imp 44 13
s 9
+ 46 7
v n9
= 47 48
imp 49 13
all 50
imp 51 13
s 1
+ 53 7
s 0
* 55 26
s 56
= 54 57
imp 58 13
all 59
imp 60 13
* 7 57
+ 62 1
= 3 63
imp 64 13
all 65
imp 66 13
imp 67 13
imp 61 68
imp 69 13
+ 0 48
s 71
+ 72 7
v n11
= 73 74
imp 75 13
all 76
imp 77 13
+ 29 7
v n16
= 79 80
imp 81 13
all 82
imp 83 13
v n7
+ 85 26
v n15
= 86 87
imp 84 88
+ 80 7
= 90 29
imp 91 13
all 92
imp 93 13
= 26 5
imp 94 95
imp 96 13
imp 89 97
imp 98 13
s 80
+ 100 7
= 101 29
imp 102 13
all 103
imp 104 13
= 0 5
imp 105 106
+ 74 0
v n19
= 108 109
s 6
+ 111 7
= 112 11
imp 113 13
all 114
imp 115 13
+ 17 6
= 1 117
imp 118 13
all 119
imp 120 13
imp 121 13
imp 116 122
imp 123 13
v n24
= 54 125
imp 126 13
all 127
imp 128 13
* 53 0
s 130
= 47 131
imp 132 13
all 133
imp 134 13
* 7 131
+ 136 9
= 26 137
imp 138 13
all 139
imp 140 13
imp 141 13
imp 135 142
imp 143 13
* 53 9
s 145
+ 146 7
s 53
* 148 0
s 149
= 147 150
imp 151 13
all 152
imp 153 13
* 7 150
+ 155 145
= 26 156
imp 157 13
all 158
imp 159 13
imp 160 13
imp 154 161
imp 162 13
imp 144 163
imp 129 164
all 165
all 166
s 3
+ 168 7
v n22
s 170
* 171 9
s 172
= 169 173
imp 174 13
all 175
imp 176 13
* 7 173
+ 178 3
= 1 179
imp 180 13
all 181
imp 182 13
imp 183 13
imp 177 184
imp 185 13
imp 186 13
imp 167 187
imp 188 13
imp 189 13
imp 124 190
imp 191 13
imp 192 13
all 193
imp 194 13
imp 195 13
all 196
imp 197 13
= 54 80
imp 199 13
all 200
imp 201 13
imp 202 164
all 203
all 204
v n14
s 206
* 207 9
s 208
= 28 209
imp 210 13
all 211
imp 212 13
* 7 209
+ 214 26
= 1 215
imp 216 13
all 217
imp 218 13
imp 219 13
imp 213 220
imp 221 13
imp 222 13
imp 205 223
imp 224 13
imp 225 13
imp 124 226
imp 227 13
imp 228 13
all 229
imp 230 13
imp 231 13
all 232
imp 233 13
= 54 29
imp 235 13
all 236
imp 237 13
imp 238 164
all 239
all 240
+ 55 7
v n6
s 243
* 244 9
s 245
= 242 246
imp 247 13
all 248
imp 249 13
* 7 246
+ 251 0
= 1 252
imp 253 13
all 254
imp 255 13
imp 256 13
imp 250 257
imp 258 13
imp 259 13
imp 241 260
imp 261 13
imp 262 13
imp 124 263
imp 264 13
imp 265 13
all 266
imp 267 13
imp 268 13
all 269
imp 270 13
* 9 7
* 272 85
= 273 1
imp 274 13
imp 271 275
imp 276 13
imp 277 13
imp 234 278
imp 279 13
imp 280 13
imp 198 281
imp 282 13
imp 283 13
imp 110 284
imp 285 13
imp 286 13
all 287
imp 288 13
imp 289 13
all 290
imp 291 13
imp 292 13
all 293
imp 294 13
imp 295 13
all 296
imp 297 13
imp 84 298
imp 299 13
imp 107 300
imp 301 13
= 169 206
imp 303 13
all 304
imp 305 13
= 1 5
imp 306 307
+ 206 7
= 309 3
imp 310 13
all 311
imp 312 13
v n17
+ 314 0
= 315 29
v n13
= 54 317
imp 318 13
all 319
imp 320 13
imp 321 164
all 322
all 323
s 74
* 325 9
s 326
= 169 327
imp 328 13
all 329
imp 330 13
* 7 327
+ 332 3
= 1 333
imp 334 13
all 335
imp 336 13
imp 337 13
imp 331 338
imp 339 13
imp 340 13
imp 324 341
imp 342 13
imp 343 13
imp 124 344
imp 345 13
imp 346 13
all 347
imp 348 13
imp 349 13
all 350
imp 351 13
= 54 170
imp 353 13
all 354
imp 355 13
imp 356 164
all 357
all 358
v n20
s 360
* 361 9
s 362
= 28 363
imp 364 13
all 365
imp 366 13
* 7 363
+ 368 26
= 1 369
imp 370 13
all 371
imp 372 13
imp 373 13
imp 367 374
imp 375 13
imp 376 13
imp 359 377
imp 378 13
imp 379 13
imp 124 380
imp 381 13
imp 382 13
all 383
imp 384 13
imp 385 13
all 386
imp 387 13
* 272 243
= 389 1
imp 390 13
imp 271 391
imp 392 13
imp 393 13
imp 388 394
imp 395 13
imp 396 13
imp 352 397
imp 398 13
imp 399 13
imp 316 400
imp 401 13
imp 402 13
all 403
imp 404 13
imp 405 13
all 406
imp 407 13
imp 408 13
all 409
imp 410 13
imp 411 13
all 412
imp 413 13
imp 313 414
imp 415 13
imp 308 416
imp 417 13
v n18
= 54 419
imp 420 13
all 421
imp 422 13
* 9 109
s 424
+ 425 7
= 426 150
imp 427 13
all 428
imp 429 13
+ 155 424
= 26 431
imp 432 13
all 433
imp 434 13
imp 435 13
imp 430 436
imp 437 13
imp 144 438
imp 423 439
all 440
all 441
* 100 9
s 443
= 28 444
imp 445 13
all 446
imp 447 13
* 7 444
+ 449 26
= 1 450
imp 451 13
all 452
imp 453 13
imp 454 13
imp 448 455
imp 456 13
imp 457 13
imp 442 458
imp 459 13
imp 460 13
imp 124 461
imp 462 13
imp 463 13
all 464
imp 465 13
imp 466 13
all 467
imp 468 13
* 30 314
s 470
= 47 471
imp 472 13
all 473
imp 474 13
* 7 471
+ 476 9
= 419 477
imp 478 13
all 479
imp 480 13
imp 481 13
imp 475 482
imp 483 13
* 0 1
* 485 9
* 486 7
= 3 487
imp 488 13
imp 484 489
imp 490 13
imp 491 13
imp 469 492
imp 493 13
imp 494 13
imp 418 495
imp 496 13
imp 497 13
imp 302 498
imp 499 13
imp 500 13
imp 99 501
imp 502 13
imp 503 13
all 504
imp 505 13
imp 506 13
all 507
imp 508 13
imp 509 13
all 510
imp 511 13
imp 512 13
all 513
imp 514 13
imp 515 13
all 516
imp 517 13
imp 78 518
imp 78 13
= 7 5
imp 520 521
imp 522 13
imp 519 523
imp 524 13
+ 1 9
s 526
+ 527 7
s 55
* 529 26
s 530
= 528 531
imp 532 13
all 533
imp 534 13
* 7 531
+ 536 526
= 3 537
imp 538 13
all 539
imp 540 13
imp 541 13
imp 535 542
imp 543 13
imp 544 13
imp 525 545
imp 546 13
imp 547 13
imp 70 548
imp 549 13
imp 550 13
all 551
imp 552 13
imp 553 13
all 554
imp 555 13
imp 52 556
all 557
imp 558 13
imp 45 559
imp 560 13
imp 561 13
imp 25 562
imp 563 13
imp 564 13
all 565
imp 566 13
imp 567 13
all 568
imp 569 13
* 168 9
s 571
= 242 572
imp 573 13
all 574
imp 575 13
* 7 572
+ 577 0
= 1 578
imp 579 13
all 580
imp 581 13
imp 582 13
imp 576 583
imp 584 13
= 47 243
imp 586 13
all 587
imp 588 13
imp 589 556
all 590
imp 591 13
imp 585 592
imp 593 13
imp 594 13
imp 25 595
imp 596 13
imp 597 13
all 598
imp 599 13
imp 600 13
all 601
imp 602 13
= 9 7
imp 603 604
imp 570 605
imp 4 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
all 614"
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
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
+ 51 1
* 51 5
s 357
= 356 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 0
= 17 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
+ 261 1
= 372 358
imp 373 89
all 374
imp 375 89
+ 363 112
= 17 377
imp 378 89
all 379
imp 380 89
imp 381 89
imp 376 382
imp 383 89
= 7 0
imp 385 89
all 386
imp 387 89
v n7
+ 112 389
s 390
+ 391 1
v n9
= 392 393
imp 394 89
all 395
imp 396 89
v n8
+ 398 1
v n14
= 399 400
imp 401 89
all 402
imp 403 89
+ 389 127
v n13
= 405 406
imp 404 407
+ 400 1
= 409 398
imp 410 89
all 411
imp 412 89
= 127 0
imp 413 414
imp 415 89
imp 408 416
imp 417 89
s 400
+ 419 1
= 420 398
imp 421 89
all 422
imp 423 89
= 112 0
imp 424 425
v n11
+ 427 112
v n17
= 428 429
s 51
+ 431 1
= 432 358
imp 433 89
all 434
imp 435 89
+ 363 51
= 17 437
imp 438 89
all 439
imp 440 89
imp 441 89
imp 436 442
imp 443 89
v n22
= 169 445
imp 446 89
all 447
imp 448 89
* 168 5
s 450
+ 451 1
s 168
* 453 112
s 454
= 452 455
imp 456 89
all 457
imp 458 89
* 1 455
+ 460 450
= 127 461
imp 462 89
all 463
imp 464 89
imp 465 89
imp 459 466
imp 467 89
imp 307 468
imp 449 469
all 470
all 471
+ 241 1
v n20
s 474
* 475 5
s 476
= 473 477
imp 478 89
all 479
imp 480 89
* 1 477
+ 482 240
= 17 483
imp 484 89
all 485
imp 486 89
imp 487 89
imp 481 488
imp 489 89
imp 490 89
imp 472 491
imp 492 89
imp 493 89
imp 444 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
v n16
= 169 503
imp 504 89
all 505
imp 506 89
imp 507 469
all 508
all 509
* 419 5
s 511
= 239 512
imp 513 89
all 514
imp 515 89
* 1 512
+ 517 127
= 17 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
imp 525 89
imp 510 526
imp 527 89
imp 528 89
imp 444 529
imp 530 89
imp 531 89
all 532
imp 533 89
imp 534 89
all 535
imp 536 89
= 169 398
imp 538 89
all 539
imp 540 89
imp 541 469
all 542
all 543
v n6
s 545
* 546 5
s 547
= 372 548
imp 549 89
all 550
imp 551 89
* 1 548
+ 553 112
= 17 554
imp 555 89
all 556
imp 557 89
imp 558 89
imp 552 559
imp 560 89
imp 561 89
imp 544 562
imp 563 89
imp 564 89
imp 444 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
* 59 389
= 574 17
imp 575 89
imp 573 576
imp 577 89
imp 578 89
imp 537 579
imp 580 89
imp 581 89
imp 502 582
imp 583 89
imp 584 89
imp 430 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 404 599
imp 600 89
imp 426 601
imp 602 89
v n12
= 473 604
imp 605 89
all 606
imp 607 89
= 17 0
imp 608 609
+ 604 1
= 611 240
imp 612 89
all 613
imp 614 89
v n15
+ 616 112
= 617 398
= 169 406
imp 619 89
all 620
imp 621 89
imp 622 469
all 623
all 624
s 427
* 626 5
s 627
= 473 628
imp 629 89
all 630
imp 631 89
* 1 628
+ 633 240
= 17 634
imp 635 89
all 636
imp 637 89
imp 638 89
imp 632 639
imp 640 89
imp 641 89
imp 625 642
imp 643 89
imp 644 89
imp 444 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
= 169 474
imp 654 89
all 655
imp 656 89
imp 657 469
all 658
all 659
v n18
s 661
* 662 5
s 663
= 239 664
imp 665 89
all 666
imp 667 89
* 1 664
+ 669 127
= 17 670
imp 671 89
all 672
imp 673 89
imp 674 89
imp 668 675
imp 676 89
imp 677 89
imp 660 678
imp 679 89
imp 680 89
imp 444 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 686 89
all 687
imp 688 89
* 59 545
= 690 17
imp 691 89
imp 573 692
imp 693 89
imp 694 89
imp 689 695
imp 696 89
imp 697 89
imp 653 698
imp 699 89
imp 700 89
imp 618 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 615 715
imp 716 89
imp 610 717
imp 718 89
* 5 429
s 720
+ 721 1
= 722 455
imp 723 89
all 724
imp 725 89
+ 460 720
= 127 727
imp 728 89
all 729
imp 730 89
imp 731 89
imp 726 732
imp 733 89
imp 307 734
imp 507 735
all 736
all 737
imp 738 526
imp 739 89
imp 740 89
imp 444 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
s 398
* 750 616
s 751
= 7 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 5
= 503 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
* 112 17
* 766 5
* 767 1
= 240 768
imp 769 89
imp 765 770
imp 771 89
imp 772 89
imp 749 773
imp 774 89
imp 775 89
imp 719 776
imp 777 89
imp 778 89
imp 603 779
imp 780 89
imp 781 89
imp 418 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 397 799
imp 397 89
imp 801 191
imp 802 89
imp 800 803
imp 804 89
s 18
+ 806 1
s 261
* 808 127
s 809
= 807 810
imp 811 89
all 812
imp 813 89
* 1 810
+ 815 18
= 240 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 814 821
imp 822 89
imp 823 89
imp 805 824
imp 825 89
imp 826 89
imp 336 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 832 89
all 833
imp 834 89
imp 388 835
all 836
imp 837 89
imp 384 838
imp 839 89
imp 840 89
imp 371 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 846 89
all 847
imp 848 89
imp 849 191
all 850
all 851
all 852
all 853
all 854
all 855
s 238
* 857 5
s 858
= 372 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 112
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
= 7 241
imp 873 89
all 874
imp 875 89
+ 112 398
s 877
+ 878 1
v n10
= 879 880
imp 881 89
all 882
imp 883 89
= 399 616
imp 885 89
all 886
imp 887 89
= 405 400
imp 888 889
+ 616 1
= 891 398
imp 892 89
all 893
imp 894 89
imp 895 414
imp 896 89
imp 890 897
imp 898 89
s 616
+ 900 1
= 901 398
imp 902 89
all 903
imp 904 89
imp 905 425
= 428 661
v n23
= 169 908
imp 909 89
all 910
imp 911 89
imp 912 469
all 913
all 914
v n21
s 916
* 917 5
s 918
= 473 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 240
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
imp 932 89
imp 915 933
imp 934 89
imp 935 89
imp 444 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 582
imp 945 89
imp 946 89
imp 907 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 888 961
imp 962 89
imp 906 963
imp 964 89
= 473 406
imp 966 89
all 967
imp 968 89
imp 969 609
+ 406 1
= 971 240
imp 972 89
all 973
imp 974 89
+ 503 112
= 976 398
= 169 916
imp 978 89
all 979
imp 980 89
imp 981 469
all 982
all 983
v n19
s 985
* 986 5
s 987
= 239 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 127
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
imp 1001 89
imp 984 1002
imp 1003 89
imp 1004 89
imp 444 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 695
imp 1014 89
imp 1015 89
imp 653 1016
imp 1017 89
imp 1018 89
imp 977 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 975 1033
imp 1034 89
imp 970 1035
imp 1036 89
= 169 429
imp 1038 89
all 1039
imp 1040 89
* 5 661
s 1042
+ 1043 1
= 1044 455
imp 1045 89
all 1046
imp 1047 89
+ 460 1042
= 127 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1048 1054
imp 1055 89
imp 307 1056
imp 1041 1057
all 1058
all 1059
* 900 5
s 1061
= 239 1062
imp 1063 89
all 1064
imp 1065 89
* 1 1062
+ 1067 127
= 17 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1066 1073
imp 1074 89
imp 1075 89
imp 1060 1076
imp 1077 89
imp 1078 89
imp 444 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
* 750 503
s 1088
= 7 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 5
= 429 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
imp 1102 770
imp 1103 89
imp 1104 89
imp 1087 1105
imp 1106 89
imp 1107 89
imp 1037 1108
imp 1109 89
imp 1110 89
imp 965 1111
imp 1112 89
imp 1113 89
imp 899 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 884 1131
imp 884 89
imp 1133 191
imp 1134 89
imp 1132 1135
imp 1136 89
imp 1137 824
imp 1138 89
imp 1139 89
imp 336 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 876 1148
all 1149
imp 1150 89
imp 872 1151
imp 1152 89
imp 1153 89
imp 371 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
= 239 548
imp 1163 89
all 1164
imp 1165 89
+ 553 127
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1166 1172
imp 1173 89
= 7 389
imp 1175 89
all 1176
imp 1177 89
+ 112 880
s 1179
+ 1180 1
= 1181 604
imp 1182 89
all 1183
imp 1184 89
= 399 429
imp 1186 89
all 1187
imp 1188 89
= 405 503
imp 1189 1190
+ 429 1
= 1192 398
imp 1193 89
all 1194
imp 1195 89
imp 1196 414
imp 1197 89
imp 1191 1198
imp 1199 89
s 429
+ 1201 1
= 1202 398
imp 1203 89
all 1204
imp 1205 89
imp 1206 425
= 428 474
v n25
= 169 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 469
all 1214
all 1215
s 908
* 1217 5
s 1218
= 473 1219
imp 1220 89
all 1221
imp 1222 89
* 1 1219
+ 1224 240
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1223 1230
imp 1231 89
imp 1232 89
imp 1216 1233
imp 1234 89
imp 1235 89
imp 444 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 582
imp 1245 89
imp 1246 89
imp 1208 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1189 1261
imp 1262 89
imp 1207 1263
imp 1264 89
= 473 616
imp 1266 89
all 1267
imp 1268 89
imp 1269 609
= 891 240
imp 1271 89
all 1272
imp 1273 89
+ 661 112
= 1275 398
= 239 919
imp 1277 89
all 1278
imp 1279 89
+ 924 127
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 915 1289
imp 1290 89
imp 1291 89
imp 444 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 695
imp 1301 89
imp 1302 89
imp 653 1303
imp 1304 89
imp 1305 89
imp 1276 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1274 1320
imp 1321 89
imp 1270 1322
imp 1323 89
= 169 985
imp 1325 89
all 1326
imp 1327 89
* 5 474
s 1329
+ 1330 1
= 1331 455
imp 1332 89
all 1333
imp 1334 89
+ 460 1329
= 127 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1335 1341
imp 1342 89
imp 307 1343
imp 1328 1344
all 1345
all 1346
* 1201 5
s 1348
= 239 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 127
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
imp 1362 89
imp 1347 1363
imp 1364 89
imp 1365 89
imp 444 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
* 750 661
s 1375
= 7 1376
imp 1377 89
all 1378
imp 1379 89
* 1 1376
+ 1381 5
= 985 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1380 1387
imp 1388 89
imp 1389 770
imp 1390 89
imp 1391 89
imp 1374 1392
imp 1393 89
imp 1394 89
imp 1324 1395
imp 1396 89
imp 1397 89
imp 1265 1398
imp 1399 89
imp 1400 89
imp 1200 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1185 1418
imp 1185 89
imp 1420 191
imp 1421 89
imp 1419 1422
imp 1423 89
imp 1424 824
imp 1425 89
imp 1426 89
imp 336 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1178 1435
all 1436
imp 1437 89
imp 1174 1438
imp 1439 89
imp 1440 89
imp 371 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
+ 127 240
s 1450
+ 1451 1
= 1452 389
imp 1453 89
all 1454
imp 1455 89
+ 393 1
= 1457 604
imp 1458 89
all 1459
imp 1460 89
+ 398 127
= 1462 427
imp 1461 1463
= 611 393
imp 1465 89
all 1466
imp 1467 89
imp 1468 414
imp 1469 89
imp 1464 1470
imp 1471 89
s 604
+ 1473 1
= 1474 393
imp 1475 89
all 1476
imp 1477 89
imp 1478 425
+ 604 112
= 1480 616
= 473 664
imp 1482 89
all 1483
imp 1484 89
+ 669 240
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1485 1491
imp 1492 89
imp 1493 89
imp 660 1494
imp 1495 89
imp 1496 89
imp 444 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1041 469
all 1506
all 1507
imp 1508 1076
imp 1509 89
imp 1510 89
imp 444 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 579
imp 1520 89
imp 1521 89
imp 1505 1522
imp 1523 89
imp 1524 89
imp 1481 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1461 1539
imp 1540 89
imp 1479 1541
imp 1542 89
= 473 880
imp 1544 89
all 1545
imp 1546 89
imp 1547 609
+ 880 1
= 1549 240
imp 1550 89
all 1551
imp 1552 89
+ 406 112
= 1554 398
= 169 661
imp 1556 89
all 1557
imp 1558 89
imp 1559 469
all 1560
all 1561
s 503
* 1563 5
s 1564
= 239 1565
imp 1566 89
all 1567
imp 1568 89
* 1 1565
+ 1570 127
= 17 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1569 1576
imp 1577 89
imp 1578 89
imp 1562 1579
imp 1580 89
imp 1581 89
imp 444 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 695
imp 1591 89
imp 1592 89
imp 653 1593
imp 1594 89
imp 1595 89
imp 1555 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1553 1610
imp 1611 89
imp 1548 1612
imp 1613 89
= 169 400
imp 1615 89
all 1616
imp 1617 89
* 5 616
s 1619
+ 1620 1
= 1621 455
imp 1622 89
all 1623
imp 1624 89
+ 460 1619
= 127 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
imp 307 1633
imp 1618 1634
all 1635
all 1636
* 1473 5
s 1638
= 239 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 127
= 17 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
imp 1652 89
imp 1637 1653
imp 1654 89
imp 1655 89
imp 444 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
s 393
* 1665 406
s 1666
= 7 1667
imp 1668 89
all 1669
imp 1670 89
* 1 1667
+ 1672 5
= 400 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1671 1678
imp 1679 89
imp 1680 770
imp 1681 89
imp 1682 89
imp 1664 1683
imp 1684 89
imp 1685 89
imp 1614 1686
imp 1687 89
imp 1688 89
imp 1543 1689
imp 1690 89
imp 1691 89
imp 1472 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1456 1709
imp 1456 89
imp 1711 191
imp 1712 89
imp 1710 1713
imp 1714 89
= 17 8
imp 1716 89
imp 1715 1717
imp 1718 89
imp 1719 89
imp 1449 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1162 1728
all 1729
all 1730
all 1731
all 1732
all 1733
all 1734
all 1735
imp 186 89
imp 1737 204
all 1738
all 1739
= 169 0
imp 1741 89
all 1742
imp 1743 89
imp 1744 469
all 1745
all 1746
imp 444 89
imp 1747 1748
imp 1749 89
imp 1750 89
imp 444 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
= 356 6
imp 1760 89
all 1761
imp 1762 89
all 1763
= 356 17
imp 1765 89
all 1766
imp 1767 89
= 356 5
imp 1769 89
all 1770
imp 1771 89
= 356 69
imp 1773 89
all 1774
imp 1775 89
imp 1772 1776
imp 1768 1777
all 1778
all 1779
* 112 1
= 1781 17
imp 1782 89
all 1783
imp 1784 89
= 1781 69
imp 1786 89
all 1787
imp 1788 89
imp 1785 1789
all 1790
all 1791
all 1792
imp 173 108
all 1794
all 1795
= 25 69
imp 1797 89
all 1798
imp 1799 89
imp 1772 1800
all 1801
all 1802
= 8 112
imp 1804 89
all 1805
imp 1806 89
= 59 17
imp 1808 89
all 1809
imp 1810 89
imp 1807 1811
imp 1772 1812
all 1813
imp 121 89
imp 1814 1815
imp 1816 89
imp 1817 89
imp 1772 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
all 1823
all 1824
= 279 17
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 278 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
all 1835
all 1836
imp 316 307
all 1838
all 1839
all 1840
all 1841
imp 307 89
all 1843
imp 1844 89
all 1845
all 1846
all 1847
imp 1772 197
all 1849
* 5 5
* 5 1851
s 1852
= 58 1853
imp 1854 89
all 1855
imp 1856 89
imp 1772 1857
all 1858
* 766 59
* 148 70
= 1860 1861
all 1862
all 1863
all 1864
all 1865
= 356 127
imp 1867 89
all 1868
imp 1869 89
= 8 127
imp 1871 89
all 1872
imp 1873 89
= 59 240
imp 1875 89
all 1876
imp 1877 89
imp 1874 1878
imp 1772 1879
all 1880
= 25 112
imp 1882 89
all 1883
imp 1884 89
* 168 240
s 1886
* 1887 5
* 261 240
s 1889
* 1890 1
s 1891
= 1888 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 234 1899
imp 1885 1900
imp 1881 1901
imp 1870 1902
all 1903
all 1904
all 1905
all 1906
s 70
* 5 1908
+ 1909 1
* 17 1910
s 1911
s 69
* 1913 1908
= 1912 1914
all 1915
all 1916
all 1917
= 59 112
imp 1919 89
all 1920
imp 1921 89
imp 204 1922
imp 1772 1923
all 1924
= 7 112
imp 1926 89
all 1927
imp 1928 89
* 6 127
s 1930
* 1931 1
* 323 17
s 1933
= 1932 1934
imp 1935 89
all 1936
imp 1937 89
imp 1929 1938
all 1939
imp 1940 89
all 1941
imp 1942 89
imp 1925 1943
imp 1768 1944
all 1945
all 1946
s 266
+ 766 5
* 1948 1949
+ 17 1950
* 1 1949
+ 1952 17
* 1953 261
+ 1954 5
= 1951 1955
all 1956
all 1957
all 1958
all 1959
* 323 1
= 1961 5
imp 1962 89
all 1963
imp 1964 89
+ 240 5
= 1966 329
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 327 1971
imp 1972 89
imp 1965 1973
imp 336 1974
all 1975
all 1976
all 1977
all 1978
all 1979
= 356 112
imp 1981 89
all 1982
imp 1983 89
= 59 127
imp 1985 89
all 1986
imp 1987 89
imp 1807 1988
imp 1772 1989
all 1990
= 5 329
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 327 1996
imp 1997 89
= 169 240
imp 1999 89
all 2000
imp 2001 89
* 168 545
s 2003
= 7 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 5
= 389 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
= 112 2010
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2008 2022
imp 2023 89
imp 2017 2024
imp 2002 2025
all 2026
all 2027
imp 2028 89
imp 1998 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 1807 2034
imp 1991 2035
imp 1984 2036
all 2037
all 2038
all 2039
all 2040
imp 307 1874
all 2042
all 2043
all 2044
all 2045
= 128 5
imp 2047 89
all 2048
imp 2049 89
* 168 127
s 2051
= 7 2052
imp 2053 89
all 2054
imp 2055 89
* 1 2052
+ 2057 5
= 112 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2056 2063
imp 2064 89
imp 2017 2065
imp 2002 2066
all 2067
all 2068
imp 2069 89
all 2070
imp 2071 89
imp 2050 2072
imp 1814 2073
imp 1772 2074
all 2075
all 2076
all 2077
all 2078
s 246
= 372 2080
imp 2081 89
all 2082
imp 2083 89
* 1 2080
+ 2085 112
= 17 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2084 2091
imp 2092 89
= 169 545
imp 2094 89
all 2095
imp 2096 89
* 168 389
s 2098
= 7 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 5
= 398 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
imp 2112 307
imp 2097 2113
all 2114
all 2115
imp 2116 89
imp 2093 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
all 2125
all 2126
all 2127
all 2128
* 168 398
s 2130
= 7 2131
imp 2132 89
all 2133
imp 2134 89
* 1 2131
+ 2136 5
= 393 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2135 2142
imp 2143 89
imp 2144 2017
imp 2002 2145
all 2146
all 2147
= 169 112
imp 2149 89
all 2150
imp 2151 89
= 240 2058
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2056 2157
imp 2158 89
imp 2159 2017
imp 2152 2160
imp 2148 2161
all 2162
all 2163
all 2164
all 2165
all 2166
all 2167
all 2168
imp 2097 469
all 2170
all 2171
imp 2093 89
imp 2172 2173
imp 2174 89
imp 2175 89
imp 444 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
= 169 546
imp 2185 89
all 2186
imp 2187 89
imp 2188 469
all 2189
all 2190
* 238 112
s 2192
+ 2193 1
= 2194 859
imp 2195 89
all 2196
imp 2197 89
+ 864 2192
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 89
imp 2191 2207
imp 2208 89
imp 2209 89
imp 444 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2184 2218
all 2219
all 2220
imp 2184 89
all 2222
imp 2223 89
all 2224
imp 384 89
imp 1747 2226
imp 2227 89
imp 2228 89
imp 444 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
= 1 51
imp 2237 2238
all 2239
imp 872 89
imp 2191 2241
imp 2242 89
imp 2243 89
imp 444 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
= 169 389
imp 2253 89
all 2254
imp 2255 89
imp 2256 469
all 2257
all 2258
* 241 5
s 2260
= 372 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 112
= 17 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
imp 2274 89
imp 2259 2275
imp 2276 89
imp 2277 89
imp 444 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
* 168 1
= 5 2287
imp 2288 89
imp 2286 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2252 2294
all 2295
all 2296
imp 2184 1772
all 2298
all 2299
= 239 2261
imp 2301 89
all 2302
imp 2303 89
+ 2266 127
= 17 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2304 2310
imp 2311 89
imp 2312 89
imp 2259 2313
imp 2314 89
imp 2315 89
imp 444 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2286 104
imp 2324 2325
all 2326
all 2327
all 2328
s 389
+ 2330 1
= 2331 545
imp 2332 89
all 2333
imp 2334 89
imp 2335 414
+ 545 1
= 2337 389
imp 2338 89
all 2339
imp 2340 89
+ 393 112
= 2342 880
= 169 616
imp 2344 89
all 2345
imp 2346 89
imp 2347 469
all 2348
all 2349
s 406
* 2351 5
s 2352
= 473 2353
imp 2354 89
all 2355
imp 2356 89
* 1 2353
+ 2358 240
= 17 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2357 2364
imp 2365 89
imp 2366 89
imp 2350 2367
imp 2368 89
imp 2369 89
imp 444 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 1618 469
all 2379
all 2380
imp 2381 1653
imp 2382 89
imp 2383 89
imp 444 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
* 59 398
= 2393 17
imp 2394 89
imp 573 2395
imp 2396 89
imp 2397 89
imp 2392 2398
imp 2399 89
imp 2400 89
imp 2378 2401
imp 2402 89
imp 2403 89
imp 2343 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2341 2418
imp 2419 89
imp 2336 2420
imp 2421 89
+ 240 112
= 2423 545
= 169 427
imp 2425 89
all 2426
imp 2427 89
imp 2428 469
all 2429
all 2430
* 1665 5
s 2432
= 473 2433
imp 2434 89
all 2435
imp 2436 89
* 1 2433
+ 2438 240
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2437 2444
imp 2445 89
imp 2446 89
imp 2431 2447
imp 2448 89
imp 2449 89
imp 444 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
= 169 880
imp 2459 89
all 2460
imp 2461 89
imp 2462 469
all 2463
all 2464
* 750 5
s 2466
= 239 2467
imp 2468 89
all 2469
imp 2470 89
* 1 2467
+ 2472 127
= 17 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2471 2478
imp 2479 89
imp 2480 89
imp 2465 2481
imp 2482 89
imp 2483 89
imp 444 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
* 59 127
= 2493 17
imp 573 2494
imp 2492 2495
imp 2458 2496
imp 2424 2497
imp 2422 2498
all 2499
all 2500
all 2501
all 2502
all 2503
all 2504
all 2505
= 372 17
imp 2507 89
all 2508
imp 2509 89
imp 2510 191
imp 2494 89
imp 573 2512
imp 2513 89
imp 2514 89
imp 2492 2515
imp 2516 89
imp 2517 89
imp 2458 2518
imp 2519 89
imp 2520 89
imp 2424 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 1885 2535
imp 2536 89
imp 2511 2537
imp 2538 89
imp 2539 191
imp 2510 2540
all 2541
all 2542
all 2543
= 239 112
imp 2545 89
all 2546
imp 2547 89
= 5 0
imp 2548 2549
= 113 127
imp 2551 89
all 2552
imp 2553 89
+ 545 112
= 2555 389
= 169 604
imp 2557 89
all 2558
imp 2559 89
imp 2560 469
all 2561
all 2562
s 880
* 2564 5
s 2565
= 473 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 240
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
imp 2579 89
imp 2563 2580
imp 2581 89
imp 2582 89
imp 444 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
= 239 2433
imp 2592 89
all 2593
imp 2594 89
+ 2438 127
= 17 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2595 2601
imp 2602 89
imp 2603 89
imp 2431 2604
imp 2605 89
imp 2606 89
imp 444 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
* 59 240
= 2616 17
imp 2617 89
imp 573 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 89
imp 2591 2624
imp 2625 89
imp 2626 89
imp 2556 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2554 2641
imp 2642 89
imp 2550 2643
imp 2644 89
imp 2548 191
imp 2615 2515
imp 2647 89
imp 2648 89
imp 2591 2649
imp 2650 89
imp 2651 89
imp 2556 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2554 2666
imp 2667 89
imp 2646 2668
imp 2669 89
imp 2670 104
imp 2645 2671
all 2672
all 2673
all 2674
all 2675
= 18 112
imp 2554 2677
imp 132 2549
imp 2679 89
imp 2678 2680
imp 2681 89
imp 2554 1882
imp 132 191
imp 2684 89
imp 2683 2685
imp 2686 89
imp 2687 104
imp 2682 2688
all 2689
all 2690
all 2691
all 2692
* 5 545
s 2694
+ 2695 1
= 2696 455
imp 2697 89
all 2698
imp 2699 89
+ 460 2694
= 127 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 307 2708
imp 1744 2709
all 2710
all 2711
imp 2712 2226
imp 2713 89
imp 2714 89
imp 444 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 2238
all 2724
all 2725
* 5 389
s 2727
+ 2728 1
= 2729 455
imp 2730 89
all 2731
imp 2732 89
+ 460 2727
= 127 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2733 2739
imp 2740 89
imp 307 2741
imp 2188 2742
all 2743
all 2744
imp 2745 2241
imp 2746 89
imp 2747 89
imp 444 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
* 5 398
s 2757
+ 2758 1
= 2759 455
imp 2760 89
all 2761
imp 2762 89
+ 460 2757
= 127 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2763 2769
imp 2770 89
imp 307 2771
imp 2256 2772
all 2773
all 2774
imp 2775 2275
imp 2776 89
imp 2777 89
imp 444 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
* 1 112
= 5 2787
imp 2788 89
imp 2786 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2756 2794
all 2795
all 2796
all 2797
imp 2775 2313
imp 2799 89
imp 2800 89
imp 444 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2786 104
imp 2809 2810
all 2811
all 2812
all 2813
all 2814
+ 127 112
s 2816
+ 2817 1
= 2818 545
imp 2819 89
all 2820
imp 2821 89
= 1457 427
imp 2823 89
all 2824
imp 2825 89
= 1462 880
imp 2826 2827
+ 427 1
= 2829 393
imp 2830 89
all 2831
imp 2832 89
imp 2833 414
imp 2834 89
imp 2828 2835
imp 2836 89
+ 626 1
= 2838 393
imp 2839 89
all 2840
imp 2841 89
imp 2842 425
= 1480 400
imp 1328 469
all 2845
all 2846
= 473 1349
imp 2848 89
all 2849
imp 2850 89
+ 1354 240
= 17 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2851 2857
imp 2858 89
imp 2859 89
imp 2847 2860
imp 2861 89
imp 2862 89
imp 444 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 1522
imp 2872 89
imp 2873 89
imp 2844 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2826 2888
imp 2889 89
imp 2843 2890
imp 2891 89
= 473 398
imp 2893 89
all 2894
imp 2895 89
imp 2896 609
= 399 240
imp 2898 89
all 2899
imp 2900 89
= 428 398
imp 537 695
imp 2903 89
imp 2904 89
imp 653 2905
imp 2906 89
imp 2907 89
imp 2902 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2901 2922
imp 2923 89
imp 2897 2924
imp 2925 89
* 5 400
s 2927
+ 2928 1
= 2929 455
imp 2930 89
all 2931
imp 2932 89
+ 460 2927
= 127 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 307 2941
imp 2560 2942
all 2943
all 2944
= 239 2566
imp 2946 89
all 2947
imp 2948 89
+ 2571 127
= 17 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 89
imp 2945 2958
imp 2959 89
imp 2960 89
imp 444 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 1665 604
s 2970
= 7 2971
imp 2972 89
all 2973
imp 2974 89
* 1 2971
+ 2976 5
= 406 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2975 2982
imp 2983 89
= 545 768
imp 2985 89
imp 2984 2986
imp 2987 89
imp 2988 89
imp 2969 2989
imp 2990 89
imp 2991 89
imp 2926 2992
imp 2993 89
imp 2994 89
imp 2892 2995
imp 2996 89
imp 2997 89
imp 2837 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 2822 3015
imp 2822 89
imp 3017 2549
imp 3018 89
imp 3016 3019
imp 3020 89
imp 2984 770
imp 3022 89
imp 3023 89
imp 2969 3024
imp 3025 89
imp 3026 89
imp 2926 3027
imp 3028 89
imp 3029 89
imp 2892 3030
imp 3031 89
imp 3032 89
imp 2837 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 2822 3050
imp 3017 191
imp 3052 89
imp 3051 3053
imp 3054 89
imp 3055 104
imp 3021 3056
all 3057
all 3058
all 3059
all 3060
all 3061
all 3062
all 3063
all 3064
= 7 545
imp 3066 89
all 3067
imp 3068 89
+ 112 393
s 3070
+ 3071 1
= 3072 427
imp 3073 89
all 3074
imp 3075 89
= 399 503
imp 3077 89
all 3078
imp 3079 89
= 405 616
imp 3080 3081
+ 503 1
= 3083 398
imp 3084 89
all 3085
imp 3086 89
imp 3087 414
imp 3088 89
imp 3082 3089
imp 3090 89
+ 1563 1
= 3092 398
imp 3093 89
all 3094
imp 3095 89
imp 3096 425
= 428 985
v n24
= 169 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 469
all 3104
all 3105
s 445
* 3107 5
s 3108
= 473 3109
imp 3110 89
all 3111
imp 3112 89
* 1 3109
+ 3114 240
= 17 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3113 3120
imp 3121 89
imp 3122 89
imp 3106 3123
imp 3124 89
imp 3125 89
imp 444 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 582
imp 3135 89
imp 3136 89
imp 3098 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3080 3151
imp 3152 89
imp 3097 3153
imp 3154 89
= 473 400
imp 3156 89
all 3157
imp 3158 89
imp 3159 609
= 409 240
imp 3161 89
all 3162
imp 3163 89
+ 429 112
= 3165 398
= 239 477
imp 3167 89
all 3168
imp 3169 89
+ 482 127
= 17 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3170 3176
imp 3177 89
imp 3178 89
imp 472 3179
imp 3180 89
imp 3181 89
imp 444 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 695
imp 3191 89
imp 3192 89
imp 653 3193
imp 3194 89
imp 3195 89
imp 3166 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3164 3210
imp 3211 89
imp 3160 3212
imp 3213 89
* 5 985
s 3215
+ 3216 1
= 3217 455
imp 3218 89
all 3219
imp 3220 89
+ 460 3215
= 127 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3221 3227
imp 3228 89
imp 307 3229
imp 1559 3230
all 3231
all 3232
imp 3233 1579
imp 3234 89
imp 3235 89
imp 444 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
* 750 429
s 3245
= 7 3246
imp 3247 89
all 3248
imp 3249 89
* 1 3246
+ 3251 5
= 661 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3250 3257
imp 3258 89
imp 3259 770
imp 3260 89
imp 3261 89
imp 3244 3262
imp 3263 89
imp 3264 89
imp 3214 3265
imp 3266 89
imp 3267 89
imp 3155 3268
imp 3269 89
imp 3270 89
imp 3091 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3076 3288
imp 3076 89
imp 3290 191
imp 3291 89
imp 3289 3292
imp 3293 89
imp 3294 824
imp 3295 89
imp 3296 89
imp 336 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3069 3305
all 3306
imp 3307 89
imp 2312 3308
imp 3309 89
imp 3310 89
imp 371 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 2274 3308
imp 3320 89
imp 3321 89
imp 371 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 104
imp 3319 3331
all 3332
all 3333
all 3334
all 3335
all 3336
all 3337
all 3338
all 3339
+ 112 17
+ 3341 127
s 3342
+ 3343 1
= 3344 545
imp 3345 89
all 3346
imp 3347 89
+ 398 389
+ 3349 1
= 3350 427
imp 3351 89
all 3352
imp 3353 89
+ 389 545
+ 3355 127
= 3356 880
imp 3354 3357
= 2829 3349
imp 3359 89
all 3360
imp 3361 89
imp 3362 414
imp 3363 89
imp 3358 3364
imp 3365 89
= 2838 3349
imp 3367 89
all 3368
imp 3369 89
imp 3370 425
+ 427 880
+ 3372 112
= 3373 400
+ 503 616
= 169 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 469
all 3380
all 3381
+ 400 406
s 3383
* 3384 5
s 3385
= 239 3386
imp 3387 89
all 3388
imp 3389 89
* 1 3386
+ 3391 127
= 17 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3390 3397
imp 3398 89
imp 3399 89
imp 3382 3400
imp 3401 89
imp 3402 89
imp 444 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 579
imp 3412 89
imp 3413 89
imp 2871 3414
imp 3415 89
imp 3416 89
imp 3374 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3354 3431
imp 3432 89
imp 3371 3433
imp 3434 89
= 473 393
imp 3436 89
all 3437
imp 3438 89
imp 3439 609
= 1457 240
imp 3441 89
all 3442
imp 3443 89
= 1480 398
imp 1519 695
imp 3446 89
imp 3447 89
imp 653 3448
imp 3449 89
imp 3450 89
imp 3445 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3444 3465
imp 3466 89
imp 3440 3467
imp 3468 89
imp 622 2942
all 3470
all 3471
= 239 628
imp 3473 89
all 3474
imp 3475 89
+ 633 127
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3476 3482
imp 3483 89
imp 3484 89
imp 3472 3485
imp 3486 89
imp 3487 89
imp 444 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
s 3349
* 3497 604
s 3498
= 7 3499
imp 3500 89
all 3501
imp 3502 89
* 1 3499
+ 3504 5
= 406 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3503 3510
imp 3511 89
imp 3512 770
imp 3513 89
imp 3514 89
imp 3496 3515
imp 3516 89
imp 3517 89
imp 3469 3518
imp 3519 89
imp 3520 89
imp 3435 3521
imp 3522 89
imp 3523 89
imp 3366 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3348 3541
imp 3348 89
imp 3543 191
imp 3544 89
imp 3542 3545
imp 3546 89
imp 3547 191
all 3548
all 3549
+ 545 240
s 3551
* 3552 5
s 3553
= 239 3554
imp 3555 89
all 3556
imp 3557 89
* 1 3554
+ 3559 127
= 17 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3558 3565
imp 3566 89
= 7 3355
imp 3568 89
all 3569
imp 3570 89
imp 3571 1435
all 3572
imp 3573 89
imp 3567 3574
imp 3575 89
imp 3576 89
imp 371 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 561 1438
imp 3586 89
imp 3587 89
imp 371 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 104
imp 3585 3597
all 3598
all 3599
all 3600
imp 3550 3601
all 3602
all 3603
all 3604
all 3605
all 3606
all 3607
= 3341 240
imp 3609 3548
all 3610
all 3611
all 3612
all 3613
all 3614
all 3615
all 3616
all 3617
= 113 545
imp 3619 89
all 3620
+ 17 112
= 3622 240
hyp
spec 3620 112 3624
+ 112 127
= 3626 1
= 1 2816
+ 1 127
= 128 3629
spec 15 112 3624
spec 3630 17 3631
refl 3341
law 3633
subst 3628 3341 3622 3632 3634
subst 3627 3341 240 3624 3635
mp 3623 3625 3636
intro 3637
s 2555
* 3639 5
s 3640
= 473 3641
imp 3642 89
all 3643
imp 3644 89
* 1 3641
+ 3646 240
= 17 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3645 3652
imp 3653 89
= 7 405
imp 3655 89
all 3656
imp 3657 89
imp 3658 1435
all 3659
imp 3660 89
imp 3654 3661
imp 3662 89
imp 3663 89
imp 371 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
+ 546 1
s 405
* 3674 5
s 3675
= 3673 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 545
= 17 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
+ 398 240
= 7 3690
imp 3691 89
all 3692
imp 3693 89
+ 112 427
s 3695
+ 3696 1
= 3697 406
imp 3698 89
all 3699
imp 3700 89
= 399 661
imp 3702 89
all 3703
imp 3704 89
= 405 429
imp 3705 3706
+ 661 1
= 3708 398
imp 3709 89
all 3710
imp 3711 89
imp 3712 414
imp 3713 89
imp 3707 3714
imp 3715 89
+ 662 1
= 3717 398
imp 3718 89
all 3719
imp 3720 89
imp 3721 425
= 428 916
v n26
= 169 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 469
all 3729
all 3730
s 3099
* 3732 5
s 3733
= 473 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 240
= 17 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
imp 3747 89
imp 3731 3748
imp 3749 89
imp 3750 89
imp 444 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 582
imp 3760 89
imp 3761 89
imp 3723 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3705 3776
imp 3777 89
imp 3722 3778
imp 3779 89
= 473 503
imp 3781 89
all 3782
imp 3783 89
imp 3784 609
= 3083 240
imp 3786 89
all 3787
imp 3788 89
+ 985 112
= 3790 398
= 239 3109
imp 3792 89
all 3793
imp 3794 89
+ 3114 127
= 17 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3795 3801
imp 3802 89
imp 3803 89
imp 3106 3804
imp 3805 89
imp 3806 89
imp 444 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 695
imp 3816 89
imp 3817 89
imp 653 3818
imp 3819 89
imp 3820 89
imp 3791 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3789 3835
imp 3836 89
imp 3785 3837
imp 3838 89
* 5 916
s 3840
+ 3841 1
= 3842 455
imp 3843 89
all 3844
imp 3845 89
+ 460 3840
= 127 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3846 3852
imp 3853 89
imp 307 3854
imp 657 3855
all 3856
all 3857
imp 3858 678
imp 3859 89
imp 3860 89
imp 444 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
* 750 985
s 3870
= 7 3871
imp 3872 89
all 3873
imp 3874 89
* 1 3871
+ 3876 5
= 474 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3875 3882
imp 3883 89
imp 3884 770
imp 3885 89
imp 3886 89
imp 3869 3887
imp 3888 89
imp 3889 89
imp 3839 3890
imp 3891 89
imp 3892 89
imp 3780 3893
imp 3894 89
imp 3895 89
imp 3716 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3701 3913
imp 3701 89
imp 3915 191
imp 3916 89
imp 3914 3917
imp 3918 89
imp 3919 824
imp 3920 89
imp 3921 89
imp 336 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3694 3930
all 3931
imp 3932 89
imp 3689 3933
imp 3934 89
imp 3935 89
imp 371 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
* 2330 5
s 3945
= 372 3946
imp 3947 89
all 3948
imp 3949 89
* 1 3946
+ 3951 112
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3950 3957
imp 3958 89
= 7 398
imp 3960 89
all 3961
imp 3962 89
imp 3963 3930
all 3964
imp 3965 89
imp 3959 3966
imp 3967 89
imp 3968 89
imp 371 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
= 112 1
imp 3977 3978
imp 3944 3979
s 3690
* 3981 5
s 3982
= 239 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 127
= 17 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
+ 393 545
= 7 3997
imp 3998 89
all 3999
imp 4000 89
+ 112 604
s 4002
+ 4003 1
= 4004 400
imp 4005 89
all 4006
imp 4007 89
= 399 985
imp 4009 89
all 4010
imp 4011 89
= 405 661
imp 4012 4013
+ 985 1
= 4015 398
imp 4016 89
all 4017
imp 4018 89
imp 4019 414
imp 4020 89
imp 4014 4021
imp 4022 89
+ 986 1
= 4024 398
imp 4025 89
all 4026
imp 4027 89
imp 4028 425
= 428 445
v n27
= 169 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 469
all 4036
all 4037
s 1209
* 4039 5
s 4040
= 473 4041
imp 4042 89
all 4043
imp 4044 89
* 1 4041
+ 4046 240
= 17 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4045 4052
imp 4053 89
imp 4054 89
imp 4038 4055
imp 4056 89
imp 4057 89
imp 444 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 582
imp 4067 89
imp 4068 89
imp 4030 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4012 4083
imp 4084 89
imp 4029 4085
imp 4086 89
= 473 429
imp 4088 89
all 4089
imp 4090 89
imp 4091 609
= 1192 240
imp 4093 89
all 4094
imp 4095 89
+ 474 112
= 4097 398
= 239 1219
imp 4099 89
all 4100
imp 4101 89
+ 1224 127
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4102 4108
imp 4109 89
imp 4110 89
imp 1216 4111
imp 4112 89
imp 4113 89
imp 444 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 695
imp 4123 89
imp 4124 89
imp 653 4125
imp 4126 89
imp 4127 89
imp 4098 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4096 4142
imp 4143 89
imp 4092 4144
imp 4145 89
* 5 445
s 4147
+ 4148 1
= 4149 455
imp 4150 89
all 4151
imp 4152 89
+ 460 4147
= 127 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
imp 307 4161
imp 981 4162
all 4163
all 4164
imp 4165 1002
imp 4166 89
imp 4167 89
imp 444 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
* 750 474
s 4177
= 7 4178
imp 4179 89
all 4180
imp 4181 89
* 1 4178
+ 4183 5
= 916 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4182 4189
imp 4190 89
imp 4191 770
imp 4192 89
imp 4193 89
imp 4176 4194
imp 4195 89
imp 4196 89
imp 4146 4197
imp 4198 89
imp 4199 89
imp 4087 4200
imp 4201 89
imp 4202 89
imp 4023 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4008 4220
imp 4008 89
imp 4222 191
imp 4223 89
imp 4221 4224
imp 4225 89
imp 4226 824
imp 4227 89
imp 4228 89
imp 336 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4001 4237
all 4238
imp 4239 89
imp 3996 4240
imp 4241 89
imp 4242 89
imp 371 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
= 372 2467
imp 4252 89
all 4253
imp 4254 89
+ 2472 112
= 17 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4255 4261
imp 4262 89
= 7 393
imp 4264 89
all 4265
imp 4266 89
imp 4267 4237
all 4268
imp 4269 89
imp 4263 4270
imp 4271 89
imp 4272 89
imp 371 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 104
imp 4251 4282
all 4283
+ 393 240
s 4285
* 4286 5
s 4287
= 239 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 127
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
+ 880 545
= 7 4302
imp 4303 89
all 4304
imp 4305 89
+ 112 406
s 4307
+ 4308 1
= 4309 616
imp 4310 89
all 4311
imp 4312 89
= 399 474
imp 4314 89
all 4315
imp 4316 89
= 405 985
imp 4317 4318
+ 474 1
= 4320 398
imp 4321 89
all 4322
imp 4323 89
imp 4324 414
imp 4325 89
imp 4319 4326
imp 4327 89
+ 475 1
= 4329 398
imp 4330 89
all 4331
imp 4332 89
imp 4333 425
= 428 908
v n28
= 169 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 469
all 4341
all 4342
s 3724
* 4344 5
s 4345
= 473 4346
imp 4347 89
all 4348
imp 4349 89
* 1 4346
+ 4351 240
= 17 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4350 4357
imp 4358 89
imp 4359 89
imp 4343 4360
imp 4361 89
imp 4362 89
imp 444 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 582
imp 4372 89
imp 4373 89
imp 4335 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4317 4388
imp 4389 89
imp 4334 4390
imp 4391 89
= 473 661
imp 4393 89
all 4394
imp 4395 89
imp 4396 609
= 3708 240
imp 4398 89
all 4399
imp 4400 89
+ 916 112
= 4402 398
= 239 3734
imp 4404 89
all 4405
imp 4406 89
+ 3739 127
= 17 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4407 4413
imp 4414 89
imp 4415 89
imp 3731 4416
imp 4417 89
imp 4418 89
imp 444 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 695
imp 4428 89
imp 4429 89
imp 653 4430
imp 4431 89
imp 4432 89
imp 4403 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4401 4447
imp 4448 89
imp 4397 4449
imp 4450 89
* 5 908
s 4452
+ 4453 1
= 4454 455
imp 4455 89
all 4456
imp 4457 89
+ 460 4452
= 127 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4458 4464
imp 4465 89
imp 307 4466
imp 449 4467
all 4468
all 4469
imp 4470 3179
imp 4471 89
imp 4472 89
imp 444 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
* 750 916
s 4482
= 7 4483
imp 4484 89
all 4485
imp 4486 89
* 1 4483
+ 4488 5
= 445 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4487 4494
imp 4495 89
imp 4496 770
imp 4497 89
imp 4498 89
imp 4481 4499
imp 4500 89
imp 4501 89
imp 4451 4502
imp 4503 89
imp 4504 89
imp 4392 4505
imp 4506 89
imp 4507 89
imp 4328 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4313 4525
imp 4313 89
imp 4527 191
imp 4528 89
imp 4526 4529
imp 4530 89
imp 4531 824
imp 4532 89
imp 4533 89
imp 336 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4306 4542
all 4543
imp 4544 89
imp 4301 4545
imp 4546 89
imp 4547 89
imp 371 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
= 372 2433
imp 4557 89
all 4558
imp 4559 89
+ 2438 112
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4560 4566
imp 4567 89
= 7 880
imp 4569 89
all 4570
imp 4571 89
imp 4572 4542
all 4573
imp 4574 89
imp 4568 4575
imp 4576 89
imp 4577 89
imp 371 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 104
imp 4556 4587
all 4588
all 4589
+ 545 17
+ 4591 389
s 4592
+ 4593 1
= 4594 393
imp 4595 89
all 4596
imp 4597 89
+ 427 389
+ 4599 1
= 4600 400
imp 4601 89
all 4602
imp 4603 89
+ 4302 127
= 4605 406
imp 4604 4606
= 409 4599
imp 4608 89
all 4609
imp 4610 89
imp 4611 414
imp 4612 89
imp 4607 4613
imp 4614 89
= 420 4599
imp 4616 89
all 4617
imp 4618 89
imp 4619 425
+ 400 880
+ 4621 112
= 4622 429
+ 985 616
= 169 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 469
all 4629
all 4630
+ 429 406
s 4632
* 4633 5
s 4634
= 239 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 127
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4648 89
imp 4631 4649
imp 4650 89
imp 4651 89
imp 444 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 579
imp 4661 89
imp 4662 89
imp 502 4663
imp 4664 89
imp 4665 89
imp 4623 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4604 4680
imp 4681 89
imp 4620 4682
imp 4683 89
s 4599
* 4685 616
s 4686
= 7 4687
imp 4688 89
all 4689
imp 4690 89
* 1 4687
+ 4692 5
= 503 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4691 4698
imp 4699 89
imp 4700 770
imp 4701 89
imp 4702 89
imp 749 4703
imp 4704 89
imp 4705 89
imp 719 4706
imp 4707 89
imp 4708 89
imp 4684 4709
imp 4710 89
imp 4711 89
imp 4615 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4598 4729
imp 4598 89
imp 4731 191
imp 4732 89
imp 4730 4733
imp 4734 89
imp 4735 191
all 4736
all 4737
+ 3341 398
s 4739
+ 4740 1
= 4741 880
imp 4742 89
all 4743
imp 4744 89
= 3350 616
imp 4746 89
all 4747
imp 4748 89
= 3356 400
imp 4749 4750
= 891 3349
imp 4752 89
all 4753
imp 4754 89
imp 4755 414
imp 4756 89
imp 4751 4757
imp 4758 89
= 901 3349
imp 4760 89
all 4761
imp 4762 89
imp 4763 425
= 3373 661
imp 944 3414
imp 4766 89
imp 4767 89
imp 4765 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4749 4782
imp 4783 89
imp 4764 4784
imp 4785 89
* 3497 503
s 4787
= 7 4788
imp 4789 89
all 4790
imp 4791 89
* 1 4788
+ 4793 5
= 429 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4792 4799
imp 4800 89
imp 4801 770
imp 4802 89
imp 4803 89
imp 1087 4804
imp 4805 89
imp 4806 89
imp 1037 4807
imp 4808 89
imp 4809 89
imp 4786 4810
imp 4811 89
imp 4812 89
imp 4759 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4745 4830
imp 4745 89
imp 4832 191
imp 4833 89
imp 4831 4834
imp 4835 89
imp 4836 191
all 4837
all 4838
+ 112 400
s 4840
+ 4841 1
= 4842 503
imp 4843 89
all 4844
imp 4845 89
= 399 916
imp 4847 89
all 4848
imp 4849 89
= 405 474
imp 4850 4851
+ 916 1
= 4853 398
imp 4854 89
all 4855
imp 4856 89
imp 4857 414
imp 4858 89
imp 4852 4859
imp 4860 89
+ 917 1
= 4862 398
imp 4863 89
all 4864
imp 4865 89
imp 4866 425
= 428 3099
v n29
= 169 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 469
all 4874
all 4875
s 4031
* 4877 5
s 4878
= 473 4879
imp 4880 89
all 4881
imp 4882 89
* 1 4879
+ 4884 240
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4883 4890
imp 4891 89
imp 4892 89
imp 4876 4893
imp 4894 89
imp 4895 89
imp 444 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 582
imp 4905 89
imp 4906 89
imp 4868 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4850 4921
imp 4922 89
imp 4867 4923
imp 4924 89
= 473 985
imp 4926 89
all 4927
imp 4928 89
imp 4929 609
= 4015 240
imp 4931 89
all 4932
imp 4933 89
+ 445 112
= 4935 398
= 239 4041
imp 4937 89
all 4938
imp 4939 89
+ 4046 127
= 17 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4940 4946
imp 4947 89
imp 4948 89
imp 4038 4949
imp 4950 89
imp 4951 89
imp 444 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 695
imp 4961 89
imp 4962 89
imp 653 4963
imp 4964 89
imp 4965 89
imp 4936 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4934 4980
imp 4981 89
imp 4930 4982
imp 4983 89
* 5 3099
s 4985
+ 4986 1
= 4987 455
imp 4988 89
all 4989
imp 4990 89
+ 460 4985
= 127 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4991 4997
imp 4998 89
imp 307 4999
imp 912 5000
all 5001
all 5002
imp 5003 1289
imp 5004 89
imp 5005 89
imp 444 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
* 750 445
s 5015
= 7 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 5
= 908 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
imp 5029 770
imp 5030 89
imp 5031 89
imp 5014 5032
imp 5033 89
imp 5034 89
imp 4984 5035
imp 5036 89
imp 5037 89
imp 4925 5038
imp 5039 89
imp 5040 89
imp 4861 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 4846 5058
imp 4846 89
imp 5060 191
imp 5061 89
imp 5059 5062
imp 5063 89
imp 5064 824
imp 5065 89
imp 5066 89
imp 336 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 3571 5075
all 5076
imp 5077 89
imp 3567 5078
imp 5079 89
imp 5080 89
imp 371 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 1178 5075
all 5090
imp 5091 89
imp 561 5092
imp 5093 89
imp 5094 89
imp 371 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 104
imp 5089 5104
all 5105
all 5106
all 5107
imp 4839 5108
= 3344 427
imp 5110 89
all 5111
imp 5112 89
= 3350 503
imp 5114 89
all 5115
imp 5116 89
= 3356 616
imp 5117 5118
= 3083 3349
imp 5120 89
all 5121
imp 5122 89
imp 5123 414
imp 5124 89
imp 5119 5125
imp 5126 89
= 3092 3349
imp 5128 89
all 5129
imp 5130 89
imp 5131 425
= 3373 985
imp 3134 3414
imp 5134 89
imp 5135 89
imp 5133 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5117 5150
imp 5151 89
imp 5132 5152
imp 5153 89
imp 622 3230
all 5155
all 5156
imp 5157 3485
imp 5158 89
imp 5159 89
imp 444 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
* 3497 429
s 5169
= 7 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 5
= 661 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
imp 5183 770
imp 5184 89
imp 5185 89
imp 5168 5186
imp 5187 89
imp 5188 89
imp 3469 5189
imp 5190 89
imp 5191 89
imp 5154 5192
imp 5193 89
imp 5194 89
imp 5127 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5113 5212
imp 5113 89
imp 5214 191
imp 5215 89
imp 5213 5216
imp 5217 89
imp 5218 191
all 5219
all 5220
= 1181 429
imp 5222 89
all 5223
imp 5224 89
= 399 445
imp 5226 89
all 5227
imp 5228 89
= 405 916
imp 5229 5230
+ 445 1
= 5232 398
imp 5233 89
all 5234
imp 5235 89
imp 5236 414
imp 5237 89
imp 5231 5238
imp 5239 89
+ 3107 1
= 5241 398
imp 5242 89
all 5243
imp 5244 89
imp 5245 425
= 428 1209
v n30
= 169 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 469
all 5253
all 5254
s 4336
* 5256 5
s 5257
= 473 5258
imp 5259 89
all 5260
imp 5261 89
* 1 5258
+ 5263 240
= 17 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5262 5269
imp 5270 89
imp 5271 89
imp 5255 5272
imp 5273 89
imp 5274 89
imp 444 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 582
imp 5284 89
imp 5285 89
imp 5247 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5229 5300
imp 5301 89
imp 5246 5302
imp 5303 89
* 5 1209
s 5305
+ 5306 1
= 5307 455
imp 5308 89
all 5309
imp 5310 89
+ 460 5305
= 127 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5311 5317
imp 5318 89
imp 307 5319
imp 1328 5320
all 5321
all 5322
imp 5323 1363
imp 5324 89
imp 5325 89
imp 444 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
* 750 908
s 5335
= 7 5336
imp 5337 89
all 5338
imp 5339 89
* 1 5336
+ 5341 5
= 3099 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
imp 5349 770
imp 5350 89
imp 5351 89
imp 5334 5352
imp 5353 89
imp 5354 89
imp 1324 5355
imp 5356 89
imp 5357 89
imp 5304 5358
imp 5359 89
imp 5360 89
imp 5240 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5225 5378
imp 5225 89
imp 5380 191
imp 5381 89
imp 5379 5382
imp 5383 89
imp 5384 824
imp 5385 89
imp 5386 89
imp 336 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 3571 5395
all 5396
imp 5397 89
imp 3567 5398
imp 5399 89
imp 5400 89
imp 371 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 1178 5395
all 5410
imp 5411 89
imp 561 5412
imp 5413 89
imp 5414 89
imp 371 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 104
imp 5409 5424
all 5425
all 5426
all 5427
imp 5221 5428
all 5429
= 3344 604
imp 5431 89
all 5432
imp 5433 89
= 3350 429
imp 5435 89
all 5436
imp 5437 89
= 3356 503
imp 5438 5439
= 1192 3349
imp 5441 89
all 5442
imp 5443 89
imp 5444 414
imp 5445 89
imp 5440 5446
imp 5447 89
= 1202 3349
imp 5449 89
all 5450
imp 5451 89
imp 5452 425
= 3373 474
imp 1244 3414
imp 5455 89
imp 5456 89
imp 5454 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5438 5471
imp 5472 89
imp 5453 5473
imp 5474 89
* 3497 661
s 5476
= 7 5477
imp 5478 89
all 5479
imp 5480 89
* 1 5477
+ 5482 5
= 985 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5481 5488
imp 5489 89
imp 5490 770
imp 5491 89
imp 5492 89
imp 3496 5493
imp 5494 89
imp 5495 89
imp 3469 5496
imp 5497 89
imp 5498 89
imp 5475 5499
imp 5500 89
imp 5501 89
imp 5448 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5434 5519
imp 5434 89
imp 5521 191
imp 5522 89
imp 5520 5523
imp 5524 89
imp 5525 191
all 5526
all 5527
= 1181 661
imp 5529 89
all 5530
imp 5531 89
= 399 908
imp 5533 89
all 5534
imp 5535 89
= 405 445
imp 5536 5537
+ 908 1
= 5539 398
imp 5540 89
all 5541
imp 5542 89
imp 5543 414
imp 5544 89
imp 5538 5545
imp 5546 89
+ 1217 1
= 5548 398
imp 5549 89
all 5550
imp 5551 89
imp 5552 425
= 428 3724
v n31
= 169 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 469
all 5560
all 5561
s 4869
* 5563 5
s 5564
= 473 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 240
= 17 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
imp 5578 89
imp 5562 5579
imp 5580 89
imp 5581 89
imp 444 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 582
imp 5591 89
imp 5592 89
imp 5554 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5536 5607
imp 5608 89
imp 5553 5609
imp 5610 89
* 750 3099
s 5612
= 7 5613
imp 5614 89
all 5615
imp 5616 89
* 1 5613
+ 5618 5
= 1209 5619
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 5617 5624
imp 5625 89
imp 5626 770
imp 5627 89
imp 5628 89
imp 1374 5629
imp 5630 89
imp 5631 89
imp 1324 5632
imp 5633 89
imp 5634 89
imp 5611 5635
imp 5636 89
imp 5637 89
imp 5547 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5532 5655
imp 5532 89
imp 5657 191
imp 5658 89
imp 5656 5659
imp 5660 89
imp 5661 824
imp 5662 89
imp 5663 89
imp 336 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 3571 5672
all 5673
imp 5674 89
imp 3567 5675
imp 5676 89
imp 5677 89
imp 371 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 1178 5672
all 5687
imp 5688 89
imp 561 5689
imp 5690 89
imp 5691 89
imp 371 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 104
imp 5686 5701
all 5702
all 5703
all 5704
imp 5528 5705
all 5706
all 5707
* 3497 985
s 5709
= 7 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 5
= 474 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
imp 5723 770
imp 5724 89
imp 5725 89
imp 3496 5726
imp 5727 89
imp 5728 89
imp 3469 5729
imp 5730 89
imp 5731 89
imp 3435 5732
imp 5733 89
imp 5734 89
imp 3366 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 3348 5752
imp 5753 3545
imp 5754 89
imp 5755 191
all 5756
all 5757
* 750 1209
s 5759
= 7 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 5
= 3724 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
imp 5773 770
imp 5774 89
imp 5775 89
imp 1374 5776
imp 5777 89
imp 5778 89
imp 1324 5779
imp 5780 89
imp 5781 89
imp 1265 5782
imp 5783 89
imp 5784 89
imp 1200 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 1185 5802
imp 5803 1422
imp 5804 89
imp 5805 824
imp 5806 89
imp 5807 89
imp 336 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 3571 5816
all 5817
imp 5818 89
imp 3567 5819
imp 5820 89
imp 5821 89
imp 371 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 1178 5816
all 5831
imp 5832 89
imp 561 5833
imp 5834 89
imp 5835 89
imp 371 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 104
imp 5830 5845
all 5846
all 5847
all 5848
imp 5758 5849
all 5850
all 5851
all 5852
= 916 3505
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 3503 5858
imp 5859 89
imp 5860 770
imp 5861 89
imp 5862 89
imp 3496 5863
imp 5864 89
imp 5865 89
imp 3469 5866
imp 5867 89
imp 5868 89
imp 3435 5869
imp 5870 89
imp 5871 89
imp 3366 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 3348 5889
imp 5890 3545
imp 5891 89
imp 5892 191
all 5893
all 5894
= 4031 1382
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 1380 5900
imp 5901 89
imp 5902 770
imp 5903 89
imp 5904 89
imp 1374 5905
imp 5906 89
imp 5907 89
imp 1324 5908
imp 5909 89
imp 5910 89
imp 1265 5911
imp 5912 89
imp 5913 89
imp 1200 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 1185 5931
imp 5932 1422
imp 5933 89
imp 5934 824
imp 5935 89
imp 5936 89
imp 336 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 3571 5945
all 5946
imp 5947 89
imp 3567 5948
imp 5949 89
imp 5950 89
imp 371 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 1178 5945
all 5960
imp 5961 89
imp 561 5962
imp 5963 89
imp 5964 89
imp 371 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 104
imp 5959 5974
all 5975
all 5976
all 5977
imp 5895 5978
all 5979
all 5980
all 5981
all 5982
spec 3607 398 3624
spec 5983 389 5984
spec 5853 545 5985
spec 5708 240 5986
spec 5430 127 5987
spec 5109 112 5988
= 3551 398
= 3355 393
+ 389 112
+ 5992 398
s 5993
+ 5994 1
= 5995 880
imp 5996 89
all 5997
imp 5998 89
+ 604 398
+ 6000 1
= 6001 616
imp 6002 89
all 6003
imp 6004 89
+ 4599 127
= 6006 400
imp 6005 6007
= 891 6000
imp 6009 89
all 6010
imp 6011 89
imp 6012 414
imp 6013 89
imp 6008 6014
imp 6015 89
= 901 6000
imp 6017 89
all 6018
imp 6019 89
imp 6020 425
+ 616 427
+ 6022 112
= 6023 661
+ 474 503
= 169 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 469
all 6030
all 6031
+ 661 400
s 6033
* 6034 5
s 6035
= 239 6036
imp 6037 89
all 6038
imp 6039 89
* 1 6036
+ 6041 127
= 17 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 6040 6047
imp 6048 89
imp 6049 89
imp 6032 6050
imp 6051 89
imp 6052 89
imp 444 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 579
imp 6062 89
imp 6063 89
imp 944 6064
imp 6065 89
imp 6066 89
imp 6024 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6005 6081
imp 6082 89
imp 6021 6083
imp 6084 89
s 6000
* 6086 503
s 6087
= 7 6088
imp 6089 89
all 6090
imp 6091 89
* 1 6088
+ 6093 5
= 429 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
imp 6101 770
imp 6102 89
imp 6103 89
imp 1087 6104
imp 6105 89
imp 6106 89
imp 1037 6107
imp 6108 89
imp 6109 89
imp 6085 6110
imp 6111 89
imp 6112 89
imp 6016 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 5999 6130
imp 5999 89
imp 6132 191
imp 6133 89
imp 6131 6134
imp 6135 89
imp 6136 191
imp 5991 6137
= 3349 880
+ 398 17
+ 6140 393
s 6141
+ 6142 1
= 6143 427
imp 6144 89
all 6145
imp 6146 89
+ 406 389
+ 6148 1
= 6149 503
imp 6150 89
all 6151
imp 6152 89
+ 604 545
+ 6154 127
= 6155 616
imp 6153 6156
= 3083 6148
imp 6158 89
all 6159
imp 6160 89
imp 6161 414
imp 6162 89
imp 6157 6163
imp 6164 89
= 3092 6148
imp 6166 89
all 6167
imp 6168 89
imp 6169 425
+ 503 880
+ 6171 112
= 6172 985
+ 916 616
= 169 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 469
all 6179
all 6180
+ 985 406
s 6182
* 6183 5
s 6184
= 239 6185
imp 6186 89
all 6187
imp 6188 89
* 1 6185
+ 6190 127
= 17 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6189 6196
imp 6197 89
imp 6198 89
imp 6181 6199
imp 6200 89
imp 6201 89
imp 444 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 579
imp 6211 89
imp 6212 89
imp 3134 6213
imp 6214 89
imp 6215 89
imp 6173 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6153 6230
imp 6231 89
imp 6170 6232
imp 6233 89
s 6148
* 6235 429
s 6236
= 7 6237
imp 6238 89
all 6239
imp 6240 89
* 1 6237
+ 6242 5
= 661 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6241 6248
imp 6249 89
imp 6250 770
imp 6251 89
imp 6252 89
imp 3244 6253
imp 6254 89
imp 6255 89
imp 3214 6256
imp 6257 89
imp 6258 89
imp 6234 6259
imp 6260 89
imp 6261 89
imp 6165 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6147 6279
imp 6147 89
imp 6281 191
imp 6282 89
imp 6280 6283
imp 6284 89
imp 6285 191
imp 6139 6286
all 6287
+ 393 17
= 6289 427
+ 3341 880
s 6291
+ 6292 1
= 6293 604
imp 6294 89
all 6295
imp 6296 89
imp 1374 5493
imp 6298 89
imp 6299 89
imp 1324 6300
imp 6301 89
imp 6302 89
imp 5475 6303
imp 6304 89
imp 6305 89
imp 5448 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6297 6323
imp 6297 89
imp 6325 191
imp 6326 89
imp 6324 6327
imp 6328 89
imp 6329 191
imp 6290 6330
all 6331
all 6332
= 3341 604
= 3344 406
imp 6335 89
all 6336
imp 6337 89
= 3350 661
imp 6339 89
all 6340
imp 6341 89
= 3356 429
imp 6342 6343
= 3708 3349
imp 6345 89
all 6346
imp 6347 89
imp 6348 414
imp 6349 89
imp 6344 6350
imp 6351 89
= 3717 3349
imp 6353 89
all 6354
imp 6355 89
imp 6356 425
= 3373 916
imp 3759 3414
imp 6359 89
imp 6360 89
imp 6358 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6342 6375
imp 6376 89
imp 6357 6377
imp 6378 89
imp 622 3855
all 6380
all 6381
imp 6382 3485
imp 6383 89
imp 6384 89
imp 444 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 5726
imp 6394 89
imp 6395 89
imp 3469 6396
imp 6397 89
imp 6398 89
imp 6379 6399
imp 6400 89
imp 6401 89
imp 6352 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6338 6419
imp 6338 89
imp 6421 191
imp 6422 89
imp 6420 6423
imp 6424 89
imp 6425 191
imp 6334 6426
all 6427
all 6428
all 6429
= 3341 406
= 3344 400
imp 6432 89
all 6433
imp 6434 89
= 3350 985
imp 6436 89
all 6437
imp 6438 89
= 3356 661
imp 6439 6440
= 4015 3349
imp 6442 89
all 6443
imp 6444 89
imp 6445 414
imp 6446 89
imp 6441 6447
imp 6448 89
= 4024 3349
imp 6450 89
all 6451
imp 6452 89
imp 6453 425
= 3373 445
imp 4066 3414
imp 6456 89
imp 6457 89
imp 6455 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6439 6472
imp 6473 89
imp 6454 6474
imp 6475 89
* 3497 474
s 6477
= 7 6478
imp 6479 89
all 6480
imp 6481 89
* 1 6478
+ 6483 5
= 916 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6482 6489
imp 6490 89
imp 6491 770
imp 6492 89
imp 6493 89
imp 3496 6494
imp 6495 89
imp 6496 89
imp 3469 6497
imp 6498 89
imp 6499 89
imp 6476 6500
imp 6501 89
imp 6502 89
imp 6449 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6435 6520
imp 6435 89
imp 6522 191
imp 6523 89
imp 6521 6524
imp 6525 89
imp 6526 191
imp 6431 6527
all 6528
all 6529
all 6530
all 6531
* 3497 916
s 6533
= 7 6534
imp 6535 89
all 6536
imp 6537 89
* 1 6534
+ 6539 5
= 445 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6538 6545
imp 6546 89
imp 6547 770
imp 6548 89
imp 6549 89
imp 3496 6550
imp 6551 89
imp 6552 89
imp 3469 6553
imp 6554 89
imp 6555 89
imp 3435 6556
imp 6557 89
imp 6558 89
imp 3366 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 3348 6576
imp 6577 3545
imp 6578 89
imp 6579 191
imp 3609 6580
all 6581
all 6582
all 6583
all 6584
all 6585
= 908 3505
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 3503 6591
imp 6592 89
imp 6593 770
imp 6594 89
imp 6595 89
imp 3496 6596
imp 6597 89
imp 6598 89
imp 3469 6599
imp 6600 89
imp 6601 89
imp 3435 6602
imp 6603 89
imp 6604 89
imp 3366 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 3348 6622
imp 6623 3545
imp 6624 89
imp 6625 191
imp 3609 6626
all 6627
all 6628
all 6629
all 6630
all 6631
all 6632
spec 3617 880 3624
spec 6633 393 6634
spec 6586 398 6635
spec 6532 389 6636
spec 6430 545 6637
spec 6333 240 6638
spec 6288 5 6639
spec 6138 1 6640
mp 5990 6641 3624
mp 4735 6642 3624
intro 6643
gen 6644
gen 6645
mp 4738 5989 6646
spec 4590 1 6647
spec 4284 17 6648
spec 3980 5 6649
* 261 5
s 6651
= 3673 6652
imp 6653 89
all 6654
imp 6655 89
* 1 6652
+ 6657 545
= 17 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6656 6663
imp 6664 89
= 7 127
imp 6666 89
all 6667
imp 6668 89
imp 6669 3930
all 6670
imp 6671 89
imp 6665 6672
imp 6673 89
imp 6674 89
imp 371 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
+ 127 5
= 1 6684
refl 113
law 6686
subst 6685 113 545 3624 6687
subst 6683 545 113 6688 3624
mp 3672 6650 6689
mp 1449 6690 3624
mp 37 3624 6691
intro 6692
gen 6693
mp 3621 3638 6694
intro 6695
dne 6696
intro 6697
intro 6698
intro 6699
gen 6700
gen 6701
gen 6702
gen 6703
gen 6704
gen 6705
gen 6706
gen 6707
intro 6708
mp 3544 3624 3624
intro 6710
intro 6711
mp 3546 3624 6712
intro 6713
dne 6714
= 3344 3342
imp 6716 89
all 6717
imp 6718 89
+ 18 112
spec 181 6720 3624
= 2337 3342
imp 6722 89
all 6723
imp 6724 89
+ 2816 240
s 6726
+ 6727 1
= 6728 389
imp 6729 89
all 6730
imp 6731 89
+ 389 1
= 6733 5
imp 6734 89
all 6735
imp 6736 89
= 6728 5
imp 6738 89
all 6739
imp 6740 89
imp 6737 6741
imp 6732 6742
+ 240 127
+ 6744 545
s 6745
+ 6746 1
= 6747 17
imp 6748 89
all 6749
imp 6750 89
= 6747 5
imp 6752 89
all 6753
imp 6754 89
imp 108 6755
imp 6751 6756
all 6757
s 6720
spec 125 6759 3624
spec 6758 240 6760
spec 6743 6720 6761
mp 3348 6762 3624
+ 2816 1
= 6764 3342
imp 6765 89
all 6766
imp 6767 89
= 2337 2816
imp 6769 89
all 6770
imp 6771 89
= 6733 6744
imp 6773 89
all 6774
imp 6775 89
+ 6744 1
= 6777 5
imp 6778 89
all 6779
imp 6780 89
imp 6781 6737
imp 6776 6782
= 399 17
imp 6784 89
all 6785
imp 6786 89
= 399 5
imp 6788 89
all 6789
imp 6790 89
imp 108 6791
imp 6787 6792
all 6793
spec 125 240 3624
spec 6794 3341 6795
spec 6783 6720 6796
= 240 3341
= 545 1
imp 6799 6737
spec 110 240 3624
spec 6800 3341 6801
subst 3628 3341 240 3624 3634
mp 6798 6802 6803
mp 6772 6797 6804
+ 2816 17
+ 6806 1
= 6807 3342
imp 6808 89
all 6809
imp 6810 89
= 6764 6806
imp 6812 89
all 6813
imp 6814 89
+ 6744 112
= 6777 6816
imp 6817 89
all 6818
imp 6819 89
+ 6816 1
= 6821 5
imp 6822 89
all 6823
imp 6824 89
imp 6825 6781
imp 6820 6826
+ 3551 1
= 6828 17
imp 6829 89
all 6830
imp 6831 89
= 6828 5
imp 6833 89
all 6834
imp 6835 89
imp 108 6836
imp 6832 6837
all 6838
+ 3341 5
spec 125 3341 3624
spec 6839 6840 6841
spec 6827 6720 6842
= 6840 6840
spec 6813 5 3624
refl 6840
law 6846
mp 6844 6845 6847
intro 6848
mp 6815 6843 6849
= 6840 6720
= 6806 1
imp 6852 6825
spec 110 6840 3624
spec 6853 6720 6854
+ 5 3622
= 1 3342
= 3342 1
+ 5 17
+ 6859 112
+ 3622 1
+ 17 113
= 6861 6862
+ 112 8
= 159 6864
all 6865
spec 23 5 3624
spec 6866 17 6867
spec 6863 112 6868
= 3342 3629
+ 1 112
= 113 6871
spec 15 17 3624
spec 6872 5 6873
refl 6720
law 6875
subst 6870 18 6859 6874 6876
subst 6858 6860 6856 6869 6877
subst 6857 6720 6856 6878 6876
+ 3622 5
+ 3626 17
= 6881 1
+ 5 112
+ 17 6883
+ 112 25
= 6885 6862
+ 127 8
+ 5 128
= 6887 6888
all 6889
spec 34 17 3624
spec 6890 5 6891
spec 6886 112 6892
+ 17 135
+ 112 133
= 6895 113
spec 3630 5 3631
refl 6894
law 6898
subst 6896 135 6883 6897 6899
+ 3626 1
+ 112 128
= 6901 6902
+ 6684 1
= 6904 6887
all 6905
spec 23 17 3624
spec 6906 112 6907
spec 6903 5 6908
subst 6882 6894 6884 6900 6909
subst 6882 6884 6856 6893 6910
= 6806 42
subst 6912 3341 3622 3632 6847
subst 6852 6880 6856 6911 6913
subst 6852 6856 6720 6879 6914
mp 6851 6855 6915
mp 6811 6850 6916
mp 6768 6805 6917
mp 6725 6763 6918
mp 6719 6721 6919
intro 6920
dne 6921
intro 6922
mp 3543 6715 6923
intro 6924
intro 6925
gen 6926
gen 6927
gen 6928
gen 6929
gen 6930
gen 6931
gen 6932
gen 6933
mp 3618 6709 6934
intro 6935
+ 545 241
s 6937
* 6938 5
s 6939
= 239 6940
imp 6941 89
all 6942
imp 6943 89
* 1 6940
+ 6945 127
= 17 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 6944 6951
imp 6952 89
+ 389 546
= 7 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 1435
all 6959
imp 6960 89
imp 6953 6961
imp 6962 89
imp 6963 89
imp 371 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 3597
all 6973
all 6974
imp 3600 6975
all 6976
+ 240 0
s 6978
* 6979 5
s 6980
= 239 6981
imp 6982 89
all 6983
imp 6984 89
* 1 6981
+ 6986 127
= 17 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6985 6992
imp 6993 89
+ 545 0
= 7 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 3305
all 7000
imp 7001 89
imp 6994 7002
imp 7003 89
imp 7004 89
imp 371 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 3331
all 7014
all 7015
ind 3600
= 473 548
imp 7018 89
all 7019
imp 7020 89
+ 553 240
= 17 7022
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7021 7027
imp 7028 89
imp 7029 1438
imp 7030 89
imp 7031 89
imp 371 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
= 17 1
imp 3596 7041
imp 7040 7042
= 239 3946
imp 7044 89
all 7045
imp 7046 89
+ 3951 127
= 17 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 7047 7053
imp 7054 89
imp 7055 3966
imp 7056 89
imp 7057 89
imp 371 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 3977 104
imp 7066 7067
all 7068
imp 3069 4237
all 7070
imp 7071 89
imp 2312 7072
imp 7073 89
imp 7074 89
imp 371 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 2274 7072
imp 7084 89
imp 7085 89
imp 371 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 104
imp 7083 7095
all 7096
all 7097
= 3072 616
imp 7099 89
all 7100
imp 7101 89
imp 1559 4467
all 7103
all 7104
imp 7105 1579
imp 7106 89
imp 7107 89
imp 444 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 4499
imp 7117 89
imp 7118 89
imp 3214 7119
imp 7120 89
imp 7121 89
imp 4392 7122
imp 7123 89
imp 7124 89
imp 4328 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7102 7142
imp 7102 89
imp 7144 191
imp 7145 89
imp 7143 7146
imp 7147 89
imp 7148 824
imp 7149 89
imp 7150 89
imp 336 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 3069 7159
all 7160
imp 7161 89
imp 2312 7162
imp 7163 89
imp 7164 89
imp 371 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 2274 7162
imp 7174 89
imp 7175 89
imp 371 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 104
imp 7173 7185
all 7186
all 7187
all 7188
= 3072 503
imp 7190 89
all 7191
imp 7192 89
imp 3244 5032
imp 7194 89
imp 7195 89
imp 3214 7196
imp 7197 89
imp 7198 89
imp 4925 7199
imp 7200 89
imp 7201 89
imp 4861 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7193 7219
imp 7193 89
imp 7221 191
imp 7222 89
imp 7220 7223
imp 7224 89
imp 7225 824
imp 7226 89
imp 7227 89
imp 336 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 3069 7236
all 7237
imp 7238 89
imp 2312 7239
imp 7240 89
imp 7241 89
imp 371 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 2274 7239
imp 7251 89
imp 7252 89
imp 371 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 104
imp 7250 7262
all 7263
all 7264
all 7265
all 7266
imp 3244 5352
imp 7268 89
imp 7269 89
imp 3214 7270
imp 7271 89
imp 7272 89
imp 3155 7273
imp 7274 89
imp 7275 89
imp 3091 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 3076 7293
imp 7294 3292
imp 7295 89
imp 7296 824
imp 7297 89
imp 7298 89
imp 336 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 3069 7307
all 7308
imp 7309 89
imp 2312 7310
imp 7311 89
imp 7312 89
imp 371 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 2274 7310
imp 7322 89
imp 7323 89
imp 371 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 104
imp 7321 7333
all 7334
all 7335
all 7336
all 7337
all 7338
= 1209 3252
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 3250 7344
imp 7345 89
imp 7346 770
imp 7347 89
imp 7348 89
imp 3244 7349
imp 7350 89
imp 7351 89
imp 3214 7352
imp 7353 89
imp 7354 89
imp 3155 7355
imp 7356 89
imp 7357 89
imp 3091 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 3076 7375
imp 7376 3292
imp 7377 89
imp 7378 824
imp 7379 89
imp 7380 89
imp 336 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 3069 7389
all 7390
imp 7391 89
imp 2312 7392
imp 7393 89
imp 7394 89
imp 371 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 2274 7392
imp 7404 89
imp 7405 89
imp 371 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 104
imp 7403 7415
all 7416
all 7417
all 7418
all 7419
all 7420
all 7421
spec 3339 389 3624
spec 7422 545 7423
spec 7339 240 7424
spec 7267 127 7425
spec 7189 112 7426
spec 7098 17 7427
spec 7069 5 7428
spec 7043 1 7429
= 473 6652
imp 7431 89
all 7432
imp 7433 89
+ 6657 240
= 17 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7434 7440
imp 7441 89
imp 6669 1435
all 7443
imp 7444 89
imp 7442 7445
imp 7446 89
imp 7447 89
imp 371 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
+ 17 0
add0 17
law 7458
subst 7456 7457 17 7459 3624
mp 3319 7430 7460
mp 3330 7461 3624
intro 7462
intro 7463
gen 7464
gen 7465
mp 7016 7017 7466
* 3497 5
s 7468
= 239 7469
imp 7470 89
all 7471
imp 7472 89
* 1 7469
+ 7474 127
= 17 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7473 7480
imp 7481 89
+ 393 398
= 7 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 4237
all 7488
imp 7489 89
imp 7482 7490
imp 7491 89
imp 7492 89
imp 371 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
+ 3551 389
s 7502
+ 7503 1
= 7504 393
imp 7505 89
all 7506
imp 7507 89
+ 3372 1
= 7509 400
imp 7510 89
all 7511
imp 7512 89
+ 880 393
+ 7514 127
= 7515 406
imp 7513 7516
= 409 3372
imp 7518 89
all 7519
imp 7520 89
imp 7521 414
imp 7522 89
imp 7517 7523
imp 7524 89
= 420 3372
imp 7526 89
all 7527
imp 7528 89
imp 7529 425
+ 3383 112
= 7531 429
+ 985 661
= 169 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 469
all 7538
all 7539
+ 429 503
s 7541
* 7542 5
s 7543
= 239 7544
imp 7545 89
all 7546
imp 7547 89
* 1 7544
+ 7549 127
= 17 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7548 7555
imp 7556 89
imp 7557 89
imp 7540 7558
imp 7559 89
imp 7560 89
imp 444 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7569 579
imp 7570 89
imp 7571 89
imp 502 7572
imp 7573 89
imp 7574 89
imp 7532 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7513 7589
imp 7590 89
imp 7530 7591
imp 7592 89
s 3372
* 7594 616
s 7595
= 7 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 5
= 503 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
imp 7609 770
imp 7610 89
imp 7611 89
imp 749 7612
imp 7613 89
imp 7614 89
imp 719 7615
imp 7616 89
imp 7617 89
imp 7593 7618
imp 7619 89
imp 7620 89
imp 7525 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7508 7638
imp 7508 89
imp 7640 191
imp 7641 89
imp 7639 7642
imp 7643 89
= 112 8
imp 7645 89
imp 7644 7646
imp 7647 89
imp 7648 89
imp 7501 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
s 3552
* 7657 5
s 7658
= 239 7659
imp 7660 89
all 7661
imp 7662 89
* 1 7659
+ 7664 127
= 17 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7663 7670
imp 7671 89
s 3355
= 7 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 1435
all 7678
imp 7679 89
imp 7672 7680
imp 7681 89
imp 7682 89
imp 371 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
s 7673
* 7692 5
s 7693
= 372 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 112
= 17 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
= 7 3497
imp 7708 89
all 7709
imp 7710 89
imp 7711 3930
all 7712
imp 7713 89
imp 7707 7714
imp 7715 89
imp 7716 89
imp 371 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
s 7483
* 7726 5
s 7727
= 239 7728
imp 7729 89
all 7730
imp 7731 89
* 1 7728
+ 7733 127
= 17 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7732 7739
imp 7740 89
= 7 7514
imp 7742 89
all 7743
imp 7744 89
imp 7745 4542
all 7746
imp 7747 89
imp 7741 7748
imp 7749 89
imp 7750 89
imp 371 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
+ 3355 398
s 7760
+ 7761 1
= 7762 880
imp 7763 89
all 7764
imp 7765 89
+ 604 427
+ 7767 1
= 7768 616
imp 7769 89
all 7770
imp 7771 89
+ 3372 127
= 7773 400
imp 7772 7774
= 891 7767
imp 7776 89
all 7777
imp 7778 89
imp 7779 414
imp 7780 89
imp 7775 7781
imp 7782 89
= 901 7767
imp 7784 89
all 7785
imp 7786 89
imp 7787 425
+ 616 400
+ 7789 112
= 7790 661
+ 474 985
= 169 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 469
all 7797
all 7798
+ 661 429
s 7800
* 7801 5
s 7802
= 239 7803
imp 7804 89
all 7805
imp 7806 89
* 1 7803
+ 7808 127
= 17 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7807 7814
imp 7815 89
imp 7816 89
imp 7799 7817
imp 7818 89
imp 7819 89
imp 444 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 579
imp 7829 89
imp 7830 89
imp 944 7831
imp 7832 89
imp 7833 89
imp 7791 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7772 7848
imp 7849 89
imp 7788 7850
imp 7851 89
s 7767
* 7853 503
s 7854
= 7 7855
imp 7856 89
all 7857
imp 7858 89
* 1 7855
+ 7860 5
= 429 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7859 7866
imp 7867 89
imp 7868 770
imp 7869 89
imp 7870 89
imp 1087 7871
imp 7872 89
imp 7873 89
imp 1037 7874
imp 7875 89
imp 7876 89
imp 7852 7877
imp 7878 89
imp 7879 89
imp 7783 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7766 7897
imp 7766 89
imp 7899 191
imp 7900 89
imp 7898 7901
imp 7902 89
imp 7903 1717
imp 7904 89
imp 7905 89
imp 7759 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7725 7914
imp 876 4237
all 7916
imp 7917 89
imp 872 7918
imp 7919 89
imp 7920 89
imp 371 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 1174 5092
imp 7930 89
imp 7931 89
imp 371 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
+ 127 393
s 7941
+ 7942 1
= 7943 427
imp 7944 89
all 7945
imp 7946 89
= 1457 503
imp 7948 89
all 7949
imp 7950 89
= 1462 616
imp 7951 7952
= 3083 393
imp 7954 89
all 7955
imp 7956 89
imp 7957 414
imp 7958 89
imp 7953 7959
imp 7960 89
= 3092 393
imp 7962 89
all 7963
imp 7964 89
imp 7965 425
= 1480 985
imp 3134 1522
imp 7968 89
imp 7969 89
imp 7967 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7951 7984
imp 7985 89
imp 7966 7986
imp 7987 89
* 1665 429
s 7989
= 7 7990
imp 7991 89
all 7992
imp 7993 89
* 1 7990
+ 7995 5
= 661 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7994 8001
imp 8002 89
imp 8003 770
imp 8004 89
imp 8005 89
imp 3244 8006
imp 8007 89
imp 8008 89
imp 3214 8009
imp 8010 89
imp 8011 89
imp 7988 8012
imp 8013 89
imp 8014 89
imp 7961 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 7947 8032
imp 7947 89
imp 8034 191
imp 8035 89
imp 8033 8036
imp 8037 89
imp 8038 1717
imp 8039 89
imp 8040 89
imp 7940 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 7929 8049
all 8050
= 879 616
imp 8052 89
all 8053
imp 8054 89
imp 1041 4467
all 8056
all 8057
imp 8058 1076
imp 8059 89
imp 8060 89
imp 444 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 4499
imp 8070 89
imp 8071 89
imp 1037 8072
imp 8073 89
imp 8074 89
imp 4392 8075
imp 8076 89
imp 8077 89
imp 4328 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8055 8095
imp 8055 89
imp 8097 191
imp 8098 89
imp 8096 8099
imp 8100 89
imp 8101 824
imp 8102 89
imp 8103 89
imp 336 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 876 8112
all 8113
imp 8114 89
imp 872 8115
imp 8116 89
imp 8117 89
imp 371 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 1174 5412
imp 8127 89
imp 8128 89
imp 371 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
= 1452 604
imp 8138 89
all 8139
imp 8140 89
= 1457 429
imp 8142 89
all 8143
imp 8144 89
= 1462 503
imp 8145 8146
= 1192 393
imp 8148 89
all 8149
imp 8150 89
imp 8151 414
imp 8152 89
imp 8147 8153
imp 8154 89
= 1202 393
imp 8156 89
all 8157
imp 8158 89
imp 8159 425
= 1480 474
imp 1244 1522
imp 8162 89
imp 8163 89
imp 8161 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8145 8178
imp 8179 89
imp 8160 8180
imp 8181 89
imp 1618 1344
all 8183
all 8184
imp 8185 1653
imp 8186 89
imp 8187 89
imp 444 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
* 1665 661
s 8197
= 7 8198
imp 8199 89
all 8200
imp 8201 89
* 1 8198
+ 8203 5
= 985 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 8202 8209
imp 8210 89
imp 8211 770
imp 8212 89
imp 8213 89
imp 8196 8214
imp 8215 89
imp 8216 89
imp 1614 8217
imp 8218 89
imp 8219 89
imp 8182 8220
imp 8221 89
imp 8222 89
imp 8155 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8141 8240
imp 8141 89
imp 8242 191
imp 8243 89
imp 8241 8244
imp 8245 89
imp 8246 1717
imp 8247 89
imp 8248 89
imp 8137 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8126 8257
all 8258
all 8259
= 879 503
imp 8261 89
all 8262
imp 8263 89
imp 1087 5032
imp 8265 89
imp 8266 89
imp 1037 8267
imp 8268 89
imp 8269 89
imp 4925 8270
imp 8271 89
imp 8272 89
imp 4861 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 8264 8290
imp 8264 89
imp 8292 191
imp 8293 89
imp 8291 8294
imp 8295 89
imp 8296 824
imp 8297 89
imp 8298 89
imp 336 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 876 8307
all 8308
imp 8309 89
imp 872 8310
imp 8311 89
imp 8312 89
imp 371 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 1174 5689
imp 8322 89
imp 8323 89
imp 371 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
= 1452 406
imp 8333 89
all 8334
imp 8335 89
= 1457 661
imp 8337 89
all 8338
imp 8339 89
= 1462 429
imp 8340 8341
= 3708 393
imp 8343 89
all 8344
imp 8345 89
imp 8346 414
imp 8347 89
imp 8342 8348
imp 8349 89
= 3717 393
imp 8351 89
all 8352
imp 8353 89
imp 8354 425
= 1480 916
imp 3759 1522
imp 8357 89
imp 8358 89
imp 8356 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8340 8373
imp 8374 89
imp 8355 8375
imp 8376 89
* 1665 985
s 8378
= 7 8379
imp 8380 89
all 8381
imp 8382 89
* 1 8379
+ 8384 5
= 474 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8383 8390
imp 8391 89
imp 8392 770
imp 8393 89
imp 8394 89
imp 1664 8395
imp 8396 89
imp 8397 89
imp 1614 8398
imp 8399 89
imp 8400 89
imp 8377 8401
imp 8402 89
imp 8403 89
imp 8350 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
all 8410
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
imp 8336 8421
imp 8336 89
imp 8423 191
imp 8424 89
imp 8422 8425
imp 8426 89
imp 8427 1717
imp 8428 89
imp 8429 89
imp 8332 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8321 8438
all 8439
all 8440
all 8441
imp 1087 5352
imp 8443 89
imp 8444 89
imp 1037 8445
imp 8446 89
imp 8447 89
imp 965 8448
imp 8449 89
imp 8450 89
imp 899 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 884 8468
imp 8469 1135
imp 8470 89
imp 8471 824
imp 8472 89
imp 8473 89
imp 336 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 876 8482
all 8483
imp 8484 89
imp 872 8485
imp 8486 89
imp 8487 89
imp 371 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 1174 5833
imp 8497 89
imp 8498 89
imp 371 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
* 1665 474
s 8508
= 7 8509
imp 8510 89
all 8511
imp 8512 89
* 1 8509
+ 8514 5
= 916 8515
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
imp 8513 8520
imp 8521 89
imp 8522 770
imp 8523 89
imp 8524 89
imp 1664 8525
imp 8526 89
imp 8527 89
imp 1614 8528
imp 8529 89
imp 8530 89
imp 1543 8531
imp 8532 89
imp 8533 89
imp 1472 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 1456 8551
imp 8552 1713
imp 8553 89
imp 8554 1717
imp 8555 89
imp 8556 89
imp 8507 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8496 8565
all 8566
all 8567
all 8568
all 8569
= 1209 1095
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 1093 8575
imp 8576 89
imp 8577 770
imp 8578 89
imp 8579 89
imp 1087 8580
imp 8581 89
imp 8582 89
imp 1037 8583
imp 8584 89
imp 8585 89
imp 965 8586
imp 8587 89
imp 8588 89
imp 899 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 884 8606
imp 8607 1135
imp 8608 89
imp 8609 824
imp 8610 89
imp 8611 89
imp 336 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 876 8620
all 8621
imp 8622 89
imp 872 8623
imp 8624 89
imp 8625 89
imp 371 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 1174 5962
imp 8635 89
imp 8636 89
imp 371 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
= 445 1673
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 1671 8650
imp 8651 89
imp 8652 770
imp 8653 89
imp 8654 89
imp 1664 8655
imp 8656 89
imp 8657 89
imp 1614 8658
imp 8659 89
imp 8660 89
imp 1543 8661
imp 8662 89
imp 8663 89
imp 1472 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 1456 8681
imp 8682 1713
imp 8683 89
imp 8684 1717
imp 8685 89
imp 8686 89
imp 8645 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8634 8695
all 8696
all 8697
all 8698
all 8699
all 8700
spec 1735 398 3624
spec 8701 389 8702
spec 8570 545 8703
spec 8442 240 8704
spec 8260 127 8705
spec 8051 3341 8706
spec 7915 5 8707
imp 7442 6672
imp 8709 89
imp 8710 89
imp 371 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
+ 112 168
s 3341
+ 127 261
= 8722 1
+ 51 3622
= 1 2817
= 2817 1
+ 3622 51
+ 3626 51
= 8728 1
+ 51 112
+ 17 8730
+ 112 356
+ 51 113
= 8732 8733
spec 6890 51 6891
spec 8734 112 8735
+ 112 51
+ 17 8737
+ 127 51
+ 112 8739
= 8740 113
spec 3630 51 3631
refl 8738
law 8743
subst 8741 8737 8730 8742 8744
spec 6903 51 6908
subst 8729 8738 8731 8745 8746
subst 8729 8731 8724 8736 8747
s 3622
= 1 8728
+ 3622 0
s 8751
+ 3626 0
s 8753
= 8754 193
add0 3622
law 8756
refl 8752
law 8758
subst 8755 8751 3622 8757 8759
addS 3622 0
law 8761
subst 8729 8752 8749 8760 8762
refl 8727
law 8764
subst 8750 8727 8749 8763 8765
= 2817 193
refl 8721
law 8768
subst 8767 3341 3622 3632 8769
subst 8726 8749 8727 8766 8770
subst 8726 8727 8724 8748 8771
subst 8725 8721 8724 8772 8769
+ 51 17
+ 112 8774
+ 127 8730
= 8776 1
+ 51 3341
+ 51 2816
= 8779 356
refl 8778
law 8781
subst 8780 3341 3622 3632 8782
+ 127 356
+ 51 128
= 8784 8785
+ 240 8
+ 240 1
+ 5 8788
= 8787 8789
all 8790
spec 34 112 3624
spec 8791 51 8792
spec 8786 17 8793
subst 8777 8778 8724 8783 8794
= 8722 128
= 261 1
+ 17 51
spec 6872 51 6873
= 1 8737
= 8737 1
s 7457
+ 112 0
s 8803
= 8804 193
refl 8802
law 8806
subst 8805 7457 17 7459 8807
addS 17 0
law 8809
subst 8801 8802 168 8808 8810
refl 8798
law 8812
subst 8800 8798 168 8811 8813
subst 8797 8798 8774 8799 8814
refl 8720
law 8816
subst 8796 168 8774 8815 8817
subst 8723 8775 8724 8795 8818
subst 8723 8724 8721 8773 8819
subst 8719 8720 8721 8820 3624
mp 7691 8708 8821
= 112 17
= 127 1
= 13 112
= 1 17
= 473 2467
imp 8827 89
all 8828
imp 8829 89
+ 2472 240
= 17 8831
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 8830 8836
imp 8837 89
imp 8838 4270
imp 8839 89
imp 8840 89
imp 371 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
= 473 7728
imp 8850 89
all 8851
imp 8852 89
+ 7733 240
= 17 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8853 8859
imp 8860 89
imp 8861 7748
imp 8862 89
imp 8863 89
imp 371 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 4586 7041
imp 8872 8873
s 7514
* 8875 5
s 8876
= 239 8877
imp 8878 89
all 8879
imp 8880 89
* 1 8877
+ 8882 127
= 17 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8881 8888
imp 8889 89
= 7 3372
imp 8891 89
all 8892
imp 8893 89
imp 8894 5075
all 8895
imp 8896 89
imp 8890 8897
imp 8898 89
imp 8899 89
imp 371 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
= 372 2566
imp 8909 89
all 8910
imp 8911 89
+ 2571 112
= 17 8913
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 8912 8918
imp 8919 89
= 7 427
imp 8921 89
all 8922
imp 8923 89
imp 8924 5075
all 8925
imp 8926 89
imp 8920 8927
imp 8928 89
imp 8929 89
imp 371 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 104
imp 8908 8939
all 8940
spec 8941 5 3624
spec 8874 17 8942
mp 7501 8943 3624
mp 8849 8944 3624
refl 5
law 8946
subst 8826 5 17 8945 8947
= 113 112
= 1 5
imp 7903 191
all 6286
spec 8952 127 3624
spec 8951 1 8953
mp 7644 8954 3624
refl 1
law 8956
subst 8950 1 0 8955 8957
subst 8949 0 1 8958 7459
subst 8825 17 5 8948 8959
subst 8824 8 17 8960 3624
intro 8961
mp 7645 3624 3624
intro 8963
intro 8964
mp 7647 3624 8965
intro 8966
dne 8967
mp 7645 8962 8968
intro 8969
mp 7644 3624 3624
intro 8971
intro 8972
mp 7647 3624 8973
intro 8974
dne 8975
mp 7644 8970 8976
intro 8977
mp 7648 3624 3624
intro 8979
intro 8980
mp 7650 3624 8981
intro 8982
dne 8983
mp 7648 8978 8984
intro 8985
mp 7501 3624 3624
intro 8987
intro 8988
mp 7650 3624 8989
intro 8990
dne 8991
mp 7501 8986 8992
intro 8993
mp 7651 8994 3624
mp 8823 3624 8995
intro 8996
gen 8997
mp 7653 3624 8998
intro 8999
dne 9000
mp 37 3624 9001
intro 9002
gen 9003
mp 7656 8822 9004
intro 9005
dne 9006
intro 9007
intro 9008
gen 9009
gen 9010
intro 9011
gen 9012
mp 6977 7467 9013
intro 9014
gen 9015
gen 9016
gen 9017
gen 9018
gen 9019
gen 9020
mp 3608 6936 9021
intro 9022
s 241
* 9024 5
s 9025
= 239 9026
imp 9027 89
all 9028
imp 9029 89
* 1 9026
+ 9031 127
= 17 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 9030 9037
imp 9038 89
= 7 546
imp 9040 89
all 9041
imp 9042 89
imp 9043 3305
all 9044
imp 9045 89
imp 9039 9046
imp 9047 89
imp 9048 89
imp 371 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
= 372 9026
imp 9058 89
all 9059
imp 9060 89
+ 9031 112
= 17 9062
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
imp 9061 9067
imp 9068 89
imp 9069 9046
imp 9070 89
imp 9071 89
imp 371 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 104
imp 9057 9081
all 9082
all 9083
imp 3334 9084
all 9085
= 239 358
imp 9087 89
all 9088
imp 9089 89
+ 363 127
= 17 9091
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 9090 9096
imp 9097 89
imp 388 1148
all 9099
imp 9100 89
imp 9098 9101
imp 9102 89
imp 9103 89
imp 371 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 384 9101
imp 9113 89
imp 9114 89
imp 371 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 104
imp 9112 9124
all 9125
all 9126
ind 3334
imp 388 3305
all 9129
imp 9130 89
imp 384 9131
imp 9132 89
imp 9133 89
imp 371 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 9142 191
= 392 604
imp 9144 89
all 9145
imp 9146 89
imp 507 1344
all 9148
all 9149
imp 9150 526
imp 9151 89
imp 9152 89
imp 444 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 1392
imp 9162 89
imp 9163 89
imp 719 9164
imp 9165 89
imp 9166 89
imp 1265 9167
imp 9168 89
imp 9169 89
imp 1200 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9147 9187
imp 9147 89
imp 9189 191
imp 9190 89
imp 9188 9191
imp 9192 89
imp 9193 824
imp 9194 89
imp 9195 89
imp 336 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 388 9204
all 9205
imp 9206 89
imp 384 9207
imp 9208 89
imp 9209 89
imp 371 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 191
all 9219
= 392 406
imp 9221 89
all 9222
imp 9223 89
imp 749 3887
imp 9225 89
imp 9226 89
imp 719 9227
imp 9228 89
imp 9229 89
imp 3780 9230
imp 9231 89
imp 9232 89
imp 3716 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9224 9250
imp 9224 89
imp 9252 191
imp 9253 89
imp 9251 9254
imp 9255 89
imp 9256 824
imp 9257 89
imp 9258 89
imp 336 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 388 9267
all 9268
imp 9269 89
imp 384 9270
imp 9271 89
imp 9272 89
imp 371 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 191
all 9282
all 9283
imp 749 4194
imp 9285 89
imp 9286 89
imp 719 9287
imp 9288 89
imp 9289 89
imp 603 9290
imp 9291 89
imp 9292 89
imp 418 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 397 9310
imp 9311 803
imp 9312 89
imp 9313 824
imp 9314 89
imp 9315 89
imp 336 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 388 9324
all 9325
imp 9326 89
imp 384 9327
imp 9328 89
imp 9329 89
imp 371 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 191
all 9339
all 9340
all 9341
= 445 758
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 756 9347
imp 9348 89
imp 9349 770
imp 9350 89
imp 9351 89
imp 749 9352
imp 9353 89
imp 9354 89
imp 719 9355
imp 9356 89
imp 9357 89
imp 603 9358
imp 9359 89
imp 9360 89
imp 418 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 397 9378
imp 9379 803
imp 9380 89
imp 9381 824
imp 9382 89
imp 9383 89
imp 336 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 388 9392
all 9393
imp 9394 89
imp 384 9395
imp 9396 89
imp 9397 89
imp 371 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9406 191
all 9407
all 9408
all 9409
all 9410
spec 855 545 3624
spec 9411 240 9412
spec 9342 127 9413
spec 9284 112 9414
spec 9220 17 9415
spec 9143 1 9416
mp 9123 9417 3624
subst 8950 1 0 9418 8957
spec 9143 5 9416
mp 9112 9420 3624
subst 7041 0 1 9419 9421
intro 9422
intro 9423
gen 9424
gen 9425
mp 9127 9128 9426
+ 240 545
s 9428
+ 9429 1
= 9430 398
imp 9431 89
all 9432
imp 9433 89
= 1549 406
imp 9435 89
all 9436
imp 9437 89
+ 393 127
= 9439 604
imp 9438 9440
= 971 880
imp 9442 89
all 9443
imp 9444 89
imp 9445 414
imp 9446 89
imp 9441 9447
imp 9448 89
+ 2351 1
= 9450 880
imp 9451 89
all 9452
imp 9453 89
imp 9454 425
= 1554 503
= 473 988
imp 9457 89
all 9458
imp 9459 89
+ 993 240
= 17 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9460 9466
imp 9467 89
imp 9468 89
imp 984 9469
imp 9470 89
imp 9471 89
imp 444 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 1590 579
imp 9481 89
imp 9482 89
imp 9480 9483
imp 9484 89
imp 9485 89
imp 9456 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9438 9500
imp 9501 89
imp 9455 9502
imp 9503 89
= 473 427
imp 9505 89
all 9506
imp 9507 89
imp 9508 609
= 2829 240
imp 9510 89
all 9511
imp 9512 89
+ 400 112
= 9514 398
imp 2847 1363
imp 9516 89
imp 9517 89
imp 444 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 695
imp 9527 89
imp 9528 89
imp 653 9529
imp 9530 89
imp 9531 89
imp 9515 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9513 9546
imp 9547 89
imp 9509 9548
imp 9549 89
* 5 503
s 9551
+ 9552 1
= 9553 455
imp 9554 89
all 9555
imp 9556 89
+ 460 9551
= 127 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9557 9563
imp 9564 89
imp 307 9565
imp 2347 9566
all 9567
all 9568
= 239 2353
imp 9570 89
all 9571
imp 9572 89
+ 2358 127
= 17 9574
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
imp 9573 9579
imp 9580 89
imp 9581 89
imp 9569 9582
imp 9583 89
imp 9584 89
imp 444 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
* 2564 400
s 9594
= 7 9595
imp 9596 89
all 9597
imp 9598 89
* 1 9595
+ 9600 5
= 616 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9599 9606
imp 9607 89
imp 9608 770
imp 9609 89
imp 9610 89
imp 9593 9611
imp 9612 89
imp 9613 89
imp 9550 9614
imp 9615 89
imp 9616 89
imp 9504 9617
imp 9618 89
imp 9619 89
imp 9449 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 9434 9637
imp 9434 89
imp 9639 191
imp 9640 89
imp 9638 9641
imp 9642 89
imp 9643 7646
imp 9644 89
imp 9645 89
imp 7066 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
s 546
* 9654 5
s 9655
= 372 9656
imp 9657 89
all 9658
imp 9659 89
* 1 9656
+ 9661 112
= 17 9662
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 9660 9667
imp 9668 89
= 7 2330
imp 9670 89
all 9671
imp 9672 89
imp 9673 1435
all 9674
imp 9675 89
imp 9669 9676
imp 9677 89
imp 9678 89
imp 371 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 2480 4270
imp 9688 89
imp 9689 89
imp 371 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
+ 545 389
s 9699
+ 9700 1
= 9701 393
imp 9702 89
all 9703
imp 9704 89
= 2829 400
imp 9706 89
all 9707
imp 9708 89
+ 880 127
= 9710 406
imp 9709 9711
= 409 427
imp 9713 89
all 9714
imp 9715 89
imp 9716 414
imp 9717 89
imp 9712 9718
imp 9719 89
= 420 427
imp 9721 89
all 9722
imp 9723 89
imp 9724 425
= 9514 429
imp 9526 579
imp 9727 89
imp 9728 89
imp 502 9729
imp 9730 89
imp 9731 89
imp 9726 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9709 9746
imp 9747 89
imp 9725 9748
imp 9749 89
* 626 616
s 9751
= 7 9752
imp 9753 89
all 9754
imp 9755 89
* 1 9752
+ 9757 5
= 503 9758
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9756 9763
imp 9764 89
imp 9765 770
imp 9766 89
imp 9767 89
imp 749 9768
imp 9769 89
imp 9770 89
imp 719 9771
imp 9772 89
imp 9773 89
imp 9750 9774
imp 9775 89
imp 9776 89
imp 9720 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9705 9794
imp 9705 89
imp 9796 191
imp 9797 89
imp 9795 9798
imp 9799 89
imp 9800 1717
imp 9801 89
imp 9802 89
imp 9698 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9687 9811
imp 876 3930
all 9813
imp 9814 89
imp 872 9815
imp 9816 89
imp 9817 89
imp 371 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 1178 4542
all 9827
imp 9828 89
imp 1174 9829
imp 9830 89
imp 9831 89
imp 371 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
+ 127 398
s 9841
+ 9842 1
= 9843 880
imp 9844 89
all 9845
imp 9846 89
= 1457 616
imp 9848 89
all 9849
imp 9850 89
= 1462 400
imp 9851 9852
= 891 393
imp 9854 89
all 9855
imp 9856 89
imp 9857 414
imp 9858 89
imp 9853 9859
imp 9860 89
= 901 393
imp 9862 89
all 9863
imp 9864 89
imp 9865 425
= 1480 661
imp 944 1522
imp 9868 89
imp 9869 89
imp 9867 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9851 9884
imp 9885 89
imp 9866 9886
imp 9887 89
* 1665 503
s 9889
= 7 9890
imp 9891 89
all 9892
imp 9893 89
* 1 9890
+ 9895 5
= 429 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9894 9901
imp 9902 89
imp 9903 770
imp 9904 89
imp 9905 89
imp 1087 9906
imp 9907 89
imp 9908 89
imp 1037 9909
imp 9910 89
imp 9911 89
imp 9888 9912
imp 9913 89
imp 9914 89
imp 9861 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9847 9932
imp 9847 89
imp 9934 191
imp 9935 89
imp 9933 9936
imp 9937 89
imp 9938 1717
imp 9939 89
imp 9940 89
imp 9840 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 9826 9949
all 9950
= 879 400
imp 9952 89
all 9953
imp 9954 89
imp 1041 4162
all 9956
all 9957
imp 9958 1076
imp 9959 89
imp 9960 89
imp 444 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 4194
imp 9970 89
imp 9971 89
imp 1037 9972
imp 9973 89
imp 9974 89
imp 4087 9975
imp 9976 89
imp 9977 89
imp 4023 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9955 9995
imp 9955 89
imp 9997 191
imp 9998 89
imp 9996 9999
imp 10000 89
imp 10001 824
imp 10002 89
imp 10003 89
imp 336 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 876 10012
all 10013
imp 10014 89
imp 872 10015
imp 10016 89
imp 10017 89
imp 371 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
= 1181 503
imp 10027 89
all 10028
imp 10029 89
imp 1328 5000
all 10031
all 10032
imp 10033 1363
imp 10034 89
imp 10035 89
imp 444 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10044 5032
imp 10045 89
imp 10046 89
imp 1324 10047
imp 10048 89
imp 10049 89
imp 4925 10050
imp 10051 89
imp 10052 89
imp 4861 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10030 10070
imp 10030 89
imp 10072 191
imp 10073 89
imp 10071 10074
imp 10075 89
imp 10076 824
imp 10077 89
imp 10078 89
imp 336 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 1178 10087
all 10088
imp 10089 89
imp 1174 10090
imp 10091 89
imp 10092 89
imp 371 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
= 1452 427
imp 10102 89
all 10103
imp 10104 89
imp 1618 3230
all 10106
all 10107
imp 10108 1653
imp 10109 89
imp 10110 89
imp 444 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 8006
imp 10120 89
imp 10121 89
imp 1614 10122
imp 10123 89
imp 10124 89
imp 7988 10125
imp 10126 89
imp 10127 89
imp 7961 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10105 10145
imp 10105 89
imp 10147 191
imp 10148 89
imp 10146 10149
imp 10150 89
imp 10151 1717
imp 10152 89
imp 10153 89
imp 10101 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10026 10162
all 10163
all 10164
imp 1087 4499
imp 10166 89
imp 10167 89
imp 1037 10168
imp 10169 89
imp 10170 89
imp 4392 10171
imp 10172 89
imp 10173 89
imp 4328 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 8055 10191
imp 10192 8099
imp 10193 89
imp 10194 824
imp 10195 89
imp 10196 89
imp 336 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 876 10205
all 10206
imp 10207 89
imp 872 10208
imp 10209 89
imp 10210 89
imp 371 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 1374 5352
imp 10220 89
imp 10221 89
imp 1324 10222
imp 10223 89
imp 10224 89
imp 5304 10225
imp 10226 89
imp 10227 89
imp 5240 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 5225 10245
imp 10246 5382
imp 10247 89
imp 10248 824
imp 10249 89
imp 10250 89
imp 336 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 1178 10259
all 10260
imp 10261 89
imp 1174 10262
imp 10263 89
imp 10264 89
imp 371 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 1664 8214
imp 10274 89
imp 10275 89
imp 1614 10276
imp 10277 89
imp 10278 89
imp 8182 10279
imp 10280 89
imp 10281 89
imp 8155 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 8141 10299
imp 10300 8244
imp 10301 89
imp 10302 1717
imp 10303 89
imp 10304 89
imp 10273 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10219 10313
all 10314
all 10315
all 10316
imp 965 8270
imp 10318 89
imp 10319 89
imp 899 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 884 10337
imp 10338 1135
imp 10339 89
imp 10340 824
imp 10341 89
imp 10342 89
imp 336 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 876 10351
all 10352
imp 10353 89
imp 872 10354
imp 10355 89
imp 10356 89
imp 371 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 1265 5635
imp 10366 89
imp 10367 89
imp 1200 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 1185 10385
imp 10386 1422
imp 10387 89
imp 10388 824
imp 10389 89
imp 10390 89
imp 336 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 1178 10399
all 10400
imp 10401 89
imp 1174 10402
imp 10403 89
imp 10404 89
imp 371 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 1543 8401
imp 10414 89
imp 10415 89
imp 1472 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 1456 10433
imp 10434 1713
imp 10435 89
imp 10436 1717
imp 10437 89
imp 10438 89
imp 10413 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10365 10447
all 10448
all 10449
all 10450
all 10451
= 3099 1095
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 1093 10457
imp 10458 89
imp 10459 770
imp 10460 89
imp 10461 89
imp 1087 10462
imp 10463 89
imp 10464 89
imp 1037 10465
imp 10466 89
imp 10467 89
imp 965 10468
imp 10469 89
imp 10470 89
imp 899 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 884 10488
imp 10489 1135
imp 10490 89
imp 10491 824
imp 10492 89
imp 10493 89
imp 336 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 876 10502
all 10503
imp 10504 89
imp 872 10505
imp 10506 89
imp 10507 89
imp 371 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
= 3724 1382
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 1380 10521
imp 10522 89
imp 10523 770
imp 10524 89
imp 10525 89
imp 1374 10526
imp 10527 89
imp 10528 89
imp 1324 10529
imp 10530 89
imp 10531 89
imp 1265 10532
imp 10533 89
imp 10534 89
imp 1200 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 1185 10552
imp 10553 1422
imp 10554 89
imp 10555 824
imp 10556 89
imp 10557 89
imp 336 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 1178 10566
all 10567
imp 10568 89
imp 1174 10569
imp 10570 89
imp 10571 89
imp 371 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
= 916 1673
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 1671 10585
imp 10586 89
imp 10587 770
imp 10588 89
imp 10589 89
imp 1664 10590
imp 10591 89
imp 10592 89
imp 1614 10593
imp 10594 89
imp 10595 89
imp 1543 10596
imp 10597 89
imp 10598 89
imp 1472 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 1456 10616
imp 10617 1713
imp 10618 89
imp 10619 1717
imp 10620 89
imp 10621 89
imp 10580 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10516 10630
all 10631
all 10632
all 10633
all 10634
all 10635
spec 1735 389 3624
spec 10636 545 10637
spec 10452 240 10638
spec 10317 127 10639
spec 10165 112 10640
spec 9951 17 10641
spec 9812 5 10642
mp 9057 10643 3624
imp 2603 4575
imp 10645 89
imp 10646 89
imp 371 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
+ 389 398
s 10656
+ 10657 1
= 10658 880
imp 10659 89
all 10660
imp 10661 89
= 611 616
imp 10663 89
all 10664
imp 10665 89
+ 427 127
= 10667 400
imp 10666 10668
= 891 604
imp 10670 89
all 10671
imp 10672 89
imp 10673 414
imp 10674 89
imp 10669 10675
imp 10676 89
= 901 604
imp 10678 89
all 10679
imp 10680 89
imp 10681 425
= 617 661
imp 689 579
imp 10684 89
imp 10685 89
imp 944 10686
imp 10687 89
imp 10688 89
imp 10683 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10666 10703
imp 10704 89
imp 10682 10705
imp 10706 89
* 1473 503
s 10708
= 7 10709
imp 10710 89
all 10711
imp 10712 89
* 1 10709
+ 10714 5
= 429 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10713 10720
imp 10721 89
imp 10722 770
imp 10723 89
imp 10724 89
imp 1087 10725
imp 10726 89
imp 10727 89
imp 1037 10728
imp 10729 89
imp 10730 89
imp 10707 10731
imp 10732 89
imp 10733 89
imp 10677 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10662 10751
imp 10662 89
imp 10753 191
imp 10754 89
imp 10752 10755
imp 10756 89
= 127 8
imp 10758 89
imp 10757 10759
imp 10760 89
imp 10761 89
imp 10655 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
s 2330
* 10770 5
s 10771
= 473 10772
imp 10773 89
all 10774
imp 10775 89
* 1 10772
+ 10777 240
= 17 10778
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
imp 10776 10783
imp 10784 89
= 7 750
imp 10786 89
all 10787
imp 10788 89
imp 10789 3930
all 10790
imp 10791 89
imp 10785 10792
imp 10793 89
imp 10794 89
imp 371 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
s 750
* 10804 5
s 10805
= 372 10806
imp 10807 89
all 10808
imp 10809 89
* 1 10806
+ 10811 112
= 17 10812
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
imp 10810 10817
imp 10818 89
= 7 1665
imp 10820 89
all 10821
imp 10822 89
imp 10823 4237
all 10824
imp 10825 89
imp 10819 10826
imp 10827 89
imp 10828 89
imp 371 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 2957 8927
imp 10838 89
imp 10839 89
imp 371 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
+ 398 393
s 10849
+ 10850 1
= 10851 427
imp 10852 89
all 10853
imp 10854 89
= 971 503
imp 10856 89
all 10857
imp 10858 89
+ 604 127
= 10860 616
imp 10859 10861
= 3083 406
imp 10863 89
all 10864
imp 10865 89
imp 10866 414
imp 10867 89
imp 10862 10868
imp 10869 89
= 3092 406
imp 10871 89
all 10872
imp 10873 89
imp 10874 425
= 976 985
imp 1013 579
imp 10877 89
imp 10878 89
imp 3134 10879
imp 10880 89
imp 10881 89
imp 10876 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10859 10896
imp 10897 89
imp 10875 10898
imp 10899 89
* 2351 429
s 10901
= 7 10902
imp 10903 89
all 10904
imp 10905 89
* 1 10902
+ 10907 5
= 661 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 10906 10913
imp 10914 89
imp 10915 770
imp 10916 89
imp 10917 89
imp 3244 10918
imp 10919 89
imp 10920 89
imp 3214 10921
imp 10922 89
imp 10923 89
imp 10900 10924
imp 10925 89
imp 10926 89
imp 10870 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10855 10944
imp 10855 89
imp 10946 191
imp 10947 89
imp 10945 10948
imp 10949 89
imp 10950 1717
imp 10951 89
imp 10952 89
imp 10848 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10837 10961
imp 876 4542
all 10963
imp 10964 89
imp 872 10965
imp 10966 89
imp 10967 89
imp 371 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
+ 112 616
s 10977
+ 10978 1
= 10979 429
imp 10980 89
all 10981
imp 10982 89
= 473 474
imp 10984 89
all 10985
imp 10986 89
imp 10987 609
= 4320 240
imp 10989 89
all 10990
imp 10991 89
+ 908 112
= 10993 398
= 239 4346
imp 10995 89
all 10996
imp 10997 89
+ 4351 127
= 17 10999
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 10998 11004
imp 11005 89
imp 11006 89
imp 4343 11007
imp 11008 89
imp 11009 89
imp 444 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 695
imp 11019 89
imp 11020 89
imp 653 11021
imp 11022 89
imp 11023 89
imp 10994 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 10992 11038
imp 11039 89
imp 10988 11040
imp 11041 89
imp 3103 5320
all 11043
all 11044
imp 11045 3804
imp 11046 89
imp 11047 89
imp 444 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 11056 5352
imp 11057 89
imp 11058 89
imp 11042 11059
imp 11060 89
imp 11061 89
imp 5304 11062
imp 11063 89
imp 11064 89
imp 5240 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 10983 11082
imp 10983 89
imp 11084 191
imp 11085 89
imp 11083 11086
imp 11087 89
imp 11088 824
imp 11089 89
imp 11090 89
imp 336 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 1178 11099
all 11100
imp 11101 89
imp 1174 11102
imp 11103 89
imp 11104 89
imp 371 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
+ 127 880
s 11114
+ 11115 1
= 11116 604
imp 11117 89
all 11118
imp 11119 89
imp 1374 8214
imp 11121 89
imp 11122 89
imp 1324 11123
imp 11124 89
imp 11125 89
imp 8182 11126
imp 11127 89
imp 11128 89
imp 8155 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11120 11146
imp 11120 89
imp 11148 191
imp 11149 89
imp 11147 11150
imp 11151 89
imp 11152 1717
imp 11153 89
imp 11154 89
imp 11113 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 10976 11163
all 11164
imp 1041 5000
all 11166
all 11167
imp 11168 1076
imp 11169 89
imp 11170 89
imp 444 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 5032
imp 11180 89
imp 11181 89
imp 1037 11182
imp 11183 89
imp 11184 89
imp 4925 11185
imp 11186 89
imp 11187 89
imp 4861 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 8264 11205
imp 11206 8294
imp 11207 89
imp 11208 824
imp 11209 89
imp 11210 89
imp 336 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 876 11219
all 11220
imp 11221 89
imp 872 11222
imp 11223 89
imp 11224 89
imp 371 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
* 5 3724
s 11234
+ 11235 1
= 11236 455
imp 11237 89
all 11238
imp 11239 89
+ 460 11234
= 127 11241
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 11240 11246
imp 11247 89
imp 307 11248
imp 1328 11249
all 11250
all 11251
imp 11252 1363
imp 11253 89
imp 11254 89
imp 444 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 11263 5629
imp 11264 89
imp 11265 89
imp 1324 11266
imp 11267 89
imp 11268 89
imp 5611 11269
imp 11270 89
imp 11271 89
imp 5547 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 5532 11289
imp 11290 5659
imp 11291 89
imp 11292 824
imp 11293 89
imp 11294 89
imp 336 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 1178 11303
all 11304
imp 11305 89
imp 1174 11306
imp 11307 89
imp 11308 89
imp 371 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 1618 3855
all 11318
all 11319
imp 11320 1653
imp 11321 89
imp 11322 89
imp 444 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 8395
imp 11332 89
imp 11333 89
imp 1614 11334
imp 11335 89
imp 11336 89
imp 8377 11337
imp 11338 89
imp 11339 89
imp 8350 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 8336 11357
imp 11358 8425
imp 11359 89
imp 11360 1717
imp 11361 89
imp 11362 89
imp 11317 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11233 11371
all 11372
all 11373
= 879 429
imp 11375 89
all 11376
imp 11377 89
imp 5304 8448
imp 11379 89
imp 11380 89
imp 5240 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11378 11398
imp 11378 89
imp 11400 191
imp 11401 89
imp 11399 11402
imp 11403 89
imp 11404 824
imp 11405 89
imp 11406 89
imp 336 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 876 11415
all 11416
imp 11417 89
imp 872 11418
imp 11419 89
imp 11420 89
imp 371 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
= 1181 985
imp 11430 89
all 11431
imp 11432 89
= 399 3099
imp 11434 89
all 11435
imp 11436 89
= 405 908
imp 11437 11438
+ 3099 1
= 11440 398
imp 11441 89
all 11442
imp 11443 89
imp 11444 414
imp 11445 89
imp 11439 11446
imp 11447 89
+ 3732 1
= 11449 398
imp 11450 89
all 11451
imp 11452 89
imp 11453 425
= 428 4031
v n32
= 169 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 469
all 11461
all 11462
s 5248
* 11464 5
s 11465
= 473 11466
imp 11467 89
all 11468
imp 11469 89
* 1 11466
+ 11471 240
= 17 11472
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 11470 11477
imp 11478 89
imp 11479 89
imp 11463 11480
imp 11481 89
imp 11482 89
imp 444 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 11491 582
imp 11492 89
imp 11493 89
imp 11455 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 11437 11508
imp 11509 89
imp 11454 11510
imp 11511 89
imp 11512 5782
imp 11513 89
imp 11514 89
imp 11448 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11433 11532
imp 11433 89
imp 11534 191
imp 11535 89
imp 11533 11536
imp 11537 89
imp 11538 824
imp 11539 89
imp 11540 89
imp 336 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 1178 11549
all 11550
imp 11551 89
imp 1174 11552
imp 11553 89
imp 11554 89
imp 371 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
= 1452 400
imp 11564 89
all 11565
imp 11566 89
= 1457 985
imp 11568 89
all 11569
imp 11570 89
= 1462 661
imp 11571 11572
= 4015 393
imp 11574 89
all 11575
imp 11576 89
imp 11577 414
imp 11578 89
imp 11573 11579
imp 11580 89
= 4024 393
imp 11582 89
all 11583
imp 11584 89
imp 11585 425
= 1480 445
imp 4066 1522
imp 11588 89
imp 11589 89
imp 11587 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11571 11604
imp 11605 89
imp 11586 11606
imp 11607 89
imp 11608 8531
imp 11609 89
imp 11610 89
imp 11581 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11567 11628
imp 11567 89
imp 11630 191
imp 11631 89
imp 11629 11632
imp 11633 89
imp 11634 1717
imp 11635 89
imp 11636 89
imp 11563 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11429 11645
all 11646
all 11647
all 11648
imp 1087 5629
imp 11650 89
imp 11651 89
imp 1037 11652
imp 11653 89
imp 11654 89
imp 965 11655
imp 11656 89
imp 11657 89
imp 899 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 884 11675
imp 11676 1135
imp 11677 89
imp 11678 824
imp 11679 89
imp 11680 89
imp 336 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 876 11689
all 11690
imp 11691 89
imp 872 11692
imp 11693 89
imp 11694 89
imp 371 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
* 750 3724
s 11704
= 7 11705
imp 11706 89
all 11707
imp 11708 89
* 1 11705
+ 11710 5
= 4031 11711
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 11709 11716
imp 11717 89
imp 11718 770
imp 11719 89
imp 11720 89
imp 1374 11721
imp 11722 89
imp 11723 89
imp 1324 11724
imp 11725 89
imp 11726 89
imp 1265 11727
imp 11728 89
imp 11729 89
imp 1200 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 1185 11747
imp 11748 1422
imp 11749 89
imp 11750 824
imp 11751 89
imp 11752 89
imp 336 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 1178 11761
all 11762
imp 11763 89
imp 1174 11764
imp 11765 89
imp 11766 89
imp 371 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
* 1665 916
s 11776
= 7 11777
imp 11778 89
all 11779
imp 11780 89
* 1 11777
+ 11782 5
= 445 11783
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
imp 11781 11788
imp 11789 89
imp 11790 770
imp 11791 89
imp 11792 89
imp 1664 11793
imp 11794 89
imp 11795 89
imp 1614 11796
imp 11797 89
imp 11798 89
imp 1543 11799
imp 11800 89
imp 11801 89
imp 1472 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 1456 11819
imp 11820 1713
imp 11821 89
imp 11822 1717
imp 11823 89
imp 11824 89
imp 11775 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11703 11833
all 11834
all 11835
all 11836
all 11837
= 3724 1095
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 1093 11843
imp 11844 89
imp 11845 770
imp 11846 89
imp 11847 89
imp 1087 11848
imp 11849 89
imp 11850 89
imp 1037 11851
imp 11852 89
imp 11853 89
imp 965 11854
imp 11855 89
imp 11856 89
imp 899 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 884 11874
imp 11875 1135
imp 11876 89
imp 11877 824
imp 11878 89
imp 11879 89
imp 336 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 876 11888
all 11889
imp 11890 89
imp 872 11891
imp 11892 89
imp 11893 89
imp 371 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
= 4336 1382
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
imp 1380 11907
imp 11908 89
imp 11909 770
imp 11910 89
imp 11911 89
imp 1374 11912
imp 11913 89
imp 11914 89
imp 1324 11915
imp 11916 89
imp 11917 89
imp 1265 11918
imp 11919 89
imp 11920 89
imp 1200 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 1185 11938
imp 11939 1422
imp 11940 89
imp 11941 824
imp 11942 89
imp 11943 89
imp 336 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 1178 11952
all 11953
imp 11954 89
imp 1174 11955
imp 11956 89
imp 11957 89
imp 371 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
= 908 1673
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
imp 1671 11971
imp 11972 89
imp 11973 770
imp 11974 89
imp 11975 89
imp 1664 11976
imp 11977 89
imp 11978 89
imp 1614 11979
imp 11980 89
imp 11981 89
imp 1543 11982
imp 11983 89
imp 11984 89
imp 1472 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 1456 12002
imp 12003 1713
imp 12004 89
imp 12005 1717
imp 12006 89
imp 12007 89
imp 11966 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 11902 12016
all 12017
all 12018
all 12019
all 12020
all 12021
spec 1735 393 3624
spec 12022 398 12023
spec 11838 389 12024
spec 11649 545 12025
spec 11374 240 12026
spec 11165 127 12027
spec 10962 17 12028
mp 10803 12029 3624
= 127 112
= 240 127
= 2816 1
= 1 240
refl 127
law 12035
subst 12034 127 8 3624 12036
= 6871 18
= 1 127
= 3673 2433
imp 12040 89
all 12041
imp 12042 89
+ 2438 545
= 17 12044
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 12043 12049
imp 12050 89
imp 12051 4575
imp 12052 89
imp 12053 89
imp 371 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
= 2331 2566
imp 12063 89
all 12064
imp 12065 89
+ 2571 389
= 17 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 12066 12072
imp 12073 89
imp 12074 8927
imp 12075 89
imp 12076 89
imp 371 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 8938 8824
imp 12085 12086
= 7 604
imp 12088 89
all 12089
imp 12090 89
imp 12091 11099
all 12092
imp 12093 89
imp 3484 12094
imp 12095 89
imp 12096 89
imp 371 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
= 372 628
imp 12106 89
all 12107
imp 12108 89
+ 633 112
= 17 12110
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
imp 12109 12115
imp 12116 89
imp 12117 12094
imp 12118 89
imp 12119 89
imp 371 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 104
imp 12105 12129
all 12130
spec 12131 112 3624
spec 12087 5 12132
mp 12062 12133 3624
mp 10655 12134 3624
refl 112
law 12136
subst 12039 112 5 12135 12137
= 25 18
= 1 112
= 389 768
imp 12141 89
imp 10722 12142
imp 12143 89
imp 12144 89
imp 1087 12145
imp 12146 89
imp 12147 89
imp 1037 12148
imp 12149 89
imp 12150 89
imp 10707 12151
imp 12152 89
imp 12153 89
imp 10677 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 10662 12171
imp 10753 609
imp 12173 89
imp 12172 12174
imp 12175 89
= 398 768
imp 12177 89
imp 10915 12178
imp 12179 89
imp 12180 89
imp 3244 12181
imp 12182 89
imp 12183 89
imp 3214 12184
imp 12185 89
imp 12186 89
imp 10900 12187
imp 12188 89
imp 12189 89
imp 10870 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 10855 12207
imp 10946 425
imp 12209 89
imp 12208 12210
imp 12211 89
imp 10950 3978
imp 12212 12213
+ 393 880
s 12215
+ 12216 1
= 12217 604
imp 12218 89
all 12219
imp 12220 89
= 409 429
imp 12222 89
all 12223
imp 12224 89
+ 406 127
= 12226 503
imp 12225 12227
= 1192 400
imp 12229 89
all 12230
imp 12231 89
imp 12232 414
imp 12233 89
imp 12228 12234
imp 12235 89
= 1202 400
imp 12237 89
all 12238
imp 12239 89
imp 12240 425
= 3165 474
imp 3190 579
imp 12243 89
imp 12244 89
imp 1244 12245
imp 12246 89
imp 12247 89
imp 12242 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 12225 12262
imp 12263 89
imp 12241 12264
imp 12265 89
* 419 661
s 12267
= 7 12268
imp 12269 89
all 12270
imp 12271 89
* 1 12268
+ 12273 5
= 985 12274
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 12272 12279
imp 12280 89
imp 12281 2986
imp 12282 89
imp 12283 89
imp 1374 12284
imp 12285 89
imp 12286 89
imp 1324 12287
imp 12288 89
imp 12289 89
imp 12266 12290
imp 12291 89
imp 12292 89
imp 12236 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
all 12308
imp 12309 89
imp 12221 12310
imp 12221 89
imp 12312 2549
imp 12313 89
imp 12311 12314
imp 12315 89
imp 12281 770
imp 12317 89
imp 12318 89
imp 1374 12319
imp 12320 89
imp 12321 89
imp 1324 12322
imp 12323 89
imp 12324 89
imp 12266 12325
imp 12326 89
imp 12327 89
imp 12236 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 12221 12345
imp 12312 191
imp 12347 89
imp 12346 12348
imp 12349 89
imp 12350 104
imp 12316 12351
all 12352
+ 880 112
s 12354
+ 12355 1
= 12356 406
imp 12357 89
all 12358
imp 12359 89
= 891 661
imp 12361 89
all 12362
imp 12363 89
+ 400 127
= 12365 429
imp 12364 12366
= 3708 616
imp 12368 89
all 12369
imp 12370 89
imp 12371 414
imp 12372 89
imp 12367 12373
imp 12374 89
= 3717 616
imp 12376 89
all 12377
imp 12378 89
imp 12379 425
= 1275 916
imp 1300 579
imp 12382 89
imp 12383 89
imp 3759 12384
imp 12385 89
imp 12386 89
imp 12381 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12364 12401
imp 12402 89
imp 12380 12403
imp 12404 89
imp 2560 3855
all 12406
all 12407
imp 12408 2958
imp 12409 89
imp 12410 89
imp 444 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
* 900 985
s 12420
= 7 12421
imp 12422 89
all 12423
imp 12424 89
* 1 12421
+ 12426 5
= 474 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 12425 12432
imp 12433 89
imp 12434 2986
imp 12435 89
imp 12436 89
imp 12419 12437
imp 12438 89
imp 12439 89
imp 2926 12440
imp 12441 89
imp 12442 89
imp 12405 12443
imp 12444 89
imp 12445 89
imp 12375 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
all 12461
imp 12462 89
imp 12360 12463
imp 12360 89
imp 12465 2549
imp 12466 89
imp 12464 12467
imp 12468 89
imp 12434 770
imp 12470 89
imp 12471 89
imp 12419 12472
imp 12473 89
imp 12474 89
imp 2926 12475
imp 12476 89
imp 12477 89
imp 12405 12478
imp 12479 89
imp 12480 89
imp 12375 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12360 12498
imp 12465 191
imp 12500 89
imp 12499 12501
imp 12502 89
imp 12503 104
imp 12469 12504
all 12505
all 12506
= 2818 400
imp 12508 89
all 12509
imp 12510 89
imp 2560 4162
all 12512
all 12513
imp 12514 2958
imp 12515 89
imp 12516 89
imp 444 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 8522 2986
imp 12526 89
imp 12527 89
imp 12525 12528
imp 12529 89
imp 12530 89
imp 2926 12531
imp 12532 89
imp 12533 89
imp 11608 12534
imp 12535 89
imp 12536 89
imp 11581 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 12511 12554
imp 12511 89
imp 12556 2549
imp 12557 89
imp 12555 12558
imp 12559 89
imp 12525 8525
imp 12561 89
imp 12562 89
imp 2926 12563
imp 12564 89
imp 12565 89
imp 11608 12566
imp 12567 89
imp 12568 89
imp 11581 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
imp 12511 12586
imp 12556 191
imp 12588 89
imp 12587 12589
imp 12590 89
imp 12591 104
imp 12560 12592
all 12593
all 12594
all 12595
= 2818 616
imp 12597 89
all 12598
imp 12599 89
= 1457 474
imp 12601 89
all 12602
imp 12603 89
= 1462 985
imp 12604 12605
= 4320 393
imp 12607 89
all 12608
imp 12609 89
imp 12610 414
imp 12611 89
imp 12606 12612
imp 12613 89
= 4329 393
imp 12615 89
all 12616
imp 12617 89
imp 12618 425
= 1480 908
imp 4371 1522
imp 12621 89
imp 12622 89
imp 12620 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12604 12637
imp 12638 89
imp 12619 12639
imp 12640 89
imp 11790 2986
imp 12642 89
imp 12643 89
imp 2969 12644
imp 12645 89
imp 12646 89
imp 2926 12647
imp 12648 89
imp 12649 89
imp 12641 12650
imp 12651 89
imp 12652 89
imp 12614 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12600 12670
imp 12600 89
imp 12672 2549
imp 12673 89
imp 12671 12674
imp 12675 89
imp 2969 11793
imp 12677 89
imp 12678 89
imp 2926 12679
imp 12680 89
imp 12681 89
imp 12641 12682
imp 12683 89
imp 12684 89
imp 12614 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
all 12700
imp 12701 89
imp 12600 12702
imp 12672 191
imp 12704 89
imp 12703 12705
imp 12706 89
imp 12707 104
imp 12676 12708
all 12709
all 12710
all 12711
all 12712
* 1665 445
s 12714
= 7 12715
imp 12716 89
all 12717
imp 12718 89
* 1 12715
+ 12720 5
= 908 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 12719 12726
imp 12727 89
imp 12728 2986
imp 12729 89
imp 12730 89
imp 2969 12731
imp 12732 89
imp 12733 89
imp 2926 12734
imp 12735 89
imp 12736 89
imp 2892 12737
imp 12738 89
imp 12739 89
imp 2837 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 2822 12757
imp 12758 3019
imp 12759 89
imp 12728 770
imp 12761 89
imp 12762 89
imp 2969 12763
imp 12764 89
imp 12765 89
imp 2926 12766
imp 12767 89
imp 12768 89
imp 2892 12769
imp 12770 89
imp 12771 89
imp 2837 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 2822 12789
imp 12790 3053
imp 12791 89
imp 12792 104
imp 12760 12793
all 12794
all 12795
all 12796
all 12797
all 12798
= 3099 2977
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 2975 12804
imp 12805 89
imp 12806 2986
imp 12807 89
imp 12808 89
imp 2969 12809
imp 12810 89
imp 12811 89
imp 2926 12812
imp 12813 89
imp 12814 89
imp 2892 12815
imp 12816 89
imp 12817 89
imp 2837 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 2822 12835
imp 12836 3019
imp 12837 89
imp 12806 770
imp 12839 89
imp 12840 89
imp 2969 12841
imp 12842 89
imp 12843 89
imp 2926 12844
imp 12845 89
imp 12846 89
imp 2892 12847
imp 12848 89
imp 12849 89
imp 2837 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 2822 12867
imp 12868 3053
imp 12869 89
imp 12870 104
imp 12838 12871
all 12872
all 12873
all 12874
all 12875
all 12876
all 12877
spec 3064 427 3624
spec 12878 880 12879
spec 12799 393 12880
spec 12713 398 12881
spec 12596 545 12882
spec 12507 389 12883
spec 12353 17 12884
spec 12214 1 12885
mp 12176 12886 3624
mp 10757 12887 3624
refl 17
law 12889
subst 12140 17 1 12888 12890
refl 8
law 12892
subst 12139 1 17 12891 12893
subst 12038 5 112 12138 12894
subst 12033 8 127 12037 12895
subst 6799 3341 127 12896 3624
intro 12897
mp 10758 3624 3624
intro 12899
intro 12900
mp 10760 3624 12901
intro 12902
dne 12903
mp 10758 12898 12904
intro 12905
mp 10757 3624 3624
intro 12907
intro 12908
mp 10760 3624 12909
intro 12910
dne 12911
mp 10757 12906 12912
intro 12913
mp 10761 3624 3624
intro 12915
intro 12916
mp 10763 3624 12917
intro 12918
dne 12919
mp 10761 12914 12920
intro 12921
mp 10655 3624 3624
intro 12923
intro 12924
mp 10763 3624 12925
intro 12926
dne 12927
mp 10655 12922 12928
intro 12929
mp 10764 12930 3624
mp 12032 3624 12931
intro 12932
gen 12933
mp 10766 3624 12934
intro 12935
dne 12936
mp 12031 3624 12937
intro 12938
gen 12939
mp 10769 12030 12940
intro 12941
dne 12942
intro 12943
mp 9644 3624 8965
intro 12945
dne 12946
mp 7645 12944 12947
intro 12948
mp 9643 3624 3624
intro 12950
intro 12951
mp 9644 3624 12952
intro 12953
dne 12954
mp 9643 12949 12955
intro 12956
mp 9645 3624 3624
intro 12958
intro 12959
mp 9647 3624 12960
intro 12961
dne 12962
mp 9645 12957 12963
intro 12964
mp 7066 3624 3624
intro 12966
intro 12967
mp 9647 3624 12968
intro 12969
dne 12970
mp 7066 12965 12971
intro 12972
mp 9648 12973 3624
mp 8823 3624 12974
intro 12975
gen 12976
mp 9650 3624 12977
intro 12978
dne 12979
mp 37 3624 12980
intro 12981
gen 12982
mp 9653 10644 12983
intro 12984
dne 12985
intro 12986
intro 12987
gen 12988
gen 12989
intro 12990
gen 12991
mp 9086 9427 12992
gen 12993
gen 12994
gen 12995
gen 12996
gen 12997
mp 3340 9023 12998
intro 12999
mp 3052 3624 3624
intro 13001
intro 13002
mp 3054 3624 13003
intro 13004
dne 13005
mp 3017 13006 3624
subst 8950 1 0 13007 8957
mp 3018 3624 3624
intro 13009
intro 13010
mp 3020 3624 13011
intro 13012
dne 13013
mp 3017 13014 3624
subst 7041 0 1 13008 13015
mp 104 3624 13016
intro 13017
mp 3016 3624 3624
intro 13019
intro 13020
mp 3020 3624 13021
intro 13022
dne 13023
mp 2822 13024 3624
= 545 240
= 409 503
imp 13027 89
all 13028
imp 13029 89
= 12226 616
imp 13030 13031
= 3083 400
imp 13033 89
all 13034
imp 13035 89
imp 13036 414
imp 13037 89
imp 13032 13038
imp 13039 89
= 3092 400
imp 13041 89
all 13042
imp 13043 89
imp 13044 425
= 3165 985
imp 3134 12245
imp 13047 89
imp 13048 89
imp 13046 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13030 13063
imp 13064 89
imp 13045 13065
imp 13066 89
imp 1041 3230
all 13068
all 13069
imp 13070 1076
imp 13071 89
imp 13072 89
imp 444 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
* 419 429
s 13082
= 7 13083
imp 13084 89
all 13085
imp 13086 89
* 1 13083
+ 13088 5
= 661 13089
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 13087 13094
imp 13095 89
= 880 768
imp 13097 89
imp 13096 13098
imp 13099 89
imp 13100 89
imp 13081 13101
imp 13102 89
imp 13103 89
imp 1037 13104
imp 13105 89
imp 13106 89
imp 13067 13107
imp 13108 89
imp 13109 89
imp 13040 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
+ 7726 1
= 13127 427
imp 13128 89
all 13129
imp 13130 89
imp 13126 89
imp 13131 13132
imp 13131 89
= 240 0
imp 13134 13135
imp 13136 89
imp 13133 13137
mp 13133 3624 3624
intro 13139
intro 13140
mp 13138 3624 13141
intro 13142
dne 13143
mp 13131 13144 3624
= 389 545
= 398 389
= 393 398
= 880 393
= 427 880
= 604 1
* 398 389
* 13152 545
* 13153 240
* 393 398
* 13155 389
* 13156 545
= 13157 1
= 1 427
refl 880
law 13160
subst 13159 880 768 3624 13161
* 1 398
* 13163 389
* 13164 545
* 127 112
* 13166 17
* 13167 5
= 13165 13168
= 1 393
= 398 0
imp 13044 13171
* 59 604
= 13173 17
imp 13174 89
imp 573 13175
imp 13176 89
imp 13177 89
imp 3190 13178
imp 13179 89
imp 13180 89
imp 3134 13181
imp 13182 89
imp 13183 89
imp 13046 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 13030 13198
imp 13199 89
imp 13172 13200
imp 13201 89
= 1202 616
imp 13203 89
all 13204
imp 13205 89
= 393 0
imp 13206 13207
= 891 429
imp 13209 89
all 13210
imp 13211 89
= 1275 474
* 59 406
= 13214 17
imp 13215 89
imp 573 13216
imp 13217 89
imp 13218 89
imp 1300 13219
imp 13220 89
imp 13221 89
imp 1244 13222
imp 13223 89
imp 13224 89
imp 13213 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13212 13239
imp 13240 89
imp 13208 13241
imp 13242 89
imp 13206 191
imp 1300 2515
imp 13245 89
imp 13246 89
imp 1244 13247
imp 13248 89
imp 13249 89
imp 13213 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13212 13264
imp 13265 89
imp 13244 13266
imp 13267 89
= 393 1
imp 13268 13269
imp 13243 13270
= 3717 503
imp 13272 89
all 13273
imp 13274 89
imp 13275 2549
= 3083 661
imp 13277 89
all 13278
imp 13279 89
= 3790 916
imp 3815 2621
imp 13282 89
imp 13283 89
imp 3759 13284
imp 13285 89
imp 13286 89
imp 13281 13287
imp 13288 89
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13280 13301
imp 13302 89
imp 13276 13303
imp 13304 89
imp 13275 191
imp 3815 2515
imp 13307 89
imp 13308 89
imp 3759 13309
imp 13310 89
imp 13311 89
imp 13281 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
imp 13280 13326
imp 13327 89
imp 13306 13328
imp 13329 89
imp 13330 104
imp 13305 13331
all 13332
= 4024 112
imp 13334 89
all 13335
imp 13336 89
imp 13337 2549
= 113 985
imp 13339 89
all 13340
imp 13341 89
= 2555 445
imp 4066 2624
imp 13344 89
imp 13345 89
imp 13343 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13342 13360
imp 13361 89
imp 13338 13362
imp 13363 89
imp 13337 191
imp 4066 2649
imp 13366 89
imp 13367 89
imp 13343 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13342 13382
imp 13383 89
imp 13365 13384
imp 13385 89
imp 13386 104
imp 13364 13387
all 13388
all 13389
spec 2675 616 3624
spec 13390 406 13391
spec 13333 398 13392
spec 13271 112 13393
mp 13202 13394 3624
mp 13067 13395 3624
refl 398
law 13397
subst 13170 398 112 13396 13398
* 127 1
* 13400 389
* 13401 545
= 13402 13168
= 1 398
+ 2564 1
= 13405 406
imp 13406 89
all 13407
imp 13408 89
imp 13409 609
= 976 406
= 473 1565
imp 13412 89
all 13413
imp 13414 89
+ 1570 240
= 17 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 13415 13421
imp 13422 89
imp 13423 89
imp 1562 13424
imp 13425 89
imp 13426 89
imp 444 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 1016
imp 13436 89
imp 13437 89
imp 13411 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
imp 9445 13452
imp 13453 89
imp 13410 13454
imp 13455 89
= 389 0
imp 13409 13457
* 59 427
= 13459 17
imp 13460 89
imp 573 13461
imp 13462 89
imp 13463 89
imp 1013 13464
imp 13465 89
imp 13466 89
imp 13435 13467
imp 13468 89
imp 13469 89
imp 13411 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
imp 9445 13484
imp 13485 89
imp 13458 13486
imp 13487 89
= 2838 400
imp 13489 89
all 13490
imp 13491 89
imp 13492 13171
= 3165 400
imp 2871 13181
imp 13495 89
imp 13496 89
imp 13494 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 9716 13511
imp 13512 89
imp 13493 13513
imp 13514 89
imp 13492 191
imp 3190 2515
imp 13517 89
imp 13518 89
imp 2871 13519
imp 13520 89
imp 13521 89
imp 13494 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 9716 13536
imp 13537 89
imp 13516 13538
imp 13539 89
= 398 1
imp 13540 13541
imp 13515 13542
= 1474 616
imp 13544 89
all 13545
imp 13546 89
imp 13547 2549
= 1275 616
imp 1300 2621
imp 13550 89
imp 13551 89
imp 1505 13552
imp 13553 89
imp 13554 89
imp 13549 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 10673 13569
imp 13570 89
imp 13548 13571
imp 13572 89
imp 13547 191
imp 1505 13247
imp 13575 89
imp 13576 89
imp 13549 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 10673 13591
imp 13592 89
imp 13574 13593
imp 13594 89
imp 13595 104
imp 13573 13596
all 13597
= 9450 112
imp 13599 89
all 13600
imp 13601 89
imp 13602 2549
= 113 406
imp 13604 89
all 13605
imp 13606 89
= 2555 503
imp 9480 2624
imp 13609 89
imp 13610 89
imp 13608 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13607 13625
imp 13626 89
imp 13603 13627
imp 13628 89
imp 13602 191
imp 9480 2649
imp 13631 89
imp 13632 89
imp 13608 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 13607 13647
imp 13648 89
imp 13630 13649
imp 13650 89
imp 13651 104
imp 13629 13652
all 13653
all 13654
spec 2675 393 3624
spec 13655 604 13656
spec 13598 389 13657
spec 13543 17 13658
mp 13488 13659 3624
= 7 400
imp 13661 89
all 13662
imp 13663 89
imp 13664 425
= 409 5
imp 13666 89
all 13667
imp 13668 89
= 3165 127
= 169 393
imp 13671 89
all 13672
imp 13673 89
imp 13674 469
all 13675
all 13676
= 473 3946
imp 13678 89
all 13679
imp 13680 89
+ 3951 240
= 17 13682
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 13681 13687
imp 13688 89
imp 13689 89
imp 13677 13690
imp 13691 89
imp 13692 89
imp 444 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 13701 12245
imp 13702 89
imp 13703 89
imp 13670 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13669 13718
imp 13719 89
imp 13665 13720
imp 13721 89
= 1 880
+ 406 393
= 13724 616
imp 13030 13725
imp 13036 13207
imp 13727 89
imp 13726 13728
imp 13729 89
= 4621 503
imp 13212 13731
= 1192 616
imp 13733 89
all 13734
imp 13735 89
= 880 0
imp 13736 13737
imp 13738 89
imp 13732 13739
imp 13740 89
imp 13212 13027
imp 13736 191
imp 13743 89
imp 13742 13744
imp 13745 89
= 880 1
imp 13746 13747
imp 13741 13748
+ 616 5
= 13750 429
imp 13280 13751
= 3708 503
imp 13753 89
all 13754
imp 13755 89
imp 13756 2549
imp 13757 89
imp 13752 13758
imp 13759 89
imp 13280 13209
imp 13756 191
imp 13762 89
imp 13761 13763
imp 13764 89
imp 13765 104
imp 13760 13766
all 13767
= 18 661
imp 13342 13769
= 4015 112
imp 13771 89
all 13772
imp 13773 89
imp 13774 2549
imp 13775 89
imp 13770 13776
imp 13777 89
= 25 661
imp 13342 13779
imp 13774 191
imp 13781 89
imp 13780 13782
imp 13783 89
imp 13784 104
imp 13778 13785
all 13786
all 13787
spec 2692 616 3624
spec 13788 406 13789
spec 13768 393 13790
spec 13749 127 13791
mp 13730 13792 3624
mp 13040 13793 3624
refl 393
law 13795
subst 13723 393 127 13794 13796
subst 13722 127 393 13797 3624
mp 13456 13660 13798
refl 389
law 13800
subst 13404 389 17 13799 13801
* 13166 1
* 13803 545
= 13804 13168
= 1 389
+ 1665 1
= 13807 1062
imp 13808 89
all 13809
imp 13810 89
+ 1067 393
= 17 13812
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
imp 13811 13817
imp 13818 89
imp 13819 89
imp 13070 13820
imp 13821 89
imp 13822 89
imp 444 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 1559 1344
all 13832
all 13833
= 13405 1565
imp 13835 89
all 13836
imp 13837 89
+ 1570 880
= 17 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
imp 13838 13844
imp 13845 89
imp 13846 89
imp 13834 13847
imp 13848 89
imp 13849 89
imp 444 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
= 372 1565
imp 13859 89
all 13860
imp 13861 89
+ 1570 112
= 17 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13862 13868
imp 13869 89
imp 13870 89
imp 13834 13871
imp 13872 89
imp 13873 89
imp 444 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
= 389 1
imp 13882 13883
imp 13858 13884
imp 1328 3855
all 13886
all 13887
imp 13888 1363
imp 13889 89
imp 13890 89
imp 444 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
= 372 1349
imp 13900 89
all 13901
imp 13902 89
+ 1354 112
= 17 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13903 13909
imp 13910 89
imp 13911 89
imp 13888 13912
imp 13913 89
imp 13914 89
imp 444 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 13923 104
imp 13899 13924
all 13925
imp 2256 4162
all 13927
all 13928
imp 13929 2313
imp 13930 89
imp 13931 89
imp 444 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13929 2275
imp 13941 89
imp 13942 89
imp 444 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 13951 104
imp 13940 13952
all 13953
all 13954
spec 2814 400 3624
spec 13955 604 13956
spec 13926 545 13957
spec 13885 5 13958
mp 13831 13959 3624
mp 13081 13960 3624
refl 545
law 13962
subst 13806 545 5 13961 13963
* 13167 1
= 13965 13168
= 1 545
= 3673 13083
imp 13968 89
all 13969
imp 13970 89
+ 13088 545
= 661 13972
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 13971 13977
imp 13978 89
* 900 661
s 13980
= 2331 13981
imp 13982 89
all 13983
imp 13984 89
* 1 13981
+ 13986 389
= 985 13987
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 13985 13992
imp 13993 89
= 7 13981
imp 13995 89
all 13996
imp 13997 89
+ 13986 5
= 985 13999
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
imp 13998 14004
imp 14005 89
imp 14006 6799
imp 13994 14007
* 1563 985
s 14009
= 169 14010
imp 14011 89
all 14012
imp 14013 89
* 1 14010
+ 14015 17
= 474 14016
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
imp 14014 14021
imp 14022 89
= 7 14010
imp 14024 89
all 14025
imp 14026 89
+ 14015 5
= 474 14028
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
imp 14027 14033
imp 14034 89
imp 14035 104
imp 14023 14036
all 14037
* 261 474
s 14039
= 169 14040
imp 14041 89
all 14042
imp 14043 89
* 1 14040
+ 14045 17
= 916 14046
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 14044 14051
imp 14052 89
= 7 14040
imp 14054 89
all 14055
imp 14056 89
+ 14045 5
= 916 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 14057 14063
imp 14064 89
imp 14065 104
imp 14053 14066
all 14067
all 14068
= 445 329
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 327 14074
imp 14075 89
= 445 341
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 340 14081
imp 14082 89
imp 14083 104
imp 14076 14084
all 14085
all 14086
all 14087
spec 354 429 3624
spec 14088 503 14089
spec 14069 406 14090
spec 14038 240 14091
spec 14008 1 14092
mp 13979 14093 3624
mp 13096 14094 3624
refl 240
law 14096
subst 13967 240 1 14095 14097
refl 768
law 14099
subst 13966 1 240 14098 14100
subst 13805 5 545 13964 14101
subst 13403 17 389 13802 14102
subst 13169 112 398 13399 14103
subst 13158 768 880 13162 14104
subst 13151 13154 880 14105 3624
intro 14106
mp 13097 3624 3624
intro 14108
intro 14109
mp 13099 3624 14110
intro 14111
dne 14112
mp 13097 14107 14113
intro 14114
mp 13096 3624 3624
intro 14116
intro 14117
mp 13099 3624 14118
intro 14119
dne 14120
mp 13096 14115 14121
intro 14122
mp 13100 3624 3624
intro 14124
intro 14125
mp 13102 3624 14126
intro 14127
dne 14128
mp 13100 14123 14129
intro 14130
mp 13081 3624 3624
intro 14132
intro 14133
mp 13102 3624 14134
intro 14135
dne 14136
mp 13081 14131 14137
intro 14138
mp 13103 3624 3624
intro 14140
intro 14141
mp 13105 3624 14142
intro 14143
dne 14144
mp 13103 14139 14145
intro 14146
mp 1037 3624 3624
intro 14148
intro 14149
mp 13105 3624 14150
intro 14151
dne 14152
mp 1037 14147 14153
intro 14154
mp 13106 3624 3624
intro 14156
intro 14157
mp 13108 3624 14158
intro 14159
dne 14160
mp 13106 14155 14161
intro 14162
mp 13067 3624 3624
intro 14164
intro 14165
mp 13108 3624 14166
intro 14167
dne 14168
mp 13067 14163 14169
intro 14170
mp 13109 3624 3624
intro 14172
intro 14173
mp 13111 3624 14174
intro 14175
dne 14176
mp 13109 14171 14177
intro 14178
mp 13040 3624 3624
intro 14180
intro 14181
mp 13111 3624 14182
intro 14183
dne 14184
mp 13040 14179 14185
intro 14186
mp 13112 14187 3624
mp 13150 3624 14188
intro 14189
gen 14190
mp 13114 3624 14191
intro 14192
dne 14193
mp 13149 3624 14194
intro 14195
gen 14196
mp 13117 3624 14197
intro 14198
dne 14199
mp 13148 3624 14200
intro 14201
gen 14202
mp 13120 3624 14203
intro 14204
dne 14205
mp 13147 3624 14206
intro 14207
gen 14208
mp 13123 3624 14209
intro 14210
dne 14211
mp 13146 3624 14212
intro 14213
gen 14214
mp 13126 13145 14215
intro 14216
dne 14217
intro 14218
mp 2985 3624 3624
intro 14220
intro 14221
mp 2987 3624 14222
intro 14223
dne 14224
mp 2985 14219 14225
intro 14226
mp 2984 3624 3624
intro 14228
intro 14229
mp 2987 3624 14230
intro 14231
dne 14232
mp 2984 14227 14233
intro 14234
mp 2988 3624 3624
intro 14236
intro 14237
mp 2990 3624 14238
intro 14239
dne 14240
mp 2988 14235 14241
intro 14242
mp 2969 3624 3624
intro 14244
intro 14245
mp 2990 3624 14246
intro 14247
dne 14248
mp 2969 14243 14249
intro 14250
mp 2991 3624 3624
intro 14252
intro 14253
mp 2993 3624 14254
intro 14255
dne 14256
mp 2991 14251 14257
intro 14258
mp 2926 3624 3624
intro 14260
intro 14261
mp 2993 3624 14262
intro 14263
dne 14264
mp 2926 14259 14265
intro 14266
mp 2994 3624 3624
intro 14268
intro 14269
mp 2996 3624 14270
intro 14271
dne 14272
mp 2994 14267 14273
intro 14274
mp 2892 3624 3624
intro 14276
intro 14277
mp 2996 3624 14278
intro 14279
dne 14280
mp 2892 14275 14281
intro 14282
mp 2997 3624 3624
intro 14284
intro 14285
mp 2999 3624 14286
intro 14287
dne 14288
mp 2997 14283 14289
intro 14290
mp 2837 3624 3624
intro 14292
intro 14293
mp 2999 3624 14294
intro 14295
dne 14296
mp 2837 14291 14297
intro 14298
mp 3000 14299 3624
mp 13026 3624 14300
intro 14301
gen 14302
mp 3002 3624 14303
intro 14304
dne 14305
mp 12032 3624 14306
intro 14307
gen 14308
mp 3005 3624 14309
intro 14310
dne 14311
mp 12031 3624 14312
intro 14313
gen 14314
mp 3008 3624 14315
intro 14316
dne 14317
mp 8823 3624 14318
intro 14319
gen 14320
mp 3011 3624 14321
intro 14322
dne 14323
mp 37 3624 14324
intro 14325
gen 14326
mp 3014 13025 14327
intro 14328
dne 14329
mp 104 3624 14330
intro 14331
mp 3017 13018 14332
intro 14333
dne 14334
intro 14335
intro 14336
gen 14337
gen 14338
gen 14339
gen 14340
gen 14341
gen 14342
gen 14343
gen 14344
mp 3065 13000 14345
intro 14346
= 169 2330
imp 14348 89
all 14349
imp 14350 89
imp 14351 2772
all 14352
all 14353
imp 9039 89
imp 14354 14355
imp 14356 89
imp 14357 89
imp 444 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 9069 89
imp 14354 14367
imp 14368 89
imp 14369 89
imp 444 14370
imp 14371 89
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
all 14376
imp 14377 89
imp 14378 104
imp 14366 14379
all 14380
all 14381
imp 2813 14382
all 14383
imp 1744 2742
all 14385
all 14386
imp 9098 89
imp 14387 14388
imp 14389 89
imp 14390 89
imp 444 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 14387 2226
imp 14400 89
imp 14401 89
imp 444 14402
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14410 104
imp 14399 14411
all 14412
all 14413
ind 2813
imp 1744 2772
all 14416
all 14417
imp 14418 2226
imp 14419 89
imp 14420 89
imp 444 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
all 14427
imp 14428 89
imp 14429 2238
spec 2725 17 3624
spec 14430 1 14431
mp 14410 14432 3624
subst 8950 1 51 14433 8957
spec 14430 5 14431
mp 14399 14435 3624
subst 7041 51 1 14434 14436
intro 14437
intro 14438
gen 14439
gen 14440
mp 14414 14415 14441
* 5 393
s 14443
+ 14444 1
= 14445 455
imp 14446 89
all 14447
imp 14448 89
+ 460 14443
= 127 14450
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
imp 14449 14455
imp 14456 89
imp 307 14457
imp 541 14458
all 14459
all 14460
imp 14461 562
imp 14462 89
imp 14463 89
imp 444 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
* 1 127
= 17 14473
imp 14474 89
imp 14472 14475
imp 14476 89
imp 14477 89
all 14478
= 169 750
imp 14480 89
all 14481
imp 14482 89
imp 14483 14458
all 14484
all 14485
imp 9669 89
imp 14486 14487
imp 14488 89
imp 14489 89
imp 444 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
* 5 880
s 14499
+ 14500 1
= 14501 455
imp 14502 89
all 14503
imp 14504 89
+ 460 14499
= 127 14506
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 14505 14511
imp 14512 89
imp 307 14513
imp 13674 14514
all 14515
all 14516
imp 3959 89
imp 14517 14518
imp 14519 89
imp 14520 89
imp 444 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
* 1 240
= 5 14530
imp 14531 89
imp 14529 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14498 14537
imp 2188 14514
all 14539
all 14540
imp 14541 2241
imp 14542 89
imp 14543 89
imp 444 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
* 5 427
s 14553
+ 14554 1
= 14555 455
imp 14556 89
all 14557
imp 14558 89
+ 460 14553
= 127 14560
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 14559 14565
imp 14566 89
imp 307 14567
imp 2256 14568
all 14569
all 14570
imp 14571 2275
imp 14572 89
imp 14573 89
imp 444 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
* 1 545
= 5 14583
imp 14584 89
imp 14582 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14552 14590
all 14591
spec 2797 112 3624
spec 14592 17 14593
spec 14538 5 14594
mp 14366 14595 3624
= 17 14530
imp 14597 89
imp 14529 14598
imp 14599 89
imp 14600 89
all 14601
= 239 9656
imp 14603 89
all 14604
imp 14605 89
+ 9661 127
= 17 14607
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
imp 14606 14612
imp 14613 89
imp 14614 89
imp 14486 14615
imp 14616 89
imp 14617 89
imp 444 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
= 169 1665
imp 14627 89
all 14628
imp 14629 89
imp 14630 14514
all 14631
all 14632
= 372 10772
imp 14634 89
all 14635
imp 14636 89
+ 10777 112
= 17 14638
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
imp 14637 14643
imp 14644 89
imp 14645 89
imp 14633 14646
imp 14647 89
imp 14648 89
imp 444 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
imp 2462 14568
all 14658
all 14659
imp 4263 89
imp 14660 14661
imp 14662 89
imp 14663 89
imp 444 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14672 14585
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14657 14677
imp 2188 14568
all 14679
all 14680
imp 14681 2241
imp 14682 89
imp 14683 89
imp 444 14684
imp 14685 89
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
* 5 604
s 14693
+ 14694 1
= 14695 455
imp 14696 89
all 14697
imp 14698 89
+ 460 14693
= 127 14700
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
imp 14699 14705
imp 14706 89
imp 307 14707
imp 2256 14708
all 14709
all 14710
imp 14711 2275
imp 14712 89
imp 14713 89
imp 444 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
all 14720
imp 14721 89
* 1 389
= 5 14723
imp 14724 89
imp 14722 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14692 14730
all 14731
spec 2797 127 3624
spec 14732 112 14733
spec 14678 5 14734
mp 14626 14735 3624
* 5 240
* 17 545
= 14738 1
mp 14597 3624 3624
intro 14740
intro 14741
mp 14599 3624 14742
intro 14743
dne 14744
subst 12140 17 14530 14745 12890
= 14738 14583
imp 7055 89
imp 14517 14748
imp 14749 89
imp 14750 89
imp 444 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
imp 8838 89
imp 14660 14760
imp 14761 89
imp 14762 89
imp 444 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14672 7041
imp 14771 14772
imp 2428 14708
all 14774
all 14775
imp 14776 2604
imp 14777 89
imp 14778 89
imp 444 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 4568 89
imp 14776 14788
imp 14789 89
imp 14790 89
imp 444 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 104
imp 14787 14800
all 14801
spec 14802 5 3624
spec 14773 1 14803
= 112 14737
imp 14805 89
imp 14759 14806
mp 14759 3624 3624
intro 14808
intro 14809
mp 14807 3624 14810
intro 14811
dne 14812
mp 14759 14804 14813
mp 14529 3624 3624
intro 14815
intro 14816
mp 14599 3624 14817
intro 14818
dne 14819
mp 14529 14814 14820
refl 14737
law 14822
subst 14747 5 1 14821 14823
subst 14739 14530 17 14746 14824
mp 14805 3624 3624
intro 14826
intro 14827
mp 14807 3624 14828
intro 14829
dne 14830
subst 8824 14737 17 14825 14831
mp 8823 3624 14832
intro 14833
gen 14834
mp 14602 14736 14835
intro 14836
dne 14837
mp 37 3624 14838
intro 14839
gen 14840
mp 14479 14596 14841
intro 14842
dne 14843
intro 14844
intro 14845
gen 14846
gen 14847
intro 14848
gen 14849
mp 14384 14442 14850
gen 14851
mp 2815 14347 14852
intro 14853
imp 14479 89
= 112 14530
imp 14856 89
imp 14529 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
* 241 17
s 14863
= 7 14864
imp 14865 89
all 14866
imp 14867 89
* 1 14864
+ 14869 5
= 112 14870
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
imp 14868 14875
imp 14876 89
imp 14877 89
all 14878
= 240 300
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 298 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
all 14889
spec 1847 5 3624
spec 14890 1 14891
spec 1845 112 14892
= 127 14583
imp 14894 89
imp 14672 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
spec 14898 1 3624
= 127 437
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 436 14906
imp 14907 89
= 545 300
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
imp 298 14913
imp 14914 89
= 545 14450
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
imp 14449 14920
imp 14921 89
imp 14915 14922
imp 541 14923
all 14924
all 14925
= 169 548
imp 14927 89
all 14928
imp 14929 89
+ 553 17
= 127 14931
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 14930 14936
imp 14937 89
imp 14938 89
imp 14926 14939
imp 14940 89
imp 14941 89
imp 14908 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
spec 14527 17 3624
* 51 17
s 14949
= 432 14950
imp 14951 89
all 14952
imp 14953 89
* 1 14950
+ 14955 51
= 112 14956
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
imp 14954 14961
imp 14962 89
* 453 127
s 14964
= 2759 14965
imp 14966 89
all 14967
imp 14968 89
* 1 14965
+ 14970 2757
= 240 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14969 14976
imp 14977 89
imp 2159 14978
imp 2256 14979
all 14980
all 14981
imp 14982 14878
imp 14983 89
imp 14984 89
imp 14963 14985
imp 14986 89
spec 14945 5 3624
mp 14963 3624 3624
= 372 750
imp 14990 89
all 14991
imp 14992 89
= 7 1890
imp 14994 89
all 14995
imp 14996 89
* 1 1890
+ 14998 5
= 545 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14997 15004
imp 15005 89
* 808 240
s 15007
= 14445 15008
imp 15009 89
all 15010
imp 15011 89
* 1 15008
+ 15013 14443
= 545 15014
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 15012 15019
imp 15020 89
imp 15006 15021
imp 14993 15022
* 453 545
s 15024
= 14501 15025
imp 15026 89
all 15027
imp 15028 89
* 1 15025
+ 15030 14499
= 389 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 15029 15036
imp 15037 89
imp 2017 15038
imp 14630 15039
all 15040
spec 15041 5 3624
spec 15023 1 15042
= 6733 2330
imp 15044 89
all 15045
imp 15046 89
= 372 398
imp 15048 89
all 15049
imp 15050 89
= 372 5
imp 15052 89
all 15053
imp 15054 89
imp 6791 15055
imp 15051 15056
= 239 17
imp 15058 89
all 15059
imp 15060 89
= 239 5
imp 15062 89
all 15063
imp 15064 89
imp 108 15065
imp 15061 15066
all 15067
spec 125 6 3624
spec 15068 545 15069
spec 15057 546 15070
mp 2256 15071 3624
spec 102 545 3624
mp 15047 15072 15073
mp 14351 15043 15074
mp 2159 15075 3624
intro 15076
intro 15077
gen 15078
gen 15079
mp 14982 3624 15080
mp 14877 15081 3624
intro 15082
mp 14984 14989 15083
intro 15084
mp 14987 14988 15085
intro 15086
mp 14947 14948 15087
intro 15088
mp 14529 3624 15089
* 9024 17
s 15091
= 2696 15092
imp 15093 89
all 15094
imp 15095 89
* 1 15092
+ 15097 2694
= 112 15098
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 15096 15103
imp 15104 89
= 239 15092
imp 15106 89
all 15107
imp 15108 89
+ 15097 127
= 112 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 15109 15115
imp 15116 89
* 9654 112
s 15118
= 473 15119
imp 15120 89
all 15121
imp 15122 89
* 1 15119
+ 15124 240
= 127 15125
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
imp 15123 15130
imp 15131 89
= 7 15119
imp 15133 89
all 15134
imp 15135 89
+ 15124 5
= 127 15137
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 15136 15142
imp 15143 89
imp 15144 8824
imp 15132 15145
* 10770 127
s 15147
= 169 15148
imp 15149 89
all 15150
imp 15151 89
* 1 15148
+ 15153 17
= 240 15154
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 15152 15159
imp 15160 89
= 7 15148
imp 15162 89
all 15163
imp 15164 89
+ 15153 5
= 240 15166
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 15165 15171
imp 15172 89
imp 15173 104
imp 15161 15174
all 15175
= 169 1890
imp 15177 89
all 15178
imp 15179 89
+ 14998 17
= 545 15181
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
imp 15180 15186
imp 15187 89
imp 15006 104
imp 15188 15189
all 15190
all 15191
= 389 329
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
imp 327 15197
imp 15198 89
= 389 341
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 340 15204
imp 15205 89
imp 15206 104
imp 15199 15207
all 15208
all 15209
all 15210
spec 354 17 3624
spec 15211 5 15212
spec 15192 238 15213
spec 15176 112 15214
spec 15146 14530 15215
mp 15117 15216 3624
= 473 241
imp 15218 89
all 15219
imp 15220 89
= 3673 546
imp 15222 89
all 15223
imp 15224 89
* 546 112
s 15226
= 7 15227
imp 15228 89
all 15229
imp 15230 89
* 1 15227
+ 15232 5
= 127 15233
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 15231 15238
imp 15239 89
= 2729 15119
imp 15241 89
all 15242
imp 15243 89
+ 15124 2727
= 127 15245
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
imp 15244 15250
imp 15251 89
imp 15240 15252
imp 15225 15253
imp 14351 14979
all 15255
spec 15256 127 3624
spec 15254 1 15257
spec 92 238 3624
mp 15221 15258 15259
mp 14877 15260 3624
mp 15105 15217 15261
mp 14856 15090 15262
intro 15263
mp 14859 14901 15264
intro 15265
mp 14900 3624 15266
intro 15267
gen 15268
mp 14879 14893 15269
intro 15270
dne 15271
intro 15272
mp 872 3624 3624
intro 15274
intro 15275
mp 2746 3624 15276
intro 15277
dne 15278
mp 872 15273 15279
intro 15280
mp 2745 3624 3624
intro 15282
intro 15283
mp 2746 3624 15284
intro 15285
dne 15286
mp 2745 15281 15287
intro 15288
mp 2747 3624 3624
intro 15290
intro 15291
mp 2749 3624 15292
intro 15293
dne 15294
mp 2747 15289 15295
intro 15296
mp 444 3624 3624
intro 15298
intro 15299
mp 2749 3624 15300
intro 15301
dne 15302
mp 444 15297 15303
intro 15304
mp 2750 15305 3624
mp 14862 3624 15306
intro 15307
gen 15308
mp 2752 3624 15309
intro 15310
dne 15311
mp 14855 3624 15312
intro 15313
gen 15314
mp 2755 3624 15315
intro 15316
dne 15317
intro 15318
gen 15319
gen 15320
gen 15321
mp 2798 14854 15322
intro 15323
= 5 51
= 17 51
= 239 14950
imp 15327 89
all 15328
imp 15329 89
+ 14955 127
= 112 15331
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
imp 15330 15336
imp 15337 89
= 7 14950
imp 15339 89
all 15340
imp 15341 89
+ 14955 5
= 112 15343
imp 15344 89
all 15345
imp 15346 89
imp 15347 89
imp 15342 15348
imp 15349 89
imp 15350 3978
imp 15338 15351
* 51 112
s 15353
= 169 15354
imp 15355 89
all 15356
imp 15357 89
* 1 15354
+ 15359 17
= 127 15360
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
imp 15358 15365
imp 15366 89
= 7 15354
imp 15368 89
all 15369
imp 15370 89
+ 15359 5
= 127 15372
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 15371 15377
imp 15378 89
imp 15379 104
imp 15367 15380
all 15381
= 545 329
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
imp 327 15387
imp 15388 89
= 545 341
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 340 15394
imp 15395 89
imp 15396 104
imp 15389 15397
all 15398
all 15399
all 15400
spec 354 5 3624
spec 15401 1 15402
spec 352 0 15403
spec 15382 17 15404
spec 15352 51 15405
mp 384 15406 3624
mp 444 15407 3624
intro 15408
mp 384 3624 3624
intro 15410
intro 15411
mp 2713 3624 15412
intro 15413
dne 15414
mp 384 15409 15415
intro 15416
mp 2712 3624 3624
intro 15418
intro 15419
mp 2713 3624 15420
intro 15421
dne 15422
mp 2712 15417 15423
intro 15424
mp 2714 3624 3624
intro 15426
intro 15427
mp 2716 3624 15428
intro 15429
dne 15430
mp 2714 15425 15431
intro 15432
mp 2716 3624 15300
intro 15434
dne 15435
mp 444 15433 15436
intro 15437
mp 2717 15438 3624
mp 15326 3624 15439
intro 15440
gen 15441
mp 2719 3624 15442
intro 15443
dne 15444
mp 15325 3624 15445
intro 15446
gen 15447
mp 2722 3624 15448
intro 15449
dne 15450
intro 15451
gen 15452
gen 15453
mp 2726 15324 15454
intro 15455
imp 132 89
= 18 25
= 6871 13
= 112 5
imp 15459 15460
all 15461
spec 46 5 3624
spec 15462 1 15463
spec 44 17 15464
= 3341 1
= 1 135
mp 2683 3624 3624
intro 15468
intro 15469
mp 2686 3624 15470
intro 15471
dne 15472
= 8788 5
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
= 8 240
imp 15479 89
all 15480
imp 15481 89
imp 15478 15482
spec 206 112 3624
spec 15483 17 15484
mp 15457 15485 3624
mp 2554 15473 15486
refl 25
law 15488
subst 15467 25 112 15487 15489
mp 2678 3624 3624
intro 15491
intro 15492
mp 2681 3624 15493
intro 15494
dne 15495
mp 2554 15496 15486
subst 15466 112 25 15490 15497
mp 15458 15465 15498
mp 104 3624 15499
intro 15500
mp 2684 3624 3624
intro 15502
intro 15503
mp 2686 3624 15504
intro 15505
dne 15506
mp 132 15507 3624
subst 8950 1 0 15508 8957
mp 2679 3624 3624
intro 15510
intro 15511
mp 2681 3624 15512
intro 15513
dne 15514
mp 132 15515 3624
subst 7041 0 1 15509 15516
mp 104 3624 15517
intro 15518
mp 15457 15501 15519
intro 15520
dne 15521
intro 15522
intro 15523
gen 15524
gen 15525
gen 15526
gen 15527
mp 2693 15456 15528
intro 15529
imp 2548 89
= 473 5
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
imp 15536 15482
spec 1739 112 3624
spec 15537 17 15538
mp 15531 15539 3624
imp 2465 14661
imp 15541 89
imp 15542 89
imp 444 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
spec 2224 127 3624
imp 573 89
all 15555
spec 2224 17 3624
= 69 193
imp 15558 89
all 15559
= 59 0
imp 15561 89
spec 198 59 3624
= 0 59
= 0 1
imp 15565 89
imp 1772 15566
spec 189 0 3624
spec 15567 59 15568
= 356 148
imp 15570 89
all 15571
imp 15572 89
imp 1772 15573
imp 1984 15574
spec 1779 5 3624
spec 15575 1 15576
imp 8920 89
imp 2563 15578
imp 15579 89
imp 15580 89
imp 444 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 1772
spec 2299 545 3624
spec 15590 5 15591
mp 2615 15592 3624
mp 1768 15577 15593
imp 13677 14518
imp 15595 89
imp 15596 89
imp 444 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 15605 1772
spec 2299 112 3624
spec 15606 1 15607
mp 573 15608 3624
mp 1772 15594 15609
mp 1776 15569 15610
= 1 69
refl 59
law 15613
subst 15612 59 0 3624 15614
mp 15564 15611 15615
intro 15616
mp 15562 15563 15617
* 545 193
* 240 193
= 15619 15620
* 389 193
= 15622 15619
imp 15623 13146
* 398 193
= 15625 221
= 398 5
imp 15626 15627
all 15628
spec 229 545 3624
spec 15629 240 15630
spec 15624 1 15631
* 389 1
* 545 1
= 15633 15634
* 389 766
= 15636 1
* 69 545
* 240 69
* 766 389
= 15640 1
* 69 240
* 766 545
= 15643 1
* 17 240
* 5 15645
* 545 766
= 1 15647
= 15647 1
* 5 17
* 240 15650
* 17 112
* 545 15652
= 15653 1
* 240 17
* 5 15655
* 545 112
* 17 15657
= 15658 70
= 15634 14583
spec 66 240 3624
spec 15660 17 15661
refl 15656
law 15663
subst 15659 15655 15645 15662 15664
* 14737 17
* 14738 1
* 17 15634
= 15667 15668
* 148 1
* 112 59
= 15670 15671
all 15672
spec 86 5 3624
spec 15673 240 15674
spec 15669 17 15675
* 240 5
* 15677 17
* 545 17
* 15679 112
= 15680 2787
spec 15660 5 15661
refl 15678
law 15683
subst 15681 15677 14737 15682 15684
= 1 15680
* 15679 1
* 545 70
= 15687 15688
* 389 5
* 15690 1
* 389 59
= 15691 15692
all 15693
spec 86 240 3624
spec 15694 5 15695
spec 15689 17 15696
subst 15686 15678 15651 15697 15684
subst 15654 15678 15666 15685 15698
subst 15654 15666 15656 15676 15699
subst 15654 15656 15646 15665 15700
= 15647 15634
= 1781 2787
spec 66 17 3624
spec 15703 5 15704
refl 15639
law 15706
subst 15702 69 15650 15705 15707
subst 15649 15651 15646 15701 15708
subst 15648 15639 15646 15709 15707
* 15650 240
* 15652 1
* 17 1781
= 15712 15713
spec 15673 17 15674
spec 15714 240 15715
= 15643 14583
refl 15642
law 15718
subst 15717 69 15650 15705 15719
subst 15644 15711 15646 15716 15720
subst 15644 15646 15639 15710 15721
= 1 15643
imp 13677 14748
imp 15724 89
imp 15725 89
imp 444 15726
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
= 3673 628
imp 15735 89
all 15736
imp 15737 89
+ 633 545
= 17 15739
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
imp 15738 15744
imp 15745 89
imp 15746 89
imp 625 15747
imp 15748 89
imp 15749 89
imp 444 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
= 405 398
= 13807 398
imp 15760 89
all 15761
imp 15762 89
imp 15763 13135
= 399 393
imp 15765 89
all 15766
imp 15767 89
= 428 604
= 473 1062
imp 15770 89
all 15771
imp 15772 89
+ 1067 240
= 17 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 15773 15779
imp 15780 89
imp 15781 89
imp 1508 15782
imp 15783 89
imp 15784 89
imp 444 15785
imp 15786 89
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
* 59 393
= 15794 17
imp 15795 89
imp 573 15796
imp 15797 89
imp 15798 89
imp 537 15799
imp 15800 89
imp 15801 89
imp 15793 15802
imp 15803 89
imp 15804 89
imp 15769 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
imp 15768 15819
imp 15820 89
imp 15764 15821
imp 15822 89
= 13405 393
imp 15824 89
all 15825
imp 15826 89
= 545 0
imp 15827 15828
= 1457 880
imp 15830 89
all 15831
imp 15832 89
= 1480 406
* 59 880
= 15835 17
imp 15836 89
imp 573 15837
imp 15838 89
imp 15839 89
imp 1519 15840
imp 15841 89
imp 15842 89
imp 13435 15843
imp 15844 89
imp 15845 89
imp 15834 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15833 15860
imp 15861 89
imp 15829 15862
imp 15863 89
= 3690 393
= 2331 1639
imp 15866 89
all 15867
imp 15868 89
+ 1644 389
= 17 15870
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 15869 15875
imp 15876 89
imp 15877 89
imp 2381 15878
imp 15879 89
imp 15880 89
imp 444 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
* 1781 545
= 15890 127
imp 15551 15891
imp 15758 15892
imp 15889 15893
imp 15865 15894
imp 15864 15895
= 2838 880
imp 15897 89
all 15898
imp 15899 89
imp 15900 13457
= 1549 427
imp 15902 89
all 15903
imp 15904 89
= 1554 400
imp 1590 13464
imp 15907 89
imp 15908 89
imp 2871 15909
imp 15910 89
imp 15911 89
imp 15906 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
all 15924
imp 15925 89
imp 15905 15926
imp 15927 89
imp 15901 15928
imp 15929 89
= 3997 880
+ 750 1
= 15932 2353
imp 15933 89
all 15934
imp 15935 89
+ 2358 398
= 17 15937
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
imp 15936 15942
imp 15943 89
imp 15944 89
imp 2350 15945
imp 15946 89
imp 15947 89
imp 444 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 2431 14788
imp 15957 89
imp 15958 89
imp 444 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
= 574 240
imp 15967 15968
imp 2392 15969
imp 15956 15970
imp 15931 15971
imp 15930 15972
all 15973
= 1474 427
imp 15975 89
all 15976
imp 15977 89
imp 15978 13171
= 2829 604
imp 15980 89
all 15981
imp 15982 89
= 9514 616
imp 9526 13178
imp 15985 89
imp 15986 89
imp 1505 15987
imp 15988 89
imp 15989 89
imp 15984 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 15983 16004
imp 16005 89
imp 15979 16006
imp 16007 89
+ 880 389
= 16009 427
= 473 512
imp 16011 89
all 16012
imp 16013 89
+ 517 240
= 17 16015
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
imp 16014 16020
imp 16021 89
imp 16022 89
imp 510 16023
imp 16024 89
imp 16025 89
imp 444 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
imp 2350 9582
imp 16035 89
imp 16036 89
imp 444 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
imp 15589 2394
imp 16045 16046
imp 16034 16047
imp 16010 16048
imp 16008 16049
all 16050
all 16051
= 9450 604
imp 16053 89
all 16054
imp 16055 89
imp 16056 13207
= 611 406
imp 16058 89
all 16059
imp 16060 89
= 617 503
imp 689 13219
imp 16063 89
imp 16064 89
imp 9480 16065
imp 16066 89
imp 16067 89
imp 16062 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16061 16082
imp 16083 89
imp 16057 16084
imp 16085 89
imp 573 15795
imp 537 16087
imp 15793 16088
imp 15769 16089
imp 16086 16090
all 16091
all 16092
all 16093
= 420 406
imp 16095 89
all 16096
imp 16097 89
imp 16098 414
= 971 400
imp 16100 89
all 16101
imp 16102 89
= 976 429
imp 1013 2398
imp 16105 89
imp 16106 89
imp 502 16107
imp 16108 89
imp 16109 89
imp 16104 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 16103 16124
imp 16125 89
imp 16099 16126
imp 16127 89
imp 1519 2495
imp 13435 16129
imp 15834 16130
imp 16128 16131
all 16132
all 16133
all 16134
all 16135
= 901 545
imp 16137 89
all 16138
imp 16139 89
imp 16140 414
= 2337 616
imp 16142 89
all 16143
imp 16144 89
= 2342 661
imp 944 2401
imp 16147 89
imp 16148 89
imp 16146 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 16145 16163
imp 16164 89
imp 16141 16165
imp 16166 89
= 2423 400
imp 2871 2496
imp 16168 16169
imp 16167 16170
all 16171
all 16172
all 16173
all 16174
all 16175
spec 2505 398 3624
spec 16176 389 16177
spec 16136 240 16178
spec 16094 127 16179
spec 16052 112 16180
spec 15974 17 16181
spec 15896 5 16182
mp 15823 16183 3624
mp 15759 16184 3624
mp 15758 16185 3624
mp 2591 16186 3624
mp 15734 16187 3624
subst 15723 15642 112 16188 15719
subst 8824 15642 15639 15722 16189
imp 15763 15828
imp 537 15840
imp 16192 89
imp 16193 89
imp 15793 16194
imp 16195 89
imp 16196 89
imp 15769 16197
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 15768 16211
imp 16212 89
imp 16191 16213
imp 16214 89
imp 15827 13457
imp 1519 13464
imp 16217 89
imp 16218 89
imp 13435 16219
imp 16220 89
imp 16221 89
imp 15834 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
imp 15833 16236
imp 16237 89
imp 16216 16238
imp 16239 89
* 1781 389
= 16241 127
imp 15551 16242
imp 15758 16243
imp 15889 16244
imp 15865 16245
imp 16240 16246
imp 15900 13171
imp 1590 13178
imp 16249 89
imp 16250 89
imp 2871 16251
imp 16252 89
imp 16253 89
imp 15906 16254
imp 16255 89
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 15905 16268
imp 16269 89
imp 16248 16270
imp 16271 89
= 2393 240
imp 15967 16273
imp 2392 16274
imp 15956 16275
imp 15931 16276
imp 16272 16277
all 16278
imp 15978 13207
imp 9526 13219
imp 16281 89
imp 16282 89
imp 1505 16283
imp 16284 89
imp 16285 89
imp 15984 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
imp 15983 16300
imp 16301 89
imp 16280 16302
imp 16303 89
imp 15589 15795
imp 16045 16305
imp 16034 16306
imp 16010 16307
imp 16304 16308
all 16309
all 16310
imp 16056 13737
* 59 400
= 16313 17
imp 16314 89
imp 573 16315
imp 16316 89
imp 16317 89
imp 689 16318
imp 16319 89
imp 16320 89
imp 9480 16321
imp 16322 89
imp 16323 89
imp 16062 16324
imp 16325 89
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 16061 16338
imp 16339 89
imp 16312 16340
imp 16341 89
imp 573 15836
imp 537 16343
imp 15793 16344
imp 15769 16345
imp 16342 16346
all 16347
all 16348
all 16349
spec 16136 545 16178
spec 16350 127 16351
spec 16311 112 16352
spec 16279 17 16353
spec 16247 5 16354
mp 16215 16355 3624
mp 15759 16356 3624
mp 15758 16357 3624
mp 2591 16358 3624
mp 15734 16359 3624
subst 15641 112 15639 16190 16360
* 5 14738
= 1 15640
* 15650 545
spec 15714 545 15715
= 15640 14723
refl 15638
law 16367
subst 16366 69 15650 15705 16368
subst 15641 16364 16362 16365 16369
subst 16363 15638 16362 16370 16368
* 545 15650
* 389 15652
= 16373 1
* 5 15679
* 389 112
* 17 16376
= 16377 70
= 15633 14723
spec 66 545 3624
spec 16379 17 16380
refl 16375
law 16382
subst 16378 15679 14738 16381 16383
* 2694 17
* 17 389
* 16386 1
* 17 15633
= 16387 16388
spec 15673 545 15674
spec 16389 17 16390
* 545 5
* 16392 17
* 389 17
* 16394 112
= 16395 2787
spec 16379 5 16380
refl 16393
law 16398
subst 16396 16392 2694 16397 16399
= 1 16395
* 16394 1
* 389 70
= 16402 16403
* 398 5
* 16405 1
* 398 59
= 16406 16407
all 16408
spec 86 545 3624
spec 16409 5 16410
spec 16404 17 16411
subst 16401 16393 16372 16412 16399
subst 16374 16393 16385 16400 16413
subst 16374 16385 16375 16391 16414
subst 16374 16375 16362 16384 16415
= 15636 15633
* 545 69
refl 16418
law 16419
subst 16417 69 15650 15705 16420
subst 15637 16372 16362 16416 16421
subst 15637 16362 15638 16371 16422
subst 15637 15638 15639 16361 16423
subst 15635 69 193 3624 16424
mp 15621 15632 16425
mp 13026 3624 16426
intro 16427
gen 16428
mp 15560 15618 16429
intro 16430
dne 16431
mp 12032 3624 16432
intro 16433
gen 16434
mp 15556 15557 16435
intro 16436
dne 16437
mp 12031 3624 16438
intro 16439
gen 16440
mp 15553 15554 16441
intro 16442
dne 16443
mp 8823 3624 16444
intro 16445
gen 16446
mp 15553 15554 16447
intro 16448
dne 16449
mp 37 3624 16450
intro 16451
gen 16452
mp 2553 15540 16453
intro 16454
dne 16455
mp 104 3624 16456
intro 16457
= 473 127
imp 16459 89
all 16460
imp 16461 89
imp 16462 191
= 128 240
imp 16464 89
all 16465
imp 16466 89
= 5992 398
imp 2563 2958
imp 16469 89
imp 16470 89
imp 444 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 2515
imp 16480 89
imp 16481 89
imp 653 16482
imp 16483 89
imp 16484 89
imp 16468 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
imp 16467 16499
imp 16500 89
imp 16463 16501
imp 16502 89
imp 16503 191
imp 16462 16504
= 3673 17
imp 16506 89
all 16507
imp 16508 89
imp 16509 191
= 25 545
imp 16511 89
all 16512
imp 16513 89
= 2423 393
= 473 1639
imp 16516 89
all 16517
imp 16518 89
+ 1644 240
= 17 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 16519 16525
imp 16526 89
imp 16527 89
imp 2381 16528
imp 16529 89
imp 16530 89
imp 444 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
imp 16539 2518
imp 16540 89
imp 16541 89
imp 16515 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16514 16556
imp 16557 89
imp 16510 16558
imp 16559 89
imp 16560 191
imp 16509 16561
all 16562
spec 2543 112 3624
spec 16563 17 16564
spec 16505 1 16565
mp 2548 16566 3624
mp 2670 16567 3624
subst 8950 1 0 16568 8957
spec 16505 5 16565
mp 2548 16570 3624
mp 2645 16571 3624
subst 7041 0 1 16569 16572
mp 104 3624 16573
intro 16574
mp 15531 16458 16575
intro 16576
dne 16577
intro 16578
intro 16579
gen 16580
gen 16581
gen 16582
gen 16583
mp 2676 15530 16584
intro 16585
mp 2511 3624 3624
intro 16587
intro 16588
mp 2538 3624 16589
intro 16590
dne 16591
mp 2510 16592 3624
intro 16593
intro 16594
gen 16595
gen 16596
gen 16597
mp 2544 16586 16598
intro 16599
mp 2419 3624 3624
intro 16601
intro 16602
mp 2421 3624 16603
intro 16604
dne 16605
spec 2339 112 3624
mp 2424 16607 3624
intro 16608
mp 2341 16606 16609
= 15642 112
= 15643 127
* 13166 389
= 16613 240
* 240 127
* 16615 398
= 16616 545
* 545 240
* 16618 393
= 16619 1
= 13807 2353
imp 16621 89
all 16622
imp 16623 89
+ 2358 393
= 17 16625
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 16624 16630
imp 16631 89
imp 16632 89
imp 2350 16633
imp 16634 89
imp 16635 89
imp 444 16636
imp 16637 89
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
all 16642
imp 16643 89
= 13405 512
imp 16645 89
all 16646
imp 16647 89
+ 517 880
= 17 16649
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
imp 16648 16654
imp 16655 89
imp 16656 89
imp 510 16657
imp 16658 89
imp 16659 89
imp 444 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
= 372 512
imp 16669 89
all 16670
imp 16671 89
+ 517 112
= 17 16673
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
imp 16672 16678
imp 16679 89
imp 16680 89
imp 510 16681
imp 16682 89
imp 16683 89
imp 444 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 16692 13883
imp 16668 16693
= 372 1062
imp 16695 89
all 16696
imp 16697 89
+ 1067 112
= 17 16699
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
imp 16698 16704
imp 16705 89
imp 16706 89
imp 1508 16707
imp 16708 89
imp 16709 89
imp 444 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16718 104
imp 1519 16719
all 16720
spec 2328 880 3624
spec 16721 545 16722
spec 16694 17 16723
mp 16644 16724 3624
mp 2378 16725 3624
subst 13806 545 17 16726 13963
* 14530 393
= 16728 112
= 15932 1639
imp 16730 89
all 16731
imp 16732 89
+ 1644 398
= 17 16734
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
imp 16733 16739
imp 16740 89
imp 16741 89
imp 2381 16742
imp 16743 89
imp 16744 89
imp 444 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
= 372 2353
imp 16754 89
all 16755
imp 16756 89
+ 2358 112
= 17 16758
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
imp 16757 16763
imp 16764 89
imp 16765 89
imp 2350 16766
imp 16767 89
imp 16768 89
imp 444 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16777 6799
imp 16644 16778
imp 16692 104
imp 537 16780
all 16781
spec 2328 393 3624
spec 16782 240 16783
spec 16779 5 16784
mp 16753 16785 3624
mp 2392 16786 3624
subst 13967 240 5 16787 14097
* 70 393
= 16789 112
imp 12074 89
imp 2563 16791
imp 16792 89
imp 16793 89
imp 444 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
= 15932 628
imp 16803 89
all 16804
imp 16805 89
+ 633 398
= 17 16807
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
imp 16806 16812
imp 16813 89
imp 16814 89
imp 625 16815
imp 16816 89
imp 16817 89
imp 444 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 12117 89
imp 625 16827
imp 16828 89
imp 16829 89
imp 444 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
= 240 1
imp 16838 16839
imp 16826 16840
= 372 1639
imp 16842 89
all 16843
imp 16844 89
+ 1644 112
= 17 16846
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 16845 16851
imp 16852 89
imp 16853 89
imp 2381 16854
imp 16855 89
imp 16856 89
imp 444 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
imp 16865 104
imp 2392 16866
all 16867
spec 2328 389 3624
spec 16868 127 16869
spec 16841 1 16870
mp 16802 16871 3624
imp 2002 469
all 16873
all 16874
= 239 6652
imp 16876 89
all 16877
imp 16878 89
+ 6657 127
= 17 16880
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
imp 16879 16885
imp 16886 89
imp 16887 89
imp 16875 16888
imp 16889 89
imp 16890 89
imp 444 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
+ 393 389
= 2342 16900
+ 1 398
= 3629 16902
= 127 398
imp 16903 16904
+ 1 240
= 16906 13
= 240 5
imp 16907 16908
all 16909
spec 46 112 3624
spec 16910 389 16911
spec 16905 393 16912
= 9710 1
+ 880 398
= 1 16915
refl 16900
law 16917
subst 16916 16900 880 3624 16918
subst 16914 880 16900 16919 3624
mp 16901 16913 16920
subst 16899 112 389 16921 3624
mp 15589 16872 16922
subst 12034 127 1 16923 12036
subst 16790 1 127 16924 3624
subst 16729 5 240 16788 16925
subst 16620 17 545 16727 16926
intro 16927
mp 2394 3624 3624
intro 16929
intro 16930
mp 2396 3624 16931
intro 16932
dne 16933
mp 2394 16928 16934
intro 16935
mp 573 3624 3624
intro 16937
intro 16938
mp 2396 3624 16939
intro 16940
dne 16941
mp 573 16936 16942
intro 16943
mp 2397 3624 3624
intro 16945
intro 16946
mp 2399 3624 16947
intro 16948
dne 16949
mp 2397 16944 16950
intro 16951
mp 2392 3624 3624
intro 16953
intro 16954
mp 2399 3624 16955
intro 16956
dne 16957
mp 2392 16952 16958
intro 16959
mp 2400 3624 3624
intro 16961
intro 16962
mp 2402 3624 16963
intro 16964
dne 16965
mp 2400 16960 16966
intro 16967
mp 2378 3624 3624
intro 16969
intro 16970
mp 2402 3624 16971
intro 16972
dne 16973
mp 2378 16968 16974
intro 16975
mp 2403 3624 3624
intro 16977
intro 16978
mp 2405 3624 16979
intro 16980
dne 16981
mp 2403 16976 16982
intro 16983
mp 2343 3624 3624
intro 16985
intro 16986
mp 2405 3624 16987
intro 16988
dne 16989
mp 2343 16984 16990
intro 16991
mp 2406 16992 3624
mp 16617 3624 16993
intro 16994
gen 16995
mp 2408 3624 16996
intro 16997
dne 16998
mp 16614 3624 16999
intro 17000
gen 17001
mp 2411 3624 17002
intro 17003
dne 17004
mp 16612 3624 17005
intro 17006
gen 17007
mp 2414 3624 17008
intro 17009
dne 17010
mp 16611 3624 17011
intro 17012
gen 17013
mp 2417 16610 17014
intro 17015
dne 17016
intro 17017
intro 17018
intro 17019
intro 17020
intro 17021
gen 17022
gen 17023
gen 17024
gen 17025
gen 17026
gen 17027
gen 17028
mp 2506 16600 17029
intro 17030
imp 14351 469
all 17032
all 17033
imp 17034 14355
imp 17035 89
imp 17036 89
imp 444 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 17034 14367
imp 17046 89
imp 17047 89
imp 444 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 17053 89
all 17054
imp 17055 89
imp 17056 104
imp 17045 17057
all 17058
all 17059
imp 2328 17060
all 17061
imp 1747 14388
imp 17063 89
imp 17064 89
imp 444 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 2237 104
imp 17073 17074
all 17075
all 17076
ind 2328
spec 2239 1 3624
mp 2237 17079 3624
subst 8950 1 51 17080 8957
spec 2239 5 3624
mp 17073 17082 3624
subst 7041 51 1 17081 17083
intro 17084
intro 17085
gen 17086
gen 17087
mp 17077 17078 17088
= 17 266
imp 17090 89
imp 573 17091
imp 17092 89
imp 17093 89
all 17094
imp 14483 469
all 17096
all 17097
imp 17098 14487
imp 17099 89
imp 17100 89
imp 444 17101
imp 17102 89
imp 17103 89
all 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
= 5 249
imp 17110 89
imp 15605 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17109 17116
spec 2296 17 3624
spec 17117 5 17118
mp 17045 17119 3624
= 17 249
imp 17121 89
imp 15605 17122
imp 17123 89
imp 17124 89
all 17125
imp 17098 14615
imp 17127 89
imp 17128 89
imp 444 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 14630 469
all 17138
all 17139
imp 17140 14646
imp 17141 89
imp 17142 89
imp 444 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
* 241 1
= 5 17152
imp 17153 89
imp 15551 17154
imp 17155 89
imp 17156 89
all 17157
imp 17158 89
imp 17151 17159
spec 2296 112 3624
spec 17160 5 17161
mp 17137 17162 3624
= 14863 1
mp 17121 3624 3624
intro 17165
intro 17166
mp 17123 3624 17167
intro 17168
dne 17169
subst 12140 17 249 17170 12890
= 14863 17152
imp 2465 14760
imp 17173 89
imp 17174 89
imp 444 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 15551 7041
imp 17183 17184
imp 15967 104
imp 2615 17186
all 17187
spec 17188 5 3624
spec 17185 1 17189
= 112 246
imp 17191 89
imp 15734 17192
mp 15734 3624 3624
intro 17194
intro 17195
mp 17193 3624 17196
intro 17197
dne 17198
mp 15734 17190 17199
mp 15605 3624 3624
intro 17201
intro 17202
mp 17123 3624 17203
intro 17204
dne 17205
mp 15605 17200 17206
refl 246
law 17208
subst 17172 5 1 17207 17209
subst 17164 249 17 17171 17210
mp 17191 3624 3624
intro 17212
intro 17213
mp 17193 3624 17214
intro 17215
dne 17216
subst 8824 246 17 17211 17217
mp 8823 3624 17218
intro 17219
gen 17220
mp 17126 17163 17221
intro 17222
dne 17223
mp 37 3624 17224
intro 17225
gen 17226
mp 17095 17120 17227
intro 17228
dne 17229
intro 17230
intro 17231
gen 17232
gen 17233
intro 17234
gen 17235
mp 17062 17089 17236
mp 2329 17031 17237
intro 17238
imp 2252 1772
all 17240
imp 2299 17241
all 17242
imp 2237 1772
all 17244
ind 2299
spec 1763 0 3624
subst 1772 51 1 17081 17247
intro 17248
gen 17249
mp 17245 17246 17250
= 5 266
imp 17252 89
imp 573 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 17056 17258
spec 2296 5 3624
spec 17259 1 17260
mp 2252 17261 3624
subst 8826 5 2287 3624 8947
= 356 261
imp 17264 89
all 17265
imp 17266 89
= 356 238
imp 17268 89
all 17269
imp 17270 89
= 356 246
imp 17272 89
all 17273
imp 17274 89
imp 1772 17275
imp 17271 17276
spec 1779 168 3624
spec 17277 1 17278
spec 1763 17 3624
mp 17267 17279 17280
imp 573 1772
spec 17282 1 3624
mp 2286 17283 3624
mp 1772 17281 17284
subst 1772 2287 5 17263 17285
intro 17286
mp 2288 3624 3624
intro 17288
intro 17289
mp 2290 3624 17290
intro 17291
dne 17292
mp 2288 17287 17293
intro 17294
mp 2286 3624 3624
intro 17296
intro 17297
mp 2290 3624 17298
intro 17299
dne 17300
mp 2286 17295 17301
intro 17302
mp 2291 17303 3624
mp 1768 3624 17304
intro 17305
gen 17306
mp 2293 17262 17307
intro 17308
dne 17309
intro 17310
gen 17311
intro 17312
gen 17313
mp 17243 17251 17314
mp 2300 17239 17315
intro 17316
imp 17095 89
= 112 249
imp 17319 89
imp 15605 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
= 127 17152
imp 17326 89
imp 15551 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
spec 17330 1 3624
= 545 461
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
imp 459 17338
imp 17339 89
imp 14915 17340
imp 541 17341
all 17342
all 17343
imp 17344 14939
imp 17345 89
imp 17346 89
imp 14908 17347
imp 17348 89
imp 17349 89
all 17350
imp 17351 89
spec 15603 17 3624
= 452 14965
imp 17354 89
all 17355
imp 17356 89
+ 14970 450
= 240 17358
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
imp 17357 17363
imp 17364 89
imp 2159 17365
imp 2256 17366
all 17367
all 17368
imp 17369 14878
imp 17370 89
imp 17371 89
imp 14963 17372
imp 17373 89
spec 17350 5 3624
+ 6652 1
= 17376 15008
imp 17377 89
all 17378
imp 17379 89
+ 15013 6651
= 545 17381
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17380 17386
imp 17387 89
imp 15006 17388
imp 14993 17389
= 452 15025
imp 17391 89
all 17392
imp 17393 89
+ 15030 450
= 389 17395
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
imp 17394 17400
imp 17401 89
imp 2017 17402
imp 14630 17403
all 17404
spec 17405 5 3624
spec 17390 1 17406
mp 14351 17407 15074
mp 2159 17408 3624
intro 17409
intro 17410
gen 17411
gen 17412
mp 17369 3624 17413
mp 14877 17414 3624
intro 17415
mp 17371 14989 17416
intro 17417
mp 17374 17375 17418
intro 17419
mp 17352 17353 17420
intro 17421
mp 15605 3624 17422
+ 2261 1
= 17424 15092
imp 17425 89
all 17426
imp 17427 89
+ 15097 2260
= 112 17429
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
imp 17428 17434
imp 17435 89
spec 15146 249 15215
mp 15117 17437 3624
+ 548 1
= 17439 15119
imp 17440 89
all 17441
imp 17442 89
+ 15124 547
= 127 17444
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
imp 17443 17449
imp 17450 89
imp 15240 17451
imp 15225 17452
imp 14351 17366
all 17454
spec 17455 127 3624
spec 17453 1 17456
mp 15221 17457 15259
mp 14877 17458 3624
mp 17436 17438 17459
mp 17319 17423 17460
intro 17461
mp 17322 17333 17462
intro 17463
mp 17332 3624 17464
intro 17465
gen 17466
mp 14879 14893 17467
intro 17468
dne 17469
intro 17470
mp 2242 3624 15276
intro 17472
dne 17473
mp 872 17471 17474
intro 17475
mp 2191 3624 3624
intro 17477
intro 17478
mp 2242 3624 17479
intro 17480
dne 17481
mp 2191 17476 17482
intro 17483
mp 2243 3624 3624
intro 17485
intro 17486
mp 2245 3624 17487
intro 17488
dne 17489
mp 2243 17484 17490
intro 17491
mp 2245 3624 15300
intro 17493
dne 17494
mp 444 17492 17495
intro 17496
mp 2246 17497 3624
mp 17325 3624 17498
intro 17499
gen 17500
mp 2248 3624 17501
intro 17502
dne 17503
mp 17318 3624 17504
intro 17505
gen 17506
mp 2251 3624 17507
intro 17508
dne 17509
intro 17510
gen 17511
gen 17512
mp 2297 17317 17513
intro 17514
mp 2227 3624 15412
intro 17516
dne 17517
mp 384 15409 17518
intro 17519
mp 1747 3624 3624
intro 17521
intro 17522
mp 2227 3624 17523
intro 17524
dne 17525
mp 1747 17520 17526
intro 17527
mp 2228 3624 3624
intro 17529
intro 17530
mp 2230 3624 17531
intro 17532
dne 17533
mp 2228 17528 17534
intro 17535
mp 2230 3624 15300
intro 17537
dne 17538
mp 444 17536 17539
intro 17540
mp 2231 17541 3624
mp 15326 3624 17542
intro 17543
gen 17544
mp 2233 3624 17545
intro 17546
dne 17547
mp 15325 3624 17548
intro 17549
gen 17550
mp 2236 3624 17551
intro 17552
dne 17553
intro 17554
gen 17555
mp 2240 17515 17556
intro 17557
imp 2252 89
all 17559
imp 17560 89
imp 2224 17561
all 17562
imp 2237 89
all 17564
imp 17565 89
ind 2224
spec 17564 51 3624
mp 1759 17568 3624
intro 17569
mp 17566 17567 17570
imp 17056 89
all 17572
imp 17573 89
spec 17572 58 3624
* 241 112
s 17576
+ 17577 1
= 17578 9026
imp 17579 89
all 17580
imp 17581 89
+ 9031 17576
= 17 17583
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
imp 17582 17588
imp 17589 89
imp 17590 89
imp 17034 17591
imp 17592 89
imp 17593 89
imp 444 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
imp 2286 17602
spec 2220 5 3624
spec 17603 1 17604
mp 2184 17605 3624
mp 2218 17575 17606
intro 17607
mp 17574 3624 17608
intro 17609
gen 17610
mp 2223 3624 17611
intro 17612
dne 17613
intro 17614
gen 17615
mp 17563 17571 17616
mp 2225 17558 17617
intro 17618
* 241 127
s 17620
+ 17621 1
= 17622 9026
imp 17623 89
all 17624
imp 17625 89
+ 9031 17620
= 17 17627
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
imp 17626 17632
imp 17633 89
imp 17634 89
imp 17034 17635
imp 17636 89
imp 17637 89
imp 444 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
* 546 240
s 17647
+ 17648 1
= 17649 9656
imp 17650 89
all 17651
imp 17652 89
+ 9661 17647
= 17 17654
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
imp 17653 17659
imp 17660 89
imp 17661 89
imp 17098 17662
imp 17663 89
imp 17664 89
imp 444 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
all 17671
imp 17672 89
= 7 1887
imp 17674 89
all 17675
imp 17676 89
* 1 1887
+ 17678 5
= 545 17679
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
imp 17677 17684
imp 17685 89
imp 17686 307
imp 14483 17687
all 17688
all 17689
imp 17690 89
imp 17661 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
all 17697
imp 2017 307
imp 14630 17699
all 17700
all 17701
imp 17702 89
imp 14645 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
* 261 17
= 393 2105
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
imp 2103 17717
imp 17718 89
imp 17719 307
imp 2097 17720
all 17721
all 17722
imp 17723 89
imp 2093 17724
imp 17725 89
imp 17726 89
all 17727
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
all 17732
all 17733
spec 2128 5 3624
spec 17734 1 17735
spec 2126 261 17736
spec 17711 17712 17737
* 2330 545
s 17739
+ 17740 1
= 17741 10772
imp 17742 89
all 17743
imp 17744 89
+ 10777 17739
= 17 17746
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
imp 17745 17751
imp 17752 89
imp 17753 89
imp 17140 17754
imp 17755 89
imp 17756 89
imp 444 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
all 17763
imp 17764 89
= 169 2564
imp 17766 89
all 17767
imp 17768 89
imp 17769 469
all 17770
all 17771
* 750 389
s 17773
+ 17774 1
= 17775 10806
imp 17776 89
all 17777
imp 17778 89
+ 10811 17773
= 17 17780
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
imp 17779 17785
imp 17786 89
imp 17787 89
imp 17772 17788
imp 17789 89
imp 17790 89
imp 444 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
= 112 437
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
imp 436 17804
imp 17805 89
= 240 461
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
imp 459 17811
imp 17812 89
imp 14886 17813
imp 14630 17814
all 17815
all 17816
= 112 17746
imp 17818 89
all 17819
imp 17820 89
imp 17821 89
imp 17745 17822
imp 17823 89
imp 17824 89
imp 17817 17825
imp 17826 89
imp 17827 89
imp 17806 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
spec 17797 5 3624
spec 17831 1 3624
= 432 15354
imp 17836 89
all 17837
imp 17838 89
+ 15359 51
= 127 17840
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
imp 17839 17845
imp 17846 89
= 356 546
imp 17848 89
all 17849
imp 17850 89
= 356 2330
imp 17852 89
all 17853
imp 17854 89
* 51 127
s 17856
= 7 17857
imp 17858 89
all 17859
imp 17860 89
* 1 17857
+ 17862 5
= 240 17863
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
imp 17861 17868
imp 17869 89
imp 17870 15350
imp 17855 17871
spec 17689 0 3624
spec 17872 51 17873
spec 1763 240 3624
mp 17851 17874 17875
mp 17847 17876 3624
mp 444 3624 17877
= 5 389
imp 17879 89
* 453 240
s 17881
= 452 17882
imp 17883 89
all 17884
imp 17885 89
* 1 17882
+ 17887 450
= 545 17888
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17886 17893
imp 17894 89
+ 453 1
= 17896 750
imp 17897 89
all 17898
imp 17899 89
+ 808 1
= 17901 1665
imp 17902 89
all 17903
imp 17904 89
* 808 545
s 17906
= 7 17907
imp 17908 89
all 17909
imp 17910 89
* 1 17907
+ 17912 5
= 389 17913
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
imp 17911 17918
imp 17919 89
= 7 810
imp 17921 89
all 17922
imp 17923 89
+ 815 5
= 240 17925
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
imp 17924 17930
imp 17931 89
imp 17920 17932
imp 17905 17933
imp 2112 17686
imp 17769 17935
all 17936
spec 17937 6 3624
spec 17934 58 17938
= 17901 6
imp 17940 89
all 17941
imp 17942 89
imp 15055 17943
spec 175 6 3624
spec 17944 389 17945
mp 541 17946 3624
mp 17900 17939 17947
= 372 393
imp 17949 89
all 17950
imp 17951 89
* 261 545
s 17953
= 7 17954
imp 17955 89
all 17956
imp 17957 89
* 1 17954
+ 17959 5
= 389 17960
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
imp 17958 17965
imp 17966 89
= 17376 17907
imp 17968 89
all 17969
imp 17970 89
+ 17912 6651
= 389 17972
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
imp 17971 17977
imp 17978 89
imp 17967 17979
imp 17952 17980
* 453 389
s 17982
= 452 17983
imp 17984 89
all 17985
imp 17986 89
* 1 17983
+ 17988 450
= 398 17989
imp 17990 89
all 17991
imp 17992 89
imp 17993 89
imp 17987 17994
imp 17995 89
imp 2112 17996
imp 2462 17997
all 17998
spec 17999 5 3624
spec 17981 1 18000
mp 541 18001 3624
all 17937
= 169 626
imp 18004 89
all 18005
imp 18006 89
imp 18007 2145
all 18008
all 18009
= 372 1665
imp 18011 89
all 18012
imp 18013 89
imp 348 17967
imp 18014 18015
imp 18010 18016
= 169 1473
imp 18018 89
all 18019
imp 18020 89
* 168 393
s 18022
= 7 18023
imp 18024 89
all 18025
imp 18026 89
* 1 18023
+ 18028 5
= 880 18029
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
imp 18027 18034
imp 18035 89
imp 18036 2112
imp 18021 18037
all 18038
all 18039
imp 17686 2112
imp 17769 18041
imp 18040 18042
all 18043
* 168 880
s 18045
= 7 18046
imp 18047 89
all 18048
imp 18049 89
* 1 18046
+ 18051 5
= 427 18052
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
imp 18050 18057
imp 18058 89
imp 18059 2144
imp 2002 18060
all 18061
all 18062
imp 2017 2144
imp 2152 18064
imp 18063 18065
all 18066
all 18067
* 168 427
s 18069
= 7 18070
imp 18071 89
all 18072
imp 18073 89
* 1 18070
+ 18075 5
= 604 18076
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
imp 18074 18081
imp 18082 89
= 880 2010
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
imp 2008 18088
imp 18089 89
imp 18083 18090
imp 2002 18091
all 18092
all 18093
= 398 2058
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
imp 2056 18099
imp 18100 89
imp 18101 18036
imp 2152 18102
imp 18094 18103
all 18104
all 18105
all 18106
* 168 604
s 18108
= 7 18109
imp 18110 89
all 18111
imp 18112 89
* 1 18109
+ 18114 5
= 406 18115
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
imp 18113 18120
imp 18121 89
imp 18122 2017
imp 2002 18123
all 18124
all 18125
imp 2159 18059
imp 2152 18127
imp 18126 18128
all 18129
all 18130
all 18131
all 18132
= 400 2137
imp 18134 89
all 18135
imp 18136 89
imp 18137 89
imp 2135 18138
imp 18139 89
imp 18140 2017
imp 2002 18141
all 18142
all 18143
= 604 2010
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
imp 2008 18149
imp 18150 89
imp 2159 18151
imp 2152 18152
imp 18144 18153
all 18154
all 18155
all 18156
all 18157
all 18158
spec 2168 240 3624
spec 18159 127 18160
spec 18133 112 18161
spec 18107 17 18162
spec 18068 2330 18163
spec 18044 5 18164
spec 18017 1 18165
mp 18003 18166 3624
mp 14483 18167 3624
mp 307 18168 3624
mp 17686 18002 18169
mp 17895 17948 18170
intro 18171
= 25 398
imp 18173 89
all 18174
imp 18175 89
imp 7041 89
imp 18177 15055
imp 121 18178
spec 210 5 3624
spec 18179 389 18180
= 372 6
imp 18182 89
all 18183
imp 18184 89
imp 18185 121
spec 1795 5 3624
spec 18186 389 18187
mp 14483 18188 3624
mp 18176 18181 18189
mp 17880 18190 3624
mp 541 18172 18191
mp 468 3624 18192
intro 18193
* 6 17
s 18195
+ 18196 1
s 6
* 18198 127
s 18199
= 18197 18200
imp 18201 89
all 18202
imp 18203 89
* 1 18200
+ 18205 18195
= 240 18206
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
imp 18204 18211
imp 18212 89
subst 8826 5 389 3624 8947
+ 2433 1
s 1665
* 18216 127
s 18217
= 18215 18218
imp 18219 89
all 18220
imp 18221 89
* 1 18218
+ 18223 2432
= 240 18224
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
imp 18222 18229
imp 18230 89
* 750 112
s 18232
= 7 18233
imp 18234 89
all 18235
imp 18236 89
* 1 18233
+ 18238 5
= 127 18239
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
imp 18237 18244
imp 18245 89
= 2331 18233
imp 18247 89
all 18248
imp 18249 89
+ 18238 389
= 127 18251
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
imp 18250 18256
imp 18257 89
* 1665 127
s 18259
= 15932 18260
imp 18261 89
all 18262
imp 18263 89
* 1 18260
+ 18265 398
= 240 18266
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
imp 18264 18271
imp 18272 89
= 7 18260
imp 18274 89
all 18275
imp 18276 89
+ 18265 5
= 240 18278
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
imp 18277 18283
imp 18284 89
imp 18285 13883
imp 18273 18286
* 2564 240
s 18288
= 169 18289
imp 18290 89
all 18291
imp 18292 89
* 1 18289
+ 18294 17
= 545 18295
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
imp 18293 18300
imp 18301 89
= 7 18289
imp 18303 89
all 18304
imp 18305 89
+ 18294 5
= 545 18307
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
imp 18306 18312
imp 18313 89
imp 18314 104
imp 18302 18315
all 18316
= 169 17954
imp 18318 89
all 18319
imp 18320 89
+ 17959 17
= 389 18322
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
imp 18321 18327
imp 18328 89
imp 17967 104
imp 18329 18330
all 18331
all 18332
= 398 329
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
imp 327 18338
imp 18339 89
= 398 341
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
imp 340 18345
imp 18346 89
imp 18347 104
imp 18340 18348
all 18349
all 18350
all 18351
spec 354 112 3624
spec 18352 17 18353
spec 18333 389 18354
spec 18317 545 18355
spec 18287 1 18356
* 750 240
s 18358
= 2331 18359
imp 18360 89
all 18361
imp 18362 89
* 1 18359
+ 18364 389
= 545 18365
imp 18366 89
all 18367
imp 18368 89
imp 18369 89
imp 18363 18370
imp 18371 89
= 15932 750
imp 18373 89
all 18374
imp 18375 89
= 13807 1665
imp 18377 89
all 18378
imp 18379 89
* 1665 545
s 18381
= 7 18382
imp 18383 89
all 18384
imp 18385 89
* 1 18382
+ 18387 5
= 389 18388
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
imp 18386 18393
imp 18394 89
imp 18395 18285
imp 18380 18396
spec 17937 389 3624
spec 18397 545 18398
spec 92 2330 3624
mp 18376 18399 18400
mp 18372 18401 3624
mp 18258 18357 18402
= 169 1931
imp 18404 89
all 18405
imp 18406 89
* 1 1931
+ 18408 17
= 240 18409
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
imp 18407 18414
imp 18415 89
subst 18416 5 389 3624 3624
mp 18246 18403 18417
subst 18231 545 1 18418 3624
subst 18213 389 5 18214 18419
mp 468 3624 18420
intro 18421
mp 17880 18194 18422
intro 18423
dne 18424
intro 18425
intro 18426
gen 18427
gen 18428
mp 17098 3624 18429
mp 17661 18430 3624
intro 18431
mp 17664 17878 18432
intro 18433
mp 17667 17835 18434
intro 18435
mp 17833 17834 18436
intro 18437
intro 18438
mp 17690 3624 3624
intro 18440
intro 18441
mp 17692 3624 18442
intro 18443
dne 18444
mp 17690 18439 18445
intro 18446
mp 17661 3624 3624
intro 18448
intro 18449
mp 17692 3624 18450
intro 18451
dne 18452
mp 17661 18447 18453
intro 18454
mp 17693 18455 3624
mp 17799 3624 18456
intro 18457
gen 18458
mp 17695 3624 18459
intro 18460
dne 18461
mp 17765 3624 18462
intro 18463
gen 18464
mp 17698 17738 18465
intro 18466
dne 18467
intro 18468
mp 2093 3624 3624
intro 18470
intro 18471
mp 2174 3624 18472
intro 18473
dne 18474
mp 2093 18469 18475
intro 18476
mp 2172 3624 3624
intro 18478
intro 18479
mp 2174 3624 18480
intro 18481
dne 18482
mp 2172 18477 18483
intro 18484
mp 2175 3624 3624
intro 18486
intro 18487
mp 2177 3624 18488
intro 18489
dne 18490
mp 2175 18485 18491
intro 18492
mp 2177 3624 15300
intro 18494
dne 18495
mp 444 18493 18496
intro 18497
mp 2178 18498 3624
mp 17673 3624 18499
intro 18500
gen 18501
mp 2180 3624 18502
intro 18503
dne 18504
mp 17646 3624 18505
intro 18506
gen 18507
mp 2183 3624 18508
intro 18509
dne 18510
intro 18511
gen 18512
gen 18513
mp 2221 17619 18514
intro 18515
* 261 389
s 18517
= 7 18518
imp 18519 89
all 18520
imp 18521 89
* 1 18518
+ 18523 5
= 398 18524
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
imp 18522 18529
imp 18530 89
imp 18531 89
all 18532
imp 2144 89
all 18534
imp 18535 89
= 880 300
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
imp 298 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
all 18546
spec 1847 545 3624
spec 18547 240 18548
spec 18536 5 18549
= 169 18518
imp 18551 89
all 18552
imp 18553 89
+ 18523 17
= 398 18555
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
imp 18554 18560
imp 18561 89
* 238 398
s 18563
= 7 18564
imp 18565 89
all 18566
imp 18567 89
* 1 18564
+ 18569 5
= 393 18570
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
imp 18568 18575
imp 18576 89
* 238 545
s 18578
= 169 18579
imp 18580 89
all 18581
imp 18582 89
* 1 18579
+ 18584 17
= 389 18585
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
imp 18583 18590
imp 18591 89
= 7 18579
imp 18593 89
all 18594
imp 18595 89
+ 18584 5
= 389 18597
imp 18598 89
all 18599
imp 18600 89
imp 18601 89
imp 18596 18602
imp 18603 89
imp 18604 104
imp 18592 18605
* 241 389
s 18607
= 169 18608
imp 18609 89
all 18610
imp 18611 89
* 1 18608
+ 18613 17
= 398 18614
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
imp 18612 18619
imp 18620 89
= 7 18608
imp 18622 89
all 18623
imp 18624 89
+ 18613 5
= 398 18626
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
imp 18625 18631
imp 18632 89
imp 18633 104
imp 18621 18634
all 18635
* 261 398
s 18637
= 169 18638
imp 18639 89
all 18640
imp 18641 89
* 1 18638
+ 18643 17
= 393 18644
imp 18645 89
all 18646
imp 18647 89
imp 18648 89
imp 18642 18649
imp 18650 89
= 7 18638
imp 18652 89
all 18653
imp 18654 89
+ 18643 5
= 393 18656
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
imp 18655 18661
imp 18662 89
imp 18663 104
imp 18651 18664
all 18665
all 18666
= 880 329
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
imp 327 18672
imp 18673 89
= 880 341
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 340 18679
imp 18680 89
imp 18681 104
imp 18674 18682
all 18683
all 18684
all 18685
spec 354 240 3624
spec 18686 127 18687
spec 18667 17 18688
spec 18636 1 18689
spec 18606 5 18690
= 372 127
imp 18692 89
all 18693
imp 18694 89
= 239 240
imp 18696 89
all 18697
imp 18698 89
imp 18577 18604
imp 18699 18700
imp 2097 18037
all 18702
spec 18703 17 3624
spec 18701 1 18704
mp 18695 18705 3624
mp 18531 18706 3624
mp 15006 18691 18707
mp 15188 18708 3624
subst 18577 1 5 18709 3624
mp 18562 3624 18710
intro 18711
gen 18712
mp 18533 18550 18713
intro 18714
dne 18715
intro 18716
intro 18717
intro 18718
gen 18719
gen 18720
gen 18721
gen 18722
gen 18723
gen 18724
gen 18725
mp 2169 18516 18726
intro 18727
imp 1874 1811
imp 1772 18729
all 18730
+ 240 17
+ 18732 1
= 18733 5
imp 18734 89
all 18735
imp 18736 89
imp 18737 89
imp 18731 18738
imp 18739 89
imp 18740 89
imp 1772 18741
imp 18742 89
imp 18743 89
all 18744
+ 2555 1
= 18746 5
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
imp 1814 18751
imp 18752 89
imp 18753 89
imp 1772 18754
imp 18755 89
imp 18756 89
all 18757
imp 18758 89
spec 1824 113 3624
spec 18759 5 18760
imp 2144 307
imp 2256 18762
all 18763
all 18764
imp 18765 89
imp 2312 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
imp 2112 2065
imp 2097 18775
all 18776
all 18777
imp 18778 89
all 18779
imp 15482 1811
imp 1772 18781
all 18782
= 2337 5
imp 18784 89
all 18785
imp 18786 89
imp 2144 2065
imp 2256 18788
all 18789
all 18790
imp 18791 89
all 18792
imp 18793 89
imp 18787 18794
imp 18783 18795
imp 1772 18796
imp 18036 2065
imp 2002 18798
all 18799
all 18800
imp 18801 89
all 18802
imp 18803 89
imp 6737 18804
imp 1814 18805
imp 1772 18806
all 18807
= 427 2010
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
imp 2008 18813
imp 18814 89
imp 18815 2065
imp 2002 18816
all 18817
all 18818
imp 18819 89
all 18820
imp 18821 89
imp 6791 18822
imp 1814 18823
imp 1772 18824
all 18825
all 18826
spec 2078 127 3624
spec 18827 112 18828
spec 18808 17 18829
spec 18797 1 18830
mp 1772 18831 3624
mp 18731 18832 3624
= 8788 18732
imp 18834 89
all 18835
imp 18836 89
= 2337 2555
imp 18838 89
all 18839
imp 18840 89
imp 18750 18787
imp 18841 18842
= 6733 17
imp 18844 89
all 18845
imp 18846 89
imp 108 6737
imp 18847 18848
all 18849
spec 125 127 3624
spec 18850 6684 18851
spec 18843 1 18852
= 6684 6684
spec 18835 5 3624
refl 6684
law 18856
mp 18854 18855 18857
intro 18858
mp 18837 18853 18859
mp 18737 18860 3624
mp 15477 18833 18861
imp 18036 307
imp 541 18863
all 18864
all 18865
imp 18866 89
imp 7029 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
= 239 17577
imp 18876 89
all 18877
imp 18878 89
* 1 17577
+ 18880 127
= 5 18881
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
imp 18879 18886
imp 18887 89
= 127 17679
imp 18889 89
all 18890
imp 18891 89
imp 18892 89
imp 17677 18893
imp 18894 89
= 112 17679
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
imp 17677 18900
imp 18901 89
imp 18895 18902
imp 2256 18903
all 18904
all 18905
imp 18906 89
imp 18888 18907
imp 18908 89
imp 18909 89
all 18910
imp 15482 1922
imp 1772 18912
all 18913
= 8 545
imp 18915 89
all 18916
imp 18917 89
imp 18918 1988
imp 1772 18919
all 18920
* 546 127
s 18922
= 169 18923
imp 18924 89
all 18925
imp 18926 89
* 1 18923
+ 18928 17
= 5 18929
imp 18930 89
all 18931
imp 18932 89
imp 18933 89
imp 18927 18934
imp 18935 89
= 240 2010
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
imp 2008 18941
imp 18942 89
imp 18943 2024
imp 541 18944
all 18945
all 18946
imp 18947 89
imp 18936 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 1807 18953
imp 18921 18954
imp 1984 18955
imp 1807 1878
imp 1772 18957
all 18958
= 5 15181
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
imp 15180 18964
imp 18965 89
= 545 2105
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
imp 2103 18971
imp 18972 89
= 112 2105
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
imp 2103 18978
imp 18979 89
imp 18973 18980
imp 2002 18981
all 18982
all 18983
imp 18984 89
imp 18966 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 1874 18990
imp 18959 18991
imp 1870 18992
all 18993
spec 2040 1 3624
spec 2039 5 18995
spec 18994 112 18996
spec 18956 17 18997
mp 1768 18998 3624
mp 18914 18999 3624
= 18746 17
imp 19001 89
all 19002
imp 19003 89
= 113 2555
imp 19005 89
all 19006
imp 19007 89
= 128 405
imp 19009 89
all 19010
imp 19011 89
+ 405 1
= 19013 5
imp 19014 89
all 19015
imp 19016 89
imp 19017 2050
imp 19012 19018
= 8788 17
imp 19020 89
all 19021
imp 19022 89
imp 108 15477
imp 19023 19024
all 19025
spec 125 17 3624
spec 19026 18732 19027
spec 19019 5 19028
+ 17 240
= 19030 18732
spec 19006 240 3624
spec 6872 240 6873
mp 19031 19032 19033
intro 19034
mp 19008 19029 19035
mp 19004 19036 3624
mp 117 19000 19037
= 3673 3946
imp 19039 89
all 19040
imp 19041 89
+ 3951 545
= 17 19043
imp 19044 89
all 19045
imp 19046 89
imp 19047 89
imp 19042 19048
imp 19049 89
imp 18059 307
imp 13674 19051
all 19052
all 19053
imp 19054 89
imp 19050 19055
imp 19056 89
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
all 19061
imp 19062 89
spec 19061 1 3624
imp 2144 18902
imp 2256 19065
all 19066
all 19067
imp 19068 89
imp 18888 19069
imp 19070 89
spec 18870 17 3624
mp 18888 3624 3624
= 240 17960
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
imp 17958 19078
imp 19079 89
= 127 17960
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
imp 17958 19085
imp 19086 89
imp 19080 19087
imp 15051 19088
= 240 2105
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
imp 2103 19094
imp 19095 89
imp 18973 19096
imp 13674 19097
all 19098
spec 19099 5 3624
spec 19089 1 19100
mp 2256 19101 3624
* 261 393
s 19103
= 7 19104
imp 19105 89
all 19106
imp 19107 89
* 1 19104
+ 19109 5
= 880 19110
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
imp 19108 19115
imp 19116 89
imp 19117 19080
imp 15051 19118
imp 18059 18973
imp 13674 19120
all 19121
spec 19122 5 3624
spec 19119 1 19123
mp 2256 19124 3624
mp 2144 19125 3624
mp 18895 19102 19126
intro 19127
intro 19128
gen 19129
gen 19130
mp 19068 19073 19131
intro 19132
mp 19071 19072 19133
intro 19134
mp 18872 19064 19135
intro 19136
intro 19137
mp 18906 3624 3624
intro 19139
intro 19140
mp 18908 3624 19141
intro 19142
dne 19143
mp 18906 19138 19144
intro 19145
intro 19073
intro 19147
mp 18908 3624 19148
intro 19149
dne 19150
mp 18888 19146 19151
intro 19152
mp 18909 19153 3624
mp 19063 3624 19154
intro 19155
gen 19156
mp 18911 19038 19157
intro 19158
dne 19159
mp 18875 3624 19160
intro 19161
gen 19162
mp 18780 18862 19163
intro 19164
dne 19165
intro 19166
mp 18737 3624 3624
intro 19168
intro 19169
mp 18739 3624 19170
intro 19171
dne 19172
mp 18737 19167 19173
intro 19174
mp 18731 3624 3624
intro 19176
intro 19177
mp 18739 3624 19178
intro 19179
dne 19180
mp 18731 19175 19181
intro 19182
mp 18740 3624 3624
intro 19184
intro 19185
mp 18742 3624 19186
intro 19187
dne 19188
mp 18740 19183 19189
intro 19190
mp 1772 3624 3624
intro 19192
intro 19193
mp 18742 3624 19194
intro 19195
dne 19196
mp 1772 19191 19197
intro 19198
mp 18743 19199 3624
mp 18774 3624 19200
intro 19201
gen 19202
mp 18745 18761 19203
intro 19204
dne 19205
gen 19206
gen 19207
gen 19208
gen 19209
mp 2129 18728 19210
intro 19211
= 169 127
imp 19213 89
all 19214
imp 19215 89
imp 2112 18902
imp 19216 19217
all 19218
all 19219
imp 19220 89
all 19221
imp 19222 89
imp 1807 19223
all 19224
= 25 17
imp 19226 89
all 19227
imp 19228 89
spec 19224 5 3624
spec 92 5 3624
mp 19229 19230 19231
intro 19232
= 169 238
imp 19234 89
all 19235
imp 19236 89
imp 19237 19217
all 19238
all 19239
imp 19240 89
all 19241
imp 19242 89
imp 1929 19243
imp 19224 19244
all 19245
= 2 17
imp 19247 89
all 19248
imp 19249 89
imp 1744 2066
all 19251
all 19252
imp 19253 89
all 19254
imp 19255 89
imp 19250 19256
ind 19224
= 0 300
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
imp 298 19263
imp 19264 89
imp 17686 19265
imp 1744 19266
all 19267
all 19268
spec 19254 0 3624
= 169 17
imp 19271 89
all 19272
imp 19273 89
spec 181 5 3624
= 372 0
imp 19276 89
all 19277
imp 19278 89
imp 97 15055
imp 19279 19280
spec 15068 0 15069
spec 19281 5 19282
mp 1744 19283 3624
spec 97 5 3624
mp 19250 19284 19285
mp 19274 19275 19286
intro 19287
dne 19288
intro 19289
intro 19290
gen 19291
gen 19292
mp 19269 19270 19293
intro 19294
intro 19295
mp 19257 19258 19296
mp 1807 3624 3624
= 169 241
imp 19299 89
all 19300
imp 19301 89
imp 2144 2024
imp 19302 19303
all 19304
all 19305
imp 19306 89
all 19307
imp 19308 89
imp 17967 89
all 19310
imp 2112 89
all 19312
imp 19313 89
= 393 300
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
imp 298 19319
imp 19320 89
imp 19321 89
all 19322
imp 19323 89
all 19324
spec 1847 240 3624
spec 19325 127 19326
spec 19314 5 19327
imp 18036 18980
imp 2188 19329
all 19330
all 19331
imp 19332 89
all 19333
imp 19334 89
* 238 240
s 19336
= 169 19337
imp 19338 89
all 19339
imp 19340 89
* 1 19337
+ 19342 17
= 5 19343
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
imp 19341 19348
imp 19349 89
imp 19096 18980
imp 2097 19351
all 19352
all 19353
imp 19354 89
imp 19350 19355
imp 19356 89
imp 19357 89
all 19358
= 356 240
imp 19360 89
all 19361
imp 19362 89
= 59 545
imp 19364 89
all 19365
imp 19366 89
imp 15482 19367
imp 1772 19368
all 19369
* 241 545
s 19371
= 169 19372
imp 19373 89
all 19374
imp 19375 89
* 1 19372
+ 19377 17
= 5 19378
imp 19379 89
all 19380
imp 19381 89
imp 19382 89
imp 19376 19383
imp 19384 89
= 545 2137
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
imp 2135 19390
imp 19391 89
= 112 2137
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
imp 2135 19397
imp 19398 89
imp 19392 19399
imp 2256 19400
all 19401
all 19402
imp 19403 89
imp 19385 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 15482 19409
imp 19370 19410
imp 19363 19411
= 356 545
imp 19413 89
all 19414
imp 19415 89
= 59 389
imp 19417 89
all 19418
imp 19419 89
imp 1807 19420
imp 1772 19421
all 19422
= 5 18555
imp 19424 89
all 19425
imp 19426 89
imp 19427 89
imp 18554 19428
imp 19429 89
= 389 18029
imp 19431 89
all 19432
imp 19433 89
imp 19434 89
imp 18027 19435
imp 19436 89
= 112 18029
imp 19438 89
all 19439
imp 19440 89
imp 19441 89
imp 18027 19442
imp 19443 89
imp 19437 19444
imp 2002 19445
all 19446
all 19447
imp 19448 89
imp 19430 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
imp 18918 19454
imp 19423 19455
imp 19416 19456
all 19457
= 398 2010
imp 19459 89
all 19460
imp 19461 89
imp 19462 89
imp 2008 19463
imp 19464 89
imp 19465 2024
imp 2002 19466
all 19467
all 19468
imp 19469 89
imp 1998 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 1807 19475
imp 1991 19476
imp 1984 19477
all 19478
all 19479
spec 2040 5 3624
spec 19480 112 19481
spec 19458 17 19482
spec 19412 1 19483
mp 1870 19484 3624
= 8 389
imp 19486 89
all 19487
imp 19488 89
imp 19489 19367
imp 1772 19490
spec 19491 1 3624
mp 1772 19492 3624
= 128 545
imp 19494 89
all 19495
imp 19496 89
= 25 240
imp 19498 89
all 19499
imp 19500 89
imp 15477 108
imp 19501 19502
spec 125 1 3624
spec 124 112 19504
spec 19503 240 19505
mp 1874 19506 3624
mp 19497 19507 3624
mp 18918 19493 19508
intro 19509
intro 19510
gen 19511
mp 1881 19485 19512
= 6733 127
imp 19514 89
all 19515
imp 19516 89
imp 6791 108
imp 18176 19518
spec 124 545 19504
spec 19519 112 19520
* 238 389
s 19522
= 7 19523
imp 19524 89
all 19525
imp 19526 89
* 1 19523
+ 19528 5
= 398 19529
imp 19530 89
all 19531
imp 19532 89
imp 19533 89
imp 19527 19534
imp 19535 89
= 8 398
imp 19537 89
all 19538
imp 19539 89
imp 19536 19540
= 8 393
imp 19542 89
all 19543
imp 19544 89
imp 2144 19545
all 19546
= 8 880
imp 19548 89
all 19549
imp 19550 89
imp 18543 19551
all 19552
all 19553
spec 2045 545 3624
spec 19554 240 19555
spec 19547 17 19556
spec 19541 1 19557
mp 17967 19558 3624
mp 19489 19521 19559
mp 19517 19560 3624
mp 1874 19513 19561
imp 18059 19399
imp 14351 19563
all 19564
all 19565
imp 19566 89
all 19567
imp 19568 89
spec 19567 1 3624
= 5 240
imp 19571 89
= 372 389
imp 19573 89
all 19574
imp 19575 89
= 545 18656
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
imp 18655 19581
imp 19582 89
= 127 18656
imp 19584 89
all 19585
imp 19586 89
imp 19587 89
imp 18655 19588
imp 19589 89
imp 19583 19590
imp 19576 19591
= 240 18029
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
imp 18027 19597
imp 19598 89
imp 19437 19599
imp 541 19600
all 19601
spec 19602 5 3624
spec 19592 1 19603
mp 2097 19604 3624
* 261 880
s 19606
= 7 19607
imp 19608 89
all 19609
imp 19610 89
* 1 19607
+ 19612 5
= 427 19613
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
imp 19611 19618
imp 19619 89
imp 19620 19583
imp 19576 19621
imp 18083 19437
imp 541 19623
all 19624
spec 19625 5 3624
spec 19622 1 19626
mp 2097 19627 3624
mp 18036 19628 3624
mp 19096 19605 19629
intro 19630
spec 18179 240 18180
spec 18186 240 18187
mp 2188 19633 3624
mp 16514 19632 19634
mp 19572 19635 3624
mp 2097 19631 19636
mp 18980 3624 19637
intro 19638
* 6 398
s 19640
= 169 19641
imp 19642 89
all 19643
imp 19644 89
* 1 19641
+ 19646 17
= 127 19647
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
imp 19645 19652
imp 19653 89
subst 8826 5 240 3624 8947
* 546 393
s 19656
= 7 19657
imp 19658 89
all 19659
imp 19660 89
* 1 19657
+ 19662 5
= 880 19663
imp 19664 89
all 19665
imp 19666 89
imp 19667 89
imp 19661 19668
imp 19669 89
* 2330 398
s 19671
= 7 19672
imp 19673 89
all 19674
imp 19675 89
* 1 19672
+ 19677 5
= 127 19678
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
imp 19676 19683
imp 19684 89
= 239 19657
imp 19686 89
all 19687
imp 19688 89
+ 19662 127
= 880 19690
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
imp 19689 19695
imp 19696 89
* 2330 880
s 19698
= 473 19699
imp 19700 89
all 19701
imp 19702 89
* 1 19699
+ 19704 240
= 427 19705
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
imp 19703 19710
imp 19711 89
= 7 19699
imp 19713 89
all 19714
imp 19715 89
+ 19704 5
= 427 19717
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
imp 19716 19722
imp 19723 89
imp 19724 8824
imp 19712 19725
* 750 427
s 19727
= 169 19728
imp 19729 89
all 19730
imp 19731 89
* 1 19728
+ 19733 17
= 604 19734
imp 19735 89
all 19736
imp 19737 89
imp 19738 89
imp 19732 19739
imp 19740 89
= 7 19728
imp 19742 89
all 19743
imp 19744 89
+ 19733 5
= 604 19746
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
imp 19745 19751
imp 19752 89
imp 19753 104
imp 19741 19754
all 19755
* 261 604
s 19757
= 169 19758
imp 19759 89
all 19760
imp 19761 89
* 1 19758
+ 19763 17
= 406 19764
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
imp 19762 19769
imp 19770 89
= 7 19758
imp 19772 89
all 19773
imp 19774 89
+ 19763 5
= 406 19776
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
imp 19775 19781
imp 19782 89
imp 19783 104
imp 19771 19784
all 19785
all 19786
= 400 329
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
imp 327 19792
imp 19793 89
= 400 341
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
imp 340 19799
imp 19800 89
imp 19801 104
imp 19794 19802
all 19803
all 19804
all 19805
spec 354 393 3624
spec 19806 398 19807
spec 19787 240 19808
spec 19756 112 19809
spec 19726 1 19810
mp 19697 19811 3624
mp 19670 19812 3624
subst 19685 112 1 19813 3624
intro 19814
* 6 880
s 19816
= 169 19817
imp 19818 89
all 19819
imp 19820 89
* 1 19817
+ 19822 17
= 427 19823
imp 19824 89
all 19825
imp 19826 89
imp 19827 89
imp 19821 19828
imp 19829 89
subst 13967 240 5 19655 14097
subst 19830 5 240 19831 3624
mp 19670 19815 19832
subst 19654 240 5 19655 19833
mp 18980 3624 19834
intro 19835
mp 19572 19639 19836
intro 19837
dne 19838
intro 19839
intro 19840
gen 19841
gen 19842
mp 19332 19570 19843
intro 19844
intro 19845
mp 19354 3624 3624
intro 19847
intro 19848
mp 19356 3624 19849
intro 19850
dne 19851
mp 19354 19846 19852
intro 19853
mp 19350 3624 3624
intro 19855
intro 19856
mp 19356 3624 19857
intro 19858
dne 19859
mp 19350 19854 19860
intro 19861
mp 19357 19862 3624
mp 19569 3624 19863
intro 19864
gen 19865
mp 19359 19562 19866
intro 19867
dne 19868
mp 19335 3624 19869
intro 19870
gen 19871
mp 19311 19328 19872
intro 19873
dne 19874
mp 19309 3624 19875
intro 19876
gen 19877
mp 19222 19298 19878
intro 19879
dne 19880
intro 19881
= 25 168
imp 19883 89
all 19884
imp 19885 89
imp 186 108
imp 19886 19887
spec 124 193 19504
spec 19888 17 19889
spec 102 1 3624
mp 102 19890 19891
mp 1929 19892 3624
mp 1807 19882 19893
intro 19894
intro 19895
gen 19896
mp 19246 19297 19897
mp 19225 19233 19898
intro 19899
intro 19900
intro 19901
gen 19902
gen 19903
gen 19904
gen 19905
mp 2079 19212 19906
intro 19907
mp 304 3624 3624
intro 19909
intro 19910
mp 306 3624 19911
intro 19912
dne 19913
+ 5 299
= 19915 127
spec 19499 299 3624
* 5 323
+ 17 19918
= 19919 1
subst 12034 127 300 3624 12036
= 25 42
spec 15 5 3624
spec 19922 299 19923
subst 19920 300 127 19921 19924
mp 19916 19917 19925
intro 19926
mp 19501 3624 19927
intro 19928
gen 19929
mp 303 19914 19930
intro 19931
dne 19932
intro 19933
gen 19934
gen 19935
gen 19936
gen 19937
mp 2046 19908 19938
intro 19939
* 6 240
s 19941
* 19942 1
* 19337 17
s 19944
= 19943 19945
imp 19946 89
all 19947
imp 19948 89
imp 6669 19949
all 19950
imp 19951 89
all 19952
imp 204 1878
imp 1772 19954
all 19955
* 6 545
s 19957
* 19958 1
* 17954 17
s 19960
= 19959 19961
imp 19962 89
all 19963
imp 19964 89
imp 1929 19965
all 19966
imp 19967 89
all 19968
imp 19969 89
imp 19956 19970
imp 1870 19971
spec 1946 17 3624
spec 19972 5 19973
mp 1984 19974 3624
mp 1991 19975 3624
= 372 19337
imp 19977 89
all 19978
imp 19979 89
+ 19342 112
= 5 19981
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
imp 19980 19986
imp 19987 89
imp 2112 18980
imp 2097 19989
all 19990
all 19991
imp 19992 89
imp 19988 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
* 323 5
s 19999
* 322 240
+ 20001 17
* 20000 20002
+ 240 20003
= 20004 329
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
imp 327 20009
imp 20010 89
* 19372 112
s 20012
* 19371 389
+ 20014 127
* 20013 20015
+ 389 20016
= 20017 2010
imp 20018 89
all 20019
imp 20020 89
imp 20021 89
imp 2008 20022
imp 20023 89
imp 2017 20024
imp 2002 20025
all 20026
all 20027
imp 20028 89
imp 20011 20029
imp 20030 89
s 308
* 293 127
+ 20033 5
* 20032 20034
+ 127 20035
spec 19996 20036 3624
= 25 322
imp 20038 89
all 20039
imp 20040 89
imp 121 18185
spec 175 5 3624
spec 20042 293 20043
= 128 322
imp 20045 89
all 20046
imp 20047 89
= 25 127
imp 20049 89
all 20050
imp 20051 89
= 113 240
imp 20053 89
all 20054
imp 20055 89
imp 15477 121
imp 20056 20057
= 128 17
imp 20059 89
all 20060
imp 20061 89
imp 108 2050
imp 20062 20063
all 20064
spec 125 5 3624
spec 20065 112 20066
spec 20058 293 20067
mp 20052 20068 3624
+ 17856 1
= 20070 322
imp 20071 89
all 20072
imp 20073 89
= 128 17856
imp 20075 89
all 20076
imp 20077 89
* 51 240
= 8788 20079
imp 20080 89
all 20081
imp 20082 89
+ 20079 1
= 20084 5
imp 20085 89
all 20086
imp 20087 89
imp 20088 15477
imp 20083 20089
= 2337 17
imp 20091 89
all 20092
imp 20093 89
imp 108 18787
imp 20094 20095
all 20096
spec 125 112 3624
spec 20097 15353 20098
spec 20090 293 20099
= 112 15353
imp 8824 15477
spec 110 112 3624
spec 20102 15353 20103
= 1 17856
spec 56 112 3624
refl 15353
law 20107
subst 20105 15353 112 20106 20108
mp 20101 20104 20109
mp 20078 20100 20110
= 128 127
imp 20112 89
all 20113
imp 20114 89
= 20084 246
imp 20116 89
all 20117
imp 20118 89
imp 15477 20119
imp 17271 20120
= 356 241
imp 20122 89
all 20123
imp 20124 89
+ 14949 1
= 20126 2260
imp 20127 89
all 20128
imp 20129 89
imp 108 20130
imp 20125 20131
all 20132
= 20126 148
imp 20134 89
all 20135
imp 20136 89
imp 108 20137
imp 1984 20138
all 20139
all 20140
spec 157 51 3624
spec 20141 168 20142
spec 20133 112 20143
spec 20121 112 20144
mp 17267 20145 17280
spec 92 112 3624
mp 20115 20146 20147
mp 20074 20111 20148
mp 20048 20069 20149
mp 20041 20044 20150
mp 327 3624 20151
* 1 20034
+ 20153 127
* 20154 294
+ 20155 5
= 20036 20156
spec 20006 20154 3624
s 1961
* 20159 20002
+ 240 20160
* 1 20002
+ 20162 240
* 20163 323
+ 20164 17
= 20161 20165
* 19337 1
s 20167
* 19336 545
+ 20169 5
* 20168 20170
+ 545 20171
* 1 20170
+ 20173 545
* 20174 19337
+ 20175 5
= 20172 20176
all 20177
* 19372 1
s 20179
* 19371 17
+ 20181 5
* 20180 20182
+ 17 20183
* 1 20182
+ 20185 17
* 20186 19372
+ 20187 5
= 20184 20188
all 20189
all 20190
spec 1959 293 3624
spec 20191 127 20192
spec 20178 5 20193
spec 20166 1 20194
mp 20157 20158 20195
intro 20196
mp 20008 20152 20197
intro 20198
mp 20011 3624 20199
* 2004 1
= 20201 20016
imp 20202 89
all 20203
imp 20204 89
* 18518 1
= 20206 5
imp 20207 89
all 20208
imp 20209 89
+ 398 5
= 20211 18555
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
imp 18554 20216
imp 20217 89
imp 20210 20218
imp 18562 20219
+ 20169 112
* 19945 20221
= 169 18564
imp 20223 89
all 20224
imp 20225 89
+ 18569 17
= 393 20227
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
imp 20226 20232
imp 20233 89
* 18564 1
= 20235 5
imp 20236 89
all 20237
imp 20238 89
+ 393 5
= 20240 20227
imp 20241 89
all 20242
imp 20243 89
imp 20244 89
imp 20226 20245
imp 20246 89
imp 20239 20247
imp 20234 20248
all 20249
= 169 19104
imp 20251 89
all 20252
imp 20253 89
+ 19109 17
= 880 20255
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
imp 20254 20260
imp 20261 89
* 19104 1
= 20263 5
imp 20264 89
all 20265
imp 20266 89
+ 880 5
= 20268 20255
imp 20269 89
all 20270
imp 20271 89
imp 20272 89
imp 20254 20273
imp 20274 89
imp 20267 20275
imp 20262 20276
all 20277
all 20278
= 427 329
imp 20280 89
all 20281
imp 20282 89
imp 20283 89
imp 327 20284
imp 20285 89
+ 427 5
= 20287 329
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
imp 327 20292
imp 20293 89
imp 1965 20294
imp 20286 20295
all 20296
all 20297
all 20298
spec 1979 545 3624
spec 20299 240 20300
spec 20279 5 20301
spec 20250 1 20302
spec 20220 20222 20303
mp 2017 20304 3624
= 20201 20013
imp 20306 89
all 20307
imp 20308 89
* 546 389
s 20310
* 20311 127
s 20312
= 20206 20313
imp 20314 89
all 20315
imp 20316 89
* 20313 5
= 20206 20318
imp 20319 89
all 20320
imp 20321 89
imp 20317 20322
= 20235 17
imp 20324 89
all 20325
imp 20326 89
= 20235 69
imp 20328 89
all 20329
imp 20330 89
imp 20327 20331
all 20332
spec 1792 19942 3624
spec 20333 19945 20334
spec 20323 20221 20335
* 6 389
s 20337
* 20338 1
= 20339 20313
imp 20340 89
all 20341
imp 20342 89
imp 3069 20343
spec 20344 5 3624
mp 2002 20345 3624
mp 20309 20336 20346
mp 20205 20305 20347
intro 20348
intro 20349
gen 20350
gen 20351
mp 20028 20200 20352
intro 20353
mp 20031 20037 20354
intro 20355
mp 19998 3624 20356
intro 20357
gen 20358
mp 19953 19976 20359
intro 20360
dne 20361
intro 20362
intro 20363
intro 20364
gen 20365
gen 20366
gen 20367
gen 20368
mp 2041 19940 20369
intro 20370
mp 327 3624 3624
intro 20372
intro 20373
mp 335 3624 20374
intro 20375
dne 20376
mp 327 3624 20377
mp 333 3624 3624
intro 20379
intro 20380
mp 335 3624 20381
intro 20382
dne 20383
= 4591 19981
imp 20385 89
all 20386
imp 20387 89
= 20167 17
imp 20389 89
all 20390
+ 19377 127
= 5992 20392
imp 20393 89
all 20394
imp 20395 89
* 8 19337
+ 20397 112
= 4591 20398
spec 20394 8 3624
* 18 19372
+ 20401 127
= 6871 20402
* 5 19337
+ 20404 112
subst 13806 545 20405 3624 13963
* 17 19372
+ 20407 127
+ 20408 1
= 20409 20402
* 19372 5
= 1 20411
refl 20167
law 20413
subst 20412 20167 17 3624 20414
subst 12140 17 20167 20415 12890
+ 20408 20411
= 20417 1
* 127 240
* 1 20419
* 5 20419
+ 14737 112
+ 20421 20422
+ 5 20423
+ 14530 20424
+ 20420 20425
+ 1 20426
= 1 20402
= 20402 1
+ 20421 14737
+ 5 20430
+ 14530 20431
+ 20420 20432
+ 1 20433
+ 20434 112
* 240 545
* 5 20436
* 17 20436
+ 20438 14738
+ 17 20439
+ 2694 20440
+ 20437 20441
+ 5 20442
+ 20443 127
= 20444 1
+ 20433 112
+ 1 20446
+ 20442 127
+ 5 20448
= 20449 8
= 20448 1
+ 20432 112
+ 20420 20452
+ 20441 127
+ 20437 20454
+ 20437 1
= 20455 20456
= 20454 1
+ 20431 112
+ 14530 20459
+ 20440 127
+ 2694 20461
+ 2694 1
= 20462 20463
= 20461 1
+ 20430 112
+ 5 20466
+ 20439 127
+ 17 20468
= 20469 25
+ 20439 1
+ 14738 1
+ 20438 20472
= 20471 20473
* 545 389
* 112 20475
+ 20476 5
+ 20477 1
+ 20476 8
= 20478 20479
all 20480
spec 23 20421 3624
spec 20481 14737 20482
spec 20474 112 20483
refl 20467
law 20485
subst 20470 20466 20423 20484 20486
+ 20440 1
+ 17 20471
= 20488 20489
spec 6866 20430 6867
spec 20490 112 20491
subst 20465 20467 20424 20487 20492
refl 20460
law 20494
subst 20464 20459 20424 20493 20495
+ 20441 1
+ 2694 20488
= 20497 20498
+ 16386 5
+ 20500 1
+ 16386 8
= 20501 20502
all 20503
spec 23 14530 3624
spec 20504 20431 20505
spec 20499 112 20506
subst 20458 20460 20425 20496 20507
refl 20453
law 20509
subst 20457 20452 20425 20508 20510
+ 20442 1
+ 20437 20497
= 20512 20513
* 17 20475
+ 20515 5
+ 20516 1
+ 20515 8
= 20517 20518
all 20519
spec 23 20420 3624
spec 20520 20432 20521
spec 20514 112 20522
subst 20451 20453 20426 20511 20523
refl 20447
law 20525
subst 20450 20446 20426 20524 20526
+ 20443 1
+ 5 20512
= 20528 20529
spec 23 1 3624
spec 22 20433 20531
spec 20530 112 20532
subst 20445 20447 20427 20527 20533
= 20402 3629
= 20401 1
+ 20419 240
+ 51 20537
* 13 20538
+ 20436 545
+ 51 20540
* 6859 20541
= 20542 1
+ 20420 14530
+ 1 20544
+ 20545 20431
+ 20437 2694
+ 5 20547
+ 20548 20440
= 20549 1
+ 20544 20431
+ 1 20551
+ 20547 20440
+ 5 20553
= 20554 8
+ 20547 1
+ 20437 20463
= 20556 20557
spec 20520 14530 20521
spec 20558 20431 20559
refl 20552
law 20561
subst 20555 20551 20433 20560 20562
+ 20548 1
+ 5 20556
= 20564 20565
spec 22 20544 20531
spec 20566 20431 20567
subst 20550 20552 20434 20563 20568
* 1 20538
* 5 20538
+ 20570 20571
* 5 20541
* 17 20541
+ 20573 20574
= 20575 1
+ 20545 20571
+ 20548 20574
= 20578 20564
= 20574 1
* 5 51
* 5 20537
+ 20581 20582
* 17 51
* 17 20540
+ 20584 20585
= 20586 1
+ 5 20582
+ 17 20585
= 20589 25
+ 20436 1
* 17 20591
+ 20438 70
= 20592 20593
* 112 8
+ 148 1781
= 20595 20596
all 20597
spec 74 5 3624
spec 20598 20419 20599
spec 20594 240 20600
refl 20588
law 20602
subst 20590 20582 20430 20601 20603
+ 1 20585
= 20586 20605
spec 53 5 3624
refl 20583
law 20608
subst 20606 20581 5 20607 20609
subst 20587 20588 20431 20604 20610
* 17 356
+ 20584 70
= 20612 20613
spec 20598 51 20599
spec 20614 20537 20615
subst 20580 20583 20431 20611 20616
refl 20577
law 20618
subst 20579 20571 20431 20617 20619
+ 1 20574
= 20575 20621
= 20573 1
* 1 20537
+ 52 20624
* 5 20540
+ 20581 20626
= 20627 1
+ 1 20624
+ 5 20626
= 20630 8
* 5 20591
+ 20437 59
= 20632 20633
spec 74 1 3624
spec 73 20419 20635
spec 20634 240 20636
refl 20629
law 20638
subst 20631 20624 20544 20637 20639
+ 1 20626
= 20627 20641
spec 53 1 3624
refl 20625
law 20644
subst 20642 52 1 20643 20645
subst 20628 20629 20545 20640 20646
* 5 356
+ 20581 59
= 20648 20649
spec 73 51 20635
spec 20650 20537 20651
subst 20623 20625 20545 20647 20652
refl 20572
law 20654
subst 20622 20570 20545 20653 20655
subst 20576 20577 20546 20620 20656
* 6859 1
+ 59 70
= 20658 20659
spec 80 1 3624
spec 79 5 20661
spec 20660 20538 20662
subst 20543 20572 20546 20657 20663
subst 20543 20546 20434 20569 20664
* 13 19337
* 6859 19372
= 20667 20658
= 19372 1
+ 20537 51
+ 20540 51
= 20671 1
+ 51 240
+ 20419 20673
+ 20436 356
+ 51 20591
= 20675 20676
+ 20475 8
+ 20475 1
+ 5 20679
= 20678 20680
all 20681
spec 34 20419 3624
spec 20682 51 20683
spec 20677 240 20684
+ 240 51
+ 20419 20686
+ 545 51
+ 20436 20688
= 20689 20591
+ 1 545
= 2337 20691
spec 15 240 3624
spec 20692 51 20693
refl 20687
law 20695
subst 20690 20686 20673 20694 20696
+ 20540 1
+ 20436 2337
= 20698 20699
+ 20475 5
+ 20701 1
= 20702 20678
all 20703
spec 23 20419 3624
spec 20704 240 20705
spec 20700 51 20706
subst 20672 20687 20674 20697 20707
subst 20672 20674 20538 20685 20708
s 20537
= 1 20671
+ 20537 0
s 20712
+ 20540 0
s 20714
= 20715 193
add0 20537
law 20717
refl 20713
law 20719
subst 20716 20712 20537 20718 20720
addS 20537 0
law 20722
subst 20672 20713 20710 20721 20723
refl 20670
law 20725
subst 20711 20670 20710 20724 20726
= 19372 193
= 19371 1
+ 51 127
* 20730 240
* 20673 545
= 20732 1
+ 240 20419
spec 20692 20419 20693
+ 20079 20419
* 51 545
+ 20737 20436
+ 1 20436
= 20738 20739
spec 56 240 3624
refl 20736
law 20742
subst 20740 20079 240 20741 20743
* 20673 1
* 240 1
+ 55 20746
= 20745 20747
+ 51 5
* 20749 1
+ 55 59
= 20750 20751
all 20752
spec 80 51 3624
spec 20753 127 20754
spec 20748 240 20755
subst 20733 20736 20734 20744 20756
subst 20733 20734 20537 20735 20757
= 19371 14583
= 241 1
= 8788 16906
spec 15 127 3624
spec 20761 51 20762
= 1 20686
= 20686 1
+ 127 0
s 20766
= 6979 193
add0 127
law 20769
refl 20767
law 20771
subst 20768 20766 127 20770 20772
addS 127 0
law 20774
subst 20765 20767 238 20773 20775
refl 8739
law 20777
subst 20764 8739 238 20776 20778
subst 20760 8739 20730 20763 20779
refl 19336
law 20781
subst 20759 238 20730 20780 20782
subst 20729 20731 20537 20758 20783
refl 19337
law 20785
subst 20728 19336 20537 20784 20786
subst 20669 20710 20670 20727 20787
subst 20669 20670 20538 20709 20788
refl 20666
law 20790
subst 20668 19337 20538 20789 20791
= 20401 19377
spec 19922 1 19923
refl 20397
law 20795
subst 20793 8 13 20794 20796
subst 20536 20666 20539 20792 20797
subst 20536 20539 20434 20665 20798
refl 20398
law 20800
subst 20535 20397 20434 20799 20801
subst 20429 20435 20427 20534 20802
subst 20428 20398 20427 20803 20801
+ 20424 20545
+ 14738 127
+ 20438 20806
+ 17 20807
+ 20808 20548
= 20809 1
+ 14530 20423
+ 20420 20811
+ 1 20812
+ 5 20813
+ 2694 20807
+ 20437 20815
+ 5 20816
+ 17 20817
= 20818 1
+ 5 20812
+ 1 20820
+ 17 20816
+ 5 20822
= 20823 8
= 20822 1
+ 5 20811
+ 20420 20826
+ 17 20815
+ 20437 20828
= 20829 20456
+ 17 20463
+ 2694 25
= 20831 20832
+ 5 113
= 6864 20834
all 20835
spec 34 5 3624
spec 20836 14530 20837
spec 20833 20423 20838
refl 20827
law 20840
subst 20830 20826 20425 20839 20841
+ 17 20456
+ 20437 25
= 20843 20844
spec 20836 20420 20837
spec 20845 20811 20846
subst 20825 20827 20426 20842 20847
refl 20821
law 20849
subst 20824 20820 20426 20848 20850
spec 20836 1 20837
spec 32 20812 20852
subst 20819 20821 20427 20851 20853
+ 20423 20545
+ 5 20855
+ 20807 20548
+ 17 20857
= 20858 25
= 20857 1
+ 14530 20422
+ 20420 20861
+ 1 20862
+ 20421 20863
+ 2694 20806
+ 20437 20865
+ 5 20866
+ 20438 20867
= 20868 1
+ 20421 20862
+ 1 20870
+ 20438 20866
+ 5 20872
= 20873 8
= 20872 1
+ 20421 20861
+ 20420 20876
+ 20438 20865
+ 20437 20878
= 20879 20456
+ 20438 20463
+ 20438 1
+ 2694 20882
= 20881 20883
+ 20476 1
+ 5 20885
= 20479 20886
all 20887
spec 34 20421 3624
spec 20888 14530 20889
spec 20884 20422 20890
refl 20877
law 20892
subst 20880 20876 20811 20891 20893
+ 20438 20456
+ 20437 20882
= 20895 20896
spec 20888 20420 20889
spec 20897 20861 20898
subst 20875 20877 20812 20894 20899
refl 20871
law 20901
subst 20874 20870 20812 20900 20902
+ 20438 8
+ 5 20882
= 20904 20905
spec 20888 1 20889
spec 20906 20862 20907
subst 20869 20871 20813 20903 20908
+ 20422 20545
+ 20421 20910
+ 20806 20548
+ 20438 20912
= 20913 20882
= 20912 1
+ 14530 112
+ 20420 20916
+ 1 20917
+ 14737 20918
+ 2694 127
+ 20437 20920
+ 5 20921
+ 14738 20922
= 20923 1
+ 14737 20917
+ 1 20925
+ 14738 20921
+ 5 20927
= 20928 8
= 20927 1
+ 14737 20916
+ 20420 20931
+ 14738 20920
+ 20437 20933
= 20934 20456
+ 14738 20463
+ 2694 20472
= 20936 20937
* 112 389
+ 20939 8
+ 20939 1
+ 5 20941
= 20940 20942
all 20943
spec 34 14737 3624
spec 20944 14530 20945
spec 20938 112 20946
refl 20932
law 20948
subst 20935 20931 20861 20947 20949
+ 14738 20456
+ 20437 20472
= 20951 20952
spec 20944 20420 20945
spec 20953 20916 20954
subst 20930 20932 20862 20950 20955
refl 20926
law 20957
subst 20929 20925 20862 20956 20958
+ 14738 8
+ 5 20472
= 20960 20961
spec 20944 1 20945
spec 20962 20917 20963
subst 20924 20926 20863 20959 20964
+ 112 20545
+ 14737 20966
+ 127 20548
+ 14738 20968
= 20969 20472
= 20968 1
+ 112 20544
+ 1 20972
+ 127 20547
+ 5 20974
= 20975 8
= 20974 1
+ 112 14530
+ 20420 20978
+ 127 2694
+ 20437 20980
= 20981 20456
spec 3630 14530 3631
refl 20979
law 20984
subst 20982 20978 20916 20983 20985
+ 127 20456
+ 20437 128
= 20987 20988
spec 8791 20420 8792
spec 20989 14530 20990
subst 20977 20979 20917 20986 20991
refl 20973
law 20993
subst 20976 20972 20917 20992 20994
spec 8791 1 8792
spec 6889 20544 20996
subst 20971 20973 20918 20995 20997
refl 20967
law 20999
subst 20970 20966 20918 20998 21000
+ 20806 1
+ 14738 128
= 21002 21003
+ 20939 5
+ 21005 1
= 21006 20940
all 21007
spec 23 14737 3624
spec 21008 112 21009
spec 21004 20545 21010
subst 20915 20967 20919 21001 21011
subst 20915 20919 20863 20965 21012
refl 20911
law 21014
subst 20914 20910 20863 21013 21015
+ 20807 1
+ 20438 21002
= 21017 21018
spec 20481 20422 20482
spec 21019 20545 21020
subst 20860 20911 20864 21016 21021
subst 20860 20864 20813 20909 21022
refl 20856
law 21024
subst 20859 20855 20813 21023 21025
+ 20808 1
+ 17 21017
= 21027 21028
spec 6866 20423 6867
spec 21029 20545 21030
subst 20810 20856 20814 21026 21031
subst 20810 20814 20427 20854 21032
+ 20424 20167
+ 20808 20411
= 21035 21027
= 20411 1
* 20538 1
* 20541 5
= 21039 1
* 20537 1
+ 55 21041
* 20540 5
+ 357 21043
= 21044 1
+ 1 21041
+ 5 21043
= 21047 8
= 21043 1
* 20419 1
+ 21050 20746
* 20436 5
+ 21052 16392
= 21053 1
+ 20420 20746
+ 20437 16392
= 21056 20456
spec 15660 1 15661
refl 21055
law 21059
subst 21057 20746 14530 21058 21060
+ 1 16392
= 21053 21062
= 21052 1
* 127 14530
* 240 2694
= 21066 1
* 14473 240
* 14737 1
* 5 20746
= 21069 21070
spec 86 1 3624
spec 85 127 21072
spec 21071 240 21073
* 13400 240
* 15677 545
= 21076 14583
= 20746 14530
spec 66 127 3624
spec 21078 1 21079
refl 21075
law 21081
subst 21077 13400 14473 21080 21082
= 1 21076
* 15677 1
* 240 59
= 21085 21086
* 16392 1
* 545 59
= 21088 21089
all 21090
spec 86 127 3624
spec 21091 1 21092
spec 21087 240 21093
subst 21084 21075 21065 21094 21082
subst 21067 21075 21068 21083 21095
subst 21067 21068 20420 21074 21096
* 127 20746
* 240 16392
= 21099 20746
refl 21098
law 21101
subst 21100 20746 14530 21058 21102
* 20436 1
* 240 15634
= 21104 21105
spec 21091 240 21092
spec 21106 1 21107
subst 21064 21098 21065 21103 21108
subst 21064 21065 20420 21097 21109
refl 21051
law 21111
subst 21063 21050 20420 21110 21112
subst 21054 21055 20544 21061 21113
* 20540 1
+ 21104 15634
= 21115 21116
* 20701 1
* 20475 1
+ 21119 59
= 21118 21120
all 21121
spec 80 20419 3624
spec 21122 240 21123
spec 21117 1 21124
subst 21049 21051 20544 21114 21125
refl 21046
law 21127
subst 21048 21041 20544 21126 21128
+ 1 21043
= 21044 21130
spec 56 1 3624
refl 21042
law 21133
subst 21131 55 1 21132 21134
subst 21045 21046 20545 21129 21135
* 20541 1
+ 55 21115
= 21137 21138
spec 20753 20537 20754
spec 21139 1 21140
subst 21040 21042 20545 21136 21141
= 20411 64
subst 21143 19337 20538 20789 20414
subst 21037 21038 20545 21142 21144
refl 21034
law 21146
subst 21036 20167 20545 21145 21147
+ 1 20411
= 20417 21149
= 20408 1
= 20408 3629
= 20407 1
= 20407 70
refl 20404
law 21155
subst 21154 19337 20538 20789 21156
subst 21153 20571 20431 20617 21157
refl 20405
law 21159
subst 21152 20404 20431 21158 21160
subst 21151 20459 20424 20493 21161
+ 20405 20167
refl 21163
law 21164
subst 21150 20405 20424 21162 21165
subst 20418 21034 20805 21148 21166
subst 20418 20805 20427 21033 21167
subst 20418 20427 20398 20804 21168
subst 20410 20167 17 20416 21169
subst 20403 20405 545 20406 21170
mp 20399 20400 21171
intro 21172
mp 20396 3624 21173
intro 21174
gen 21175
mp 20391 3624 21176
intro 21177
dne 21178
mp 20388 3624 21179
intro 21180
gen 21181
mp 332 20384 21182
intro 21183
dne 21184
mp 1970 20378 21185
intro 21186
intro 21187
intro 21188
gen 21189
gen 21190
gen 21191
gen 21192
gen 21193
mp 1980 20371 21194
intro 21195
+ 13166 17
* 2080 21197
+ 112 21198
= 21199 1
* 5 112
* 1 21201
* 1 15652
* 112 112
* 17 21204
* 1 21205
+ 17 15652
+ 5 21207
+ 21206 21208
+ 21203 21209
+ 21202 21210
+ 64 21211
* 5 21197
+ 21213 112
* 21214 238
+ 21215 17
= 1 21216
= 21216 1
+ 21206 21207
+ 21203 21219
+ 21202 21220
+ 64 21221
+ 21222 5
* 17 127
* 5 21224
* 112 127
* 5 21226
* 127 127
* 112 21228
* 5 21229
+ 112 21226
+ 21230 21231
+ 21227 21232
+ 21225 21233
+ 15650 21234
+ 21235 17
= 21236 1
+ 21221 5
+ 64 21238
+ 21234 17
+ 15650 21240
+ 15650 1
= 21241 21242
= 21240 1
+ 21220 5
+ 21202 21245
+ 21233 17
+ 21225 21247
+ 21225 1
= 21248 21249
= 21247 1
+ 21219 5
+ 21203 21252
+ 21232 17
+ 21227 21254
+ 21227 1
= 21255 21256
= 21254 1
+ 21207 5
+ 21206 21259
+ 21231 17
+ 21230 21261
+ 21230 1
= 21262 21263
= 21261 1
+ 5 15652
+ 17 21266
spec 6886 15652 6892
+ 15652 5
+ 17 21269
+ 21226 17
+ 112 21271
= 21272 113
+ 21226 1
+ 1 21226
= 21274 21275
spec 15 15652 3624
spec 21276 5 21277
refl 21270
law 21279
subst 21273 21269 21266 21278 21280
+ 21231 1
+ 112 21274
= 21282 21283
spec 6906 15652 6907
spec 21284 5 21285
subst 21265 21270 21267 21281 21286
subst 21265 21267 21208 21268 21287
refl 21260
law 21289
subst 21264 21259 21208 21288 21290
+ 21232 1
+ 21230 21282
= 21292 21293
* 240 240
* 127 21295
* 17 21296
+ 21297 5
+ 21298 1
+ 21297 8
= 21299 21300
all 21301
spec 23 21206 3624
spec 21302 21207 21303
spec 21294 5 21304
subst 21258 21260 21209 21291 21305
refl 21253
law 21307
subst 21257 21252 21209 21306 21308
+ 21233 1
+ 21227 21292
= 21310 21311
* 17 20419
+ 21313 5
+ 21314 1
+ 21313 8
= 21315 21316
all 21317
spec 23 21203 3624
spec 21318 21219 21319
spec 21312 5 21320
subst 21251 21253 21210 21309 21321
refl 21246
law 21323
subst 21250 21245 21210 21322 21324
+ 21234 1
+ 21225 21310
= 21326 21327
* 112 240
* 17 21329
+ 21330 5
+ 21331 1
+ 21330 8
= 21332 21333
all 21334
spec 23 21202 3624
spec 21335 21220 21336
spec 21328 5 21337
subst 21244 21246 21211 21325 21338
refl 21239
law 21340
subst 21243 21238 21211 21339 21341
+ 21235 1
+ 15650 21326
= 21343 21344
+ 21269 1
+ 15652 8
= 21346 21347
all 21348
spec 23 64 3624
spec 21349 21221 21350
spec 21345 5 21351
subst 21237 21239 21212 21342 21352
= 21216 42
= 21215 1
+ 21203 17
+ 64 21356
* 21357 8730
+ 21227 112
+ 15650 21359
* 21360 20730
= 21361 1
+ 64 21202
+ 21363 21220
+ 15650 21225
+ 21365 1
+ 15650 21249
= 21366 21367
spec 21349 21202 21350
spec 21368 21220 21369
* 64 8730
* 21356 8730
+ 21371 21372
* 15650 20730
* 21359 20730
+ 21374 21375
= 21376 1
+ 21363 21372
+ 21365 21375
= 21379 21366
= 21375 1
+ 21203 21206
+ 21382 21207
+ 21227 21230
+ 21384 1
+ 21227 21263
= 21385 21386
spec 21318 21206 21319
spec 21387 21207 21388
* 21203 8730
* 17 8730
+ 21390 21391
* 21227 20730
* 112 20730
+ 21393 21394
= 21395 1
+ 21382 21391
+ 21384 21394
= 21398 21385
= 21394 1
+ 20584 15652
* 112 51
+ 21402 21226
= 21403 21275
spec 53 17 3624
refl 21401
law 21406
subst 21404 20584 17 21405 21407
* 112 356
+ 21402 1781
= 21409 21410
* 127 8
* 127 5
+ 21413 13400
= 21412 21414
all 21415
spec 74 17 3624
spec 21416 51 21417
spec 21411 112 21418
subst 21400 21401 21207 21408 21419
refl 21397
law 21421
subst 21399 21391 21207 21420 21422
+ 1 21394
= 21395 21424
= 21393 1
* 21203 51
* 21203 112
+ 21427 21428
* 21227 51
* 21227 127
+ 21430 21431
= 21432 1
+ 21203 21428
+ 21227 21431
= 21435 21256
= 21431 1
* 15652 112
* 1 21438
* 21226 127
* 5 21440
= 21441 59
* 21226 1
* 112 13400
= 21443 21444
* 21413 1
* 127 59
= 21446 21447
all 21448
spec 86 17 3624
spec 21449 112 21450
spec 21445 112 21451
refl 21439
law 21453
subst 21442 21438 21205 21452 21454
* 21227 1
* 5 21443
= 21456 21457
spec 85 15652 21072
spec 21458 112 21459
subst 21437 21439 21206 21455 21460
refl 21434
law 21462
subst 21436 21428 21206 21461 21463
+ 1 21431
= 21432 21465
spec 53 21203 3624
refl 21429
law 21468
subst 21466 21427 21203 21467 21469
subst 21433 21434 21382 21464 21470
* 21227 356
+ 21430 21456
= 21472 21473
* 21313 8
* 21313 5
* 21313 1
+ 21476 21477
= 21475 21478
all 21479
spec 74 21203 3624
spec 21480 51 21481
spec 21474 112 21482
subst 21426 21429 21382 21471 21483
refl 21392
law 21485
subst 21425 21390 21382 21484 21486
subst 21396 21397 21383 21423 21487
* 21359 1
+ 21456 1781
= 21489 21490
* 21314 1
+ 21477 59
= 21492 21493
all 21494
spec 80 21203 3624
spec 21495 17 21496
spec 21491 8730 21497
subst 21381 21392 21383 21488 21498
subst 21381 21383 21220 21389 21499
refl 21378
law 21501
subst 21380 21372 21220 21500 21502
+ 1 21375
= 21376 21504
= 21374 1
* 64 51
* 64 112
+ 21507 21508
* 15650 51
* 15650 127
+ 21510 21511
= 21512 1
+ 64 21508
+ 15650 21511
= 21515 21242
* 15650 1
* 5 70
= 21517 21518
spec 85 5 21072
spec 21519 112 21520
refl 21514
law 21522
subst 21516 21508 21202 21521 21523
+ 1 21511
= 21512 21525
spec 53 64 3624
refl 21509
law 21528
subst 21526 21507 64 21527 21529
subst 21513 21514 21363 21524 21530
* 15650 356
+ 21510 21517
= 21532 21533
* 15652 8
* 15652 5
+ 21536 15712
= 21535 21537
all 21538
spec 74 64 3624
spec 21539 51 21540
spec 21534 112 21541
subst 21506 21509 21363 21531 21542
refl 21373
law 21544
subst 21505 21371 21363 21543 21545
subst 21377 21378 21364 21503 21546
* 21360 1
+ 21517 21489
= 21548 21549
* 21269 1
+ 15712 59
= 21551 21552
all 21553
spec 80 64 3624
spec 21554 21356 21555
spec 21550 8730 21556
subst 21362 21373 21364 21547 21557
subst 21362 21364 21222 21370 21558
* 21357 261
* 21360 238
= 21561 21548
= 238 1
= 1 8739
= 8739 1
= 20767 193
add0 112
law 21567
refl 8804
law 21569
subst 21566 8803 112 21568 21570
addS 112 0
law 21572
subst 21565 8804 261 21571 21573
refl 8737
law 21575
subst 21564 8737 261 21574 21576
subst 21563 8737 8730 8742 21577
refl 21560
law 21579
subst 21562 261 8730 21578 21580
* 1 238
= 21215 21582
= 21214 1
+ 64 21203
+ 21585 17
+ 15650 21227
+ 21587 1
+ 15650 21256
= 21588 21589
spec 21349 21203 21350
spec 21590 17 21591
= 21214 6871
= 21213 1
* 1 21266
* 5 25
+ 15650 59
= 21596 21597
spec 73 5 20635
spec 21598 15652 21599
= 21213 59
= 21197 1
= 21197 42
= 13400 14473
spec 66 112 3624
spec 21604 17 21605
refl 1949
law 21607
subst 21603 766 15652 21606 21608
subst 21602 21269 21266 21278 21609
refl 1952
law 21611
subst 21601 1949 21266 21610 21612
subst 21594 21595 21585 21600 21613
refl 1953
law 21615
subst 21593 1952 21585 21614 21616
subst 21584 21586 21357 21592 21617
refl 1954
law 21619
subst 21583 1953 21357 21618 21620
subst 21355 21560 21358 21581 21621
subst 21355 21358 21222 21559 21622
refl 1955
law 21624
subst 21354 1954 21222 21623 21625
subst 21218 21223 21212 21353 21626
subst 21217 1955 21212 21627 21625
+ 21206 21266
+ 21203 21629
+ 21202 21630
+ 64 21631
+ 17 21632
+ 17 21226
+ 21230 21634
+ 21227 21635
+ 21225 21636
+ 15650 21637
+ 112 21638
= 21639 1
+ 17 21631
+ 64 21641
+ 112 21637
+ 15650 21643
= 21644 21242
= 21643 1
+ 17 21630
+ 21202 21647
+ 112 21636
+ 21225 21649
= 21650 21249
= 21649 1
+ 17 21629
+ 21203 21653
+ 112 21635
+ 21227 21655
= 21656 21256
= 21655 1
+ 21206 21267
+ 112 21634
+ 21230 21660
= 21661 21263
refl 21659
law 21663
subst 21662 21267 21208 21268 21664
+ 112 21263
+ 21230 113
= 21666 21667
spec 6890 21206 6891
spec 21668 21266 21669
subst 21658 21659 21209 21665 21670
refl 21654
law 21672
subst 21657 21653 21209 21671 21673
+ 112 21256
+ 21227 113
= 21675 21676
spec 6890 21203 6891
spec 21677 21629 21678
subst 21652 21654 21210 21674 21679
refl 21648
law 21681
subst 21651 21647 21210 21680 21682
+ 112 21249
+ 21225 113
= 21684 21685
spec 6890 21202 6891
spec 21686 21630 21687
subst 21646 21648 21211 21683 21688
refl 21642
law 21690
subst 21645 21641 21211 21689 21691
+ 112 21242
+ 15650 113
= 21693 21694
spec 6890 64 6891
spec 21695 21631 21696
subst 21640 21642 21212 21692 21697
= 21199 113
= 21198 1
+ 1 2787
+ 51 21701
* 21702 21266
* 5 127
+ 5 21704
+ 51 21705
* 21706 21634
= 21707 1
+ 21202 21382
+ 64 21709
+ 21266 21710
+ 21225 21384
+ 15650 21712
+ 21634 21713
= 21714 1
+ 21206 15652
+ 21203 21716
+ 21202 21717
+ 64 21718
+ 5 21719
+ 21230 21226
+ 21227 21721
+ 21225 21722
+ 15650 21723
+ 17 21724
= 21725 1
+ 5 21718
+ 64 21727
+ 17 21723
+ 15650 21729
= 21730 21242
= 21729 1
+ 5 21717
+ 21202 21733
+ 17 21722
+ 21225 21735
= 21736 21249
= 21735 1
+ 5 21716
+ 21203 21739
+ 17 21721
+ 21227 21741
= 21742 21256
+ 17 21263
+ 21230 25
= 21744 21745
spec 20836 21206 20837
spec 21746 15652 21747
refl 21740
law 21749
subst 21743 21739 21629 21748 21750
+ 17 21256
+ 21227 25
= 21752 21753
spec 20836 21203 20837
spec 21754 21716 21755
subst 21738 21740 21630 21751 21756
refl 21734
law 21758
subst 21737 21733 21630 21757 21759
+ 17 21249
+ 21225 25
= 21761 21762
spec 20836 21202 20837
spec 21763 21717 21764
subst 21732 21734 21631 21760 21765
refl 21728
law 21767
subst 21731 21727 21631 21766 21768
+ 17 21242
+ 15650 25
= 21770 21771
spec 20836 64 20837
spec 21772 21718 21773
subst 21726 21728 21632 21769 21774
+ 15652 21710
+ 5 21776
+ 21226 21713
+ 17 21778
= 21779 25
= 21778 1
+ 15652 21709
+ 64 21782
+ 21226 21712
+ 15650 21784
= 21785 21242
= 21784 1
+ 15652 21382
+ 21202 21788
+ 21226 21384
+ 21225 21790
= 21791 21249
= 21790 1
+ 15652 21206
+ 21203 21794
+ 21226 21230
+ 21227 21796
= 21797 21256
spec 21276 21206 21277
refl 21795
law 21800
subst 21798 21794 21716 21799 21801
+ 21226 21256
+ 21227 21274
= 21803 21804
+ 20419 8
+ 20419 1
+ 5 21807
= 21806 21808
all 21809
spec 34 15652 3624
spec 21810 21203 21811
spec 21805 21206 21812
subst 21793 21795 21717 21802 21813
refl 21789
law 21815
subst 21792 21788 21717 21814 21816
+ 21226 21249
+ 21225 21274
= 21818 21819
spec 21810 21202 21811
spec 21820 21382 21821
subst 21787 21789 21718 21817 21822
refl 21783
law 21824
subst 21786 21782 21718 21823 21825
+ 21226 21242
+ 15650 21274
= 21827 21828
spec 21810 64 21811
spec 21829 21709 21830
subst 21781 21783 21719 21826 21831
refl 21777
law 21833
subst 21780 21776 21719 21832 21834
+ 21634 1
+ 17 21274
= 21836 21837
spec 6866 15652 6867
spec 21838 21710 21839
subst 21715 21777 21720 21835 21840
subst 21715 21720 21632 21775 21841
* 51 21266
* 21701 21266
+ 21843 21844
* 51 21634
* 21705 21634
+ 21846 21847
= 21848 1
+ 21266 21844
+ 21634 21847
= 21851 21836
= 21847 1
+ 21202 21206
+ 21585 21854
+ 21225 21230
+ 21587 21856
= 21857 1
+ 21203 21854
+ 64 21859
+ 21227 21856
+ 15650 21861
= 21862 21242
+ 21227 21249
+ 21225 21256
= 21864 21865
+ 21313 1
+ 5 21867
= 21316 21868
all 21869
spec 34 21203 3624
spec 21870 21202 21871
spec 21866 21206 21872
refl 21860
law 21874
subst 21863 21859 21709 21873 21875
spec 21590 21854 21591
subst 21858 21860 21710 21876 21877
* 2787 21266
+ 21595 21879
* 5 21634
* 21704 21634
+ 21881 21882
= 21883 1
+ 21585 21879
+ 21587 21882
= 21886 21588
= 21882 1
* 2787 5
* 2787 15652
+ 21889 21890
* 21704 17
* 21704 21226
+ 21892 21893
= 21894 1
+ 21202 21890
+ 21225 21893
= 21897 21249
= 21893 1
* 112 15652
* 1 21900
* 127 21226
* 5 21902
= 21903 59
= 21902 1
* 766 112
* 13166 127
= 21907 14473
refl 21906
law 21909
subst 21908 766 15652 21606 21910
= 1 21907
* 127 1781
= 13803 21913
all 21087
spec 86 112 3624
spec 21915 17 21916
spec 21914 112 21917
subst 21912 21906 21900 21918 21910
subst 21905 21906 21438 21911 21919
subst 21905 21438 21205 21452 21920
refl 21901
law 21922
subst 21904 21900 21205 21921 21923
* 21704 1
* 5 13400
= 21925 21926
spec 85 112 21072
spec 21927 15652 21928
subst 21899 21901 21206 21924 21929
refl 21896
law 21931
subst 21898 21890 21206 21930 21932
+ 1 21893
= 21894 21934
= 21892 1
* 1 148
* 5 146
= 21938 59
spec 21604 5 21605
refl 21937
law 21941
subst 21939 148 21201 21940 21942
spec 21927 5 21928
subst 21936 21937 21202 21943 21944
refl 21891
law 21946
subst 21935 21889 21202 21945 21947
subst 21895 21896 21854 21933 21948
* 21704 25
+ 21892 21925
= 21950 21951
* 15645 8
* 15645 5
* 15645 1
+ 21954 21955
= 21953 21956
all 21957
spec 74 2787 3624
spec 21958 5 21959
spec 21952 15652 21960
subst 21888 21891 21854 21949 21961
refl 21885
law 21963
subst 21887 21879 21854 21962 21964
+ 1 21882
= 21883 21966
refl 21880
law 21968
subst 21967 21595 21585 21600 21969
subst 21884 21885 21855 21965 21970
* 21705 1
+ 59 21925
= 21972 21973
spec 79 2787 20661
spec 21974 21266 21975
subst 21853 21880 21855 21971 21976
subst 21853 21855 21710 21878 21977
refl 21850
law 21979
subst 21852 21844 21710 21978 21980
+ 1 21847
= 21848 21982
= 21846 1
* 51 15652
+ 357 21985
* 51 21226
+ 14949 21987
= 21988 1
+ 5 21985
+ 17 21987
= 21991 25
spec 56 15652 3624
refl 21990
law 21994
subst 21992 21985 15652 21993 21995
+ 1 21987
= 21988 21997
spec 56 5 3624
refl 21986
law 22000
subst 21998 357 5 21999 22001
subst 21989 21990 21266 21996 22002
* 51 25
+ 14949 55
= 22004 22005
* 51 8
+ 357 55
= 22007 22008
all 22009
spec 74 51 3624
spec 22010 5 22011
spec 22006 15652 22012
subst 21984 21986 21266 22003 22013
refl 21845
law 22015
subst 21983 21843 21266 22014 22016
subst 21849 21850 21711 21981 22017
* 21706 1
+ 55 21972
= 22019 22020
spec 20753 21701 20754
spec 22021 21266 22022
subst 21708 21845 21711 22018 22023
subst 21708 21711 21632 21842 22024
* 21702 1949
* 21706 21197
= 22027 22019
refl 22026
law 22029
subst 22028 1949 21266 21610 22030
* 1 21197
= 21198 22032
= 2080 1
+ 21701 51
+ 21705 51
= 22036 1
+ 51 2787
+ 1 22038
+ 5 356
+ 51 8
= 22040 22041
spec 34 1 3624
spec 33 51 22043
spec 22042 2787 22044
+ 2787 51
+ 1 22046
+ 21704 51
+ 5 22048
= 22049 8
+ 21704 1
+ 1 21704
= 22051 22052
spec 15 2787 3624
spec 22053 51 22054
refl 22047
law 22056
subst 22050 22046 22038 22055 22057
+ 21705 1
+ 5 22051
= 22059 22060
spec 22 2787 20531
spec 22061 51 22062
subst 22037 22047 22039 22058 22063
subst 22037 22039 21702 22045 22064
s 21701
= 1 22036
+ 21701 0
s 22068
+ 21705 0
s 22070
= 22071 193
add0 21701
law 22073
refl 22069
law 22075
subst 22072 22068 21701 22074 22076
addS 21701 0
law 22078
subst 22037 22069 22066 22077 22079
refl 22035
law 22081
subst 22067 22035 22066 22080 22082
= 2080 193
= 246 1
* 8730 1
* 20730 5
= 22087 1
+ 55 1781
+ 357 21413
= 22090 1
+ 1 1781
+ 5 21413
= 22093 8
spec 21604 1 21605
refl 22092
law 22096
subst 22094 1781 2787 22095 22097
+ 1 21413
= 22090 22099
refl 22089
law 22101
subst 22100 55 1 21132 22102
subst 22091 22092 21701 22098 22103
* 20730 1
+ 55 13400
= 22105 22106
spec 20753 112 20754
spec 22107 1 22108
subst 22088 22089 21701 22104 22109
= 246 64
refl 266
law 22112
subst 22111 261 8730 21578 22113
subst 22085 22086 21701 22110 22114
refl 1948
law 22116
subst 22084 266 21701 22115 22117
subst 22034 22066 22035 22083 22118
subst 22034 22035 21702 22065 22119
refl 1950
law 22121
subst 22033 1948 21702 22120 22122
subst 21700 22026 21703 22031 22123
subst 21700 21703 21632 22025 22124
refl 1951
law 22126
subst 21699 1950 21632 22125 22127
subst 21200 21633 21212 21698 22128
subst 21200 21212 1955 21628 22129
gen 22130
gen 22131
gen 22132
gen 22133
mp 1960 21196 22134
intro 22135
imp 1929 19949
all 22137
imp 22138 89
all 22139
imp 22140 89
imp 204 22141
all 22142
spec 22142 1 3624
spec 92 1 3624
mp 92 22144 22145
intro 22146
imp 278 19949
all 22148
imp 22149 89
all 22150
imp 22151 89
imp 234 22152
imp 22142 22153
all 22154
imp 388 1938
all 22156
imp 22157 89
all 22158
imp 22159 89
imp 97 22160
ind 22142
* 6 112
s 22163
* 22164 1
* 294 0
s 22166
= 22165 22167
imp 22168 89
all 22169
imp 22170 89
imp 388 22171
all 22172
spec 22158 0 3624
spec 181 1 3624
imp 97 186
imp 1744 22176
imp 108 15055
imp 2510 22178
all 22179
spec 125 193 3624
spec 22180 0 22181
spec 22177 1 22182
mp 388 22183 3624
spec 97 1 3624
mp 97 22184 22185
mp 180 22175 22186
intro 22187
dne 22188
intro 22189
gen 22190
mp 22173 22174 22191
intro 22192
intro 22193
mp 22161 22162 22194
spec 19888 5 19889
mp 102 22196 19891
mp 234 22197 3624
mp 204 3624 22198
= 7 238
imp 22200 89
all 22201
imp 22202 89
* 19372 17
s 22204
= 19959 22205
imp 22206 89
all 22207
imp 22208 89
imp 22203 22209
all 22210
imp 22211 89
all 22212
imp 22213 89
* 1890 5
= 22215 20168
imp 22216 89
all 22217
imp 22218 89
imp 22219 89
all 22220
imp 8949 89
all 22222
imp 22223 89
* 2004 5
= 22225 20180
imp 22226 89
all 22227
imp 22228 89
imp 22229 89
all 22230
imp 22231 89
imp 6669 22232
imp 20115 22233
imp 19370 22234
imp 19363 22235
imp 18918 19420
imp 1772 22237
all 22238
* 2099 5
s 20206
= 22240 22241
imp 22242 89
all 22243
imp 22244 89
imp 22245 89
all 22246
imp 22247 89
imp 234 22248
imp 19501 22249
imp 22239 22250
imp 19416 22251
all 22252
= 356 389
imp 22254 89
all 22255
imp 22256 89
= 59 398
imp 22258 89
all 22259
imp 22260 89
imp 1874 22261
imp 1772 22262
all 22263
* 2131 5
* 18638 1
s 22266
= 22265 22267
imp 22268 89
all 22269
imp 22270 89
imp 22271 89
all 22272
imp 22273 89
imp 234 22274
imp 1885 22275
imp 22264 22276
imp 22257 22277
all 22278
all 22279
spec 1906 112 3624
spec 22280 17 22281
spec 22253 17 22282
spec 22236 5 22283
mp 1870 22284 3624
mp 1881 22285 3624
spec 92 17 3624
mp 22224 22286 22287
mp 2152 22288 3624
* 20311 17
s 22290
= 20339 22291
imp 22292 89
all 22293
imp 22294 89
imp 876 22295
all 22296
imp 22297 89
all 22298
imp 22299 89
* 19641 1
* 19672 17
s 22302
= 22301 22303
imp 22304 89
all 22305
imp 22306 89
imp 9043 22307
all 22308
imp 22309 89
all 22310
imp 22311 89
* 127 22291
+ 22313 17
* 20311 22314
s 22315
= 20339 22316
imp 22317 89
all 22318
imp 22319 89
imp 876 22320
all 22321
* 17 20168
+ 22323 1
spec 22310 22324 3624
* 2131 1
= 22326 5
imp 22327 89
all 22328
imp 22329 89
s 20411
* 20013 22331
* 112 22331
+ 22333 5
* 19372 22334
s 22335
= 1 22316
* 20311 1
s 22338
* 127 22339
+ 22340 1
* 20311 22341
s 22342
* 20313 22339
= 22343 22344
* 19672 1
s 22346
* 5 22347
+ 22348 1
* 19672 22349
s 22350
* 19672 5
s 22352
* 22353 22347
= 22351 22354
all 22355
spec 1917 19372 3624
spec 22356 112 22357
spec 22345 5 22358
refl 22336
law 22360
subst 22337 22336 22332 22359 22361
imp 12039 89
* 20313 22291
= 20339 22364
imp 22365 89
all 22366
imp 22367 89
* 19672 240
s 22369
= 22326 22370
imp 22371 89
all 22372
imp 22373 89
* 22370 5
= 22326 22375
imp 22376 89
all 22377
imp 22378 89
imp 22374 22379
= 20263 17
imp 22381 89
all 22382
imp 22383 89
= 20263 69
imp 22385 89
all 22386
imp 22387 89
imp 22384 22388
all 22389
* 193 545
s 22391
spec 1792 22392 3624
spec 22390 20013 22393
spec 22380 22331 22394
= 7 240
imp 22396 89
all 22397
imp 22398 89
= 22301 22370
imp 22400 89
all 22401
imp 22402 89
imp 3069 22403
spec 22404 1 3624
spec 210 1 3624
spec 209 127 22406
spec 1795 1 3624
spec 1794 127 22408
mp 876 22409 3624
mp 15482 22407 22410
mp 22363 22411 3624
mp 22399 22405 22412
mp 20343 22395 22413
mp 22368 3624 22414
intro 22415
* 19672 112
s 22417
* 22370 22418
= 22301 22419
imp 22420 89
all 22421
imp 22422 89
subst 8950 1 127 3624 8957
* 546 398
s 22425
* 22426 1
= 22427 5
imp 22428 89
all 22429
imp 22430 89
* 22331 20013
= 1 22364
* 20313 1
* 1 20313
= 22434 22435
spec 66 20013 3624
spec 22436 22331 22437
refl 22332
law 22439
subst 22433 22332 22432 22438 22440
* 18608 1
= 22442 22291
imp 22443 89
all 22444
imp 22445 89
= 22427 22418
imp 22447 89
all 22448
imp 22449 89
* 22418 5
= 22427 22451
imp 22452 89
all 22453
imp 22454 89
imp 22450 22455
* 2330 393
s 22457
* 22458 1
= 22459 17
imp 22460 89
all 22461
imp 22462 89
= 22459 69
imp 22464 89
all 22465
imp 22466 89
imp 22463 22467
all 22468
spec 1792 18579 3624
spec 22469 22331 22470
spec 22456 20013 22471
* 18579 17
= 22473 22331
spec 22444 17 3624
mp 22474 22475 3624
intro 22476
mp 22446 22472 22477
subst 22431 22432 22332 22441 22478
subst 22423 127 1 22424 22479
mp 22368 3624 22480
intro 22481
mp 22363 22416 22482
intro 22483
dne 22484
subst 22330 22332 22336 22362 22485
intro 22486
gen 22487
mp 22322 22325 22488
intro 22489
mp 22312 3624 22490
intro 22491
gen 22492
mp 22218 3624 22493
intro 22494
dne 22495
mp 22300 3624 22496
intro 22497
gen 22498
mp 22221 22289 22499
intro 22500
dne 22501
mp 22214 3624 22502
intro 22503
gen 22504
mp 22140 22199 22505
intro 22506
dne 22507
intro 22508
intro 22509
gen 22510
mp 22155 22195 22511
mp 22143 22147 22512
intro 22513
intro 22514
gen 22515
gen 22516
mp 1947 22136 22517
intro 22518
s 148
* 17 22520
+ 22521 5
* 112 22522
s 22523
= 22524 1
* 17 17
* 5 22526
* 1 22527
* 1 17
+ 22529 15650
+ 22528 22530
+ 51 22531
s 766
* 22533 22520
= 1 22534
= 22534 1
+ 51 15650
+ 51 22529
* 22537 22538
+ 51 15652
+ 51 21201
* 22540 22541
= 22542 1
+ 22528 15650
+ 22538 22544
* 5 21205
+ 22546 15652
+ 22541 22547
= 22548 1
+ 22529 22544
+ 51 22550
+ 21201 22547
+ 51 22552
= 22553 356
+ 22546 1
+ 21201 22555
+ 21201 1
+ 22546 22557
= 22556 22558
+ 21224 8
+ 21224 1
+ 5 22561
= 22560 22562
all 22563
spec 34 22529 3624
spec 22564 22528 22565
spec 22559 15650 22566
refl 22551
law 22568
subst 22554 22550 22531 22567 22569
+ 22541 1
+ 51 22557
= 22571 22572
+ 20749 1
= 22574 22041
all 22575
spec 23 51 3624
spec 22576 22529 22577
spec 22573 22544 22578
subst 22549 22551 22532 22570 22579
* 51 22538
* 15650 22538
+ 22581 22582
* 51 22541
* 15652 22541
+ 22584 22585
= 22586 1
+ 22538 22582
+ 22541 22585
= 22589 22571
= 22585 1
+ 15650 22528
+ 15652 1
+ 1 15652
= 22593 22594
spec 15 15650 3624
spec 22595 22528 22596
* 15650 22529
+ 21510 22598
* 15652 51
* 15652 21201
+ 22600 22601
= 22602 1
+ 15650 22598
+ 15652 22601
= 22605 22593
= 22601 1
* 1 22526
* 5 22608
* 5 21204
* 17 22610
= 22611 1
* 64 22526
spec 21519 22526 21520
* 59 22526
* 69 21204
* 1 21204
= 22616 22617
= 70 22529
spec 66 5 3624
spec 22619 1 22620
refl 22615
law 22622
subst 22618 59 64 22621 22623
= 1 22616
spec 15673 1 15674
spec 84 22526 22626
subst 22625 22615 22609 22627 22623
subst 22612 22615 22613 22624 22628
subst 22612 22613 22528 22614 22629
* 17 22529
* 5 22631
* 112 21201
* 17 22633
= 22634 70
= 22633 1
* 22529 17
* 21201 1
* 5 1781
= 22638 22639
spec 85 17 21072
spec 22640 17 22641
* 70 17
* 148 112
= 22644 2787
spec 15703 1 15704
refl 22643
law 22647
subst 22645 70 22529 22646 22648
= 1 22644
spec 21449 1 21450
spec 15672 17 22651
subst 22650 22643 22631 22652 22648
subst 22636 22643 22637 22649 22653
subst 22636 22637 22608 22642 22654
refl 22632
law 22656
subst 22635 22631 22608 22655 22657
spec 15714 22529 15715
subst 22607 22632 22609 22658 22659
subst 22607 22609 22528 22630 22660
refl 22604
law 22662
subst 22606 22598 22528 22661 22663
+ 1 22601
= 22602 22665
spec 53 15650 3624
refl 22599
law 22668
subst 22666 21510 15650 22667 22669
subst 22603 22604 22592 22664 22670
* 15652 356
+ 22600 15712
= 22672 22673
* 21226 8
* 21226 5
+ 22676 21443
= 22675 22677
all 22678
spec 74 15650 3624
spec 22679 51 22680
spec 22674 22529 22681
subst 22591 22599 22592 22671 22682
subst 22591 22592 22544 22597 22683
refl 22588
law 22685
subst 22590 22582 22544 22684 22686
+ 1 22585
= 22586 22688
= 22584 1
* 51 51
* 51 22529
+ 22691 22692
* 51 21201
+ 22691 22694
= 22695 1
+ 51 22692
+ 51 22694
= 22698 356
spec 56 22529 3624
refl 22697
law 22701
subst 22699 22692 22529 22700 22702
+ 1 22694
= 22695 22704
spec 56 51 3624
refl 22693
law 22707
subst 22705 22691 51 22706 22708
subst 22696 22697 22538 22703 22709
* 51 356
+ 22691 55
= 22711 22712
spec 22010 51 22011
spec 22713 22529 22714
subst 22690 22693 22538 22710 22715
refl 22583
law 22717
subst 22689 22581 22538 22716 22718
subst 22587 22588 22545 22687 22719
* 22540 1
+ 55 15712
= 22721 22722
spec 20753 15650 20754
spec 22723 22538 22724
subst 22543 22583 22545 22720 22725
subst 22543 22545 22532 22580 22726
* 22537 1908
* 22540 22520
= 22729 22721
= 22520 1
+ 22529 51
+ 1 21201
= 22557 22733
spec 15 22529 3624
spec 22734 51 22735
s 22529
+ 21201 51
= 1 22738
= 22738 1
+ 22529 0
s 22741
+ 21201 0
s 22743
= 22744 193
add0 22529
law 22746
refl 22742
law 22748
subst 22745 22741 22529 22747 22749
addS 22529 0
law 22751
subst 22740 22742 22737 22750 22752
refl 22732
law 22754
subst 22739 22732 22737 22753 22755
= 22520 193
refl 1908
law 22758
subst 22757 70 22529 22646 22759
subst 22731 22737 22732 22756 22760
subst 22731 22732 22538 22736 22761
refl 22728
law 22763
subst 22730 1908 22538 22762 22764
* 1 22520
= 22534 22766
= 22533 1
+ 15650 51
spec 22595 51 22596
s 15650
+ 15652 51
= 1 22772
= 22772 1
+ 15650 0
s 22775
+ 15652 0
s 22777
= 22778 193
add0 15650
law 22780
refl 22776
law 22782
subst 22779 22775 15650 22781 22783
addS 15650 0
law 22785
subst 22774 22776 22771 22784 22786
refl 22769
law 22788
subst 22773 22769 22771 22787 22789
= 22533 193
refl 1913
law 22792
subst 22791 69 15650 15705 22793
subst 22768 22771 22769 22790 22794
subst 22768 22769 22537 22770 22795
refl 1914
law 22797
subst 22767 1913 22537 22796 22798
subst 22536 22728 22539 22765 22799
subst 22536 22539 22532 22727 22800
subst 22535 1914 22532 22801 22798
+ 22531 51
+ 21201 15652
+ 22546 22804
+ 22805 51
= 22806 1
+ 51 22530
+ 22528 22808
+ 22546 356
+ 51 22555
= 22810 22811
* 17 21229
+ 22813 8
+ 22813 1
+ 5 22815
= 22814 22816
all 22817
spec 34 22528 3624
spec 22818 51 22819
spec 22812 22530 22820
+ 22530 51
+ 22528 22822
+ 22804 51
+ 22546 22824
= 22825 22555
= 22824 1
+ 22529 22537
+ 21201 356
= 22829 22572
spec 22564 51 22565
spec 22830 15650 22831
+ 22529 22769
+ 21201 22772
= 22834 22557
refl 22833
law 22836
subst 22835 22769 22537 22770 22837
+ 22804 1
+ 21201 22593
= 22839 22840
+ 21224 5
+ 22842 1
= 22843 22560
all 22844
spec 23 22529 3624
spec 22845 15650 22846
spec 22841 51 22847
subst 22827 22833 22828 22838 22848
subst 22827 22828 22808 22832 22849
refl 22823
law 22851
subst 22826 22822 22808 22850 22852
+ 22805 1
+ 22546 22839
= 22854 22855
+ 22813 5
+ 22857 1
= 22858 22814
all 22859
spec 23 22528 3624
spec 22860 22530 22861
spec 22856 51 22862
subst 22807 22823 22809 22853 22863
subst 22807 22809 22532 22821 22864
s 22531
= 1 22806
+ 22531 0
s 22868
+ 22805 0
s 22870
= 22871 193
add0 22531
law 22873
refl 22869
law 22875
subst 22872 22868 22531 22874 22876
addS 22531 0
law 22878
subst 22807 22869 22866 22877 22879
refl 22803
law 22881
subst 22867 22803 22866 22880 22882
= 22524 193
= 22523 1
* 1 15650
+ 22886 5
+ 1 22887
* 17 22888
* 5 15652
+ 22890 17
+ 5 22891
* 112 22892
= 22893 1
* 17 22887
+ 70 22895
* 112 22891
+ 148 22897
= 22898 1
+ 22529 22895
+ 21201 22897
= 22901 22557
= 22897 1
* 17 22886
+ 22904 69
* 112 22890
+ 22906 766
= 22907 1
+ 22528 69
+ 22546 766
= 22910 22555
refl 22909
law 22912
subst 22911 69 15650 15705 22913
+ 1 766
= 22907 22915
= 22906 1
* 17 15650
* 1 22918
* 5 21900
= 22920 59
= 21900 1
* 15650 17
spec 15714 17 15715
* 69 17
= 21906 2787
refl 22925
law 22927
subst 22926 69 15650 15705 22928
= 1 21906
* 766 1
* 112 70
= 22931 22932
spec 21449 5 21450
spec 22933 17 22934
subst 22930 22925 22918 22935 22928
subst 22922 22925 22923 22929 22936
subst 22922 22923 22527 22924 22937
refl 22919
law 22939
subst 22921 22918 22527 22938 22940
* 22529 15650
spec 22640 15650 22641
* 70 15650
* 148 15652
= 22945 21203
refl 22944
law 22947
subst 22946 70 22529 22646 22948
= 1 22945
spec 15672 15650 22651
subst 22950 22944 22904 22951 22948
subst 22917 22944 22942 22949 22952
subst 22917 22942 22919 22943 22953
subst 22917 22919 22528 22941 22954
refl 22905
law 22956
subst 22916 22904 22528 22955 22957
subst 22908 22909 22544 22914 22958
+ 22890 1
* 112 22960
+ 22906 1781
= 22961 22962
spec 21416 22886 21417
spec 22963 5 22964
subst 22903 22905 22544 22959 22965
refl 22900
law 22967
subst 22902 22895 22544 22966 22968
+ 1 22897
= 22898 22970
refl 22896
law 22972
subst 22971 70 22529 22646 22973
subst 22899 22900 22550 22969 22974
spec 21416 1 21417
spec 20597 22887 22976
subst 22894 22896 22550 22975 22977
subst 22894 22550 22531 22567 22978
= 22523 1781
= 22522 1
+ 22887 1
+ 22891 5
= 22983 1
+ 22886 13
+ 22890 8
+ 5 22960
= 22986 22987
* 17 21226
+ 22989 8
+ 22989 1
+ 5 22991
= 22990 22992
all 22993
spec 34 22886 3624
spec 22994 1 22995
spec 22988 5 22996
+ 22886 8
+ 22890 18
= 22999 22960
refl 22998
law 23001
subst 23000 8 13 20794 23002
+ 22891 1
+ 22890 25
= 23004 23005
+ 22989 5
+ 23007 1
= 23008 22990
all 23009
spec 23 22886 3624
spec 23010 5 23011
spec 23006 1 23012
subst 22984 22998 22985 23003 23013
subst 22984 22985 22888 22997 23014
= 22522 13
= 22521 1
* 5 22538
* 17 22541
= 23019 1
+ 5 22886
spec 19922 22886 19923
* 5 22529
+ 20581 23023
* 17 21201
+ 20584 23025
= 23026 1
+ 5 23023
+ 17 23025
= 23029 25
= 23025 1
* 64 17
spec 21519 17 21520
* 59 17
* 69 112
= 23035 2787
refl 23034
law 23037
subst 23036 59 64 22621 23038
= 1 23035
spec 84 17 22626
subst 23040 23034 23023 23041 23038
subst 23031 23034 23032 23039 23042
subst 23031 23032 22886 23033 23043
refl 23028
law 23045
subst 23030 23023 22886 23044 23046
+ 1 23025
= 23026 23048
refl 23024
law 23050
subst 23049 20581 5 20607 23051
subst 23027 23028 23021 23047 23052
spec 20614 22529 20615
subst 23020 23024 23021 23053 23054
subst 23020 23021 22887 23022 23055
= 22521 70
refl 1909
law 23058
subst 23057 1908 22538 22762 23059
subst 23017 23018 22887 23056 23060
refl 1910
law 23062
subst 23016 1909 22887 23061 23063
subst 22981 22982 22888 23015 23064
refl 1911
law 23066
subst 22980 1910 22888 23065 23067
subst 22885 22889 22531 22979 23068
refl 1912
law 23070
subst 22884 1911 22531 23069 23071
subst 22525 22866 22803 22883 23072
subst 22525 22803 22532 22865 23073
subst 22525 22532 1914 22802 23074
gen 23075
gen 23076
gen 23077
mp 1918 22519 23078
intro 23079
* 17954 5
* 18579 1
s 23082
= 23081 23083
imp 23084 89
all 23085
imp 23086 89
imp 23087 89
all 23088
imp 23089 89
= 58 240
imp 23091 89
all 23092
spec 19369 193 3624
spec 1763 1 3624
mp 1763 23094 23095
imp 2050 186
imp 19216 23097
spec 22180 17 22181
spec 23098 112 23099
+ 193 5
= 23101 17
spec 1927 5 3624
+ 6 17
= 23104 1
+ 51 13
+ 168 5
= 1 23107
= 23107 1
+ 8774 5
= 23110 1
+ 51 18
= 23112 356
refl 22041
law 23114
subst 23113 8 13 20794 23115
+ 8774 1
+ 51 25
= 23117 23118
spec 22576 5 22577
spec 23119 1 23120
subst 23111 22041 23106 23116 23121
= 23107 13
= 168 1
+ 5 51
spec 19922 51 19923
= 1 8798
= 8798 1
+ 5 0
s 23129
= 8802 193
add0 5
law 23132
refl 23130
law 23134
subst 23131 23129 5 23133 23135
addS 5 0
law 23137
subst 23128 23130 6 23136 23138
refl 23125
law 23140
subst 23127 23125 6 23139 23141
subst 23124 23125 20749 23126 23142
refl 7
law 23144
subst 23123 6 20749 23143 23145
subst 23109 22574 23106 23122 23146
subst 23108 7 23106 23147 23145
+ 356 5
spec 22576 1 22577
spec 22575 5 23150
= 23104 42
= 6 1
+ 1 51
spec 15 1 3624
spec 14 51 23155
= 1 23125
= 23125 1
+ 1 0
s 23159
= 23130 193
add0 1
law 23162
refl 23160
law 23164
subst 23161 23159 1 23163 23165
addS 1 0
law 23167
subst 23158 23160 193 23166 23168
refl 23154
law 23170
subst 23157 23154 193 23169 23171
subst 23153 23154 356 23156 23172
refl 23101
law 23174
subst 23152 193 356 23173 23175
subst 23105 23149 23106 23151 23176
subst 23105 23106 7 23148 23177
subst 23105 7 17 3624 23178
mp 23102 23103 23179
intro 23180
mp 1929 23100 23181
mp 2554 23182 3624
mp 6669 23096 23183
* 19523 5
s 22442
= 23185 23186
imp 23187 89
all 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
* 17954 1
* 17953 17953
* 17953 23195
s 23196
= 23194 23197
imp 23198 89
all 23199
= 356 17953
imp 23201 89
all 23202
imp 23203 89
spec 1858 1886 3624
spec 17277 240 17278
mp 17267 23206 17280
mp 19416 23207 3624
mp 23204 23205 23208
* 241 398
s 23210
* 23211 5
s 22427
= 23212 23213
imp 23214 89
all 23215
imp 23216 89
imp 23217 89
all 23218
imp 23219 89
* 238 17
* 238 19522
* 23221 23222
+ 23223 5
* 19523 23224
= 23225 23186
imp 23226 89
all 23227
imp 23228 89
* 261 17953
* 6651 23230
+ 23231 1
spec 23218 23232 3624
* 17954 23232
* 18579 23231
s 23235
= 23234 23236
spec 23227 23231 3624
= 23225 1
* 17954 23231
+ 23240 23194
* 19523 23223
+ 23242 23185
= 23243 1
+ 23240 23197
* 19522 19522
* 19522 23246
s 23247
+ 23242 23248
= 23249 1
* 2003 23231
s 23251
+ 23240 23252
* 18517 23223
s 23254
+ 23242 23255
= 23256 1
+ 17954 2003
* 23258 23231
s 23259
+ 19523 18517
* 23261 23223
s 23262
* 1 23223
s 23264
= 23263 23265
= 1 18608
= 18608 1
+ 261 168
* 23269 545
s 23270
+ 238 261
* 23272 389
s 23273
= 23274 1
+ 17953 2003
s 23276
= 1 23261
+ 19523 1
+ 19522 1
s 23280
= 23279 23281
spec 11 17953 3624
spec 23282 2003 23283
refl 23258
law 23285
subst 23278 23258 23277 23284 23286
= 23274 193
* 23272 1
+ 249 266
= 23289 23290
+ 241 5
* 23292 1
+ 17152 59
= 23293 23294
all 23295
spec 80 261 3624
spec 23296 168 23297
spec 23291 545 23298
refl 23271
law 23300
subst 23288 23270 23276 23299 23301
subst 23275 23277 23258 23287 23302
s 14723
= 18608 23304
+ 261 17
s 23306
= 1 23272
addS 261 17
law 23309
refl 23269
law 23311
subst 23308 23269 23307 23310 23312
= 241 193
+ 238 112
= 1 23315
refl 23306
law 23317
subst 23316 23306 127 3624 23318
refl 238
law 23320
subst 23314 127 23306 23319 23321
subst 20760 23307 23269 23313 23322
refl 18579
law 23324
subst 23305 238 23269 23323 23325
subst 23268 23271 23258 23303 23326
subst 23267 18579 23258 23327 23325
refl 23260
law 23329
subst 23266 23258 18579 23328 23330
+ 23240 23251
s 23332
+ 23242 23254
s 23334
= 23335 193
= 1 23262
* 23261 1
* 19523 1
* 18517 1
+ 23339 23340
= 23338 23341
+ 23211 5
* 23343 1
* 23211 1
+ 23345 59
= 23344 23346
all 23347
spec 80 17954 3624
spec 23348 2003 23349
spec 23342 23231 23350
refl 23259
law 23352
subst 23337 23259 23332 23351 23353
refl 23333
law 23355
subst 23336 23332 23259 23354 23356
addS 23240 23251
law 23358
subst 23257 23333 23260 23357 23359
subst 23257 23260 23236 23331 23360
+ 23242 193
= 23249 23362
= 1 23254
= 23254 1
* 168 6651
* 545 23230
* 23366 23367
* 389 23222
* 1 23369
= 23370 23247
* 261 23221
= 1 23372
= 23372 1
* 261 450
* 238 17712
= 23376 249
refl 23375
law 23378
subst 23377 450 545 3624 23379
+ 22890 21201
+ 15650 23381
+ 5 23382
= 1 23376
= 23376 1
+ 5 15650
* 8730 23386
* 20730 21207
= 23388 1
+ 23386 23381
+ 21207 1
+ 17 22593
= 23391 23392
spec 6866 15650 6867
spec 23393 23381 23394
* 51 23386
* 112 23386
+ 23396 23397
* 51 21207
* 127 21207
+ 23399 23400
= 23401 1
+ 23386 23397
+ 21207 23400
= 23404 23391
= 23400 1
+ 21201 22890
+ 1 21224
= 22561 23408
spec 15 21201 3624
spec 23409 22890 23410
* 112 15650
+ 148 23412
* 127 15652
+ 146 23414
= 23415 1
+ 21201 23412
+ 21224 23414
= 23418 22561
= 23414 1
* 5 766
* 17 13166
= 23422 70
refl 23421
law 23424
subst 23423 766 15652 21606 23425
* 21201 17
* 21224 1
* 17 13400
= 23428 23429
spec 15673 112 15674
spec 23430 17 23431
* 148 17
* 146 112
= 23434 2787
refl 23433
law 23436
subst 23435 148 21201 21940 23437
= 1 23434
* 146 1
* 127 70
= 23440 23441
spec 21915 5 21916
spec 23442 17 23443
subst 23439 23433 23412 23444 23437
subst 23420 23433 23427 23438 23445
subst 23420 23427 23421 23432 23446
subst 23420 23421 22890 23426 23447
refl 23417
law 23449
subst 23419 23412 22890 23448 23450
+ 1 23414
= 23415 23452
refl 23413
law 23454
subst 23453 148 21201 21940 23455
subst 23416 23417 23407 23451 23456
* 127 25
+ 146 13400
= 23458 23459
* 240 8
+ 15677 20746
= 23461 23462
all 23463
spec 74 112 3624
spec 23464 5 23465
spec 23460 15650 23466
subst 23406 23413 23407 23457 23467
subst 23406 23407 23381 23411 23468
refl 23403
law 23470
subst 23405 23397 23381 23469 23471
+ 1 23400
= 23401 23473
= 23399 1
* 51 15650
+ 357 23476
+ 14949 21985
= 23478 1
+ 5 23476
+ 17 21985
= 23481 25
spec 56 15650 3624
refl 23480
law 23484
subst 23482 23476 15650 23483 23485
+ 1 21985
= 23478 23487
refl 23477
law 23489
subst 23488 357 5 21999 23490
subst 23479 23480 23386 23486 23491
spec 22006 15650 22012
subst 23475 23477 23386 23492 23493
refl 23398
law 23495
subst 23474 23396 23386 23494 23496
subst 23402 23403 23390 23472 23497
spec 22107 23386 22108
subst 23389 23398 23390 23498 23499
subst 23389 23390 23383 23395 23500
* 8730 450
* 20730 17712
= 23503 22105
= 17712 1
* 8774 5
* 8730 17
= 23507 1
+ 357 69
+ 14949 766
= 23510 1
+ 5 69
+ 17 766
= 23513 25
refl 23512
law 23515
subst 23514 69 15650 15705 23516
= 23510 22915
refl 23509
law 23519
subst 23518 357 5 21999 23520
subst 23511 23512 23386 23517 23521
= 22086 22089
spec 20753 17 20754
spec 23523 5 23524
subst 23508 23509 23386 23522 23525
= 17712 22529
refl 450
law 23528
subst 23527 168 8774 8815 23529
subst 23505 23506 23386 23526 23530
refl 23502
law 23532
subst 23504 450 23386 23531 23533
* 1 17712
= 23376 23535
subst 23536 261 8730 21578 23379
subst 23385 23502 23387 23534 23537
subst 23385 23387 23383 23501 23538
subst 23384 23375 23383 23539 23379
+ 5 21201
* 8774 23541
+ 17 21224
* 8730 23543
= 23544 1
+ 15650 22890
+ 23541 23546
+ 15652 22989
+ 23543 23548
= 23549 1
+ 21201 23546
+ 5 23551
+ 21224 23548
+ 17 23553
= 23554 25
= 23553 1
+ 15650 23407
+ 21224 22989
+ 15652 23558
= 23559 22593
refl 23557
law 23561
subst 23560 23407 23381 23411 23562
+ 21224 22593
+ 15652 22561
= 23564 23565
+ 21329 8
+ 21329 1
+ 5 23568
= 23567 23569
all 23570
spec 34 21201 3624
spec 23571 15650 23572
spec 23566 22890 23573
subst 23556 23557 23382 23563 23574
refl 23552
law 23576
subst 23555 23551 23382 23575 23577
+ 23543 1
+ 17 22561
= 23579 23580
spec 6866 21201 6867
spec 23581 23546 23582
subst 23550 23552 23383 23578 23583
* 51 23541
* 17 23541
+ 23585 23586
* 51 23543
* 112 23543
+ 23588 23589
= 23590 1
+ 23541 23586
+ 23543 23589
= 23593 23579
= 23589 1
+ 69 23025
* 112 21224
+ 766 23597
= 23598 1
+ 15650 23025
+ 15652 23597
= 23601 22593
= 23597 1
* 15650 112
spec 15714 112 15715
* 766 127
= 23606 14473
refl 23035
law 23608
subst 23607 69 15650 15705 23609
= 1 23606
spec 22933 112 22934
subst 23611 23035 23025 23612 23609
subst 23603 23035 23604 23610 23613
subst 23603 23604 22890 23605 23614
refl 23600
law 23616
subst 23602 23025 22890 23615 23617
+ 1 23597
= 23598 23619
refl 23596
law 23621
subst 23620 69 15650 15705 23622
subst 23599 23600 23546 23618 23623
* 112 25
+ 766 1781
= 23625 23626
spec 21416 5 21417
spec 23627 21201 23628
subst 23595 23596 23546 23624 23629
refl 23592
law 23631
subst 23594 23586 23546 23630 23632
+ 1 23589
= 23590 23634
= 23588 1
+ 357 22694
* 51 21224
+ 14949 23638
= 23639 1
+ 5 22694
+ 17 23638
= 23642 25
spec 56 21201 3624
refl 23641
law 23645
subst 23643 22694 21201 23644 23646
+ 1 23638
= 23639 23648
refl 23637
law 23650
subst 23649 357 5 21999 23651
subst 23640 23641 23541 23647 23652
spec 22006 21201 22012
subst 23636 23637 23541 23653 23654
refl 23587
law 23656
subst 23635 23585 23541 23655 23657
subst 23591 23592 23547 23633 23658
spec 23523 23541 23524
subst 23545 23587 23547 23659 23660
subst 23545 23547 23383 23584 23661
* 8774 6651
* 8730 23221
= 23664 22086
= 23221 1
* 8730 5
* 20730 17
= 23668 1
+ 357 148
+ 14949 146
= 23671 1
+ 5 148
+ 17 146
= 23674 25
refl 23673
law 23676
subst 23675 148 21201 21940 23677
+ 1 146
= 23671 23679
refl 23670
law 23681
subst 23680 357 5 21999 23682
subst 23672 23673 23541 23678 23683
spec 22107 5 22108
subst 23669 23670 23541 23684 23685
= 23221 22529
refl 6651
law 23688
subst 23687 261 8730 21578 23689
subst 23666 23667 23541 23686 23690
refl 23663
law 23692
subst 23665 6651 23541 23691 23693
* 1 23221
= 23372 23695
refl 23366
law 23697
subst 23696 168 8774 8815 23698
subst 23374 23663 23542 23694 23699
subst 23374 23542 23383 23662 23700
subst 23374 23383 23375 23540 23701
subst 23374 23375 17953 23380 23702
subst 23373 23366 17953 23703 23698
* 19522 1
= 23705 23247
= 1 23369
= 23369 1
* 545 261
* 23709 17953
* 389 238
* 23711 19522
* 1 19522
= 23712 23713
spec 16379 261 16380
refl 23710
law 23716
subst 23714 23709 17953 23715 23717
= 1 23712
* 23711 1
* 389 249
= 23720 23721
spec 16409 261 16410
spec 23722 17953 23723
subst 23719 23710 23367 23724 23717
subst 23708 23710 23195 23718 23725
refl 23367
law 23727
subst 23707 23367 23195 23726 23728
refl 23196
law 23730
subst 23706 23195 23367 23729 23731
subst 23371 17953 23366 23704 23732
* 23221 1
* 18517 23734
* 23372 15633
= 23735 23736
* 18563 59
* 398 1
* 246 23739
= 23738 23740
all 23741
* 14863 59
* 2260 70
= 23743 23744
all 23745
all 23746
spec 1865 168 3624
spec 23747 545 23748
spec 23742 6651 23749
spec 23737 23230 23750
subst 23365 23368 23196 23733 23751
refl 23251
law 23753
subst 23364 23251 23196 23752 23754
refl 23245
law 23756
subst 23363 23196 23251 23755 23757
subst 23250 23253 23236 23361 23758
+ 23242 1
= 23243 23760
refl 23241
law 23762
subst 23761 23194 23197 3624 23763
subst 23244 23245 23236 23759 23764
+ 23223 1
* 19523 23766
+ 23242 23339
= 23767 23768
* 23211 8
+ 23212 23345
= 23770 23771
all 23772
spec 74 17954 3624
spec 23773 23231 23774
spec 23769 1 23775
subst 23239 23241 23236 23765 23776
mp 23237 23238 23777
intro 23778
mp 23229 23233 23779
intro 23780
mp 23220 3624 23781
intro 23782
gen 23783
mp 23200 23209 23784
intro 23785
dne 23786
mp 23193 3624 23787
intro 23788
gen 23789
mp 23093 23184 23790
intro 23791
dne 23792
mp 23090 3624 23793
intro 23794
gen 23795
mp 233 3624 23796
intro 23797
dne 23798
intro 23799
intro 23800
intro 23801
intro 23802
gen 23803
gen 23804
gen 23805
gen 23806
mp 1907 23080 23807
intro 23808
* 13166 69
= 23810 1
* 112 83
* 112 69
* 127 23813
= 23814 1
* 112 21518
* 146 148
= 1 23817
spec 23442 70 23443
refl 1861
law 23820
subst 23818 1861 23816 23819 23821
= 23814 13400
= 23813 1
* 17 148
= 1 23825
= 23825 1
= 23825 70
refl 21518
law 23829
subst 23828 70 22529 22646 23830
subst 23827 23023 22886 23044 23831
subst 23826 21518 22886 23832 23830
* 17 64
= 23412 1
* 1 69
= 23421 59
refl 23836
law 23838
subst 23837 69 15650 15705 23839
* 22529 5
spec 22640 5 22641
* 70 5
= 23433 22529
refl 23843
law 23845
subst 23844 70 22529 22646 23846
= 1 23433
spec 15672 5 22651
subst 23848 23843 23834 23849 23846
subst 23835 23843 23841 23847 23850
subst 23835 23841 23836 23842 23851
subst 23835 23836 22886 23840 23852
= 23813 1781
refl 83
law 23855
subst 23854 59 64 22621 23856
subst 23824 23834 22886 23853 23857
subst 23824 22886 21518 23833 23858
refl 23812
law 23860
subst 23823 83 21518 23859 23861
subst 23815 23816 1861 23822 23862
spec 21914 59 21917
subst 23811 23812 1861 23863 23864
gen 23865
gen 23866
gen 23867
gen 23868
mp 1866 23809 23869
intro 23870
spec 1849 1 3624
mp 1772 23872 3624
* 17 22526
s 23874
= 2287 23875
imp 23876 89
all 23877
imp 23878 89
s 59
* 6 23880
= 23881 1853
spec 23877 23880 3624
s 64
* 193 23884
* 1 1
* 1 23886
s 23887
= 23885 23888
subst 8826 5 193 3624 8947
* 6 5
s 23891
* 18198 23892
= 23893 1
+ 23886 23887
+ 23886 23895
+ 23886 23896
+ 1 23897
+ 1 23898
+ 1 23899
+ 51 23900
+ 51 23901
* 193 193
* 193 23903
s 23904
* 6 6
* 6 23906
s 23907
= 1 23908
= 23908 1
+ 23901 51
+ 1851 1852
+ 1851 23912
+ 1851 23913
+ 5 23914
+ 5 23915
+ 5 23916
+ 51 23917
+ 23918 51
= 23919 1
+ 23900 51
+ 51 23921
+ 23917 51
+ 51 23923
= 23924 356
= 23923 1
+ 51 23899
+ 1 23927
spec 22042 23899 22044
+ 23899 51
+ 1 23930
+ 23916 51
+ 5 23932
= 23933 8
= 23932 1
+ 51 23898
+ 1 23936
spec 22042 23898 22044
+ 23898 51
+ 1 23939
+ 23915 51
+ 5 23941
= 23942 8
= 23941 1
+ 51 23897
+ 1 23945
spec 22042 23897 22044
+ 23897 51
+ 1 23948
+ 23914 51
+ 5 23950
= 23951 8
= 23950 1
+ 51 23896
+ 23886 23954
+ 1851 356
+ 1851 1
+ 51 23957
= 23956 23958
+ 22526 8
+ 22526 1
+ 5 23961
= 23960 23962
all 23963
spec 34 23886 3624
spec 23964 51 23965
spec 23959 23896 23966
+ 23896 51
+ 23886 23968
+ 23913 51
+ 1851 23970
= 23971 23957
= 23970 1
+ 51 23895
+ 23886 23974
spec 23959 23895 23966
+ 23895 51
+ 23886 23977
+ 23912 51
+ 1851 23979
= 23980 23957
= 23979 1
+ 51 23887
+ 23886 23983
spec 23959 23887 23966
+ 23887 51
+ 23886 23986
+ 1852 51
+ 1851 23988
= 23989 23957
+ 1852 1
+ 1 1852
= 23991 23992
spec 15 23887 3624
spec 23993 51 23994
refl 23987
law 23996
subst 23990 23986 23983 23995 23997
+ 23912 1
+ 1851 23991
= 23999 24000
+ 22526 5
+ 24002 1
= 24003 23960
all 24004
spec 23 23886 3624
spec 24005 23887 24006
spec 24001 51 24007
subst 23982 23987 23984 23998 24008
subst 23982 23984 23974 23985 24009
refl 23978
law 24011
subst 23981 23977 23974 24010 24012
+ 23913 1
+ 1851 23999
= 24014 24015
spec 24005 23895 24006
spec 24016 51 24017
subst 23973 23978 23975 24013 24018
subst 23973 23975 23954 23976 24019
refl 23969
law 24021
subst 23972 23968 23954 24020 24022
+ 23914 1
+ 1851 24014
= 24024 24025
spec 24005 23896 24006
spec 24026 51 24027
subst 23953 23969 23955 24023 24028
subst 23953 23955 23945 23967 24029
refl 23949
law 24031
subst 23952 23948 23945 24030 24032
+ 23915 1
+ 5 24024
= 24034 24035
spec 22 23897 20531
spec 24036 51 24037
subst 23944 23949 23946 24033 24038
subst 23944 23946 23936 23947 24039
refl 23940
law 24041
subst 23943 23939 23936 24040 24042
+ 23916 1
+ 5 24034
= 24044 24045
spec 22 23898 20531
spec 24046 51 24047
subst 23935 23940 23937 24043 24048
subst 23935 23937 23927 23938 24049
refl 23931
law 24051
subst 23934 23930 23927 24050 24052
+ 23917 1
+ 5 24044
= 24054 24055
spec 22 23899 20531
spec 24056 51 24057
subst 23926 23931 23928 24053 24058
subst 23926 23928 23901 23929 24059
refl 23922
law 24061
subst 23925 23921 23901 24060 24062
+ 23918 1
+ 51 24054
= 24064 24065
spec 22576 23900 22577
spec 24066 51 24067
subst 23920 23922 23902 24063 24068
s 23901
= 1 23919
+ 23901 0
s 24072
+ 23918 0
s 24074
= 24075 193
add0 23901
law 24077
refl 24073
law 24079
subst 24076 24072 23901 24078 24080
addS 23901 0
law 24082
subst 23920 24073 24070 24081 24083
refl 23911
law 24085
subst 24071 23911 24070 24084 24086
= 23908 193
= 23907 1
+ 1 23886
+ 1 24090
+ 51 24091
* 356 24092
+ 5 1851
+ 5 24094
+ 51 24095
* 20749 24096
= 24097 1
+ 1 23896
+ 24092 24099
+ 5 23913
+ 24096 24101
= 24102 1
+ 24091 24099
+ 51 24104
+ 24095 24101
+ 51 24106
= 24107 356
= 24106 1
+ 24090 24099
+ 1 24110
+ 24094 24101
+ 5 24112
= 24113 8
= 24112 1
+ 23886 24099
+ 1 24116
+ 1851 24101
+ 5 24118
= 24119 8
+ 1851 8
+ 5 23957
= 24121 24122
spec 23964 1 23965
spec 24123 23896 24124
refl 24117
law 24126
subst 24120 24116 23898 24125 24127
+ 24094 1
= 24129 24122
spec 22 23886 20531
spec 24130 24099 24131
subst 24115 24117 23899 24128 24132
refl 24111
law 24134
subst 24114 24110 23899 24133 24135
+ 24095 1
+ 5 24129
= 24137 24138
spec 22 24090 20531
spec 24139 24099 24140
subst 24109 24111 23900 24136 24141
refl 24105
law 24143
subst 24108 24104 23900 24142 24144
+ 24096 1
+ 51 24137
= 24146 24147
spec 22576 24091 22577
spec 24148 24099 24149
subst 24103 24105 23901 24145 24150
* 51 24092
* 1 24092
+ 24152 24153
* 51 24096
* 5 24096
+ 24155 24156
= 24157 1
+ 24092 24153
+ 24096 24156
= 24160 24146
= 24156 1
* 1 24091
+ 52 24163
* 5 24095
+ 20581 24165
= 24166 1
+ 1 24163
+ 5 24165
= 24169 8
= 24165 1
* 1 24090
+ 23886 24172
* 5 24094
+ 1851 24174
= 24175 23957
* 5 8
+ 1851 59
= 24177 24178
spec 73 1 20635
spec 24179 23886 24180
refl 24173
law 24182
subst 24176 24172 23895 24181 24183
spec 24179 24090 24180
subst 24171 24173 23896 24184 24185
refl 24168
law 24187
subst 24170 24163 23896 24186 24188
+ 1 24165
= 24166 24190
refl 24164
law 24192
subst 24191 52 1 20643 24193
subst 24167 24168 24099 24189 24194
spec 20650 24091 20651
subst 24162 24164 24099 24195 24196
refl 24159
law 24198
subst 24161 24153 24099 24197 24199
+ 1 24156
= 24157 24201
= 24155 1
* 51 24091
+ 22691 24204
* 51 24095
+ 22691 24206
= 24207 1
+ 51 24204
+ 51 24206
= 24210 356
= 24206 1
* 51 24090
+ 55 24213
* 51 24094
+ 357 24215
= 24216 1
+ 1 24213
+ 5 24215
= 24219 8
= 24215 1
* 51 23886
+ 55 24222
* 51 1851
+ 357 24224
= 24225 1
+ 1 24222
+ 5 24224
= 24228 8
spec 56 23886 3624
refl 24227
law 24231
subst 24229 24222 23886 24230 24232
+ 1 24224
= 24225 24234
refl 24223
law 24236
subst 24235 55 1 21132 24237
subst 24226 24227 24090 24233 24238
spec 22010 1 22011
spec 22009 23886 24240
subst 24221 24223 24090 24239 24241
refl 24218
law 24243
subst 24220 24213 24090 24242 24244
+ 1 24215
= 24216 24246
refl 24214
law 24248
subst 24247 55 1 21132 24249
subst 24217 24218 24091 24245 24250
spec 22009 24090 24240
subst 24212 24214 24091 24251 24252
refl 24209
law 24254
subst 24211 24204 24091 24253 24255
+ 1 24206
= 24207 24257
refl 24205
law 24259
subst 24258 22691 51 22706 24260
subst 24208 24209 24092 24256 24261
spec 22713 24091 22714
subst 24203 24205 24092 24262 24263
refl 24154
law 24265
subst 24202 24152 24092 24264 24266
subst 24158 24159 24100 24200 24267
spec 20753 1 20754
spec 20752 24092 24269
subst 24098 24154 24100 24268 24270
subst 24098 24100 23901 24151 24271
* 356 23903
* 20749 23906
= 24274 20750
= 23906 1
* 356 356
* 20749 20749
= 24278 1
+ 356 24090
spec 22575 24090 23150
* 1 356
+ 22711 24282
* 51 20749
* 5 20749
+ 24284 24285
= 24286 1
+ 356 24282
+ 20749 24285
= 24289 22574
= 24285 1
+ 52 23886
+ 20581 1851
+ 1 1851
= 24293 24294
refl 24292
law 24296
subst 24295 52 1 20643 24297
spec 20650 1 20651
subst 24291 24292 24090 24298 24299
refl 24288
law 24301
subst 24290 24282 24090 24300 24302
+ 1 24285
= 24286 24304
= 24284 1
+ 22691 357
= 24307 1
+ 51 55
+ 51 357
= 24310 356
refl 24309
law 24312
subst 24311 55 1 21132 24313
+ 1 357
= 24307 24315
refl 22712
law 24317
subst 24316 22691 51 22706 24318
subst 24308 24309 356 24314 24319
spec 22713 1 22714
subst 24306 22712 356 24320 24321
refl 24283
law 24323
subst 24305 22711 356 24322 24324
subst 24287 24288 24280 24303 24325
spec 20752 356 24269
subst 24279 24283 24280 24326 24327
subst 24279 24280 24092 24281 24328
* 356 193
* 20749 6
= 24331 20750
refl 24330
law 24333
subst 24332 193 356 23173 24334
* 1 6
= 23906 24336
refl 23903
law 24338
subst 24337 193 356 23173 24339
subst 24276 24330 24277 24335 24340
subst 24276 24277 24092 24329 24341
refl 24273
law 24343
subst 24275 23903 24092 24342 24344
* 1 23906
= 23907 24346
refl 23904
law 24348
subst 24347 193 356 23173 24349
subst 24089 24273 24093 24345 24350
subst 24089 24093 23901 24272 24351
refl 23905
law 24353
subst 24088 23904 23901 24352 24354
subst 23910 24070 23911 24087 24355
subst 23910 23911 23902 24069 24356
subst 23909 23905 23902 24357 24354
+ 51 356
+ 51 24090
* 24359 24360
+ 51 20749
+ 51 24094
* 24362 24363
= 24364 1
+ 1 24099
+ 51 24366
+ 24360 24367
+ 5 24101
+ 51 24369
+ 24363 24370
= 24371 1
+ 24090 24367
+ 51 24373
+ 24094 24370
+ 51 24375
= 24376 356
= 24375 1
+ 23886 24367
+ 1 24379
+ 1851 24370
+ 5 24381
= 24382 8
= 24381 1
+ 23886 24366
+ 51 24385
+ 1851 24369
+ 51 24387
= 24388 356
= 24387 1
spec 24123 24099 24124
subst 24390 24117 23899 24128 24391
refl 24386
law 24393
subst 24389 24385 23899 24392 24394
spec 23959 24366 23966
subst 24384 24386 23927 24395 24396
refl 24380
law 24398
subst 24383 24379 23927 24397 24399
spec 24130 24367 24131
subst 24378 24380 23928 24400 24401
subst 24378 23928 23901 23929 24402
refl 24374
law 24404
subst 24377 24373 23901 24403 24405
+ 24363 1
+ 51 24129
= 24407 24408
spec 22576 24090 22577
spec 24409 24367 24410
subst 24372 24374 23902 24406 24411
* 51 24360
* 356 24360
+ 24413 24414
* 51 24363
* 20749 24363
+ 24416 24417
= 24418 1
+ 24360 24414
+ 24363 24417
= 24421 24407
= 24417 1
+ 1 23895
+ 24360 24424
+ 5 23912
+ 24363 24426
= 24427 1
+ 24090 24424
+ 51 24429
+ 24094 24426
+ 51 24431
= 24432 356
= 24431 1
+ 23886 24424
+ 1 24435
+ 1851 24426
+ 5 24437
= 24438 8
spec 24123 23895 24124
refl 24436
law 24441
subst 24439 24435 24099 24440 24442
spec 24130 24424 24131
subst 24434 24436 24366 24443 24444
refl 24430
law 24446
subst 24433 24429 24366 24445 24447
spec 24409 24424 24410
subst 24428 24430 24367 24448 24449
* 1 24360
+ 24413 24451
* 5 24363
+ 24416 24453
= 24454 1
+ 24360 24451
+ 24363 24453
= 24457 24407
= 24453 1
+ 52 24172
+ 20581 24174
= 24461 1
+ 1 24172
+ 5 24174
= 24464 8
refl 24463
law 24466
subst 24465 24172 23895 24181 24467
+ 1 24174
= 24461 24469
refl 24460
law 24471
subst 24470 52 1 20643 24472
subst 24462 24463 24424 24468 24473
spec 20650 24090 20651
subst 24459 24460 24424 24474 24475
refl 24456
law 24477
subst 24458 24451 24424 24476 24478
+ 1 24453
= 24454 24480
= 24416 1
+ 22691 24213
+ 22691 24215
= 24484 1
+ 51 24213
+ 51 24215
= 24487 356
refl 24486
law 24489
subst 24488 24213 24090 24242 24490
= 24484 24246
refl 24483
law 24493
subst 24492 22691 51 22706 24494
subst 24485 24486 24360 24491 24495
spec 22713 24090 22714
subst 24482 24483 24360 24496 24497
refl 24452
law 24499
subst 24481 24413 24360 24498 24500
subst 24455 24456 24425 24479 24501
spec 20752 24360 24269
subst 24423 24452 24425 24502 24503
subst 24423 24425 24367 24450 24504
refl 24420
law 24506
subst 24422 24414 24367 24505 24507
+ 1 24417
= 24418 24509
refl 24415
law 24511
subst 24510 24413 24360 24498 24512
subst 24419 24420 24368 24508 24513
* 24362 1
+ 55 20750
= 24515 24516
spec 20753 356 20754
spec 24517 24360 24518
subst 24365 24415 24368 24514 24519
subst 24365 24368 23902 24412 24520
* 193 1
s 24522
* 24359 24523
* 24362 23892
= 24525 24515
= 23892 1
+ 24090 51
+ 24094 51
= 24529 1
+ 51 23886
+ 1 24531
spec 22042 23886 22044
+ 23886 51
+ 1 24534
+ 1851 51
+ 5 24536
= 24537 8
= 23957 24294
spec 15 23886 3624
spec 24539 51 24540
refl 24535
law 24542
subst 24538 24534 24531 24541 24543
spec 24130 51 24131
subst 24530 24535 24532 24544 24545
subst 24530 24532 24360 24533 24546
s 24090
= 1 24529
+ 24090 0
s 24550
+ 24094 0
s 24552
= 24553 193
add0 24090
law 24555
refl 24551
law 24557
subst 24554 24550 24090 24556 24558
addS 24090 0
law 24560
subst 24530 24551 24548 24559 24561
refl 24528
law 24563
subst 24549 24528 24548 24562 24564
= 23892 193
= 23891 1
* 356 1
* 20749 5
= 24569 1
+ 55 23886
+ 357 1851
= 24572 24294
refl 24571
law 24574
subst 24573 55 1 21132 24575
spec 20752 1 24269
subst 24570 24571 24090 24576 24577
= 23891 64
refl 24522
law 24580
subst 24579 193 356 23173 24581
subst 24567 24568 24090 24578 24582
refl 24523
law 24584
subst 24566 24522 24090 24583 24585
subst 24527 24548 24528 24565 24586
subst 24527 24528 24360 24547 24587
refl 24524
law 24589
subst 24526 24523 24360 24588 24590
* 1 23892
= 23893 24592
s 193
= 18198 1
+ 356 51
+ 20749 51
= 24597 1
+ 51 23154
+ 51 23125
= 24600 356
refl 24599
law 24602
subst 24601 23154 356 23156 24603
spec 22575 51 23150
subst 24598 24599 24359 24604 24605
s 356
= 1 24597
+ 356 0
s 24609
+ 20749 0
s 24611
= 24612 193
add0 356
law 24614
refl 24610
law 24616
subst 24613 24609 356 24615 24617
addS 356 0
law 24619
subst 24598 24610 24607 24618 24620
refl 24596
law 24622
subst 24608 24596 24607 24621 24623
= 18198 193
refl 24594
law 24626
subst 24625 193 356 23173 24627
subst 24595 24607 24596 24624 24628
subst 24595 24596 24359 24606 24629
* 24594 24523
refl 24631
law 24632
subst 24593 24594 24359 24630 24633
subst 23894 24524 24361 24591 24634
subst 23894 24361 23902 24521 24635
subst 23894 23902 23905 24358 24636
subst 23889 193 5 23890 24637
mp 23882 23883 24638
intro 24639
mp 23879 3624 24640
intro 24641
gen 24642
mp 196 23873 24643
intro 24644
dne 24645
intro 24646
gen 24647
mp 1859 23871 24648
intro 24649
spec 198 1 3624
spec 15567 1 15568
mp 1772 24652 3624
subst 8950 1 0 3624 8957
mp 15565 24653 24654
intro 24655
mp 192 24651 24656
intro 24657
gen 24658
mp 1850 24650 24659
intro 24660
imp 316 89
all 24662
+ 1961 5
= 24664 17
imp 24665 89
all 24666
imp 24667 89
imp 24668 89
imp 340 24669
imp 24670 89
imp 24671 89
all 24672
imp 24673 89
* 193 5
spec 1836 24675 3624
spec 24674 17 24676
imp 348 89
all 24678
imp 24679 89
spec 24678 1 3624
= 24664 240
imp 24682 89
all 24683
imp 24684 89
imp 24685 89
imp 340 24686
imp 24687 89
imp 24688 348
* 1887 1
+ 24690 5
= 24691 545
imp 24692 89
all 24693
imp 24694 89
imp 24695 89
imp 17677 24696
imp 24697 89
imp 24698 17686
all 24699
= 309 389
imp 24701 89
all 24702
imp 24703 89
imp 24704 89
imp 298 24705
imp 24706 89
= 389 300
imp 24708 89
all 24709
imp 24710 89
imp 24711 89
imp 298 24712
imp 24713 89
imp 24707 24714
all 24715
all 24716
spec 1841 112 3624
spec 24717 17 24718
spec 24700 5 24719
spec 24689 1 24720
mp 316 24721 3624
mp 307 24681 24722
intro 24723
mp 24680 3624 24724
intro 24725
gen 24726
mp 24663 24677 24727
intro 24728
dne 24729
gen 24730
gen 24731
gen 24732
mp 1848 24661 24733
intro 24734
mp 298 3624 3624
intro 24736
intro 24737
mp 315 3624 24738
intro 24739
dne 24740
mp 298 3624 24741
mp 313 3624 3624
intro 24743
intro 24744
mp 315 3624 24745
intro 24746
dne 24747
spec 331 1 3624
+ 19999 17
= 24750 42
= 1961 328
spec 66 294 3624
spec 24752 1 24753
refl 309
law 24755
subst 24751 308 299 24754 24756
= 1 24750
subst 24758 309 127 3624 24756
subst 16839 309 300 24757 24759
mp 301 24749 24760
intro 24761
mp 333 3624 24762
intro 24763
gen 24764
mp 312 24748 24765
intro 24766
dne 24767
mp 304 24742 24768
intro 24769
intro 24770
gen 24771
gen 24772
gen 24773
gen 24774
mp 1842 24735 24775
intro 24776
= 279 168
imp 24778 89
all 24779
imp 24780 89
imp 24781 89
imp 278 24782
imp 24783 89
imp 24784 89
all 24785
imp 24786 89
imp 1835 24787
all 24788
= 7 168
imp 24790 89
all 24791
imp 24792 89
+ 2287 5
= 24794 0
imp 24795 89
all 24796
imp 24797 89
imp 24798 89
imp 24793 24799
imp 24800 89
imp 24801 89
all 24802
imp 24803 89
ind 1835
+ 58 0
= 24806 0
imp 24807 89
all 24808
imp 24809 89
imp 24810 89
imp 1763 24811
imp 24812 89
spec 24802 0 3624
mp 1763 3624 23095
* 193 0
+ 24816 0
= 24817 0
spec 24808 0 3624
* 6 0
+ 24820 0
= 24821 1
mul0 193
law 24823
add0 24816
law 24825
subst 24822 24816 0 24824 24826
mp 24818 24819 24827
intro 24828
mp 24810 24815 24829
intro 24830
mp 24813 24814 24831
intro 24832
mp 24804 24805 24833
+ 249 5
= 24835 261
imp 24836 89
all 24837
imp 24838 89
imp 24839 89
imp 22203 24840
imp 24841 89
imp 24842 89
all 24843
imp 24844 89
mp 1829 3624 3624
intro 24846
intro 24847
mp 1831 3624 24848
intro 24849
dne 24850
+ 17152 5
= 24852 238
imp 24853 89
all 24854
imp 24855 89
imp 24856 89
imp 876 24857
imp 24858 89
imp 24859 89
all 24860
imp 24861 89
= 6 261
imp 24863 89
= 17896 238
imp 24865 89
all 24866
imp 24867 89
+ 249 168
= 24869 261
imp 24870 89
all 24871
imp 24872 89
imp 24873 89
imp 24868 24874
imp 24875 89
spec 24860 6 3624
imp 23124 89
= 17901 5
imp 24879 89
all 24880
imp 24881 89
imp 24878 24882
imp 15055 24883
spec 210 6 3624
spec 24884 261 24885
mp 19237 24886 3624
mp 24864 24887 3624
mp 24868 3624 24888
+ 266 6
= 24890 168
spec 24871 1 3624
+ 246 168
= 24893 1
s 279
+ 246 17
s 24896
= 24897 193
refl 24895
law 24899
subst 24898 279 17 3624 24900
addS 266 5
law 24902
subst 24894 24895 168 24901 24903
mp 24891 24892 24904
intro 24905
mp 24873 24889 24906
intro 24907
mp 24876 24877 24908
intro 24909
mp 24862 3624 24910
intro 24911
+ 249 0
= 24913 261
imp 24914 89
all 24915
imp 24916 89
imp 24917 89
imp 17271 24918
imp 24919 89
spec 24860 0 3624
spec 1763 112 3624
mp 17271 3624 24922
* 261 193
+ 24924 0
= 24925 168
spec 24915 193 3624
* 238 6
+ 24928 0
= 24929 1
+ 266 261
+ 246 238
= 24932 1
+ 64 1
+ 64 168
= 24934 24935
= 1 238
= 1 168
refl 6
law 24939
subst 24938 6 261 3624 24940
refl 261
law 24942
subst 24937 261 6 24941 24943
+ 58 6
refl 24945
law 24946
subst 24936 6 261 24944 24947
subst 24933 24890 168 24904 24948
mulS 261 1
law 24950
add0 24924
law 24952
subst 24930 24924 24931 24951 24953
subst 24930 24931 168 24949 24954
mp 24926 24927 24955
intro 24956
mp 24917 24923 24957
intro 24958
mp 24920 24921 24959
intro 24960
mp 24862 3624 24961
intro 24962
mp 24864 24912 24963
intro 24964
dne 24965
mp 24862 3624 24966
intro 24967
gen 24968
mp 1828 24851 24969
intro 24970
dne 24971
intro 24972
mp 278 3624 3624
intro 24974
intro 24975
mp 1831 3624 24976
intro 24977
dne 24978
mp 278 24973 24979
mp 24845 3624 24980
intro 24981
gen 24982
mp 1834 3624 24983
intro 24984
dne 24985
intro 24986
gen 24987
mp 24789 24834 24988
gen 24989
mp 1837 24777 24990
intro 24991
= 8 261
imp 24993 89
all 24994
imp 24995 89
imp 24996 1811
imp 1772 24997
all 24998
imp 24999 1815
imp 25000 89
imp 25001 89
imp 1772 25002
imp 25003 89
imp 25004 89
all 25005
imp 25006 89
imp 1823 25007
all 25008
imp 216 89
all 25010
imp 25011 89
imp 25012 1811
imp 1772 25013
all 25014
imp 25015 200
imp 25016 89
imp 25017 89
imp 1772 25018
imp 25019 89
imp 25020 89
all 25021
imp 25022 89
ind 1823
= 59 168
imp 25025 89
all 25026
imp 25027 89
imp 25012 25028
imp 1772 25029
all 25030
imp 102 89
imp 25031 25032
imp 25033 89
imp 25034 89
imp 1763 25035
imp 25036 89
spec 25021 193 3624
= 356 0
imp 25039 89
all 25040
imp 25041 89
spec 181 0 3624
imp 108 1772
imp 1768 25044
all 25045
spec 125 51 3624
spec 25046 1 25047
spec 25045 0 25048
mp 1772 25049 3624
mp 25012 25050 3624
mp 25042 25043 25051
intro 25052
dne 25053
intro 25054
intro 25055
gen 25056
mp 25031 3624 25057
mp 102 25058 19891
intro 25059
mp 25034 24815 25060
intro 25061
mp 25037 25038 25062
intro 25063
mp 25023 25024 25064
= 8 238
imp 25066 89
all 25067
imp 25068 89
imp 25069 1811
imp 1772 25070
all 25071
imp 2050 89
imp 25072 25073
imp 25074 89
imp 25075 89
imp 1772 25076
imp 25077 89
imp 25078 89
all 25079
imp 25080 89
* 5 168
= 356 25082
imp 25083 89
all 25084
imp 25085 89
* 17 261
= 59 25087
imp 25088 89
all 25089
imp 25090 89
imp 24996 25091
imp 1772 25092
all 25093
= 113 25082
imp 25095 89
all 25096
imp 25097 89
imp 25098 89
imp 25094 25099
imp 25100 89
imp 25101 89
imp 25086 25102
imp 25103 89
spec 25079 24336 3624
= 356 168
imp 25106 89
all 25107
imp 25108 89
spec 1779 1 3624
spec 1778 6 25110
mp 1772 25111 3624
spec 1763 5 3624
mp 25109 25112 25113
mp 25086 3624 25114
imp 24938 89
= 70 112
imp 25117 89
all 25118
imp 25119 89
= 70 148
imp 25121 89
all 25122
imp 25123 89
imp 25120 25124
spec 1792 1 3624
spec 1791 5 25126
spec 25125 168 25127
imp 1874 1922
imp 1772 25129
spec 25130 1 3624
mp 1772 25131 3624
spec 1794 17 22408
spec 209 168 22406
mp 24996 25134 3624
mp 25116 25135 3624
mp 278 25133 25136
mp 1807 25132 25137
mp 1811 25128 25138
mp 25091 3624 25139
intro 25140
= 64 25082
spec 25089 5 3624
= 22529 25087
subst 8950 1 168 3624 8957
* 1 261
= 266 25146
spec 66 168 3624
spec 25147 5 25148
subst 25144 168 1 25145 25149
mp 25142 25143 25150
intro 25151
mp 25091 3624 25152
intro 25153
mp 25116 25141 25154
intro 25155
dne 25156
intro 25157
intro 25158
gen 25159
mp 25094 3624 25160
= 8 25082
imp 25162 89
all 25163
imp 25164 89
spec 19026 1 19027
spec 20064 24336 25166
mp 121 25167 3624
spec 1802 1 3624
spec 1801 6 25169
mp 25109 25170 25113
mp 25165 25168 25171
mp 25098 25161 25172
intro 25173
mp 25101 25115 25174
intro 25175
mp 25104 25105 25176
intro 25177
intro 25178
mp 121 3624 3624
intro 25180
intro 25181
mp 1816 3624 25182
intro 25183
dne 25184
mp 121 25179 25185
intro 25186
mp 1814 3624 3624
intro 25188
intro 25189
mp 1816 3624 25190
intro 25191
dne 25192
mp 1814 25187 25193
intro 25194
mp 1817 3624 3624
intro 25196
intro 25197
mp 1819 3624 25198
intro 25199
dne 25200
mp 1817 25195 25201
intro 25202
mp 1819 3624 19194
intro 25204
dne 25205
mp 1772 25203 25206
intro 25207
mp 1820 25208 3624
mp 25081 3624 25209
intro 25210
gen 25211
mp 1822 3624 25212
intro 25213
dne 25214
intro 25215
gen 25216
mp 25009 25065 25217
gen 25218
mp 1825 24992 25219
intro 25220
+ 20584 1
= 25222 69
imp 25223 89
all 25224
imp 25225 89
= 25 20584
imp 25227 89
all 25228
imp 25229 89
= 113 21402
imp 25231 89
all 25232
imp 25233 89
+ 21402 1
= 25235 5
imp 25236 89
all 25237
imp 25238 89
imp 25239 121
imp 25234 25240
spec 20065 20581 20066
spec 25241 59 25242
= 5 20581
imp 7041 121
spec 110 5 3624
spec 25245 20581 25246
= 1 20584
refl 20581
law 25249
subst 25248 20581 5 20607 25250
mp 25244 25247 25251
mp 25230 25243 25252
= 25235 148
imp 25254 89
all 25255
imp 25256 89
imp 1772 25257
imp 22224 25258
= 147 21413
imp 25260 89
all 25261
imp 25262 89
imp 108 25263
imp 20115 25264
all 25265
= 8788 112
imp 25267 89
all 25268
imp 25269 89
+ 15655 1
= 25271 148
imp 25272 89
all 25273
imp 25274 89
imp 108 25275
imp 25270 25276
all 25277
all 25278
spec 157 5 3624
spec 25279 5 25280
spec 25266 51 25281
spec 25259 1 25282
mp 19229 25283 19231
mp 1772 25284 3624
mp 25226 25253 25285
intro 25286
gen 25287
gen 25288
mp 1803 25221 25289
intro 25290
+ 8798 1
= 25292 23125
imp 25293 89
all 25294
imp 25295 89
= 6904 18
imp 25297 89
all 25298
imp 25299 89
imp 25300 20062
all 25301
spec 166 5 3624
spec 25302 1 25303
spec 164 51 25304
= 169 23125
imp 25306 89
all 25307
imp 25308 89
= 25292 168
imp 25310 89
all 25311
imp 25312 89
+ 8737 1
= 25314 261
imp 25315 89
all 25316
imp 25317 89
= 25314 5
imp 25319 89
all 25320
imp 25321 89
imp 15055 25322
imp 25318 25323
+ 8739 1
= 25325 17
imp 25326 89
all 25327
imp 25328 89
= 25325 5
imp 25330 89
all 25331
imp 25332 89
imp 108 25333
imp 25329 25334
all 25335
spec 125 23125 3624
spec 25336 6 25337
spec 25324 23154 25338
= 23125 6
imp 23128 25322
spec 110 23125 3624
spec 25341 6 25342
subst 24938 6 20749 23143 24940
subst 23128 20749 6 25344 23126
mp 25340 25343 25345
mp 25313 25339 25346
= 7 23125
imp 25348 89
all 25349
imp 25350 89
= 372 168
imp 25352 89
all 25353
imp 25354 89
imp 186 15055
imp 25355 25356
spec 15068 193 15069
spec 25357 23154 25358
mp 173 25359 3624
= 193 23154
imp 23153 186
spec 110 193 3624
spec 25362 23154 25363
subst 23157 23154 356 23156 23171
subst 23153 356 23154 25365 23173
mp 25361 25364 25366
mp 25351 25360 25367
mp 25309 25347 25368
mp 25296 25305 25369
intro 25370
gen 25371
gen 25372
mp 1796 25291 25373
intro 25374
= 13400 766
imp 25376 89
all 25377
imp 25378 89
* 112 64
= 25380 69
spec 25377 64 3624
* 127 15650
= 25383 1
* 1781 5
* 21413 17
= 25386 22529
refl 25385
law 25388
subst 25387 1781 17 3624 25389
= 1 25386
spec 21915 1 21916
spec 21448 5 25392
subst 25391 25385 25380 25393 25389
subst 25384 25385 69 25390 25394
mp 25381 25382 25395
intro 25396
mp 25379 3624 25397
intro 25398
gen 25399
mp 1784 3624 25400
intro 25401
dne 25402
intro 25403
gen 25404
gen 25405
gen 25406
mp 1793 25375 25407
intro 25408
+ 22691 1
= 25410 69
imp 25411 89
all 25412
imp 25413 89
= 356 22691
imp 25415 89
all 25416
imp 25417 89
= 25410 5
imp 25419 89
all 25420
imp 25421 89
imp 25422 1772
imp 25418 25423
spec 25046 22691 25047
spec 25424 59 25425
= 51 22691
= 51 1
imp 25428 1772
spec 110 51 3624
spec 25429 22691 25430
= 1 22691
refl 22691
law 25433
subst 25432 22691 51 22706 25434
mp 25427 25431 25435
mp 25418 25426 25436
= 25410 148
imp 25438 89
all 25439
imp 25440 89
imp 1772 25441
imp 1984 25442
= 20126 21413
imp 25444 89
all 25445
imp 25446 89
imp 108 25447
imp 1870 25448
all 25449
spec 20141 5 20142
spec 25450 51 25451
spec 25443 1 25452
mp 1768 25453 3624
mp 1772 25454 3624
mp 25414 25437 25455
intro 25456
intro 25457
gen 25458
gen 25459
mp 1780 25409 25460
intro 25461
imp 97 1763
spec 175 0 3624
spec 25463 1 25464
mp 97 25465 22185
gen 25466
mp 1764 25462 25467
intro 25468
= 51 437
imp 25470 89
all 25471
imp 25472 89
imp 25473 89
imp 436 25474
imp 25475 89
= 51 300
imp 25477 89
all 25478
imp 25479 89
imp 25480 89
imp 298 25481
imp 25482 89
= 51 461
imp 25484 89
all 25485
imp 25486 89
imp 25487 89
imp 459 25488
imp 25489 89
imp 25483 25490
imp 1744 25491
all 25492
all 25493
imp 25476 89
imp 25494 25495
imp 25496 89
imp 25497 89
imp 25476 25498
imp 25499 89
imp 25500 89
all 25501
imp 25502 89
spec 1757 51 3624
s 22691
= 432 25505
imp 25506 89
all 25507
imp 25508 89
* 1 25505
+ 25510 51
= 51 25511
imp 25512 89
all 25513
imp 25514 89
imp 25515 89
imp 25509 25516
imp 25517 89
* 168 51
s 25519
= 7 25520
imp 25521 89
all 25522
imp 25523 89
* 1 25520
+ 25525 5
= 51 25526
imp 25527 89
all 25528
imp 25529 89
imp 25530 89
imp 25524 25531
imp 25532 89
* 453 51
s 25534
= 452 25535
imp 25536 89
all 25537
imp 25538 89
* 1 25535
+ 25540 450
= 51 25541
imp 25542 89
all 25543
imp 25544 89
imp 25545 89
imp 25539 25546
imp 25547 89
imp 25533 25548
imp 1744 25549
all 25550
all 25551
imp 25518 89
imp 25552 25553
imp 25554 89
imp 25555 89
imp 25518 25556
imp 25557 89
spec 25501 51 3624
+ 431 0
= 25560 25505
spec 25507 0 3624
= 25560 1
+ 51 51
= 1 25505
= 25505 1
= 1 25564
= 25564 1
+ 51 0
s 25569
= 25570 193
add0 51
law 25572
refl 25570
law 25574
subst 25571 25569 51 25573 25575
addS 51 0
law 25577
subst 25568 25570 431 25576 25578
refl 25564
law 25580
subst 25567 25564 431 25579 25581
= 25505 193
refl 25505
law 25584
subst 25583 22691 51 22706 25585
subst 25566 431 25564 25582 25586
subst 25565 25505 25564 25587 25585
+ 25564 0
add0 25564
law 25590
= 25560 23159
refl 25560
law 25593
subst 25592 431 25564 25582 25594
subst 25563 25589 25564 25591 25595
subst 25563 25564 25505 25588 25596
mp 25561 25562 25597
intro 25598
mp 25509 3624 25599
* 0 25505
+ 25601 51
= 51 25602
spec 25513 0 3624
= 1 25602
= 25602 1
+ 0 51
spec 3 51 3624
= 25602 23154
= 25601 1
* 0 25564
spec 49 25564 3624
= 25601 48
refl 25601
law 25614
subst 25613 25505 25564 25587 25615
subst 25610 25611 0 25612 25616
refl 25602
law 25618
subst 25609 25601 0 25617 25619
subst 25606 25607 51 25608 25620
subst 25605 25602 51 25621 25619
mp 25603 25604 25622
intro 25623
mp 25515 25600 25624
intro 25625
mp 25518 3624 25626
mp 25552 3624 19293
mp 25518 25628 25626
intro 25629
mp 25555 25627 25630
intro 25631
mp 25558 25559 25632
intro 25633
mp 25503 25504 25634
intro 25635
mp 1759 25469 25636
intro 25637
imp 204 89
spec 236 1 3624
spec 235 5 25640
mp 25639 25641 3624
mp 186 3624 25642
intro 25643
dne 25644
intro 25645
gen 25646
gen 25647
mp 1740 25638 25648
intro 25649
imp 9653 89
imp 9800 10759
imp 25652 89
imp 25653 89
imp 9698 25654
imp 25655 89
imp 25656 89
all 25657
imp 25658 89
imp 25659 89
all 25660
imp 25661 89
= 169 15227
imp 25663 89
all 25664
imp 25665 89
+ 15232 17
= 127 25667
imp 25668 89
all 25669
imp 25670 89
imp 25671 89
imp 25666 25672
imp 25673 89
= 807 15119
imp 25675 89
all 25676
imp 25677 89
+ 15124 18
= 127 25679
imp 25680 89
all 25681
imp 25682 89
imp 25683 89
imp 25678 25684
imp 25685 89
imp 25686 89
imp 9800 25687
imp 25688 89
imp 25689 89
imp 25674 25690
imp 25691 89
imp 25692 89
all 25693
imp 25694 89
imp 25695 89
all 25696
= 239 238
imp 25698 89
all 25699
imp 25700 89
spec 1149 112 3624
spec 92 261 3624
mp 25701 25702 25703
= 240 8
imp 25705 89
imp 10757 25706
imp 25707 89
imp 25708 89
imp 10655 25709
imp 25710 89
imp 25711 89
all 25712
imp 25713 89
imp 25714 89
all 25715
imp 25716 89
= 545 8
imp 25718 89
imp 10950 25719
imp 25720 89
imp 25721 89
imp 10848 25722
imp 25723 89
imp 25724 89
all 25725
imp 25726 89
imp 25727 89
all 25728
imp 25729 89
imp 2446 4575
imp 25731 89
imp 25732 89
imp 371 25733
imp 25734 89
imp 25735 89
all 25736
imp 25737 89
imp 25738 89
all 25739
imp 25740 89
= 240 25
imp 25742 89
imp 10757 25743
imp 25744 89
imp 25745 89
imp 25741 25746
imp 25747 89
imp 25748 89
all 25749
imp 25750 89
spec 25728 5 3624
spec 25749 1 3624
= 240 364
imp 25754 89
all 25755
imp 25756 89
imp 25757 89
imp 362 25758
imp 25759 89
= 240 3952
imp 25761 89
all 25762
imp 25763 89
imp 25764 89
imp 3950 25765
imp 25766 89
= 398 816
imp 25768 89
all 25769
imp 25770 89
imp 25771 89
imp 814 25772
imp 25773 89
imp 25774 89
imp 3919 25775
imp 25776 89
imp 25777 89
imp 18340 25778
imp 25779 89
imp 25780 89
all 25781
imp 25782 89
imp 25783 89
all 25784
imp 25785 89
imp 3963 25786
all 25787
imp 25788 89
imp 25767 25789
imp 25790 89
imp 25791 89
imp 25760 25792
imp 25793 89
imp 25794 89
all 25795
imp 25796 89
spec 9696 112 3624
= 356 15354
imp 25799 89
all 25800
imp 25801 89
+ 15359 0
= 127 25803
imp 25804 89
all 25805
imp 25806 89
imp 25807 89
imp 25802 25808
imp 25809 89
= 807 17907
imp 25811 89
all 25812
imp 25813 89
+ 17912 18
= 389 25815
imp 25816 89
all 25817
imp 25818 89
imp 25819 89
imp 25814 25820
imp 25821 89
imp 25822 89
imp 1424 25823
imp 25824 89
imp 25825 89
imp 18329 25826
imp 25827 89
imp 25828 89
all 25829
imp 25830 89
imp 25831 89
all 25832
imp 25833 89
imp 1178 25834
all 25835
imp 25836 89
imp 25674 25837
imp 25838 89
imp 25839 89
imp 25810 25840
imp 25841 89
spec 25795 17 3624
mp 25810 3624 3624
mp 25674 3624 3624
* 808 389
s 25846
= 807 25847
imp 25848 89
all 25849
imp 25850 89
* 1 25847
+ 25852 18
= 398 25853
imp 25854 89
all 25855
imp 25856 89
imp 25857 89
imp 25851 25858
imp 25859 89
imp 25860 89
imp 3919 25861
imp 25862 89
imp 25863 89
imp 18562 25864
imp 25865 89
imp 25866 89
all 25867
imp 25868 89
imp 25869 89
all 25870
imp 25871 89
imp 10789 25872
spec 25873 1 3624
imp 6791 186
imp 541 25875
spec 22180 545 22181
spec 25876 546 25877
mp 1178 25878 3624
mp 15047 25879 15073
mp 9673 25874 25880
intro 25881
gen 25882
mp 25836 25845 25883
intro 25884
mp 25839 25844 25885
intro 25886
mp 25842 25843 25887
intro 25888
mp 25797 25798 25889
intro 25890
mp 9698 3624 25891
mp 9800 3624 3624
= 3673 15148
imp 25894 89
all 25895
imp 25896 89
+ 15153 545
= 240 25898
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
imp 25897 25903
imp 25904 89
imp 15173 16839
imp 25905 25906
* 10804 240
s 25908
= 169 25909
imp 25910 89
all 25911
imp 25912 89
* 1 25909
+ 25914 17
= 545 25915
imp 25916 89
all 25917
imp 25918 89
imp 25919 89
imp 25913 25920
imp 25921 89
= 7 25909
imp 25923 89
all 25924
imp 25925 89
+ 25914 5
= 545 25927
imp 25928 89
all 25929
imp 25930 89
imp 25931 89
imp 25926 25932
imp 25933 89
imp 25934 104
imp 25922 25935
all 25936
spec 18333 241 18354
spec 25937 127 25938
spec 25907 8 25939
mp 15132 25940 3624
mp 25686 25941 3624
mp 10758 25893 25942
intro 25943
mp 25653 25892 25944
intro 25945
mp 25656 25753 25946
intro 25947
mp 25751 25752 25948
intro 25949
intro 25950
mp 25686 3624 3624
intro 25952
intro 25953
mp 25688 3624 25954
intro 25955
dne 25956
mp 25686 25951 25957
intro 25958
intro 25893
intro 25960
mp 25688 3624 25961
intro 25962
dne 25963
mp 9800 25959 25964
intro 25965
mp 25689 3624 3624
intro 25967
intro 25968
mp 25691 3624 25969
intro 25970
dne 25971
mp 25689 25966 25972
intro 25973
intro 25845
intro 25975
mp 25691 3624 25976
intro 25977
dne 25978
mp 25674 25974 25979
intro 25980
mp 25692 25981 3624
mp 25730 3624 25982
intro 25983
gen 25984
mp 25694 3624 25985
intro 25986
dne 25987
mp 25717 3624 25988
intro 25989
gen 25990
mp 25697 25704 25991
intro 25992
dne 25993
intro 25994
mp 1150 3624 3624
intro 25996
intro 25997
mp 1152 3624 25998
intro 25999
dne 26000
mp 1150 25995 26001
intro 26002
mp 1152 3624 15276
intro 26004
dne 26005
mp 872 26003 26006
intro 26007
mp 1153 3624 3624
intro 26009
intro 26010
mp 1155 3624 26011
intro 26012
dne 26013
mp 1153 26008 26014
intro 26015
mp 371 3624 3624
intro 26017
intro 26018
mp 1155 3624 26019
intro 26020
dne 26021
mp 371 26016 26022
intro 26023
mp 1156 26024 3624
mp 25662 3624 26025
intro 26026
gen 26027
mp 1158 3624 26028
intro 26029
dne 26030
mp 25651 3624 26031
intro 26032
gen 26033
mp 1161 3624 26034
intro 26035
dne 26036
intro 26037
gen 26038
gen 26039
gen 26040
gen 26041
gen 26042
gen 26043
gen 26044
mp 1736 25650 26045
intro 26046
spec 15352 0 15405
mp 384 26048 3624
mp 371 26049 3624
intro 26050
mp 837 3624 3624
intro 26052
intro 26053
mp 839 3624 26054
intro 26055
dne 26056
mp 837 26051 26057
intro 26058
mp 839 3624 15412
intro 26060
dne 26061
mp 384 26059 26062
intro 26063
mp 840 3624 3624
intro 26065
intro 26066
mp 842 3624 26067
intro 26068
dne 26069
mp 840 26064 26070
intro 26071
mp 842 3624 26019
intro 26073
dne 26074
mp 371 26072 26075
intro 26076
mp 843 26077 3624
mp 609 3624 26078
intro 26079
gen 26080
mp 845 3624 26081
intro 26082
dne 26083
mp 2549 3624 26084
intro 26085
gen 26086
mp 848 3624 26087
intro 26088
dne 26089
intro 26090
gen 26091
gen 26092
gen 26093
gen 26094
gen 26095
gen 26096
mp 856 26047 26097
intro 26098
+ 1961 17
= 26100 240
imp 26101 89
all 26102
imp 26103 89
imp 26104 89
imp 327 26105
imp 26106 89
+ 20167 112
= 26108 545
imp 26109 89
all 26110
imp 26111 89
imp 26112 89
imp 19980 26113
imp 26114 89
= 7 19337
imp 26116 89
all 26117
imp 26118 89
+ 20167 5
= 26120 545
imp 26121 89
all 26122
imp 26123 89
imp 26124 89
imp 26119 26125
imp 26126 89
imp 26127 7041
imp 26115 26128
+ 20179 17
= 26130 389
imp 26131 89
all 26132
imp 26133 89
imp 26134 89
imp 19376 26135
imp 26136 89
= 7 19372
imp 26138 89
all 26139
imp 26140 89
+ 20179 5
= 26142 389
imp 26143 89
all 26144
imp 26145 89
imp 26146 89
imp 26141 26147
imp 26148 89
imp 26149 104
imp 26137 26150
all 26151
= 267 398
imp 26153 89
all 26154
imp 26155 89
imp 26156 89
imp 265 26157
imp 26158 89
= 279 398
imp 26160 89
all 26161
imp 26162 89
imp 26163 89
imp 278 26164
imp 26165 89
imp 26166 104
imp 26159 26167
all 26168
all 26169
spec 291 127 3624
spec 26170 293 26171
spec 26152 5 26172
spec 26129 1 26173
+ 19342 5
= 545 26175
imp 26176 89
all 26177
imp 26178 89
imp 26179 89
imp 26119 26180
imp 26181 89
imp 26182 26127
+ 20201 5
= 26184 389
imp 26185 89
all 26186
imp 26187 89
imp 26188 89
imp 2008 26189
imp 26190 89
imp 2017 26191
all 26192
= 398 300
imp 26194 89
all 26195
imp 26196 89
imp 26197 89
imp 298 26198
imp 26199 89
= 309 398
imp 26201 89
all 26202
imp 26203 89
imp 26204 89
imp 298 26205
imp 26206 89
imp 26200 26207
all 26208
all 26209
spec 320 127 3624
spec 26210 112 26211
spec 26193 17 26212
spec 26183 5 26213
mp 336 26214 3624
mp 26107 26174 26215
spec 26183 1 26213
mp 348 26217 3624
mp 24688 26216 26218
intro 26219
intro 26220
gen 26221
gen 26222
gen 26223
gen 26224
gen 26225
mp 355 26099 26226
intro 26227
mp 306 3624 24738
intro 26229
dne 26230
mp 298 3624 26231
spec 26102 1 3624
= 24750 1
subst 26234 300 127 19921 24757
mp 310 26233 26235
intro 26236
mp 26104 3624 26237
intro 26238
gen 26239
mp 303 19914 26240
intro 26241
dne 26242
mp 313 26232 26243
intro 26244
intro 26245
gen 26246
gen 26247
gen 26248
gen 26249
mp 321 26228 26250
intro 26251
imp 251 89
all 26253
= 247 24896
= 3629 6871
imp 26256 12031
spec 16910 17 16911
spec 26257 246 26258
+ 14863 127
= 26260 1
+ 17152 112
+ 14863 112
= 26262 26263
imp 1807 7041
imp 121 26265
spec 214 5 3624
spec 26266 1 26267
= 372 241
imp 26269 89
all 26270
imp 26271 89
= 239 546
imp 26273 89
all 26274
imp 26275 89
+ 2260 112
= 26277 545
+ 17152 127
= 26279 545
imp 26280 204
imp 26278 26281
imp 26276 26282
= 473 2330
imp 26284 89
all 26285
imp 26286 89
+ 547 127
= 26288 389
* 546 1
+ 26290 240
= 26291 389
imp 26292 204
imp 26289 26293
imp 26287 26294
all 26295
= 3673 750
imp 26297 89
all 26298
imp 26299 89
+ 3945 240
= 26301 398
* 2330 1
+ 26303 17
= 26304 398
imp 26305 204
imp 26302 26306
imp 26300 26307
all 26308
all 26309
= 239 1665
imp 26311 89
all 26312
imp 26313 89
+ 2466 112
= 26315 393
* 750 1
+ 26317 17
= 26318 393
imp 26319 204
imp 26316 26320
imp 26314 26321
all 26322
all 26323
all 26324
= 247 880
= 250 880
imp 26327 204
imp 26326 26328
imp 245 26329
all 26330
all 26331
all 26332
all 26333
spec 259 240 3624
spec 26334 127 26335
spec 26325 17 26336
spec 26310 112 26337
spec 26296 1 26338
spec 26283 5 26339
mp 26272 26340 3624
mp 251 26341 3624
mp 248 26342 3624
mp 108 26268 26343
= 473 546
imp 26345 89
all 26346
imp 26347 89
= 26260 545
= 26262 545
imp 26350 1807
imp 26349 26351
imp 26348 26352
= 3673 2330
imp 26354 89
all 26355
imp 26356 89
+ 547 240
= 26358 389
+ 26290 127
= 26360 389
imp 26361 204
imp 26359 26362
imp 26357 26363
all 26364
= 2331 750
imp 26366 89
all 26367
imp 26368 89
+ 3945 545
= 26370 398
imp 26371 26306
imp 26369 26372
all 26373
all 26374
spec 26325 112 26336
spec 26375 17 26376
spec 26365 5 26377
spec 26353 1 26378
mp 245 26379 3624
mp 248 26380 3624
mp 251 26381 3624
mp 204 26344 26382
subst 8826 5 1 26383 8947
subst 8950 1 5 26384 8957
refl 24896
law 26386
subst 26264 5 1 26385 26387
= 1 26277
refl 250
law 26390
subst 26389 250 240 3624 26391
subst 6799 250 24896 26388 26392
subst 26261 240 24896 26393 3624
mp 26255 26259 26394
mp 8823 3624 26395
intro 26396
gen 26397
mp 26254 3624 26398
intro 26399
dne 26400
mp 37 3624 26401
intro 26402
gen 26403
mp 270 3624 26404
intro 26405
dne 26406
intro 26407
mp 283 3624 3624
intro 26409
intro 26410
mp 285 3624 26411
intro 26412
dne 26413
mp 283 26408 26414
intro 26415
mp 285 3624 24976
intro 26417
dne 26418
mp 278 26416 26419
intro 26420
mp 286 26421 3624
intro 26422
mp 271 3624 3624
intro 26424
intro 26425
mp 273 3624 26426
intro 26427
dne 26428
mp 271 26423 26429
intro 26430
mp 265 3624 3624
intro 26432
intro 26433
mp 273 3624 26434
intro 26435
dne 26436
mp 265 26431 26437
intro 26438
mp 274 26439 3624
intro 26440
intro 26441
gen 26442
gen 26443
gen 26444
gen 26445
mp 292 26252 26446
intro 26447
s 26260
+ 26449 1
= 26450 26260
imp 26451 89
all 26452
imp 26453 89
spec 181 247 3624
+ 26277 1
= 26456 26260
imp 26457 89
all 26458
imp 26459 89
= 26450 26277
imp 26461 89
all 26462
imp 26463 89
+ 15226 240
s 26465
+ 26466 1
* 546 17
+ 26468 127
= 26467 26469
imp 26470 89
all 26471
imp 26472 89
+ 26469 1
= 26474 5
imp 26475 89
all 26476
imp 26477 89
= 26467 5
imp 26479 89
all 26480
imp 26481 89
imp 26478 26482
imp 26473 26483
* 2330 127
+ 26485 545
s 26486
+ 26487 1
= 26488 17
imp 26489 89
all 26490
imp 26491 89
= 26488 5
imp 26493 89
all 26494
imp 26495 89
imp 108 26496
imp 26492 26497
all 26498
s 247
spec 125 26500 3624
spec 26499 250 26501
spec 26484 247 26502
+ 14863 241
+ 26504 1
= 26505 26277
imp 26506 89
all 26507
imp 26508 89
= 26450 26504
imp 26510 89
all 26511
imp 26512 89
+ 15226 546
= 26467 26514
imp 26515 89
all 26516
imp 26517 89
+ 26514 1
= 26519 5
imp 26520 89
all 26521
imp 26522 89
imp 26523 26482
imp 26518 26524
spec 26499 24932 26501
spec 26525 250 26526
+ 14863 238
+ 26528 1
= 26529 26504
imp 26530 89
all 26531
imp 26532 89
= 26450 26528
imp 26534 89
all 26535
imp 26536 89
+ 15226 241
= 26467 26538
imp 26539 89
all 26540
imp 26541 89
+ 26538 1
= 26543 5
imp 26544 89
all 26545
imp 26546 89
imp 26547 26482
imp 26542 26548
+ 246 261
spec 26499 26550 26501
spec 26549 24932 26551
= 26500 26550
= 26449 1
imp 26554 26482
spec 110 26500 3624
spec 26555 26550 26556
= 1 26528
addS 246 112
law 26559
refl 26550
law 26561
subst 26558 26550 26500 26560 26562
mp 26553 26557 26563
mp 26537 26552 26564
+ 14863 1
= 26566 14863
imp 26567 89
all 26568
imp 26569 89
+ 15226 1
= 26571 15226
imp 26572 89
all 26573
imp 26574 89
+ 15226 5
= 26543 26576
imp 26577 89
all 26578
imp 26579 89
imp 15535 26580
imp 26575 26581
+ 26485 1
= 26583 26485
imp 26584 89
all 26585
imp 26586 89
+ 26485 17
+ 26588 1
+ 26485 5
= 26589 26590
imp 26591 89
all 26592
imp 26593 89
imp 108 26594
imp 26587 26595
all 26596
+ 18358 1
= 26598 112
imp 26599 89
all 26600
imp 26601 89
+ 18358 17
+ 26603 1
= 26604 135
imp 26605 89
all 26606
imp 26607 89
imp 108 26608
imp 26602 26609
all 26610
all 26611
spec 144 246 3624
spec 26612 246 26613
spec 26597 261 26614
spec 26582 238 26615
spec 92 246 3624
mp 26570 26616 26617
mp 245 26618 3624
mp 26533 26565 26619
mp 26513 26527 26620
+ 2260 1
= 26622 26277
imp 26623 89
all 26624
imp 26625 89
= 26505 2260
imp 26627 89
all 26628
imp 26629 89
= 26519 26468
imp 26631 89
all 26632
imp 26633 89
+ 26468 1
= 26635 5
imp 26636 89
all 26637
imp 26638 89
imp 26639 26523
imp 26634 26640
+ 26485 2330
+ 26642 1
= 26643 17
imp 26644 89
all 26645
imp 26646 89
= 26643 5
imp 26648 89
all 26649
imp 26650 89
imp 108 26651
imp 26647 26652
all 26653
spec 125 24932 3624
spec 26654 249 26655
spec 26641 250 26656
* 241 168
+ 26658 1
= 26659 2260
imp 26660 89
all 26661
imp 26662 89
= 26505 26658
imp 26664 89
all 26665
imp 26666 89
* 546 261
= 26519 26668
imp 26669 89
all 26670
imp 26671 89
+ 26668 1
= 26673 5
imp 26674 89
all 26675
imp 26676 89
imp 26677 26523
imp 26672 26678
spec 26654 24928 26655
spec 26679 249 26680
= 24932 24928
= 26504 1
imp 26683 26523
spec 110 24932 3624
spec 26684 24928 26685
= 1 26658
mulS 238 5
law 26688
refl 24928
law 26690
subst 26687 24928 24932 26689 26691
mp 26682 26686 26692
mp 26667 26681 26693
= 26673 547
imp 26695 89
all 26696
imp 26697 89
imp 15055 26698
imp 15225 26699
= 2331 2330
imp 26701 89
all 26702
imp 26703 89
* 2330 17
+ 26705 1
= 26706 3945
imp 26707 89
all 26708
imp 26709 89
imp 108 26710
imp 26704 26711
all 26712
= 15932 112
imp 26714 89
all 26715
imp 26716 89
* 750 17
+ 26718 1
= 26719 148
imp 26720 89
all 26721
imp 26722 89
imp 108 26723
imp 26717 26724
all 26725
all 26726
spec 157 238 3624
spec 26727 238 26728
spec 26713 6 26729
spec 26700 1 26730
mp 15221 26731 15259
mp 186 26732 3624
mp 26663 26694 26733
mp 26630 26657 26734
= 250 250
spec 26624 17 3624
mp 26736 26737 26391
intro 26738
mp 26626 26735 26739
mp 26509 26621 26740
mp 26464 26503 26741
= 250 247
= 26277 1
imp 26744 26478
spec 110 250 3624
spec 26745 247 26746
= 1 26260
refl 247
law 26749
subst 26748 247 240 3624 26750
subst 26744 240 247 26751 3624
mp 26743 26747 26752
mp 26460 26742 26753
mp 26454 26455 26754
intro 26755
mp 186 26756 25642
intro 26757
dne 26758
intro 26759
intro 26760
intro 26761
gen 26762
gen 26763
gen 26764
gen 26765
gen 26766
gen 26767
mp 260 26448 26768
intro 26769
imp 8950 89
spec 209 5 22406
imp 1815 1807
spec 206 5 3624
spec 26773 1 26774
mp 200 26775 3624
mp 204 26772 26776
spec 25245 1 25246
subst 8950 1 5 3624 8957
mp 104 26778 26779
mp 108 3624 26780
intro 26781
mp 26771 26777 26782
intro 26783
gen 26784
gen 26785
mp 237 26770 26786
intro 26787
imp 117 89
= 221 220
* 112 193
= 220 26791
= 17 112
imp 26792 26793
imp 2554 26794
= 26791 221
imp 26796 15460
imp 20062 26797
all 26798
spec 226 5 3624
spec 26799 17 26800
spec 26795 1 26801
imp 25073 1874
spec 206 17 3624
spec 26803 5 26804
mp 26789 26805 3624
mp 1885 26802 26806
* 112 6
= 1 26808
refl 220
law 26810
subst 26809 220 221 3624 26811
mp 26790 26807 26812
subst 8826 5 17 26813 8947
mp 37 3624 26814
intro 26815
= 26791 220
imp 26817 8823
imp 132 26818
* 127 193
= 26820 221
= 127 5
imp 26821 26822
imp 19023 26823
all 26824
spec 226 17 3624
spec 26825 5 26826
spec 26819 1 26827
mp 117 26828 3624
mp 222 26829 3624
mp 37 3624 26830
intro 26831
mp 26789 26816 26832
intro 26833
dne 26834
intro 26835
gen 26836
gen 26837
gen 26838
mp 230 26788 26839
intro 26840
= 24336 0
= 127 128
= 1 20766
refl 8803
law 26845
subst 26844 8803 112 21568 26846
subst 26843 0 1 24654 26847
subst 8824 113 17 3624 26848
intro 26849
= 24934 0
= 21242 0
imp 26852 191
spec 218 64 3624
spec 26853 1 26854
+ 15650 5
= 26856 1
= 1 25082
mulS 1 5
law 26859
refl 24336
law 26861
subst 26858 24336 24934 26860 26862
subst 26857 24336 0 3624 26863
mp 26851 26855 26864
mp 191 26850 26865
intro 26866
+ 26808 24336
+ 26808 0
= 26868 26869
+ 1 25082
= 26871 23159
= 25082 0
imp 26872 26873
+ 1 25087
= 26875 13
= 25087 5
imp 26876 26877
all 26878
spec 46 24336 3624
spec 26879 0 26880
spec 26874 26808 26881
* 127 168
+ 26883 25082
= 26884 1
* 113 6
* 6684 168
= 26887 1
* 17 6
* 112 168
= 26890 1
+ 26883 0
= 1 26892
add0 26808
law 26894
refl 26869
law 26896
subst 26893 26869 26808 26895 26897
= 1 26883
refl 26808
law 26900
subst 26899 26808 26889 3624 26901
subst 26891 26808 26869 26898 26902
* 1 168
= 26887 26904
refl 26886
law 26906
subst 26905 113 17 3624 26907
subst 26888 26889 26869 26903 26908
+ 21201 112
+ 64 26910
+ 1 26911
= 1 26887
* 6871 20749
+ 5 127
* 26915 8774
= 26916 1
+ 1 64
+ 26918 26910
+ 23386 1
+ 5 21242
= 26920 26921
spec 22 64 20531
spec 26922 26910 26923
* 1 20749
* 112 20749
+ 26925 26926
* 5 8774
* 127 8774
+ 26928 26929
= 26930 1
+ 26918 26926
+ 23386 26929
= 26933 26920
= 26929 1
+ 112 21201
spec 3630 21201 3631
+ 21402 148
* 127 51
+ 26939 146
= 26940 1
+ 112 148
+ 127 146
= 26943 128
refl 26942
law 26945
subst 26944 148 21201 21940 26946
= 26940 23679
spec 53 112 3624
refl 26938
law 26950
subst 26948 21402 112 26949 26951
subst 26941 26942 26936 26947 26952
* 127 356
+ 26939 13400
= 26954 26955
spec 23464 51 23465
spec 26956 5 26957
subst 26935 26938 26936 26953 26958
subst 26935 26936 26910 26937 26959
refl 26932
law 26961
subst 26934 26926 26910 26960 26962
+ 1 26929
= 26930 26964
= 26928 1
+ 52 64
+ 20581 15650
+ 1 15650
= 26968 26969
refl 26967
law 26971
subst 26970 52 1 20643 26972
spec 20650 5 20651
subst 26966 26967 26918 26973 26974
refl 26927
law 26976
subst 26965 26925 26918 26975 26977
subst 26931 26932 26919 26963 26978
* 26915 1
+ 59 13400
= 26980 26981
spec 79 112 20661
spec 26982 20749 26983
subst 26917 26927 26919 26979 26984
subst 26917 26919 26912 26924 26985
* 6871 6
* 26915 168
= 26988 26980
refl 26987
law 26990
subst 26989 6 20749 23143 26991
spec 3630 1 3631
subst 26905 113 6871 26993 26907
subst 26888 26987 26914 26992 26994
subst 26888 26914 26912 26986 26995
subst 26913 26886 26912 26996 26907
+ 26910 26918
+ 21224 127
+ 26999 23386
= 27000 1
+ 64 112
+ 1 27002
+ 21201 27003
+ 15650 127
+ 5 27005
+ 21224 27006
= 27007 1
+ 21201 27002
+ 1 27009
+ 21224 27005
+ 5 27011
= 27012 8
+ 21224 21242
+ 15650 22561
= 27014 27015
spec 23571 64 23572
spec 27016 112 27017
refl 27010
law 27019
subst 27013 27009 26911 27018 27020
spec 23571 1 23572
spec 22563 27002 27022
subst 27008 27010 26912 27021 27023
+ 112 26918
+ 21201 27025
+ 127 23386
+ 21224 27027
= 27028 22561
= 27027 1
+ 112 64
+ 1 27031
+ 127 15650
+ 5 27033
= 27034 8
spec 3630 64 3631
refl 27032
law 27037
subst 27035 27031 27002 27036 27038
spec 6889 64 20996
subst 27030 27032 27003 27039 27040
refl 27026
law 27042
subst 27029 27025 27003 27041 27043
+ 26999 1
+ 21224 128
= 27045 27046
+ 21329 5
+ 27048 1
= 27049 23567
all 27050
spec 23 21201 3624
spec 27051 112 27052
spec 27047 26918 27053
subst 27001 27026 27004 27044 27054
subst 27001 27004 26912 27024 27055
+ 26910 24336
+ 26999 25082
= 27058 27045
= 25082 1
= 25082 59
subst 27061 6 20749 23143 26862
subst 27060 26925 26918 26975 27062
refl 27057
law 27064
subst 27059 24336 26918 27063 27065
= 26884 26871
= 26883 1
= 26883 13400
subst 27069 6 20749 23143 26901
subst 27068 26926 26910 26960 27070
refl 26868
law 27072
subst 27067 26808 26910 27071 27073
subst 26885 27057 26998 27066 27074
subst 26885 26998 26912 27056 27075
subst 26885 26912 26886 26997 27076
subst 26885 26886 26869 26909 27077
mp 26870 26882 27078
mp 26842 26867 27079
mp 8823 3624 27080
intro 27081
gen 27082
mp 116 3624 27083
intro 27084
dne 27085
intro 27086
intro 27087
gen 27088
gen 27089
gen 27090
mp 227 26841 27091
intro 27092
+ 5 193
= 27094 0
= 193 0
imp 27095 27096
imp 217 27097
all 27098
= 23159 0
= 0 0
imp 27100 27101
ind 217
refl 0
law 27104
intro 27105
mp 27102 27103 27106
= 9 0
nz 8
law 27109
= 806 1
+ 17 6
= 1 27112
addS 5 1
law 27114
refl 27094
law 27116
subst 27113 27094 9 27115 27117
subst 27111 27094 0 3624 27118
mp 27108 27110 27119
intro 27120
dne 27121
intro 27122
intro 27123
gen 27124
mp 27099 27107 27125
gen 27126
mp 219 27093 27127
intro 27128
spec 15068 1 15069
spec 22179 5 27130
spec 18179 1 18180
mp 108 27132 3624
mp 187 27133 3624
mp 186 27131 27134
mp 204 27135 3624
mp 19274 19275 27136
intro 27137
dne 27138
intro 27139
intro 27140
gen 27141
gen 27142
mp 215 27129 27143
intro 27144
mp 192 24651 3624
spec 2546 1 3624
+ 238 5
= 27148 1
= 1 133
refl 135
law 27151
subst 27150 135 17 3624 27152
subst 12140 17 135 27153 12890
= 27148 128
+ 51 6871
+ 112 193
+ 127 6
= 1 27158
= 27158 1
+ 127 20749
= 27161 1
+ 51 6684
= 27163 356
refl 8733
law 27165
subst 27164 113 6871 26993 27166
spec 8786 1 8793
subst 27162 8733 27156 27167 27168
= 27158 128
refl 27157
law 27171
subst 27170 193 356 23173 27172
subst 27160 8732 27156 27169 27173
subst 27159 27157 27156 27174 27172
+ 8730 1
+ 20730 5
= 27177 1
+ 20730 1
= 27179 8785
spec 22576 112 22577
spec 27180 1 27181
subst 27178 8733 27156 27167 27182
= 27148 13
refl 372
law 27185
subst 27184 261 8730 21578 27186
subst 27149 27176 27156 27183 27187
subst 27149 27156 27157 27175 27188
subst 27155 193 5 23890 27189
subst 27149 135 17 27154 27190
mp 2507 27147 27191
intro 27192
mp 2548 3624 27193
intro 27194
gen 27195
mp 196 27146 27196
intro 27197
dne 27198
mp 2510 3624 27199
intro 27200
= 112 113
= 1 8803
refl 7457
law 27204
subst 27203 7457 17 7459 27205
subst 27202 0 1 24654 27206
subst 3978 25 5 3624 27207
mp 37 3624 27208
intro 27209
dne 27210
mp 2510 3624 27211
intro 27212
mp 192 27201 27213
intro 27214
dne 27215
mp 2510 3624 27216
intro 27217
gen 27218
mp 107 3624 27219
intro 27220
dne 27221
intro 27222
intro 27223
gen 27224
gen 27225
mp 211 27145 27226
intro 27227
= 8 168
imp 27229 89
all 27230
imp 27231 89
imp 1737 27232
all 27233
imp 206 27234
all 27235
imp 97 89
imp 27237 25012
all 27238
ind 206
mp 97 3624 22185
intro 27241
dne 27242
intro 27243
gen 27244
mp 27239 27240 27245
= 25 261
imp 27247 89
all 27248
imp 27249 89
spec 175 1 3624
spec 174 17 27251
spec 26803 1 3624
= 239 6
imp 27254 89
all 27255
imp 27256 89
imp 2050 27257
spec 175 17 3624
spec 27258 1 27259
mp 121 27260 3624
subst 15065 193 5 23890 27261
mp 2510 3624 27262
intro 27263
mp 1815 27253 27264
mp 1807 27252 27265
subst 25069 193 5 23890 27266
mp 27250 3624 27267
intro 27268
gen 27269
mp 196 27146 27270
intro 27271
dne 27272
mp 27232 3624 27273
intro 27274
spec 97 6 3624
subst 24996 0 1 24654 27276
mp 27232 3624 27277
intro 27278
mp 192 27275 27279
intro 27280
dne 27281
intro 27282
gen 27283
intro 27284
gen 27285
mp 27236 27246 27286
mp 207 27228 27287
intro 27288
imp 27096 89
= 6 193
imp 27291 89
all 27292
imp 27293 89
imp 27290 27294
imp 198 27295
all 27296
imp 27101 89
= 0 193
imp 27299 89
all 27300
imp 27301 89
imp 27298 27302
ind 198
mp 27101 3624 27105
intro 27305
dne 27306
intro 27307
mp 27303 27304 27308
= 193 193
spec 27292 1 3624
refl 193
law 27312
mp 27310 27311 27313
intro 27314
intro 27315
intro 27316
gen 27317
mp 27297 27309 27318
mp 199 27289 27319
intro 27320
mp 186 27131 3624
spec 110 1 3624
spec 109 5 27323
subst 8826 5 1 3624 8947
mp 8950 27324 27325
mp 204 27322 27326
mp 19274 19275 27327
intro 27328
intro 27329
gen 27330
gen 27331
mp 190 27321 27332
intro 27333
nz 1
law 27335
= 27094 23129
+ 1 6
= 27338 23159
= 6 0
imp 27339 27340
+ 1 168
= 27342 13
= 168 5
imp 27343 27344
all 27345
spec 46 193 3624
spec 27346 0 27347
spec 27341 5 27348
= 27112 1
= 1 7457
refl 23129
law 27352
subst 27351 23129 5 23133 27353
subst 23109 5 23129 27354 3624
+ 17 20749
= 27356 1
+ 17 356
= 27358 23118
spec 20836 51 20837
spec 27359 1 27360
subst 27357 22041 23106 23116 27361
= 27112 25
subst 27363 193 356 23173 27117
subst 27350 22040 23106 27362 27364
subst 27350 23106 7 23148 27365
subst 27350 7 23129 27355 27366
mp 27337 27349 27367
mp 27096 27336 27368
mp 89 3624 27369
intro 27370
gen 27371
mp 179 3624 27372
intro 27373
dne 27374
intro 27375
gen 27376
mp 182 27334 27377
intro 27378
spec 25353 1 3624
+ 261 5
= 27381 193
subst 15467 25 5 3624 15489
subst 8826 5 25 27383 8947
= 27381 1
+ 51 42
s 25
s 135
= 1 27388
= 27388 1
+ 42 51
+ 6883 51
= 27392 1
+ 1 8774
spec 22042 17 22044
+ 1 8798
+ 5 8737
= 27397 8
refl 27396
law 27399
subst 27398 8798 8774 8799 27400
+ 6883 1
= 27402 20834
spec 22 17 20531
spec 27403 51 27404
subst 27393 27396 27394 27401 27405
subst 27393 27394 27386 27395 27406
s 42
= 1 27392
+ 42 0
s 27410
+ 6883 0
s 27412
= 27413 193
add0 42
law 27415
refl 27411
law 27417
subst 27414 27410 42 27416 27418
addS 42 0
law 27420
subst 27393 27411 27408 27419 27421
refl 27391
law 27423
subst 27409 27391 27408 27422 27424
= 27388 193
spec 6872 1 6873
refl 27387
law 27428
subst 27426 25 42 27427 27429
subst 27390 27408 27391 27425 27430
subst 27390 27391 27386 27407 27431
subst 27389 27387 27386 27432 27429
+ 8730 5
= 27434 1
+ 51 135
= 27436 356
refl 23118
law 27438
subst 27437 25 42 27427 27439
= 27176 8733
spec 22576 17 22577
spec 27441 1 27442
subst 27435 23118 27386 27440 27443
= 27381 13
refl 169
law 27446
subst 27445 168 8774 8815 27447
subst 27385 23117 27386 27444 27448
subst 27385 27386 27387 27433 27449
subst 27382 25 5 27384 27450
mp 170 27380 27451
intro 27452
mp 25355 3624 27453
intro 27454
gen 27455
mp 107 3624 27456
intro 27457
dne 27458
intro 27459
gen 27460
gen 27461
mp 176 27379 27462
intro 27463
spec 130 1 3624
+ 113 5
= 27466 18
= 6904 113
= 6684 112
imp 27468 27469
= 18733 8
= 18732 5
imp 27471 27472
all 27473
spec 40 113 3624
spec 27474 17 27475
spec 27470 5 27476
+ 6684 17
= 27478 1
+ 1 6883
+ 133 5
= 1 27481
= 27481 1
+ 17 127
+ 27484 5
= 27485 1
+ 5 6871
spec 32 112 20852
+ 17 6684
= 27489 25
refl 20834
law 27491
subst 27490 113 6871 26993 27492
+ 27484 1
+ 17 128
= 27494 27495
spec 6866 112 6867
spec 27496 1 27497
subst 27486 20834 27487 27493 27498
subst 27486 27487 27480 27488 27499
= 27481 13
refl 159
law 27502
subst 27501 135 6883 6897 27503
subst 27483 27402 27480 27500 27504
subst 27482 159 27480 27505 27503
+ 6871 5
+ 26915 17
= 27508 1
+ 1 135
+ 5 133
= 27511 8
refl 27510
law 27513
subst 27512 135 6883 6897 27514
+ 26915 1
= 27516 6888
spec 22 112 20531
spec 27517 5 27518
subst 27509 27510 27480 27515 27519
= 27478 42
refl 27466
law 27522
subst 27521 113 6871 26993 27523
subst 27479 27507 27480 27520 27524
subst 27479 27480 159 27506 27525
subst 27479 159 18 3624 27526
mp 27467 27477 27527
mp 114 27465 27528
intro 27529
mp 132 3624 27530
intro 27531
gen 27532
mp 162 3624 27533
intro 27534
dne 27535
intro 27536
gen 27537
gen 27538
gen 27539
mp 167 27464 27540
intro 27541
* 240 112
+ 27543 1
= 27544 146
imp 27545 89
all 27546
imp 27547 89
* 545 127
+ 27549 1
= 27550 27543
imp 27551 89
all 27552
imp 27553 89
+ 21201 13400
+ 27543 27555
= 27556 146
spec 27552 27555 3624
+ 21224 64
+ 27549 27559
= 27560 2787
= 1 4591
refl 1966
law 27563
subst 27562 1966 127 3624 27564
subst 12034 127 1966 27565 12036
* 4591 5
+ 21224 27567
+ 27549 27568
* 4591 1
= 27569 27570
subst 6685 113 17 3624 6687
subst 12140 17 113 27572 12890
= 27569 1
+ 21201 21329
+ 14530 27575
+ 64 27576
* 1966 113
* 4591 6684
= 1 27579
= 27579 1
+ 5 240
* 27582 6871
+ 17 545
* 27584 26915
= 27585 1
+ 64 21201
+ 14530 21329
+ 27587 27588
+ 15650 21224
* 127 545
+ 2694 27591
+ 27590 27592
= 27593 1
+ 21201 27588
+ 64 27595
+ 21224 27592
+ 15650 27597
= 27598 21242
+ 21224 20463
+ 2694 22561
= 27600 27601
spec 23571 14530 23572
spec 27602 21329 27603
refl 27596
law 27605
subst 27599 27595 27576 27604 27606
+ 27590 1
= 27608 27015
spec 21349 21201 21350
spec 27609 27588 27610
subst 27594 27596 27577 27607 27611
* 5 6871
* 240 6871
+ 27613 27614
* 17 26915
* 545 26915
+ 27616 27617
= 27618 1
+ 27587 27614
+ 27590 27617
= 27621 27608
= 27617 1
+ 20746 27543
+ 16392 27549
= 27625 1
+ 14530 27543
+ 2694 27549
= 27628 20463
spec 15660 112 15661
refl 27627
law 27631
subst 27629 27543 21329 27630 27632
+ 1 27549
= 27625 27634
refl 27624
law 27636
subst 27635 20746 14530 21058 27637
subst 27626 27627 27588 27633 27638
* 545 8
+ 16392 15634
= 27640 27641
* 389 8
+ 15690 15633
= 27643 27644
all 27645
spec 74 240 3624
spec 27646 1 27647
spec 27642 112 27648
subst 27623 27624 27588 27639 27649
refl 27620
law 27651
subst 27622 27614 27588 27650 27652
+ 1 27617
= 27618 27654
= 27616 1
+ 59 21201
+ 69 21224
= 27658 23408
refl 27657
law 27660
subst 27659 59 64 22621 27661
spec 20598 1 20599
spec 72 112 27663
subst 27656 27657 27587 27662 27664
refl 27615
law 27666
subst 27655 27613 27587 27665 27667
subst 27619 27620 27589 27653 27668
* 27584 1
+ 70 15634
= 27670 27671
* 135 1
+ 1781 59
= 27673 27674
all 27675
spec 80 5 3624
spec 27676 240 27677
spec 27672 6871 27678
subst 27586 27615 27589 27669 27679
subst 27586 27589 27577 27612 27680
* 27582 113
* 27584 6684
= 27683 27670
refl 27682
law 27685
subst 27684 113 6871 26993 27686
* 1 6684
= 27579 27688
spec 20692 5 20693
refl 27578
law 27691
subst 27689 1966 27582 27690 27692
subst 27581 27682 27583 27687 27693
subst 27581 27583 27577 27681 27694
subst 27580 27578 27577 27695 27692
+ 14530 21201
+ 64 27697
+ 21329 27698
+ 2694 21224
+ 15650 27700
+ 27591 27701
= 27702 1
+ 21329 27697
+ 64 27704
+ 27591 27700
+ 15650 27706
= 27707 21242
= 27706 1
+ 21329 21201
+ 14530 27710
+ 27591 21224
+ 2694 27712
= 27713 20463
+ 27591 1
+ 1 27591
= 27715 27716
spec 15 21329 3624
spec 27717 21201 27718
refl 27711
law 27720
subst 27714 27710 27575 27719 27721
+ 27591 20463
+ 2694 27715
= 27723 27724
* 240 389
+ 27726 8
+ 27726 1
+ 5 27728
= 27727 27729
all 27730
spec 34 21329 3624
spec 27731 14530 27732
spec 27725 21201 27733
subst 27709 27711 27576 27722 27734
refl 27705
law 27736
subst 27708 27704 27576 27735 27737
+ 27591 21242
+ 15650 27715
= 27739 27740
spec 27731 64 27732
spec 27741 27697 27742
subst 27703 27705 27577 27738 27743
* 1966 1
+ 21201 27745
+ 21329 27746
+ 27591 27568
= 27748 27715
= 27568 1
+ 64 14530
+ 21201 27751
+ 15650 2694
+ 21224 27753
= 27754 1
+ 21201 14530
+ 64 27756
+ 21224 2694
+ 15650 27758
= 27759 21242
spec 23409 14530 23410
refl 27757
law 27762
subst 27760 27756 27697 27761 27763
spec 27016 14530 27017
subst 27755 27757 27698 27764 27765
= 27568 22561
= 27567 1
* 27582 1
* 27584 5
= 27770 1
+ 59 20746
+ 69 16392
= 27773 1
+ 64 20746
+ 15650 16392
= 27776 21242
refl 27775
law 27778
subst 27777 20746 14530 21058 27779
= 27773 21062
refl 27772
law 27782
subst 27781 59 64 22621 27783
subst 27774 27775 27751 27780 27784
spec 27672 1 27678
subst 27771 27772 27751 27785 27786
= 27567 64
refl 27745
law 27789
subst 27788 1966 27582 27690 27790
subst 27768 27769 27751 27787 27791
refl 27746
law 27793
subst 27767 27745 27751 27792 27794
subst 27750 27752 27698 27766 27795
refl 27747
law 27797
subst 27749 27746 27698 27796 27798
+ 1 27568
= 27569 27800
+ 27543 27746
refl 27802
law 27803
subst 27801 27543 21329 27630 27804
subst 27574 27747 27699 27799 27805
subst 27574 27699 27577 27744 27806
subst 27574 27577 27578 27696 27807
subst 27571 113 17 27573 27808
subst 27561 1966 127 27566 27809
mp 27557 27558 27810
intro 27811
mp 27554 3624 27812
intro 27813
gen 27814
mp 116 3624 27815
intro 27816
dne 27817
mp 27548 3624 27818
intro 27819
gen 27820
mp 131 3624 27821
intro 27822
dne 27823
intro 27824
intro 27825
gen 27826
gen 27827
gen 27828
gen 27829
mp 158 27542 27830
intro 27831
+ 2423 1
= 27833 133
imp 27834 89
all 27835
imp 27836 89
+ 545 127
+ 27838 1
= 27839 2423
imp 27840 89
all 27841
imp 27842 89
+ 2423 8
= 27844 133
spec 27841 8 3624
+ 27838 18
= 27847 6871
+ 4591 1
= 27847 27849
= 27847 1
+ 112 240
+ 5 27852
+ 1 27853
+ 1966 113
+ 4591 6684
= 1 27856
= 27856 1
+ 27582 6871
+ 27584 26915
= 27860 1
+ 1 27852
+ 5 27862
spec 32 27852 20852
+ 240 6871
+ 5 27865
+ 545 26915
+ 17 27867
= 27868 25
= 27867 1
+ 1 2423
+ 5 27838
= 27872 8
spec 20692 112 20693
refl 27871
law 27875
subst 27873 2423 27852 27874 27876
+ 545 8
+ 5 2337
= 27878 27879
+ 389 8
+ 5 6733
= 27881 27882
all 27883
spec 34 240 3624
spec 27884 1 27885
spec 27880 112 27886
subst 27870 27871 27862 27877 27887
refl 27866
law 27889
subst 27869 27865 27862 27888 27890
+ 27584 1
+ 17 2337
= 27892 27893
spec 6866 240 6867
spec 27894 6871 27895
subst 27861 27866 27863 27891 27896
subst 27861 27863 27854 27864 27897
+ 27582 113
+ 27584 6684
= 27900 27892
refl 27899
law 27902
subst 27901 113 6871 26993 27903
+ 1 6684
= 27856 27905
refl 27855
law 27907
subst 27906 1966 27582 27690 27908
subst 27858 27899 27859 27904 27909
subst 27858 27859 27854 27898 27910
subst 27857 27855 27854 27911 27908
+ 27852 13
+ 127 545
+ 27914 6859
= 27915 1
+ 1 27582
+ 112 27917
+ 5 27584
+ 127 27919
= 27920 1
+ 112 27582
+ 1 27922
+ 127 27584
+ 5 27924
= 27925 8
+ 127 25
= 27927 27495
spec 8791 5 8792
spec 27928 240 27929
refl 27923
law 27931
subst 27926 27922 27853 27930 27932
spec 6889 27582 20996
subst 27921 27923 27854 27933 27934
+ 240 13
+ 112 27936
+ 545 6859
+ 127 27938
= 27939 128
= 27938 1
+ 1 1966
+ 5 4591
= 27943 8
refl 27942
law 27945
subst 27944 1966 27582 27690 27946
spec 27880 5 27886
subst 27941 27942 27917 27947 27948
refl 27937
law 27950
subst 27940 27936 27917 27949 27951
+ 27914 1
+ 127 2337
= 27953 27954
+ 1966 1
= 27956 8787
all 27957
spec 23 112 3624
spec 27958 240 27959
spec 27955 13 27960
subst 27916 27937 27918 27952 27961
subst 27916 27918 27854 27935 27962
+ 27852 8
+ 27914 18
= 27965 27953
refl 27964
law 27967
subst 27966 8 13 20794 27968
+ 1 18
= 27847 27970
refl 27844
law 27972
subst 27971 2423 27852 27874 27973
subst 27851 27964 27913 27969 27974
subst 27851 27913 27854 27963 27975
subst 27851 27854 27855 27912 27976
subst 27850 113 17 27573 27977
subst 27848 1966 127 27566 27978
mp 27845 27846 27979
intro 27980
mp 27843 3624 27981
intro 27982
gen 27983
mp 116 3624 27984
intro 27985
dne 27986
mp 27837 3624 27987
intro 27988
gen 27989
mp 131 3624 27990
intro 27991
dne 27992
intro 27993
intro 27994
gen 27995
gen 27996
gen 27997
gen 27998
mp 145 27832 27999
intro 28000
= 6887 17
spec 25268 8 3624
+ 240 18
= 28004 1
= 28004 13
= 1 18732
subst 28007 6684 112 3624 18857
subst 12039 112 6684 28008 12137
+ 1 26915
+ 18732 5
= 1 28011
= 28011 1
+ 19030 5
= 28014 1
+ 5 3629
spec 32 127 20852
+ 17 1966
= 28018 25
spec 20761 1 20762
refl 6888
law 28021
subst 28019 128 3629 28020 28022
+ 19030 1
+ 17 8788
= 28024 28025
spec 6866 127 6867
spec 28026 1 28027
subst 28015 6888 28016 28023 28028
subst 28015 28016 28010 28017 28029
= 28011 13
spec 20761 5 20762
refl 6904
law 28033
subst 28031 6684 26915 28032 28034
subst 28013 27516 28010 28030 28035
subst 28012 6904 28010 28036 28034
+ 127 13
+ 240 6859
= 28039 1
+ 5 18732
= 28041 8
refl 27905
law 28043
subst 28042 6684 26915 28032 28044
all 27880
spec 34 127 3624
spec 28046 1 28047
spec 8790 5 28048
subst 28040 27905 28010 28045 28049
= 28004 8788
refl 6887
law 28052
subst 28051 8 13 20794 28053
subst 28005 28038 28010 28050 28054
subst 28005 28010 6904 28037 28055
subst 28006 6684 112 28009 28056
subst 28005 113 17 27573 28057
mp 28002 28003 28058
intro 28059
mp 25270 3624 28060
intro 28061
gen 28062
mp 116 3624 28063
intro 28064
dne 28065
mp 20062 3624 28066
intro 28067
gen 28068
mp 116 3624 28069
intro 28070
dne 28071
intro 28072
intro 28073
gen 28074
gen 28075
gen 28076
mp 126 28001 28077
intro 28078
= 23129 1
spec 106 0 3624
= 7457 1
subst 28082 5 1 3624 23133
mp 28080 28081 28083
intro 28084
intro 28085
gen 28086
gen 28087
mp 111 28079 28088
intro 28089
= 23154 193
spec 100 51 3624
= 1 6
subst 28093 193 356 23173 27313
subst 23158 356 193 28094 23156
mp 28091 28092 28095
intro 28096
gen 28097
mp 103 28090 28098
intro 28099
spec 95 1 3624
spec 3 1 3624
mp 3 28101 28102
intro 28103
gen 28104
mp 98 28100 28105
intro 28106
= 23159 1
spec 90 0 3624
mp 28108 28109 23163
intro 28110
gen 28111
mp 93 28107 28112
intro 28113
* 69 193
* 17 221
= 28115 28116
imp 84 28117
all 28118
* 59 0
* 1 0
* 5 28121
= 28120 28122
ind 84
* 69 0
= 28125 1
* 5 0
* 17 0
= 28128 70
= 1 28127
mul0 1
law 28131
refl 28121
law 28133
subst 28130 28121 0 28132 28134
refl 28127
law 28136
subst 28129 0 28121 28135 28137
= 1 28128
mul0 5
law 28140
subst 28139 28127 0 28141 28137
subst 15565 28127 28122 28138 28142
mul0 59
law 28144
subst 28126 0 28122 28143 28145
mp 28123 28124 28146
* 766 6
= 28148 1
+ 82 69
+ 767 766
= 28151 1
+ 83 69
+ 23813 766
= 28154 1
+ 59 5
* 17 28156
+ 69 17
* 112 28158
= 28159 1781
= 1 26889
mulS 5 1
law 28162
refl 221
law 28164
subst 28161 221 28156 28163 28165
refl 28157
law 28167
subst 28160 28156 221 28166 28168
= 1 28159
+ 69 1
* 112 28171
+ 23813 1781
= 28172 28173
spec 21416 59 21417
spec 28174 5 28175
subst 28170 28157 28153 28176 28168
subst 28155 28157 28116 28169 28177
= 28151 22915
refl 28150
law 28180
subst 28179 82 83 3624 28181
subst 28152 28153 28116 28178 28182
mulS 69 1
law 28184
subst 28149 28150 28116 28183 28185
intro 28186
gen 28187
mp 28119 28147 28188
gen 28189
gen 28190
mp 87 28114 28191
intro 28192
* 3341 5
= 28194 1
* 1 18
* 5 3341
= 28197 1
+ 22529 64
+ 21201 15650
= 28200 1
+ 70 64
+ 148 15650
+ 148 1
= 28203 28204
spec 66 1 3624
spec 65 5 28206
refl 28202
law 28208
subst 28205 64 59 28207 28209
= 28200 26969
spec 65 17 28206
refl 28199
law 28213
subst 28211 22529 70 28212 28214
subst 28201 28202 77 28210 28215
* 5 113
+ 21201 59
= 28217 28218
spec 73 17 20635
spec 28219 5 28220
subst 28198 28199 77 28216 28221
* 3341 1
* 1 3341
= 28223 28224
spec 66 18 3624
spec 28225 1 28226
subst 28195 28196 77 28222 28227
gen 28228
gen 28229
gen 28230
mp 81 28193 28231
intro 28232
* 17 27094
+ 69 220
= 28234 28235
imp 72 28236
all 28237
* 5 23159
+ 59 28127
= 28239 28240
ind 72
* 17 23129
= 28243 1
= 69 1
+ 59 0
+ 69 0
= 28247 28171
refl 28246
law 28249
subst 28248 0 28127 28142 28250
= 1 28247
add0 59
law 28253
subst 28252 28246 59 28254 28250
subst 28245 28246 28240 28251 28255
= 28243 70
refl 28239
law 28258
subst 28257 23159 1 23163 28259
subst 28244 59 28240 28256 28260
mp 28241 28242 28261
* 112 27112
= 28263 1
* 17 9
* 112 806
= 28266 1
+ 68 17
* 112 18
+ 28269 112
= 28270 1
+ 71 17
+ 766 148
+ 28273 112
= 28274 1
+ 70 17
+ 69 28276
+ 148 112
+ 766 28278
+ 766 1
= 28279 28280
mulS 17 1
law 28282
subst 26809 220 28276 28283 26811
refl 28277
law 28285
subst 28281 28276 220 28284 28286
+ 28273 1
+ 766 28204
= 28288 28289
+ 13166 5
+ 28291 1
+ 13166 8
= 28292 28293
all 28294
spec 23 69 3624
spec 28295 70 28296
spec 28290 17 28297
subst 28275 28277 28235 28287 28298
= 28270 6871
refl 28268
law 28301
subst 28300 68 71 3624 28302
subst 28271 28272 28235 28299 28303
mulS 17 8
law 28305
subst 28267 28268 28235 28304 28306
= 28263 1781
refl 28234
law 28309
subst 28308 27094 9 27115 28310
subst 28264 28265 28235 28307 28311
intro 28312
gen 28313
mp 28238 28262 28314
gen 28315
gen 28316
mp 75 28233 28317
intro 28318
= 221 24675
imp 65 28320
all 28321
= 28121 48
ind 65
= 28127 1
* 0 5
= 1 28326
spec 49 1 3624
refl 48
law 28329
subst 28327 48 0 28328 28330
subst 28325 0 48 28331 28132
mp 28323 28324 28332
= 26889 1
= 28158 1
+ 64 5
= 1 18195
spec 62 1 3624
spec 61 5 28338
refl 24675
law 28340
subst 28337 24675 28336 28339 28341
= 28158 42
refl 28156
law 28344
subst 28343 59 64 3624 28345
subst 28335 28336 24675 28342 28346
subst 28334 28156 24675 28347 28163
intro 28348
gen 28349
mp 28322 28333 28350
gen 28351
mp 67 28319 28352
intro 28353
* 6 193
+ 221 193
= 28355 28356
imp 61 28357
all 28358
+ 28121 0
= 24816 28360
ind 61
= 24820 1
+ 28127 0
= 1 28364
add0 28121
law 28366
refl 28360
law 28368
subst 28365 28360 28121 28367 28369
subst 15565 28121 28360 28370 28135
subst 28363 0 28360 28371 24824
mp 28361 28362 28372
* 168 6
= 28374 1
+ 450 168
= 28376 1
+ 60 6
+ 69 5
+ 28379 168
= 28380 1
+ 60 5
s 28382
+ 28379 17
s 28384
= 28385 1
+ 28156 1
s 28387
+ 28158 5
s 28389
= 28390 1
+ 28156 193
+ 28158 6
= 28393 27338
refl 28392
law 28395
subst 28394 28156 221 28166 28396
= 1 28393
addS 28156 1
law 28399
subst 28398 28392 28388 28400 28396
subst 28391 28392 28356 28397 28401
= 28385 193
+ 28379 1
+ 28171 5
= 28404 28405
+ 1949 1
+ 28280 5
= 28407 28408
all 28409
spec 29 59 3624
spec 28410 1 28411
spec 28406 5 28412
refl 28383
law 28414
subst 28403 28382 28387 28413 28415
subst 28386 28388 28356 28402 28416
addS 60 5
law 28418
subst 28381 28383 28356 28417 28419
= 28376 27342
subst 28421 58 60 3624 24947
subst 28377 28378 28356 28420 28422
mulS 6 1
law 28424
subst 28375 24945 28356 28423 28425
intro 28426
gen 28427
mp 28359 28373 28428
gen 28429
mp 63 28354 28430
intro 28431
* 51 193
= 28433 193
imp 56 28434
all 28435
* 51 0
= 28437 0
ind 56
mul0 51
law 28440
mp 28438 28439 28441
* 51 6
= 28443 1
+ 55 51
+ 357 51
= 28446 1
+ 55 0
s 28448
+ 357 0
s 28450
= 28451 1
s 55
= 358 193
refl 28453
law 28455
subst 28454 55 1 3624 28456
= 28451 193
add0 55
law 28459
refl 28449
law 28461
subst 28458 28448 55 28460 28462
subst 28452 28453 193 28457 28463
addS 55 0
law 28465
subst 28447 28449 193 28464 28466
mulS 51 1
law 28468
subst 28444 28445 193 28467 28469
intro 28470
gen 28471
mp 28436 28442 28472
mp 57 28432 28473
intro 28474
= 20581 1
+ 28121 1
+ 28127 5
= 28478 1
= 28478 13
refl 28477
law 28481
subst 28480 28121 0 28132 28482
subst 28479 2 1 28102 28483
mulS 1 0
law 28485
subst 28476 28477 1 28484 28486
gen 28487
mp 54 28475 28488
intro 28489
* 0 193
= 28491 0
imp 49 28492
all 28493
* 0 0
= 28495 0
ind 49
mul0 0
law 28498
mp 28496 28497 28499
* 0 6
= 28501 1
+ 48 0
+ 28326 0
= 28504 1
add0 48
law 28506
subst 28505 48 0 3624 28507
mulS 0 1
law 28509
subst 28502 28503 0 28508 28510
intro 28511
gen 28512
mp 28494 28500 28513
mp 50 28490 28514
intro 28515
= 113 25
imp 28517 8823
= 128 8
imp 28519 26822
all 28520
spec 40 17 3624
spec 28521 5 28522
spec 28518 1 28523
= 135 1
= 6883 1
spec 14 5 23155
subst 28526 13 8 28527 3624
subst 28525 42 8 28528 27427
mp 36 28524 28529
intro 28530
gen 28531
gen 28532
gen 28533
mp 47 28516 28534
intro 28535
+ 17 193
= 28537 27094
imp 28538 37
imp 38 28539
all 28540
= 23129 23159
imp 28542 104
ind 38
subst 28082 23159 1 23163 3624
subst 7041 23129 1 28545 27354
intro 28546
mp 28543 28544 28547
= 27387 9
inj 25 8
law 28550
+ 112 6
= 28552 1
subst 28553 27094 9 27115 3624
= 1 28552
addS 17 1
law 28556
refl 28537
law 28558
subst 28555 28537 27387 28557 28559
subst 27390 28537 9 28554 28560
mp 28549 28551 28561
mp 36 3624 28562
intro 28563
intro 28564
gen 28565
mp 28541 28548 28566
gen 28567
gen 28568
mp 41 28536 28569
intro 28570
+ 112 18
= 28572 1
= 6840 1
+ 6859 1
spec 6863 1 6868
= 6840 13
refl 19
law 28578
subst 28577 18 6859 6874 28579
subst 28574 28575 31 28576 28580
= 1 6840
+ 3341 1
= 28583 6885
spec 6906 5 6907
spec 28584 1 28585
subst 28582 19 20 28586 28579
subst 28573 19 31 28581 28587
gen 28588
gen 28589
gen 28590
mp 35 28571 28591
intro 28592
+ 17 13
+ 135 17
= 1 28595
spec 6906 1 6907
spec 6865 5 28597
refl 26
law 28599
subst 28596 26 28594 28598 28600
= 28572 113
refl 20
law 28603
subst 28602 8 13 20794 28604
subst 28573 28594 26 28601 28605
subst 28574 20 26 28606 28586
gen 28607
gen 28608
gen 28609
mp 30 28593 28610
intro 28611
+ 18 193
+ 17 27094
= 28613 28614
imp 21 28615
all 28616
+ 8 0
+ 5 23159
= 28618 28619
ind 21
+ 18 0
= 28622 1
= 1 23129
refl 23159
law 28625
subst 28624 23159 1 23163 28626
subst 15458 1 23159 28627 12893
add0 8
law 28629
subst 28623 8 28619 28628 28630
mp 28620 28621 28631
+ 3341 6
= 28633 1
s 19
s 6840
= 28636 1
s 20
s 28572
= 28639 1
+ 17 9
+ 112 806
= 28642 113
refl 28641
law 28644
subst 28643 9 27094 27118 28645
= 1 28642
addS 17 8
law 28648
subst 28647 28641 28638 28649 28645
subst 28640 28641 28614 28646 28650
= 28636 193
refl 28635
law 28653
subst 28652 19 20 3624 28654
subst 28637 28638 28614 28651 28655
addS 18 1
law 28657
subst 28634 28635 28614 28656 28658
intro 28659
gen 28660
mp 28617 28632 28661
gen 28662
gen 28663
mp 24 28612 28664
intro 28665
= 27094 23101
imp 14 28667
all 28668
= 23159 2
ind 14
+ 0 5
= 1 28672
refl 2
law 28674
subst 28673 2 1 28102 28675
subst 28080 1 2 28676 23163
mp 28670 28671 28677
s 13
= 1 23104
spec 11 1 3624
spec 10 5 28681
subst 28680 23101 28679 28682 23175
= 806 193
refl 9
law 28685
subst 28684 8 13 3624 28686
subst 27111 28679 23101 28683 28687
subst 27350 9 23101 28688 27115
intro 28689
gen 28690
mp 28669 28678 28691
gen 28692
mp 16 28666 28693
intro 28694
+ 6 193
s 27094
= 28696 28697
imp 10 28698
all 28699
+ 193 0
= 28701 23160
ind 10
+ 6 0
= 28704 1
subst 27291 1 23159 28627 27313
add0 193
law 28707
subst 28705 193 23160 28706 28708
mp 28702 28703 28709
+ 168 6
= 28711 1
s 7
s 23107
= 28714 1
s 9
s 806
= 28717 193
refl 28716
law 28719
subst 28718 9 27094 27118 28720
= 28714 193
refl 28713
law 28723
subst 28722 7 9 3624 28724
subst 28715 28716 28697 28721 28725
addS 6 1
law 28727
subst 28712 28713 28697 28726 28728
intro 28729
gen 28730
mp 28700 28710 28731
gen 28732
mp 12 28695 28733
intro 28734
+ 0 193
= 28736 193
imp 3 28737
all 28738
+ 0 0
= 28740 0
ind 3
add0 0
law 28743
mp 28741 28742 28744
+ 0 6
= 28746 1
s 2
s 28672
= 28749 193
refl 28748
law 28751
subst 28750 2 1 3624 28752
addS 0 1
law 28754
subst 28747 28748 193 28753 28755
intro 28756
gen 28757
mp 28739 28745 28758
mp 4 28735 28759"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n4 + n5) = n2) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (n10 + n4)) + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, ((((((((∀ n18 : Nat, (((n10 + n18) = n2) → False)) → False) → ((n10 + n13) = n2)) → ((((∀ n18 : Nat, (((n2 + n18) = n10) → False)) → False) → (n13 = 0)) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n2) + n18) = n10) → False)) → False) → (n14 = 0)) → ((((∀ n18 : Nat, (((n10 + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n10 + n18) = n2) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n2) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n14) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = n4) → False)) → False) → (n15 = 0)) → ((((∀ n18 : Nat, (((n4 + n18) = n13) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n4 + n18) = n13) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n13) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n13) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n4) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n15) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n4) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ (n21 * n3)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n4) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n18 : Nat, ((n0 = ((n18 * (Nat.succ ((Nat.succ n10) * n1))) + n17)) → False)) → False) → False)) → False) → ((n12 = (((n14 * n15) * n16) * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n13 : Nat, ((((Nat.succ (n10 + n4)) + n13) = n2) → False)) → False) → False) → (n12 = 0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n5) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (n10 + n4)) + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, ((((((((∀ n18 : Nat, (((n10 + n18) = n2) → False)) → False) → ((n10 + n13) = n2)) → ((((∀ n18 : Nat, (((n2 + n18) = n10) → False)) → False) → (n13 = 0)) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n2) + n18) = n10) → False)) → False) → (n14 = 0)) → ((((∀ n18 : Nat, (((n10 + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n10 + n18) = n2) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n2) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n14) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = n4) → False)) → False) → (n15 = 0)) → ((((∀ n18 : Nat, (((n4 + n18) = n13) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n4 + n18) = n13) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n13) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n13) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n4) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n15) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n4) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ (n21 * n3)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n4) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n18 : Nat, ((n0 = ((n18 * (Nat.succ ((Nat.succ n10) * n1))) + n17)) → False)) → False) → False)) → False) → ((n12 = (((n14 * n15) * n16) * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n13 : Nat, ((((Nat.succ (n10 + n4)) + n13) = n2) → False)) → False) → False) → (n12 = 0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n6 = n7)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n4 + n5) = n2) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n2)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ (n10 + n4)) + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, ((((∃ n18 : Nat, ((n10 + n18) = n2)) → ((n10 + n13) = n2)) ∧ ((∃ n18 : Nat, ((n2 + n18) = n10)) → (n13 = 0))) ∧ ((((∃ n18 : Nat, (((Nat.succ n2) + n18) = n10)) → (n14 = 0)) ∧ ((∃ n18 : Nat, ((n10 + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n10 + n18) = n2) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n2)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n14) = n19))))))))))) ∧ ((((∃ n18 : Nat, (((Nat.succ n13) + n18) = n4)) → (n15 = 0)) ∧ ((∃ n18 : Nat, ((n4 + n18) = n13)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n4 + n18) = n13) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n13)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n13) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n4) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n15) = n19))))))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n4)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ (n21 * n3)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 * n3))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n4) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n16)))))))) ∧ (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n18 : Nat, (n0 = ((n18 * (Nat.succ ((Nat.succ n10) * n1))) + n17)))) ∧ (n12 = (((n14 * n15) * n16) * n17))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n10 + n4)) + n13) = n2)) → False) → (n12 = 0))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n5)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ (n10 + n4)) + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, ((((∃ n18 : Nat, ((n10 + n18) = n2)) → ((n10 + n13) = n2)) ∧ ((∃ n18 : Nat, ((n2 + n18) = n10)) → (n13 = 0))) ∧ ((((∃ n18 : Nat, (((Nat.succ n2) + n18) = n10)) → (n14 = 0)) ∧ ((∃ n18 : Nat, ((n10 + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n10 + n18) = n2) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n2)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n14) = n19))))))))))) ∧ ((((∃ n18 : Nat, (((Nat.succ n13) + n18) = n4)) → (n15 = 0)) ∧ ((∃ n18 : Nat, ((n4 + n18) = n13)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n4 + n18) = n13) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n13)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n13) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n4) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n15) = n19))))))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n4)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ (n21 * n3)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 * n3))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n4) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n16)))))))) ∧ (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n18 : Nat, (n0 = ((n18 * (Nat.succ ((Nat.succ n10) * n1))) + n17)))) ∧ (n12 = (((n14 * n15) * n16) * n17))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n10 + n4)) + n13) = n2)) → False) → (n12 = 0))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → (n6 = n7)))))))))))) :=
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
