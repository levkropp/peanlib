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
  peanis_table% "v n5
v n4
+ 0 1
v n7
= 2 3
v n8
s 5
v n0
+ 6 7
v n6
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n3
z
= 15 16
imp 14 17
+ 9 7
= 19 5
imp 20 11
all 21
imp 22 11
v n9
+ 24 15
v n11
= 25 26
s 16
s 28
+ 29 7
v n1
* 28 31
s 32
= 30 33
imp 34 11
all 35
imp 36 11
v n2
* 7 33
+ 39 28
= 38 40
imp 41 11
all 42
imp 43 11
imp 44 11
imp 37 45
imp 46 11
s 38
+ 48 7
v n16
= 49 50
imp 51 11
all 52
imp 53 11
s 31
+ 55 7
* 48 15
s 57
= 56 58
imp 59 11
all 60
imp 61 11
* 7 58
+ 63 31
= 1 64
imp 65 11
all 66
imp 67 11
imp 68 11
imp 62 69
imp 70 11
* 48 31
s 72
+ 73 7
s 48
* 75 15
s 76
= 74 77
imp 78 11
all 79
imp 80 11
* 7 77
+ 82 72
= 1 83
imp 84 11
all 85
imp 86 11
imp 87 11
imp 81 88
imp 89 11
imp 71 90
imp 54 91
all 92
all 93
s 0
+ 95 7
v n14
s 97
* 98 31
s 99
= 96 100
imp 101 11
all 102
imp 103 11
* 7 100
+ 105 0
= 38 106
imp 107 11
all 108
imp 109 11
imp 110 11
imp 104 111
imp 112 11
imp 113 11
imp 94 114
imp 115 11
imp 116 11
imp 47 117
imp 118 11
imp 119 11
all 120
imp 121 11
imp 122 11
all 123
imp 124 11
= 49 97
imp 126 11
all 127
imp 128 11
imp 129 91
all 130
all 131
s 1
+ 133 7
v n12
s 135
* 136 31
s 137
= 134 138
imp 139 11
all 140
imp 141 11
* 7 138
+ 143 1
= 38 144
imp 145 11
all 146
imp 147 11
imp 148 11
imp 142 149
imp 150 11
imp 151 11
imp 132 152
imp 153 11
imp 154 11
imp 47 155
imp 156 11
imp 157 11
all 158
imp 159 11
imp 160 11
all 161
imp 162 11
= 49 5
imp 164 11
all 165
imp 166 11
imp 167 91
all 168
all 169
s 15
+ 171 7
s 9
* 173 31
s 174
= 172 175
imp 176 11
all 177
imp 178 11
* 7 175
+ 180 15
= 38 181
imp 182 11
all 183
imp 184 11
imp 185 11
imp 179 186
imp 187 11
imp 188 11
imp 170 189
imp 190 11
imp 191 11
imp 47 192
imp 193 11
imp 194 11
all 195
imp 196 11
imp 197 11
all 198
imp 199 11
* 31 7
* 201 3
= 202 38
imp 203 11
imp 200 204
imp 205 11
imp 206 11
imp 163 207
imp 208 11
imp 209 11
imp 125 210
imp 211 11
imp 212 11
imp 27 213
imp 214 11
imp 215 11
all 216
imp 217 11
imp 218 11
all 219
imp 220 11
imp 221 11
all 222
imp 223 11
imp 224 11
all 225
imp 226 11
imp 23 227
imp 228 11
imp 18 229
imp 230 11
v n10
= 49 232
imp 233 11
all 234
imp 235 11
* 31 26
s 237
+ 238 7
= 239 77
imp 240 11
all 241
imp 242 11
+ 82 237
= 1 244
imp 245 11
all 246
imp 247 11
imp 248 11
imp 243 249
imp 250 11
imp 71 251
imp 236 252
all 253
all 254
* 6 31
s 256
= 96 257
imp 258 11
all 259
imp 260 11
* 7 257
+ 262 0
= 38 263
imp 264 11
all 265
imp 266 11
imp 267 11
imp 261 268
imp 269 11
imp 270 11
imp 255 271
imp 272 11
imp 273 11
imp 47 274
imp 275 11
imp 276 11
all 277
imp 278 11
imp 279 11
all 280
imp 281 11
+ 28 7
= 283 33
imp 284 11
all 285
imp 286 11
+ 39 16
= 38 288
imp 289 11
all 290
imp 291 11
imp 292 11
imp 287 293
imp 294 11
s 3
* 296 31
s 297
= 134 298
imp 299 11
all 300
imp 301 11
* 7 298
+ 303 1
= 38 304
imp 305 11
all 306
imp 307 11
imp 308 11
imp 302 309
imp 310 11
= 56 5
imp 312 11
all 313
imp 314 11
* 171 1
s 316
= 49 317
imp 318 11
all 319
imp 320 11
* 7 317
+ 322 38
= 0 323
imp 324 11
all 325
imp 326 11
imp 327 11
imp 321 328
imp 329 11
+ 15 26
s 331
+ 332 7
v n13
= 333 334
imp 335 11
all 336
imp 337 11
+ 5 7
v n18
= 339 340
imp 341 11
all 342
imp 343 11
+ 3 1
v n17
= 345 346
imp 344 347
+ 340 7
= 349 5
imp 350 11
all 351
imp 352 11
= 1 16
imp 353 354
imp 355 11
imp 348 356
imp 357 11
s 340
+ 359 7
= 360 5
imp 361 11
all 362
imp 363 11
imp 364 17
+ 26 15
v n21
= 366 367
v n26
= 49 369
imp 370 11
all 371
imp 372 11
imp 373 91
all 374
all 375
v n24
s 377
* 378 31
s 379
= 96 380
imp 381 11
all 382
imp 383 11
* 7 380
+ 385 0
= 38 386
imp 387 11
all 388
imp 389 11
imp 390 11
imp 384 391
imp 392 11
imp 393 11
imp 376 394
imp 395 11
imp 396 11
imp 47 397
imp 398 11
imp 399 11
all 400
imp 401 11
imp 402 11
all 403
imp 404 11
= 134 100
imp 406 11
all 407
imp 408 11
+ 105 1
= 38 410
imp 411 11
all 412
imp 413 11
imp 414 11
imp 409 415
imp 416 11
imp 417 11
imp 94 418
imp 419 11
imp 420 11
imp 47 421
imp 422 11
imp 423 11
all 424
imp 425 11
imp 426 11
all 427
imp 428 11
imp 429 207
imp 430 11
imp 431 11
imp 405 432
imp 433 11
imp 434 11
imp 368 435
imp 436 11
imp 437 11
all 438
imp 439 11
imp 440 11
all 441
imp 442 11
imp 443 11
all 444
imp 445 11
imp 446 11
all 447
imp 448 11
imp 344 449
imp 450 11
imp 365 451
imp 452 11
= 96 50
imp 454 11
all 455
imp 456 11
= 38 16
imp 457 458
+ 50 7
= 460 0
imp 461 11
all 462
imp 463 11
v n19
+ 465 15
= 466 5
= 49 334
imp 468 11
all 469
imp 470 11
imp 471 91
all 472
all 473
s 26
* 475 31
s 476
= 96 477
imp 478 11
all 479
imp 480 11
* 7 477
+ 482 0
= 38 483
imp 484 11
all 485
imp 486 11
imp 487 11
imp 481 488
imp 489 11
imp 490 11
imp 474 491
imp 492 11
imp 493 11
imp 47 494
imp 495 11
imp 496 11
all 497
imp 498 11
imp 499 11
all 500
imp 501 11
= 49 377
imp 503 11
all 504
imp 505 11
imp 506 91
all 507
all 508
v n22
s 510
* 511 31
s 512
= 134 513
imp 514 11
all 515
imp 516 11
* 7 513
+ 518 1
= 38 519
imp 520 11
all 521
imp 522 11
imp 523 11
imp 517 524
imp 525 11
imp 526 11
imp 509 527
imp 528 11
imp 529 11
imp 47 530
imp 531 11
imp 532 11
all 533
imp 534 11
imp 535 11
all 536
imp 537 11
* 201 9
= 539 38
imp 540 11
imp 200 541
imp 542 11
imp 543 11
imp 538 544
imp 545 11
imp 546 11
imp 502 547
imp 548 11
imp 549 11
imp 467 550
imp 551 11
imp 552 11
all 553
imp 554 11
imp 555 11
all 556
imp 557 11
imp 558 11
all 559
imp 560 11
imp 561 11
all 562
imp 563 11
imp 464 564
imp 565 11
imp 459 566
imp 567 11
v n20
= 49 569
imp 570 11
all 571
imp 572 11
* 31 367
s 574
+ 575 7
= 576 77
imp 577 11
all 578
imp 579 11
+ 82 574
= 1 581
imp 582 11
all 583
imp 584 11
imp 585 11
imp 580 586
imp 587 11
imp 71 588
imp 573 589
all 590
all 591
* 359 31
s 593
= 134 594
imp 595 11
all 596
imp 597 11
* 7 594
+ 599 1
= 38 600
imp 601 11
all 602
imp 603 11
imp 604 11
imp 598 605
imp 606 11
imp 607 11
imp 592 608
imp 609 11
imp 610 11
imp 47 611
imp 612 11
imp 613 11
all 614
imp 615 11
imp 616 11
all 617
imp 618 11
* 6 465
s 620
= 56 621
imp 622 11
all 623
imp 624 11
* 7 621
+ 626 31
= 569 627
imp 628 11
all 629
imp 630 11
imp 631 11
imp 625 632
imp 633 11
* 15 38
* 635 31
* 636 7
= 0 637
imp 638 11
imp 634 639
imp 640 11
imp 641 11
imp 619 642
imp 643 11
imp 644 11
imp 568 645
imp 646 11
imp 647 11
imp 453 648
imp 649 11
imp 650 11
imp 358 651
imp 652 11
imp 653 11
all 654
imp 655 11
imp 656 11
all 657
imp 658 11
imp 659 11
all 660
imp 661 11
imp 662 11
all 663
imp 664 11
imp 665 11
all 666
imp 667 11
imp 338 668
imp 338 11
= 7 16
imp 670 671
imp 672 11
imp 669 673
imp 674 11
+ 38 31
s 676
+ 677 7
s 171
* 679 1
s 680
= 678 681
imp 682 11
all 683
imp 684 11
* 7 681
+ 686 676
= 0 687
imp 688 11
all 689
imp 690 11
imp 691 11
imp 685 692
imp 693 11
imp 694 11
imp 675 695
imp 696 11
imp 697 11
imp 330 698
imp 699 11
imp 700 11
all 701
imp 702 11
imp 703 11
all 704
imp 705 11
imp 315 706
all 707
imp 708 11
imp 311 709
imp 710 11
imp 711 11
imp 295 712
imp 713 11
imp 714 11
all 715
imp 716 11
imp 717 11
all 718
imp 719 11
= 172 298
imp 721 11
all 722
imp 723 11
+ 303 15
= 38 725
imp 726 11
all 727
imp 728 11
imp 729 11
imp 724 730
imp 731 11
* 95 50
s 733
= 49 734
imp 735 11
all 736
imp 737 11
* 7 734
+ 739 38
= 346 740
imp 741 11
all 742
imp 743 11
imp 744 11
imp 738 745
imp 746 11
+ 136 7
= 748 0
imp 749 11
all 750
imp 751 11
imp 752 671
+ 0 7
= 754 135
imp 755 11
all 756
imp 757 11
+ 5 15
v n15
= 759 760
imp 573 91
all 762
all 763
= 96 594
imp 765 11
all 766
imp 767 11
+ 599 0
= 38 769
imp 770 11
all 771
imp 772 11
imp 773 11
imp 768 774
imp 775 11
imp 776 11
imp 764 777
imp 778 11
imp 779 11
imp 47 780
imp 781 11
imp 782 11
all 783
imp 784 11
imp 785 11
all 786
imp 787 11
= 134 477
imp 789 11
all 790
imp 791 11
+ 482 1
= 38 793
imp 794 11
all 795
imp 796 11
imp 797 11
imp 792 798
imp 799 11
imp 800 11
imp 474 801
imp 802 11
imp 803 11
imp 47 804
imp 805 11
imp 806 11
all 807
imp 808 11
imp 809 11
all 810
imp 811 11
* 201 1
= 813 38
imp 814 11
imp 200 815
imp 816 11
imp 817 11
imp 812 818
imp 819 11
imp 820 11
imp 788 821
imp 822 11
imp 823 11
imp 761 824
imp 825 11
imp 826 11
all 827
imp 828 11
imp 829 11
all 830
imp 831 11
imp 832 11
all 833
imp 834 11
imp 835 11
all 836
imp 837 11
imp 758 838
imp 839 11
imp 753 840
imp 841 11
= 38 201
imp 843 11
imp 842 844
imp 845 11
imp 846 11
imp 747 847
imp 848 11
imp 849 11
all 850
imp 851 11
imp 852 11
all 853
imp 854 11
imp 855 695
imp 856 11
imp 857 11
imp 330 858
imp 859 11
imp 860 11
all 861
imp 862 11
imp 863 11
all 864
imp 865 11
imp 315 866
all 867
imp 868 11
imp 732 869
imp 870 11
imp 871 11
imp 295 872
imp 873 11
imp 874 11
all 875
imp 876 11
imp 877 11
all 878
imp 879 11
* 635 7
= 31 881
imp 880 882
imp 720 883
imp 282 884
imp 231 885
imp 4 886
all 887
all 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
all 896"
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
v n10
* 241 857
s 858
= 169 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 17
= 427 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
s 393
+ 873 1
= 874 240
imp 875 89
all 876
imp 877 89
imp 878 191
+ 240 1
= 880 393
imp 881 89
all 882
imp 883 89
+ 398 112
= 885 604
= 169 429
imp 887 89
all 888
imp 889 89
imp 890 469
all 891
all 892
s 616
* 894 5
s 895
= 473 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 240
= 17 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 900 907
imp 908 89
imp 909 89
imp 893 910
imp 911 89
imp 912 89
imp 444 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
= 239 628
imp 922 89
all 923
imp 924 89
+ 633 127
= 17 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 925 931
imp 932 89
imp 933 89
imp 625 934
imp 935 89
imp 936 89
imp 444 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
* 59 127
= 946 17
imp 947 89
imp 573 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 921 954
imp 955 89
imp 956 89
imp 886 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 884 971
imp 972 89
imp 879 973
imp 974 89
= 17 59
imp 976 89
imp 975 977
imp 978 89
imp 979 89
imp 872 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 824
imp 989 89
imp 990 89
imp 336 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 388 999
all 1000
imp 1001 89
imp 384 1002
imp 1003 89
imp 1004 89
imp 371 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 191
all 1014
all 1015
all 1016
all 1017
s 238
* 1019 5
s 1020
= 372 1021
imp 1022 89
all 1023
imp 1024 89
* 1 1021
+ 1026 112
= 17 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1025 1032
imp 1033 89
= 7 241
imp 1035 89
all 1036
imp 1037 89
+ 112 398
s 1039
+ 1040 1
= 1041 857
imp 1042 89
all 1043
imp 1044 89
= 399 616
imp 1046 89
all 1047
imp 1048 89
= 405 400
imp 1049 1050
+ 616 1
= 1052 398
imp 1053 89
all 1054
imp 1055 89
imp 1056 414
imp 1057 89
imp 1051 1058
imp 1059 89
+ 894 1
= 1061 398
imp 1062 89
all 1063
imp 1064 89
imp 1065 425
= 428 661
v n23
= 169 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 469
all 1073
all 1074
v n21
s 1076
* 1077 5
s 1078
= 473 1079
imp 1080 89
all 1081
imp 1082 89
* 1 1079
+ 1084 240
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1083 1090
imp 1091 89
imp 1092 89
imp 1075 1093
imp 1094 89
imp 1095 89
imp 444 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1104 582
imp 1105 89
imp 1106 89
imp 1067 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1049 1121
imp 1122 89
imp 1066 1123
imp 1124 89
= 473 406
imp 1126 89
all 1127
imp 1128 89
imp 1129 609
+ 406 1
= 1131 240
imp 1132 89
all 1133
imp 1134 89
+ 503 112
= 1136 398
= 169 1076
imp 1138 89
all 1139
imp 1140 89
imp 1141 469
all 1142
all 1143
v n19
s 1145
* 1146 5
s 1147
= 239 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 127
= 17 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 89
imp 1144 1162
imp 1163 89
imp 1164 89
imp 444 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 695
imp 1174 89
imp 1175 89
imp 653 1176
imp 1177 89
imp 1178 89
imp 1137 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1135 1193
imp 1194 89
imp 1130 1195
imp 1196 89
* 5 661
s 1198
+ 1199 1
= 1200 455
imp 1201 89
all 1202
imp 1203 89
+ 460 1198
= 127 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1204 1210
imp 1211 89
imp 307 1212
imp 890 1213
all 1214
all 1215
= 239 896
imp 1217 89
all 1218
imp 1219 89
+ 901 127
= 17 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1220 1226
imp 1227 89
imp 1228 89
imp 1216 1229
imp 1230 89
imp 1231 89
imp 444 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
* 750 503
s 1241
= 7 1242
imp 1243 89
all 1244
imp 1245 89
* 1 1242
+ 1247 5
= 429 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
imp 1246 1253
imp 1254 89
imp 1255 770
imp 1256 89
imp 1257 89
imp 1240 1258
imp 1259 89
imp 1260 89
imp 1197 1261
imp 1262 89
imp 1263 89
imp 1125 1264
imp 1265 89
imp 1266 89
imp 1060 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1045 1284
imp 1045 89
imp 1286 191
imp 1287 89
imp 1285 1288
imp 1289 89
imp 1290 824
imp 1291 89
imp 1292 89
imp 336 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1038 1301
all 1302
imp 1303 89
imp 1034 1304
imp 1305 89
imp 1306 89
imp 371 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
= 239 548
imp 1316 89
all 1317
imp 1318 89
+ 553 127
= 17 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
= 7 389
imp 1328 89
all 1329
imp 1330 89
+ 112 857
s 1332
+ 1333 1
= 1334 604
imp 1335 89
all 1336
imp 1337 89
= 399 429
imp 1339 89
all 1340
imp 1341 89
= 405 503
imp 1342 1343
+ 429 1
= 1345 398
imp 1346 89
all 1347
imp 1348 89
imp 1349 414
imp 1350 89
imp 1344 1351
imp 1352 89
s 429
+ 1354 1
= 1355 398
imp 1356 89
all 1357
imp 1358 89
imp 1359 425
= 428 474
v n25
= 169 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 469
all 1367
all 1368
s 1068
* 1370 5
s 1371
= 473 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 240
= 17 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
imp 1385 89
imp 1369 1386
imp 1387 89
imp 1388 89
imp 444 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 582
imp 1398 89
imp 1399 89
imp 1361 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1342 1414
imp 1415 89
imp 1360 1416
imp 1417 89
= 473 616
imp 1419 89
all 1420
imp 1421 89
imp 1422 609
= 1052 240
imp 1424 89
all 1425
imp 1426 89
+ 661 112
= 1428 398
= 239 1079
imp 1430 89
all 1431
imp 1432 89
+ 1084 127
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
imp 1441 89
imp 1075 1442
imp 1443 89
imp 1444 89
imp 444 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 695
imp 1454 89
imp 1455 89
imp 653 1456
imp 1457 89
imp 1458 89
imp 1429 1459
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
imp 1427 1473
imp 1474 89
imp 1423 1475
imp 1476 89
= 169 1145
imp 1478 89
all 1479
imp 1480 89
* 5 474
s 1482
+ 1483 1
= 1484 455
imp 1485 89
all 1486
imp 1487 89
+ 460 1482
= 127 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1488 1494
imp 1495 89
imp 307 1496
imp 1481 1497
all 1498
all 1499
* 1354 5
s 1501
= 239 1502
imp 1503 89
all 1504
imp 1505 89
* 1 1502
+ 1507 127
= 17 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1506 1513
imp 1514 89
imp 1515 89
imp 1500 1516
imp 1517 89
imp 1518 89
imp 444 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
* 750 661
s 1528
= 7 1529
imp 1530 89
all 1531
imp 1532 89
* 1 1529
+ 1534 5
= 1145 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1533 1540
imp 1541 89
imp 1542 770
imp 1543 89
imp 1544 89
imp 1527 1545
imp 1546 89
imp 1547 89
imp 1477 1548
imp 1549 89
imp 1550 89
imp 1418 1551
imp 1552 89
imp 1553 89
imp 1353 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1338 1571
imp 1338 89
imp 1573 191
imp 1574 89
imp 1572 1575
imp 1576 89
imp 1577 824
imp 1578 89
imp 1579 89
imp 336 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1331 1588
all 1589
imp 1590 89
imp 1327 1591
imp 1592 89
imp 1593 89
imp 371 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
+ 127 240
s 1603
+ 1604 1
= 1605 389
imp 1606 89
all 1607
imp 1608 89
+ 393 1
= 1610 604
imp 1611 89
all 1612
imp 1613 89
+ 398 127
= 1615 427
imp 1614 1616
= 611 393
imp 1618 89
all 1619
imp 1620 89
imp 1621 414
imp 1622 89
imp 1617 1623
imp 1624 89
s 604
+ 1626 1
= 1627 393
imp 1628 89
all 1629
imp 1630 89
imp 1631 425
+ 604 112
= 1633 616
= 473 664
imp 1635 89
all 1636
imp 1637 89
+ 669 240
= 17 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
imp 660 1647
imp 1648 89
imp 1649 89
imp 444 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 893 1229
imp 1659 89
imp 1660 89
imp 444 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 579
imp 1670 89
imp 1671 89
imp 1658 1672
imp 1673 89
imp 1674 89
imp 1634 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1614 1689
imp 1690 89
imp 1632 1691
imp 1692 89
= 473 857
imp 1694 89
all 1695
imp 1696 89
imp 1697 609
+ 857 1
= 1699 240
imp 1700 89
all 1701
imp 1702 89
+ 406 112
= 1704 398
= 169 661
imp 1706 89
all 1707
imp 1708 89
imp 1709 469
all 1710
all 1711
s 503
* 1713 5
s 1714
= 239 1715
imp 1716 89
all 1717
imp 1718 89
* 1 1715
+ 1720 127
= 17 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1719 1726
imp 1727 89
imp 1728 89
imp 1712 1729
imp 1730 89
imp 1731 89
imp 444 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 695
imp 1741 89
imp 1742 89
imp 653 1743
imp 1744 89
imp 1745 89
imp 1705 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1703 1760
imp 1761 89
imp 1698 1762
imp 1763 89
= 169 400
imp 1765 89
all 1766
imp 1767 89
* 5 616
s 1769
+ 1770 1
= 1771 455
imp 1772 89
all 1773
imp 1774 89
+ 460 1769
= 127 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1775 1781
imp 1782 89
imp 307 1783
imp 1768 1784
all 1785
all 1786
* 1626 5
s 1788
= 239 1789
imp 1790 89
all 1791
imp 1792 89
* 1 1789
+ 1794 127
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
imp 1802 89
imp 1787 1803
imp 1804 89
imp 1805 89
imp 444 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
* 873 406
s 1815
= 7 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 5
= 400 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1820 1827
imp 1828 89
imp 1829 770
imp 1830 89
imp 1831 89
imp 1814 1832
imp 1833 89
imp 1834 89
imp 1764 1835
imp 1836 89
imp 1837 89
imp 1693 1838
imp 1839 89
imp 1840 89
imp 1625 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1609 1858
imp 1609 89
imp 1860 191
imp 1861 89
imp 1859 1862
imp 1863 89
= 17 8
imp 1865 89
imp 1864 1866
imp 1867 89
imp 1868 89
imp 1602 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1315 1877
all 1878
all 1879
all 1880
all 1881
all 1882
all 1883
all 1884
* 241 427
s 1886
= 169 1887
imp 1888 89
all 1889
imp 1890 89
* 1 1887
+ 1892 17
= 604 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1891 1898
imp 1899 89
s 857
+ 1901 1
= 1902 240
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 880 857
imp 1908 89
all 1909
imp 1910 89
= 885 406
= 473 1715
imp 1913 89
all 1914
imp 1915 89
+ 1720 240
= 17 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1916 1922
imp 1923 89
imp 1924 89
imp 1712 1925
imp 1926 89
imp 1927 89
imp 444 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 954
imp 1937 89
imp 1938 89
imp 1912 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1911 1953
imp 1954 89
imp 1907 1955
imp 1956 89
imp 1957 977
imp 1958 89
imp 1959 89
imp 1900 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 824
imp 1969 89
imp 1970 89
imp 336 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1038 1979
all 1980
imp 1981 89
imp 1034 1982
imp 1983 89
imp 1984 89
imp 371 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
* 241 406
s 1994
= 169 1995
imp 1996 89
all 1997
imp 1998 89
* 1 1995
+ 2000 17
= 400 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 1999 2006
imp 2007 89
= 1627 240
imp 2009 89
all 2010
imp 2011 89
imp 2012 191
= 880 604
imp 2014 89
all 2015
imp 2016 89
= 885 616
imp 1658 954
imp 2019 89
imp 2020 89
imp 2018 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2017 2035
imp 2036 89
imp 2013 2037
imp 2038 89
imp 2039 977
imp 2040 89
imp 2041 89
imp 2008 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 824
imp 2051 89
imp 2052 89
imp 336 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 1331 2061
all 2062
imp 2063 89
imp 1327 2064
imp 2065 89
imp 2066 89
imp 371 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
* 546 398
s 2076
= 169 2077
imp 2078 89
all 2079
imp 2080 89
* 1 2077
+ 2082 17
= 393 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2081 2088
imp 2089 89
s 389
+ 2091 1
= 2092 545
imp 2093 89
all 2094
imp 2095 89
imp 2096 191
+ 545 1
= 2098 389
imp 2099 89
all 2100
imp 2101 89
+ 393 112
= 2103 857
= 169 616
imp 2105 89
all 2106
imp 2107 89
imp 2108 469
all 2109
all 2110
s 406
* 2112 5
s 2113
= 473 2114
imp 2115 89
all 2116
imp 2117 89
* 1 2114
+ 2119 240
= 17 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2118 2125
imp 2126 89
imp 2127 89
imp 2111 2128
imp 2129 89
imp 2130 89
imp 444 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 1768 469
all 2140
all 2141
imp 2142 1803
imp 2143 89
imp 2144 89
imp 444 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 951
imp 2154 89
imp 2155 89
imp 2139 2156
imp 2157 89
imp 2158 89
imp 2104 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2102 2173
imp 2174 89
imp 2097 2175
imp 2176 89
imp 2177 977
imp 2178 89
imp 2179 89
imp 2090 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 1866
imp 2189 89
imp 2190 89
imp 2075 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 1993 2199
all 2200
all 2201
all 2202
all 2203
all 2204
= 372 127
imp 2206 89
all 2207
imp 2208 89
= 545 768
imp 2210 89
imp 1255 2211
imp 2212 89
imp 2213 89
imp 1240 2214
imp 2215 89
imp 2216 89
imp 1197 2217
imp 2218 89
imp 2219 89
imp 1125 2220
imp 2221 89
imp 2222 89
imp 1060 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 1045 2240
= 5 0
imp 1286 2242
imp 2243 89
imp 2241 2244
imp 2245 89
imp 2008 980
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
* 240 127
* 2255 1
= 5 2256
imp 2254 2257
imp 2246 2258
imp 2209 2259
all 2260
all 2261
all 2262
* 241 5
s 2264
= 239 2265
imp 2266 89
all 2267
imp 2268 89
* 1 2265
+ 2270 127
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
= 7 545
imp 2279 89
all 2280
imp 2281 89
+ 112 604
s 2283
+ 2284 1
= 2285 400
imp 2286 89
all 2287
imp 2288 89
= 399 1145
imp 2290 89
all 2291
imp 2292 89
= 405 661
imp 2293 2294
+ 1145 1
= 2296 398
imp 2297 89
all 2298
imp 2299 89
imp 2300 414
imp 2301 89
imp 2295 2302
imp 2303 89
+ 1146 1
= 2305 398
imp 2306 89
all 2307
imp 2308 89
imp 2309 425
= 428 445
v n27
= 169 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 469
all 2317
all 2318
s 1362
* 2320 5
s 2321
= 473 2322
imp 2323 89
all 2324
imp 2325 89
* 1 2322
+ 2327 240
= 17 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2326 2333
imp 2334 89
imp 2335 89
imp 2319 2336
imp 2337 89
imp 2338 89
imp 444 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 582
imp 2348 89
imp 2349 89
imp 2311 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2293 2364
imp 2365 89
imp 2310 2366
imp 2367 89
= 473 429
imp 2369 89
all 2370
imp 2371 89
imp 2372 609
= 1345 240
imp 2374 89
all 2375
imp 2376 89
+ 474 112
= 2378 398
= 239 1372
imp 2380 89
all 2381
imp 2382 89
+ 1377 127
= 17 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2383 2389
imp 2390 89
imp 2391 89
imp 1369 2392
imp 2393 89
imp 2394 89
imp 444 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 695
imp 2404 89
imp 2405 89
imp 653 2406
imp 2407 89
imp 2408 89
imp 2379 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2377 2423
imp 2424 89
imp 2373 2425
imp 2426 89
* 5 445
s 2428
+ 2429 1
= 2430 455
imp 2431 89
all 2432
imp 2433 89
+ 460 2428
= 127 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2434 2440
imp 2441 89
imp 307 2442
imp 1141 2443
all 2444
all 2445
imp 2446 1162
imp 2447 89
imp 2448 89
imp 444 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
* 750 474
s 2458
= 7 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 5
= 1076 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
imp 2472 770
imp 2473 89
imp 2474 89
imp 2457 2475
imp 2476 89
imp 2477 89
imp 2427 2478
imp 2479 89
imp 2480 89
imp 2368 2481
imp 2482 89
imp 2483 89
imp 2304 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2289 2501
imp 2289 89
imp 2503 191
imp 2504 89
imp 2502 2505
imp 2506 89
imp 2507 824
imp 2508 89
imp 2509 89
imp 336 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2282 2518
all 2519
imp 2520 89
imp 2278 2521
imp 2522 89
imp 2523 89
imp 371 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
= 372 2265
imp 2533 89
all 2534
imp 2535 89
+ 2270 112
= 17 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2536 2542
imp 2543 89
* 241 429
s 2545
= 169 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 17
= 661 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
+ 2112 1
= 2560 240
imp 2561 89
all 2562
imp 2563 89
imp 2564 191
= 880 406
imp 2566 89
all 2567
imp 2568 89
= 885 503
= 473 1148
imp 2571 89
all 2572
imp 2573 89
+ 1153 240
= 17 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2574 2580
imp 2581 89
imp 2582 89
imp 1144 2583
imp 2584 89
imp 2585 89
imp 444 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 954
imp 2595 89
imp 2596 89
imp 2570 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2569 2611
imp 2612 89
imp 2565 2613
imp 2614 89
imp 2615 977
imp 2616 89
imp 2617 89
imp 2559 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 824
imp 2627 89
imp 2628 89
imp 336 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2282 2637
all 2638
imp 2639 89
imp 2544 2640
imp 2641 89
imp 2642 89
imp 371 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
* 127 112
* 2652 1
= 5 2653
imp 2651 2654
imp 2532 2655
all 2656
all 2657
imp 2263 2658
all 2659
all 2660
all 2661
all 2662
all 2663
all 2664
all 2665
all 2666
all 2667
= 239 112
imp 2669 89
all 2670
imp 2671 89
s 133
+ 2673 1
= 2674 135
imp 2675 89
all 2676
imp 2677 89
imp 108 2678
imp 2672 2679
all 2680
all 2681
all 2682
all 2683
= 169 0
imp 2685 89
all 2686
imp 2687 89
imp 2688 469
all 2689
all 2690
imp 444 89
imp 2691 2692
imp 2693 89
imp 2694 89
imp 444 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
= 356 6
imp 2704 89
all 2705
imp 2706 89
all 2707
= 356 17
imp 2709 89
all 2710
imp 2711 89
= 356 5
imp 2713 89
all 2714
imp 2715 89
= 356 69
imp 2717 89
all 2718
imp 2719 89
imp 2716 2720
imp 2712 2721
all 2722
all 2723
* 112 1
= 2725 17
imp 2726 89
all 2727
imp 2728 89
= 2725 69
imp 2730 89
all 2731
imp 2732 89
imp 2729 2733
all 2734
all 2735
all 2736
imp 173 108
all 2738
all 2739
= 25 69
imp 2741 89
all 2742
imp 2743 89
imp 2716 2744
all 2745
all 2746
= 8 112
imp 2748 89
all 2749
imp 2750 89
= 59 17
imp 2752 89
all 2753
imp 2754 89
imp 2751 2755
imp 2716 2756
all 2757
imp 121 89
imp 2758 2759
imp 2760 89
imp 2761 89
imp 2716 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
all 2767
all 2768
= 279 17
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 278 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
all 2779
all 2780
imp 316 307
all 2782
all 2783
all 2784
all 2785
imp 307 89
all 2787
imp 2788 89
all 2789
all 2790
all 2791
imp 2716 197
all 2793
* 5 5
* 5 2795
s 2796
= 58 2797
imp 2798 89
all 2799
imp 2800 89
imp 2716 2801
all 2802
* 766 59
* 148 70
= 2804 2805
all 2806
all 2807
all 2808
all 2809
= 356 127
imp 2811 89
all 2812
imp 2813 89
= 8 127
imp 2815 89
all 2816
imp 2817 89
= 59 240
imp 2819 89
all 2820
imp 2821 89
imp 2818 2822
imp 2716 2823
all 2824
= 25 112
imp 2826 89
all 2827
imp 2828 89
* 168 240
s 2830
* 2831 5
* 261 240
s 2833
* 2834 1
s 2835
= 2832 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 234 2843
imp 2829 2844
imp 2825 2845
imp 2814 2846
all 2847
all 2848
all 2849
all 2850
s 70
* 5 2852
+ 2853 1
* 17 2854
s 2855
s 69
* 2857 2852
= 2856 2858
all 2859
all 2860
all 2861
= 59 112
imp 2863 89
all 2864
imp 2865 89
imp 204 2866
imp 2716 2867
all 2868
= 7 112
imp 2870 89
all 2871
imp 2872 89
* 6 127
s 2874
* 2875 1
* 323 17
s 2877
= 2876 2878
imp 2879 89
all 2880
imp 2881 89
imp 2873 2882
all 2883
imp 2884 89
all 2885
imp 2886 89
imp 2869 2887
imp 2712 2888
all 2889
all 2890
s 266
+ 766 5
* 2892 2893
+ 17 2894
* 1 2893
+ 2896 17
* 2897 261
+ 2898 5
= 2895 2899
all 2900
all 2901
all 2902
all 2903
* 323 1
= 2905 5
imp 2906 89
all 2907
imp 2908 89
+ 240 5
= 2910 329
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 327 2915
imp 2916 89
imp 2909 2917
imp 336 2918
all 2919
all 2920
all 2921
all 2922
all 2923
= 356 112
imp 2925 89
all 2926
imp 2927 89
= 59 127
imp 2929 89
all 2930
imp 2931 89
imp 2751 2932
imp 2716 2933
all 2934
= 5 329
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 327 2940
imp 2941 89
= 169 240
imp 2943 89
all 2944
imp 2945 89
* 168 545
s 2947
= 7 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 5
= 389 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
= 112 2954
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2952 2966
imp 2967 89
imp 2961 2968
imp 2946 2969
all 2970
all 2971
imp 2972 89
imp 2942 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2751 2978
imp 2935 2979
imp 2928 2980
all 2981
all 2982
all 2983
all 2984
imp 307 2818
all 2986
all 2987
all 2988
all 2989
= 128 5
imp 2991 89
all 2992
imp 2993 89
* 168 127
s 2995
= 7 2996
imp 2997 89
all 2998
imp 2999 89
* 1 2996
+ 3001 5
= 112 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3000 3007
imp 3008 89
imp 2961 3009
imp 2946 3010
all 3011
all 3012
imp 3013 89
all 3014
imp 3015 89
imp 2994 3016
imp 2758 3017
imp 2716 3018
all 3019
all 3020
all 3021
all 3022
s 246
= 372 3024
imp 3025 89
all 3026
imp 3027 89
* 1 3024
+ 3029 112
= 17 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3028 3035
imp 3036 89
= 169 545
imp 3038 89
all 3039
imp 3040 89
* 168 389
s 3042
= 7 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 5
= 398 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
imp 3056 307
imp 3041 3057
all 3058
all 3059
imp 3060 89
imp 3037 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
all 3069
all 3070
all 3071
all 3072
* 168 398
s 3074
= 7 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 5
= 393 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 2961
imp 2946 3089
all 3090
all 3091
= 169 112
imp 3093 89
all 3094
imp 3095 89
= 240 3002
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3000 3101
imp 3102 89
imp 3103 2961
imp 3096 3104
imp 3092 3105
all 3106
all 3107
all 3108
all 3109
all 3110
all 3111
all 3112
imp 3041 469
all 3114
all 3115
imp 3037 89
imp 3116 3117
imp 3118 89
imp 3119 89
imp 444 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
= 169 546
imp 3129 89
all 3130
imp 3131 89
imp 3132 469
all 3133
all 3134
* 238 112
s 3136
+ 3137 1
= 3138 1021
imp 3139 89
all 3140
imp 3141 89
+ 1026 3136
= 17 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3142 3148
imp 3149 89
imp 3150 89
imp 3135 3151
imp 3152 89
imp 3153 89
imp 444 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3128 3162
all 3163
all 3164
imp 3128 89
all 3166
imp 3167 89
all 3168
imp 384 89
imp 2691 3170
imp 3171 89
imp 3172 89
imp 444 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
= 1 51
imp 3181 3182
all 3183
imp 1034 89
imp 3135 3185
imp 3186 89
imp 3187 89
imp 444 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
= 169 389
imp 3197 89
all 3198
imp 3199 89
imp 3200 469
all 3201
all 3202
imp 2544 89
imp 3203 3204
imp 3205 89
imp 3206 89
imp 444 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
* 168 1
= 5 3216
imp 3217 89
imp 3215 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3196 3223
all 3224
all 3225
imp 3128 2716
all 3227
all 3228
imp 2278 89
imp 3203 3230
imp 3231 89
imp 3232 89
imp 444 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3215 104
imp 3241 3242
all 3243
all 3244
all 3245
imp 2096 414
* 59 398
= 3248 17
imp 3249 89
imp 573 3250
imp 3251 89
imp 3252 89
imp 2153 3253
imp 3254 89
imp 3255 89
imp 2139 3256
imp 3257 89
imp 3258 89
imp 2104 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 2102 3273
imp 3274 89
imp 3247 3275
imp 3276 89
+ 240 112
= 3278 545
= 169 427
imp 3280 89
all 3281
imp 3282 89
imp 3283 469
all 3284
all 3285
* 873 5
s 3287
= 473 3288
imp 3289 89
all 3290
imp 3291 89
* 1 3288
+ 3293 240
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3292 3299
imp 3300 89
imp 3301 89
imp 3286 3302
imp 3303 89
imp 3304 89
imp 444 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
= 169 857
imp 3314 89
all 3315
imp 3316 89
imp 3317 469
all 3318
all 3319
* 750 5
s 3321
= 239 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 127
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
imp 3335 89
imp 3320 3336
imp 3337 89
imp 3338 89
imp 444 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 573 947
imp 3347 3348
imp 3313 3349
imp 3279 3350
imp 3277 3351
all 3352
all 3353
all 3354
all 3355
all 3356
all 3357
all 3358
+ 545 240
+ 389 3360
= 3361 127
= 473 398
imp 3363 89
all 3364
imp 3365 89
imp 3366 425
= 399 240
imp 3368 89
all 3369
imp 3370 89
= 428 398
imp 653 582
imp 3373 89
imp 3374 89
imp 3372 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3371 3389
imp 3390 89
imp 3367 3391
imp 3392 89
+ 389 545
s 3394
+ 3395 1
= 3396 389
imp 3397 89
all 3398
imp 3399 89
imp 3400 609
+ 389 1
= 3402 3394
imp 3403 89
all 3404
imp 3405 89
+ 857 112
+ 857 393
= 3407 3408
+ 616 400
= 169 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 469
all 3415
all 3416
+ 406 604
s 3418
* 3419 5
s 3420
= 473 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 240
= 17 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
imp 3434 89
imp 3417 3435
imp 3436 89
imp 3437 89
imp 444 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
= 239 2114
imp 3447 89
all 3448
imp 3449 89
+ 2119 127
= 17 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3450 3456
imp 3457 89
imp 3458 89
imp 2111 3459
imp 3460 89
imp 3461 89
imp 444 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 695
imp 3471 89
imp 3472 89
imp 3446 3473
imp 3474 89
imp 3475 89
imp 3409 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3406 3490
imp 3491 89
imp 3401 3492
imp 3493 89
= 473 389
imp 3495 89
all 3496
imp 3497 89
imp 3498 2242
= 3402 240
imp 3500 89
all 3501
imp 3502 89
= 3407 398
* 59 240
= 3505 17
imp 3506 89
imp 573 3507
imp 3508 89
imp 3509 89
imp 3470 3510
imp 3511 89
imp 3512 89
imp 653 3513
imp 3514 89
imp 3515 89
imp 3504 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3503 3530
imp 3531 89
imp 3499 3532
imp 3533 89
+ 398 545
s 3535
+ 3536 1
= 3537 398
imp 3538 89
all 3539
imp 3540 89
imp 3541 191
= 399 3535
imp 3543 89
all 3544
imp 3545 89
+ 427 393
= 428 3547
+ 503 400
= 169 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 469
all 3554
all 3555
+ 400 604
s 3557
* 3558 5
s 3559
= 473 3560
imp 3561 89
all 3562
imp 3563 89
* 1 3560
+ 3565 240
= 17 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3564 3571
imp 3572 89
imp 3573 89
imp 3556 3574
imp 3575 89
imp 3576 89
imp 444 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 537 951
imp 3586 89
imp 3587 89
imp 3585 3588
imp 3589 89
imp 3590 89
imp 3548 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3546 3605
imp 3606 89
imp 3542 3607
imp 3608 89
= 766 59
imp 3609 3610
imp 3534 3611
imp 3494 3612
imp 3393 3613
imp 3362 3614
all 3615
all 3616
all 3617
all 3618
all 3619
all 3620
all 3621
all 3622
* 5 545
s 3624
+ 3625 1
= 3626 455
imp 3627 89
all 3628
imp 3629 89
+ 460 3624
= 127 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
imp 307 3638
imp 2688 3639
all 3640
all 3641
imp 3642 3170
imp 3643 89
imp 3644 89
imp 444 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 3182
all 3654
all 3655
* 5 389
s 3657
+ 3658 1
= 3659 455
imp 3660 89
all 3661
imp 3662 89
+ 460 3657
= 127 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 3663 3669
imp 3670 89
imp 307 3671
imp 3132 3672
all 3673
all 3674
imp 3675 3185
imp 3676 89
imp 3677 89
imp 444 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
* 5 398
s 3687
+ 3688 1
= 3689 455
imp 3690 89
all 3691
imp 3692 89
+ 460 3687
= 127 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3693 3699
imp 3700 89
imp 307 3701
imp 3200 3702
all 3703
all 3704
imp 3705 3204
imp 3706 89
imp 3707 89
imp 444 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
* 1 112
= 5 3717
imp 3718 89
imp 3716 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3686 3724
all 3725
all 3726
all 3727
imp 3705 3230
imp 3729 89
imp 3730 89
imp 444 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3716 104
imp 3739 3740
all 3741
all 3742
all 3743
all 3744
= 3360 398
= 473 545
imp 3747 89
all 3748
imp 3749 89
= 874 389
imp 3751 89
all 3752
imp 3753 89
imp 3754 425
= 3402 393
imp 3756 89
all 3757
imp 3758 89
= 3407 604
imp 3470 579
imp 3761 89
imp 3762 89
imp 921 3763
imp 3764 89
imp 3765 89
imp 3760 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3759 3780
imp 3781 89
imp 3755 3782
imp 3783 89
* 5 604
s 3785
+ 3786 1
= 3787 455
imp 3788 89
all 3789
imp 3790 89
+ 460 3785
= 127 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3791 3797
imp 3798 89
imp 307 3799
imp 3283 3800
all 3801
all 3802
imp 3803 3302
imp 3804 89
imp 3805 89
imp 444 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
+ 240 389
s 3815
+ 3816 1
= 3817 393
imp 3818 89
all 3819
imp 3820 89
= 1699 400
imp 3822 89
all 3823
imp 3824 89
+ 393 127
= 3826 406
imp 3825 3827
= 409 857
imp 3829 89
all 3830
imp 3831 89
imp 3832 414
imp 3833 89
imp 3828 3834
imp 3835 89
= 420 857
imp 3837 89
all 3838
imp 3839 89
imp 3840 425
= 1704 429
imp 1740 579
imp 3843 89
imp 3844 89
imp 502 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3825 3862
imp 3863 89
imp 3841 3864
imp 3865 89
* 1901 616
s 3867
= 7 3868
imp 3869 89
all 3870
imp 3871 89
* 1 3868
+ 3873 5
= 503 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3872 3879
imp 3880 89
imp 3881 2211
imp 3882 89
imp 3883 89
imp 749 3884
imp 3885 89
imp 3886 89
imp 719 3887
imp 3888 89
imp 3889 89
imp 3866 3890
imp 3891 89
imp 3892 89
imp 3836 3893
imp 3894 89
imp 3895 89
all 3896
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
imp 3821 3910
imp 3821 89
imp 3912 2242
imp 3913 89
imp 3911 3914
imp 3915 89
* 2091 604
s 3917
= 169 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 17
= 406 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
+ 750 1
= 3932 389
imp 3933 89
all 3934
imp 3935 89
imp 3936 191
= 3402 398
imp 3938 89
all 3939
imp 3940 89
= 3407 427
= 473 512
imp 3943 89
all 3944
imp 3945 89
+ 517 240
= 17 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3946 3952
imp 3953 89
imp 3954 89
imp 510 3955
imp 3956 89
imp 3957 89
imp 444 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3470 951
imp 3967 89
imp 3968 89
imp 3966 3969
imp 3970 89
imp 3971 89
imp 3942 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3941 3986
imp 3987 89
imp 3937 3988
imp 3989 89
imp 3990 977
imp 3991 89
imp 3992 89
imp 3931 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
* 766 1
= 5 4002
imp 4001 4003
imp 3916 4004
imp 3814 4005
imp 3784 4006
imp 3750 4007
imp 3746 4008
all 4009
all 4010
all 4011
all 4012
all 4013
all 4014
all 4015
all 4016
all 4017
all 4018
all 4019
* 2091 5
s 4021
= 372 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 112
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
= 7 398
imp 4036 89
all 4037
imp 4038 89
* 241 503
s 4040
= 169 4041
imp 4042 89
all 4043
imp 4044 89
* 1 4041
+ 4046 17
= 429 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4045 4052
imp 4053 89
imp 4054 2042
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 824
imp 4063 89
imp 4064 89
imp 336 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4039 4073
all 4074
imp 4075 89
imp 4035 4076
imp 4077 89
imp 4078 89
imp 371 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
= 239 4022
imp 4088 89
all 4089
imp 4090 89
+ 4027 127
= 17 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4091 4097
imp 4098 89
+ 112 427
s 4100
+ 4101 1
= 4102 406
imp 4103 89
all 4104
imp 4105 89
= 399 661
imp 4107 89
all 4108
imp 4109 89
= 405 429
imp 4110 4111
+ 661 1
= 4113 398
imp 4114 89
all 4115
imp 4116 89
imp 4117 414
imp 4118 89
imp 4112 4119
imp 4120 89
+ 662 1
= 4122 398
imp 4123 89
all 4124
imp 4125 89
imp 4126 425
= 428 1076
v n26
= 169 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 469
all 4134
all 4135
v n24
s 4137
* 4138 5
s 4139
= 473 4140
imp 4141 89
all 4142
imp 4143 89
* 1 4140
+ 4145 240
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4144 4151
imp 4152 89
imp 4153 89
imp 4136 4154
imp 4155 89
imp 4156 89
imp 444 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 582
imp 4166 89
imp 4167 89
imp 4128 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4110 4182
imp 4183 89
imp 4127 4184
imp 4185 89
= 473 503
imp 4187 89
all 4188
imp 4189 89
imp 4190 609
+ 503 1
= 4192 240
imp 4193 89
all 4194
imp 4195 89
+ 1145 112
= 4197 398
= 169 4137
imp 4199 89
all 4200
imp 4201 89
imp 4202 469
all 4203
all 4204
s 445
* 4206 5
s 4207
= 239 4208
imp 4209 89
all 4210
imp 4211 89
* 1 4208
+ 4213 127
= 17 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4212 4219
imp 4220 89
imp 4221 89
imp 4205 4222
imp 4223 89
imp 4224 89
imp 444 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 695
imp 4234 89
imp 4235 89
imp 653 4236
imp 4237 89
imp 4238 89
imp 4198 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4196 4253
imp 4254 89
imp 4191 4255
imp 4256 89
* 5 1076
s 4258
+ 4259 1
= 4260 455
imp 4261 89
all 4262
imp 4263 89
+ 460 4258
= 127 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
imp 307 4272
imp 657 4273
all 4274
all 4275
imp 4276 678
imp 4277 89
imp 4278 89
imp 444 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
* 750 1145
s 4288
= 7 4289
imp 4290 89
all 4291
imp 4292 89
* 1 4289
+ 4294 5
= 474 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4293 4300
imp 4301 89
imp 4302 770
imp 4303 89
imp 4304 89
imp 4287 4305
imp 4306 89
imp 4307 89
imp 4257 4308
imp 4309 89
imp 4310 89
imp 4186 4311
imp 4312 89
imp 4313 89
imp 4121 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4106 4331
imp 4106 89
imp 4333 191
imp 4334 89
imp 4332 4335
imp 4336 89
imp 4337 824
imp 4338 89
imp 4339 89
imp 336 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4039 4348
all 4349
imp 4350 89
imp 4099 4351
imp 4352 89
imp 4353 89
imp 371 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
= 473 3322
imp 4363 89
all 4364
imp 4365 89
+ 3327 240
= 17 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 4366 4372
imp 4373 89
= 7 393
imp 4375 89
all 4376
imp 4377 89
imp 4378 2518
all 4379
imp 4380 89
imp 4374 4381
imp 4382 89
imp 4383 89
imp 371 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
= 372 3322
imp 4393 89
all 4394
imp 4395 89
+ 3327 112
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4396 4402
imp 4403 89
imp 4378 2637
all 4405
imp 4406 89
imp 4404 4407
imp 4408 89
imp 4409 89
imp 371 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
= 17 2653
imp 4418 4419
imp 4392 4420
= 239 3288
imp 4422 89
all 4423
imp 4424 89
+ 3293 127
= 17 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 4425 4431
imp 4432 89
= 7 857
imp 4434 89
all 4435
imp 4436 89
+ 112 406
s 4438
+ 4439 1
= 4440 616
imp 4441 89
all 4442
imp 4443 89
= 399 474
imp 4445 89
all 4446
imp 4447 89
= 405 1145
imp 4448 4449
+ 474 1
= 4451 398
imp 4452 89
all 4453
imp 4454 89
imp 4455 414
imp 4456 89
imp 4450 4457
imp 4458 89
+ 475 1
= 4460 398
imp 4461 89
all 4462
imp 4463 89
imp 4464 425
= 428 1068
v n28
= 169 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 469
all 4472
all 4473
s 4129
* 4475 5
s 4476
= 473 4477
imp 4478 89
all 4479
imp 4480 89
* 1 4477
+ 4482 240
= 17 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4481 4488
imp 4489 89
imp 4490 89
imp 4474 4491
imp 4492 89
imp 4493 89
imp 444 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 582
imp 4503 89
imp 4504 89
imp 4466 4505
imp 4506 89
imp 4507 89
all 4508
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
imp 4448 4519
imp 4520 89
imp 4465 4521
imp 4522 89
= 473 661
imp 4524 89
all 4525
imp 4526 89
imp 4527 609
= 4113 240
imp 4529 89
all 4530
imp 4531 89
+ 1076 112
= 4533 398
= 239 4140
imp 4535 89
all 4536
imp 4537 89
+ 4145 127
= 17 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4538 4544
imp 4545 89
imp 4546 89
imp 4136 4547
imp 4548 89
imp 4549 89
imp 444 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 695
imp 4559 89
imp 4560 89
imp 653 4561
imp 4562 89
imp 4563 89
imp 4534 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4532 4578
imp 4579 89
imp 4528 4580
imp 4581 89
* 5 1068
s 4583
+ 4584 1
= 4585 455
imp 4586 89
all 4587
imp 4588 89
+ 460 4583
= 127 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4589 4595
imp 4596 89
imp 307 4597
imp 449 4598
all 4599
all 4600
= 239 477
imp 4602 89
all 4603
imp 4604 89
+ 482 127
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
imp 4613 89
imp 4601 4614
imp 4615 89
imp 4616 89
imp 444 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
* 750 1076
s 4626
= 7 4627
imp 4628 89
all 4629
imp 4630 89
* 1 4627
+ 4632 5
= 445 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4631 4638
imp 4639 89
imp 4640 770
imp 4641 89
imp 4642 89
imp 4625 4643
imp 4644 89
imp 4645 89
imp 4582 4646
imp 4647 89
imp 4648 89
imp 4523 4649
imp 4650 89
imp 4651 89
imp 4459 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4444 4669
imp 4444 89
imp 4671 191
imp 4672 89
imp 4670 4673
imp 4674 89
imp 4675 824
imp 4676 89
imp 4677 89
imp 336 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4437 4686
all 4687
imp 4688 89
imp 4433 4689
imp 4690 89
imp 4691 89
imp 371 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
= 372 3288
imp 4701 89
all 4702
imp 4703 89
+ 3293 112
= 17 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4704 4710
imp 4711 89
* 241 661
s 4713
= 169 4714
imp 4715 89
all 4716
imp 4717 89
* 1 4714
+ 4719 17
= 1145 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4718 4725
imp 4726 89
= 420 240
imp 4728 89
all 4729
imp 4730 89
imp 4731 191
= 880 400
imp 4733 89
all 4734
imp 4735 89
= 885 429
imp 502 954
imp 4738 89
imp 4739 89
imp 4737 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4736 4754
imp 4755 89
imp 4732 4756
imp 4757 89
imp 4758 977
imp 4759 89
imp 4760 89
imp 4727 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 824
imp 4770 89
imp 4771 89
imp 336 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4437 4780
all 4781
imp 4782 89
imp 4712 4783
imp 4784 89
imp 4785 89
imp 371 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 2257
imp 4700 4795
all 4796
= 372 398
imp 4798 89
all 4799
imp 4800 89
+ 112 393
s 4802
+ 4803 1
= 4804 427
imp 4805 89
all 4806
imp 4807 89
= 399 503
imp 4809 89
all 4810
imp 4811 89
= 405 616
imp 4812 4813
= 4192 398
imp 4815 89
all 4816
imp 4817 89
imp 4818 414
imp 4819 89
imp 4814 4820
imp 4821 89
+ 1713 1
= 4823 398
imp 4824 89
all 4825
imp 4826 89
imp 4827 425
= 428 1145
= 473 4208
imp 4830 89
all 4831
imp 4832 89
+ 4213 240
= 17 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
imp 4841 89
imp 4205 4842
imp 4843 89
imp 4844 89
imp 444 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 582
imp 4854 89
imp 4855 89
imp 4829 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4812 4870
imp 4871 89
imp 4828 4872
imp 4873 89
= 473 400
imp 4875 89
all 4876
imp 4877 89
imp 4878 609
= 409 240
imp 4880 89
all 4881
imp 4882 89
+ 429 112
= 4884 398
imp 472 4614
imp 4886 89
imp 4887 89
imp 444 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 695
imp 4897 89
imp 4898 89
imp 653 4899
imp 4900 89
imp 4901 89
imp 4885 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4883 4916
imp 4917 89
imp 4879 4918
imp 4919 89
* 5 1145
s 4921
+ 4922 1
= 4923 455
imp 4924 89
all 4925
imp 4926 89
+ 460 4921
= 127 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4927 4933
imp 4934 89
imp 307 4935
imp 1709 4936
all 4937
all 4938
imp 4939 1729
imp 4940 89
imp 4941 89
imp 444 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
* 750 429
s 4951
= 7 4952
imp 4953 89
all 4954
imp 4955 89
* 1 4952
+ 4957 5
= 661 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 4956 4963
imp 4964 89
imp 4965 2211
imp 4966 89
imp 4967 89
imp 4950 4968
imp 4969 89
imp 4970 89
imp 4920 4971
imp 4972 89
imp 4973 89
imp 4874 4974
imp 4975 89
imp 4976 89
imp 4822 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4808 4994
imp 4808 89
imp 4996 2242
imp 4997 89
imp 4995 4998
imp 4999 89
* 241 400
s 5001
= 169 5002
imp 5003 89
all 5004
imp 5005 89
* 1 5002
+ 5007 17
= 616 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5006 5013
imp 5014 89
imp 5015 1960
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
* 545 240
* 5024 1
= 5 5025
imp 5023 5026
imp 5000 5027
imp 4801 5028
all 5029
all 5030
all 5031
imp 1542 2211
imp 5033 89
imp 5034 89
imp 1527 5035
imp 5036 89
imp 5037 89
imp 1477 5038
imp 5039 89
imp 5040 89
imp 1418 5041
imp 5042 89
imp 5043 89
imp 1353 5044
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
imp 5058 89
all 5059
imp 5060 89
imp 1338 5061
imp 1573 2242
imp 5063 89
imp 5062 5064
imp 5065 89
* 241 616
s 5067
= 169 5068
imp 5069 89
all 5070
imp 5071 89
* 1 5068
+ 5073 17
= 503 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5072 5079
imp 5080 89
+ 626 1
= 5082 240
imp 5083 89
all 5084
imp 5085 89
imp 5086 191
= 880 427
imp 5088 89
all 5089
imp 5090 89
= 885 400
imp 1481 469
all 5093
all 5094
= 473 1502
imp 5096 89
all 5097
imp 5098 89
+ 1507 240
= 17 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5099 5105
imp 5106 89
imp 5107 89
imp 5095 5108
imp 5109 89
imp 5110 89
imp 444 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 954
imp 5120 89
imp 5121 89
imp 5092 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5091 5136
imp 5137 89
imp 5087 5138
imp 5139 89
imp 5140 977
imp 5141 89
imp 5142 89
imp 5081 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
* 389 545
* 5152 1
= 5 5153
imp 5151 5154
imp 5066 5155
imp 2209 5156
all 5157
all 5158
all 5159
+ 112 400
s 5161
+ 5162 1
= 5163 503
imp 5164 89
all 5165
imp 5166 89
= 399 1076
imp 5168 89
all 5169
imp 5170 89
= 405 474
imp 5171 5172
+ 1076 1
= 5174 398
imp 5175 89
all 5176
imp 5177 89
imp 5178 414
imp 5179 89
imp 5173 5180
imp 5181 89
+ 1077 1
= 5183 398
imp 5184 89
all 5185
imp 5186 89
imp 5187 425
= 428 4137
v n29
= 169 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 469
all 5195
all 5196
s 2312
* 5198 5
s 5199
= 473 5200
imp 5201 89
all 5202
imp 5203 89
* 1 5200
+ 5205 240
= 17 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5204 5211
imp 5212 89
imp 5213 89
imp 5197 5214
imp 5215 89
imp 5216 89
imp 444 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 582
imp 5226 89
imp 5227 89
imp 5189 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5171 5242
imp 5243 89
imp 5188 5244
imp 5245 89
= 473 1145
imp 5247 89
all 5248
imp 5249 89
imp 5250 609
= 2296 240
imp 5252 89
all 5253
imp 5254 89
+ 445 112
= 5256 398
= 239 2322
imp 5258 89
all 5259
imp 5260 89
+ 2327 127
= 17 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 5261 5267
imp 5268 89
imp 5269 89
imp 2319 5270
imp 5271 89
imp 5272 89
imp 444 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 695
imp 5282 89
imp 5283 89
imp 653 5284
imp 5285 89
imp 5286 89
imp 5257 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5255 5301
imp 5302 89
imp 5251 5303
imp 5304 89
* 5 4137
s 5306
+ 5307 1
= 5308 455
imp 5309 89
all 5310
imp 5311 89
+ 460 5306
= 127 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5312 5318
imp 5319 89
imp 307 5320
imp 1072 5321
all 5322
all 5323
imp 5324 1442
imp 5325 89
imp 5326 89
imp 444 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
* 750 445
s 5336
= 7 5337
imp 5338 89
all 5339
imp 5340 89
* 1 5337
+ 5342 5
= 1068 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5341 5348
imp 5349 89
imp 5350 770
imp 5351 89
imp 5352 89
imp 5335 5353
imp 5354 89
imp 5355 89
imp 5305 5356
imp 5357 89
imp 5358 89
imp 5246 5359
imp 5360 89
imp 5361 89
imp 5182 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5167 5379
imp 5167 89
imp 5381 191
imp 5382 89
imp 5380 5383
imp 5384 89
imp 5385 824
imp 5386 89
imp 5387 89
imp 336 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 2282 5396
all 5397
imp 5398 89
imp 2278 5399
imp 5400 89
imp 5401 89
imp 371 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
* 241 1145
s 5411
= 169 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 17
= 474 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
= 1061 240
imp 5426 89
all 5427
imp 5428 89
imp 5429 191
= 880 616
imp 5431 89
all 5432
imp 5433 89
= 885 661
imp 1104 954
imp 5436 89
imp 5437 89
imp 5435 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5434 5452
imp 5453 89
imp 5430 5454
imp 5455 89
imp 5456 977
imp 5457 89
imp 5458 89
imp 5425 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 824
imp 5468 89
imp 5469 89
imp 336 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 2282 5478
all 5479
imp 5480 89
imp 2544 5481
imp 5482 89
imp 5483 89
imp 371 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 5026
imp 5410 5493
all 5494
all 5495
imp 5160 5496
imp 4302 2211
imp 5498 89
imp 5499 89
imp 4287 5500
imp 5501 89
imp 5502 89
imp 4257 5503
imp 5504 89
imp 5505 89
imp 4186 5506
imp 5507 89
imp 5508 89
imp 4121 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 4106 5526
imp 4333 2242
imp 5528 89
imp 5527 5529
imp 5530 89
* 398 127
* 5532 1
= 5 5533
imp 4062 5534
imp 5531 5535
imp 2209 5536
all 5537
all 5538
all 5539
+ 112 616
s 5541
+ 5542 1
= 5543 429
imp 5544 89
all 5545
imp 5546 89
= 399 445
imp 5548 89
all 5549
imp 5550 89
= 405 1076
imp 5551 5552
+ 445 1
= 5554 398
imp 5555 89
all 5556
imp 5557 89
imp 5558 414
imp 5559 89
imp 5553 5560
imp 5561 89
+ 4206 1
= 5563 398
imp 5564 89
all 5565
imp 5566 89
imp 5567 425
= 428 1362
v n30
= 169 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 469
all 5575
all 5576
s 4467
* 5578 5
s 5579
= 473 5580
imp 5581 89
all 5582
imp 5583 89
* 1 5580
+ 5585 240
= 17 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5584 5591
imp 5592 89
imp 5593 89
imp 5577 5594
imp 5595 89
imp 5596 89
imp 444 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 582
imp 5606 89
imp 5607 89
imp 5569 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5551 5622
imp 5623 89
imp 5568 5624
imp 5625 89
= 473 474
imp 5627 89
all 5628
imp 5629 89
imp 5630 609
= 4451 240
imp 5632 89
all 5633
imp 5634 89
+ 1068 112
= 5636 398
= 239 4477
imp 5638 89
all 5639
imp 5640 89
+ 4482 127
= 17 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5641 5647
imp 5648 89
imp 5649 89
imp 4474 5650
imp 5651 89
imp 5652 89
imp 444 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 695
imp 5662 89
imp 5663 89
imp 653 5664
imp 5665 89
imp 5666 89
imp 5637 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5635 5681
imp 5682 89
imp 5631 5683
imp 5684 89
* 5 1362
s 5686
+ 5687 1
= 5688 455
imp 5689 89
all 5690
imp 5691 89
+ 460 5686
= 127 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 5692 5698
imp 5699 89
imp 307 5700
imp 4202 5701
all 5702
all 5703
imp 5704 4222
imp 5705 89
imp 5706 89
imp 444 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
* 750 1068
s 5716
= 7 5717
imp 5718 89
all 5719
imp 5720 89
* 1 5717
+ 5722 5
= 4137 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5721 5728
imp 5729 89
imp 5730 770
imp 5731 89
imp 5732 89
imp 5715 5733
imp 5734 89
imp 5735 89
imp 5685 5736
imp 5737 89
imp 5738 89
imp 5626 5739
imp 5740 89
imp 5741 89
imp 5562 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5547 5759
imp 5547 89
imp 5761 191
imp 5762 89
imp 5760 5763
imp 5764 89
imp 5765 824
imp 5766 89
imp 5767 89
imp 336 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 2282 5776
all 5777
imp 5778 89
imp 2278 5779
imp 5780 89
imp 5781 89
imp 371 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
* 241 474
s 5791
= 169 5792
imp 5793 89
all 5794
imp 5795 89
* 1 5792
+ 5797 17
= 1076 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5796 5803
imp 5804 89
= 4823 240
imp 5806 89
all 5807
imp 5808 89
imp 5809 191
= 880 503
imp 5811 89
all 5812
imp 5813 89
= 885 1145
imp 4853 954
imp 5816 89
imp 5817 89
imp 5815 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5814 5832
imp 5833 89
imp 5810 5834
imp 5835 89
imp 5836 977
imp 5837 89
imp 5838 89
imp 5805 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 824
imp 5848 89
imp 5849 89
imp 336 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 2282 5858
all 5859
imp 5860 89
imp 2544 5861
imp 5862 89
imp 5863 89
imp 371 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
* 389 112
* 5873 1
= 5 5874
imp 5872 5875
imp 5790 5876
all 5877
all 5878
imp 5540 5879
all 5880
imp 2472 2211
imp 5882 89
imp 5883 89
imp 2457 5884
imp 5885 89
imp 5886 89
imp 2427 5887
imp 5888 89
imp 5889 89
imp 2368 5890
imp 5891 89
imp 5892 89
imp 2304 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 2289 5910
imp 2503 2242
imp 5912 89
imp 5911 5913
imp 5914 89
imp 2626 2257
imp 5915 5916
imp 2209 5917
all 5918
all 5919
all 5920
+ 112 503
s 5922
+ 5923 1
= 5924 661
imp 5925 89
all 5926
imp 5927 89
= 399 1068
imp 5929 89
all 5930
imp 5931 89
= 405 445
imp 5932 5933
+ 1068 1
= 5935 398
imp 5936 89
all 5937
imp 5938 89
imp 5939 414
imp 5940 89
imp 5934 5941
imp 5942 89
+ 1370 1
= 5944 398
imp 5945 89
all 5946
imp 5947 89
imp 5948 425
= 428 4129
v n31
= 169 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 469
all 5956
all 5957
s 5190
* 5959 5
s 5960
= 473 5961
imp 5962 89
all 5963
imp 5964 89
* 1 5961
+ 5966 240
= 17 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5965 5972
imp 5973 89
imp 5974 89
imp 5958 5975
imp 5976 89
imp 5977 89
imp 444 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 582
imp 5987 89
imp 5988 89
imp 5950 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 5932 6003
imp 6004 89
imp 5949 6005
imp 6006 89
= 473 1076
imp 6008 89
all 6009
imp 6010 89
imp 6011 609
= 5174 240
imp 6013 89
all 6014
imp 6015 89
+ 4137 112
= 6017 398
= 239 5200
imp 6019 89
all 6020
imp 6021 89
+ 5205 127
= 17 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6022 6028
imp 6029 89
imp 6030 89
imp 5197 6031
imp 6032 89
imp 6033 89
imp 444 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 695
imp 6043 89
imp 6044 89
imp 653 6045
imp 6046 89
imp 6047 89
imp 6018 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6016 6062
imp 6063 89
imp 6012 6064
imp 6065 89
* 5 4129
s 6067
+ 6068 1
= 6069 455
imp 6070 89
all 6071
imp 6072 89
+ 460 6067
= 127 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6073 6079
imp 6080 89
imp 307 6081
imp 1366 6082
all 6083
all 6084
imp 6085 2392
imp 6086 89
imp 6087 89
imp 444 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
* 750 4137
s 6097
= 7 6098
imp 6099 89
all 6100
imp 6101 89
* 1 6098
+ 6103 5
= 1362 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6102 6109
imp 6110 89
imp 6111 770
imp 6112 89
imp 6113 89
imp 6096 6114
imp 6115 89
imp 6116 89
imp 6066 6117
imp 6118 89
imp 6119 89
imp 6007 6120
imp 6121 89
imp 6122 89
imp 5943 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 5928 6140
imp 5928 89
imp 6142 191
imp 6143 89
imp 6141 6144
imp 6145 89
imp 6146 824
imp 6147 89
imp 6148 89
imp 336 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 2282 6157
all 6158
imp 6159 89
imp 2278 6160
imp 6161 89
imp 6162 89
imp 371 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
* 241 1076
s 6172
= 169 6173
imp 6174 89
all 6175
imp 6176 89
* 1 6173
+ 6178 17
= 445 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6177 6184
imp 6185 89
= 1355 240
imp 6187 89
all 6188
imp 6189 89
imp 6190 191
= 880 429
imp 6192 89
all 6193
imp 6194 89
= 885 474
imp 1397 954
imp 6197 89
imp 6198 89
imp 6196 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6195 6213
imp 6214 89
imp 6191 6215
imp 6216 89
imp 6217 977
imp 6218 89
imp 6219 89
imp 6186 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 824
imp 6229 89
imp 6230 89
imp 336 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 2282 6239
all 6240
imp 6241 89
imp 2544 6242
imp 6243 89
imp 6244 89
imp 371 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 2654
imp 6171 6254
all 6255
all 6256
imp 5921 6257
all 6258
all 6259
imp 4640 2211
imp 6261 89
imp 6262 89
imp 4625 6263
imp 6264 89
imp 6265 89
imp 4582 6266
imp 6267 89
imp 6268 89
imp 4523 6269
imp 6270 89
imp 6271 89
imp 4459 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 4444 6289
imp 4671 2242
imp 6291 89
imp 6290 6292
imp 6293 89
imp 4727 980
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 2257
imp 6294 6303
imp 2209 6304
all 6305
all 6306
all 6307
+ 112 429
s 6309
+ 6310 1
= 6311 1145
imp 6312 89
all 6313
imp 6314 89
= 399 4137
imp 6316 89
all 6317
imp 6318 89
= 405 1068
imp 6319 6320
+ 4137 1
= 6322 398
imp 6323 89
all 6324
imp 6325 89
imp 6326 414
imp 6327 89
imp 6321 6328
imp 6329 89
+ 4138 1
= 6331 398
imp 6332 89
all 6333
imp 6334 89
imp 6335 425
= 428 2312
v n32
= 169 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 469
all 6343
all 6344
s 5570
* 6346 5
s 6347
= 473 6348
imp 6349 89
all 6350
imp 6351 89
* 1 6348
+ 6353 240
= 17 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6352 6359
imp 6360 89
imp 6361 89
imp 6345 6362
imp 6363 89
imp 6364 89
imp 444 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 582
imp 6374 89
imp 6375 89
imp 6337 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6319 6390
imp 6391 89
imp 6336 6392
imp 6393 89
= 473 445
imp 6395 89
all 6396
imp 6397 89
imp 6398 609
= 5554 240
imp 6400 89
all 6401
imp 6402 89
+ 1362 112
= 6404 398
= 239 5580
imp 6406 89
all 6407
imp 6408 89
+ 5585 127
= 17 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6409 6415
imp 6416 89
imp 6417 89
imp 5577 6418
imp 6419 89
imp 6420 89
imp 444 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 695
imp 6430 89
imp 6431 89
imp 653 6432
imp 6433 89
imp 6434 89
imp 6405 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6403 6449
imp 6450 89
imp 6399 6451
imp 6452 89
* 5 2312
s 6454
+ 6455 1
= 6456 455
imp 6457 89
all 6458
imp 6459 89
+ 460 6454
= 127 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6460 6466
imp 6467 89
imp 307 6468
imp 4133 6469
all 6470
all 6471
imp 6472 4547
imp 6473 89
imp 6474 89
imp 444 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
* 750 1362
s 6484
= 7 6485
imp 6486 89
all 6487
imp 6488 89
* 1 6485
+ 6490 5
= 4129 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6489 6496
imp 6497 89
imp 6498 770
imp 6499 89
imp 6500 89
imp 6483 6501
imp 6502 89
imp 6503 89
imp 6453 6504
imp 6505 89
imp 6506 89
imp 6394 6507
imp 6508 89
imp 6509 89
imp 6330 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6315 6527
imp 6315 89
imp 6529 191
imp 6530 89
imp 6528 6531
imp 6532 89
imp 6533 824
imp 6534 89
imp 6535 89
imp 336 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 2282 6544
all 6545
imp 6546 89
imp 2278 6547
imp 6548 89
imp 6549 89
imp 371 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
* 241 445
s 6559
= 169 6560
imp 6561 89
all 6562
imp 6563 89
* 1 6560
+ 6565 17
= 1068 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6564 6571
imp 6572 89
imp 6573 2618
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 824
imp 6582 89
imp 6583 89
imp 336 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 2282 6592
all 6593
imp 6594 89
imp 2544 6595
imp 6596 89
imp 6597 89
imp 371 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6606 2654
imp 6558 6607
all 6608
all 6609
imp 6308 6610
all 6611
all 6612
all 6613
= 1041 503
imp 6615 89
all 6616
imp 6617 89
imp 890 5321
all 6619
all 6620
imp 6621 1229
imp 6622 89
imp 6623 89
imp 444 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 5350 2211
imp 6633 89
imp 6634 89
imp 6632 6635
imp 6636 89
imp 6637 89
imp 1197 6638
imp 6639 89
imp 6640 89
imp 5246 6641
imp 6642 89
imp 6643 89
imp 5182 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6618 6661
imp 6618 89
imp 6663 2242
imp 6664 89
imp 6662 6665
imp 6666 89
imp 5425 980
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 2257
imp 6667 6676
imp 2209 6677
all 6678
all 6679
all 6680
= 2285 474
imp 6682 89
all 6683
imp 6684 89
= 399 1362
imp 6686 89
all 6687
imp 6688 89
= 405 4137
imp 6689 6690
+ 1362 1
= 6692 398
imp 6693 89
all 6694
imp 6695 89
imp 6696 414
imp 6697 89
imp 6691 6698
imp 6699 89
+ 2320 1
= 6701 398
imp 6702 89
all 6703
imp 6704 89
imp 6705 425
= 428 4467
v n33
= 169 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 469
all 6713
all 6714
s 5951
* 6716 5
s 6717
= 473 6718
imp 6719 89
all 6720
imp 6721 89
* 1 6718
+ 6723 240
= 17 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6722 6729
imp 6730 89
imp 6731 89
imp 6715 6732
imp 6733 89
imp 6734 89
imp 444 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 582
imp 6744 89
imp 6745 89
imp 6707 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6689 6760
imp 6761 89
imp 6706 6762
imp 6763 89
* 5 4467
s 6765
+ 6766 1
= 6767 455
imp 6768 89
all 6769
imp 6770 89
+ 460 6765
= 127 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6771 6777
imp 6778 89
imp 307 6779
imp 1141 6780
all 6781
all 6782
imp 6783 1162
imp 6784 89
imp 6785 89
imp 444 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
* 750 4129
s 6795
= 7 6796
imp 6797 89
all 6798
imp 6799 89
* 1 6796
+ 6801 5
= 2312 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6800 6807
imp 6808 89
imp 6809 770
imp 6810 89
imp 6811 89
imp 6794 6812
imp 6813 89
imp 6814 89
imp 2427 6815
imp 6816 89
imp 6817 89
imp 6764 6818
imp 6819 89
imp 6820 89
imp 6700 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6685 6838
imp 6685 89
imp 6840 191
imp 6841 89
imp 6839 6842
imp 6843 89
imp 6844 824
imp 6845 89
imp 6846 89
imp 336 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 2282 6855
all 6856
imp 6857 89
imp 2278 6858
imp 6859 89
imp 6860 89
imp 371 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
* 241 1068
s 6870
= 169 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 17
= 4137 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
imp 6884 2618
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 824
imp 6893 89
imp 6894 89
imp 336 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 2282 6903
all 6904
imp 6905 89
imp 2544 6906
imp 6907 89
imp 6908 89
imp 371 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 2654
imp 6869 6918
all 6919
all 6920
imp 6681 6921
all 6922
all 6923
all 6924
all 6925
= 1041 429
imp 6927 89
all 6928
imp 6929 89
imp 5730 2211
imp 6931 89
imp 6932 89
imp 1240 6933
imp 6934 89
imp 6935 89
imp 1197 6936
imp 6937 89
imp 6938 89
imp 5626 6939
imp 6940 89
imp 6941 89
imp 5562 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6930 6959
imp 6930 89
imp 6961 2242
imp 6962 89
imp 6960 6963
imp 6964 89
imp 5805 980
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 2257
imp 6965 6974
imp 2209 6975
all 6976
all 6977
all 6978
= 2285 1076
imp 6980 89
all 6981
imp 6982 89
= 399 4129
imp 6984 89
all 6985
imp 6986 89
= 405 1362
imp 6987 6988
+ 4129 1
= 6990 398
imp 6991 89
all 6992
imp 6993 89
imp 6994 414
imp 6995 89
imp 6989 6996
imp 6997 89
+ 4475 1
= 6999 398
imp 7000 89
all 7001
imp 7002 89
imp 7003 425
= 428 5190
v n34
= 169 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 469
all 7011
all 7012
s 6338
* 7014 5
s 7015
= 473 7016
imp 7017 89
all 7018
imp 7019 89
* 1 7016
+ 7021 240
= 17 7022
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7020 7027
imp 7028 89
imp 7029 89
imp 7013 7030
imp 7031 89
imp 7032 89
imp 444 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 582
imp 7042 89
imp 7043 89
imp 7005 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 6987 7058
imp 7059 89
imp 7004 7060
imp 7061 89
* 750 2312
s 7063
= 7 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 5
= 4467 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
imp 7077 770
imp 7078 89
imp 7079 89
imp 2457 7080
imp 7081 89
imp 7082 89
imp 2427 7083
imp 7084 89
imp 7085 89
imp 7062 7086
imp 7087 89
imp 7088 89
imp 6998 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 6983 7106
imp 6983 89
imp 7108 191
imp 7109 89
imp 7107 7110
imp 7111 89
imp 7112 824
imp 7113 89
imp 7114 89
imp 336 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 2282 7123
all 7124
imp 7125 89
imp 2278 7126
imp 7127 89
imp 7128 89
imp 371 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
* 241 4137
s 7138
= 169 7139
imp 7140 89
all 7141
imp 7142 89
* 1 7139
+ 7144 17
= 1362 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7143 7150
imp 7151 89
imp 7152 2618
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 824
imp 7161 89
imp 7162 89
imp 336 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 2282 7171
all 7172
imp 7173 89
imp 2544 7174
imp 7175 89
imp 7176 89
imp 371 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 2654
imp 7137 7186
all 7187
all 7188
imp 6979 7189
all 7190
all 7191
all 7192
all 7193
all 7194
imp 6111 2211
imp 7196 89
imp 7197 89
imp 1240 7198
imp 7199 89
imp 7200 89
imp 1197 7201
imp 7202 89
imp 7203 89
imp 1125 7204
imp 7205 89
imp 7206 89
imp 1060 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 1045 7224
imp 7225 2244
imp 7226 89
imp 6186 980
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 2257
imp 7227 7236
imp 2209 7237
all 7238
all 7239
all 7240
* 750 4467
s 7242
= 7 7243
imp 7244 89
all 7245
imp 7246 89
* 1 7243
+ 7248 5
= 5190 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7247 7254
imp 7255 89
imp 7256 770
imp 7257 89
imp 7258 89
imp 2457 7259
imp 7260 89
imp 7261 89
imp 2427 7262
imp 7263 89
imp 7264 89
imp 2368 7265
imp 7266 89
imp 7267 89
imp 2304 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 2289 7285
imp 7286 2505
imp 7287 89
imp 7288 824
imp 7289 89
imp 7290 89
imp 336 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 2282 7299
all 7300
imp 7301 89
imp 2278 7302
imp 7303 89
imp 7304 89
imp 371 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
* 241 1362
s 7314
= 169 7315
imp 7316 89
all 7317
imp 7318 89
* 1 7315
+ 7320 17
= 4129 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7319 7326
imp 7327 89
imp 7328 2618
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 824
imp 7337 89
imp 7338 89
imp 336 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 2282 7347
all 7348
imp 7349 89
imp 2544 7350
imp 7351 89
imp 7352 89
imp 371 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 2654
imp 7313 7362
all 7363
all 7364
imp 7241 7365
all 7366
all 7367
all 7368
all 7369
all 7370
all 7371
= 4129 1248
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 1246 7377
imp 7378 89
imp 7379 2211
imp 7380 89
imp 7381 89
imp 1240 7382
imp 7383 89
imp 7384 89
imp 1197 7385
imp 7386 89
imp 7387 89
imp 1125 7388
imp 7389 89
imp 7390 89
imp 1060 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 1045 7408
imp 7409 2244
imp 7410 89
= 1068 2001
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 1999 7416
imp 7417 89
imp 7418 980
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 2257
imp 7411 7427
imp 2209 7428
all 7429
all 7430
all 7431
= 5570 2465
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 2463 7437
imp 7438 89
imp 7439 770
imp 7440 89
imp 7441 89
imp 2457 7442
imp 7443 89
imp 7444 89
imp 2427 7445
imp 7446 89
imp 7447 89
imp 2368 7448
imp 7449 89
imp 7450 89
imp 2304 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 2289 7468
imp 7469 2505
imp 7470 89
imp 7471 824
imp 7472 89
imp 7473 89
imp 336 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 2282 7482
all 7483
imp 7484 89
imp 2278 7485
imp 7486 89
imp 7487 89
imp 371 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
= 2312 2552
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 2550 7501
imp 7502 89
imp 7503 2618
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 824
imp 7512 89
imp 7513 89
imp 336 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 2282 7522
all 7523
imp 7524 89
imp 2544 7525
imp 7526 89
imp 7527 89
imp 371 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 2654
imp 7496 7537
all 7538
all 7539
imp 7432 7540
all 7541
all 7542
all 7543
all 7544
all 7545
all 7546
all 7547
hyp
spec 2667 393 7549
spec 7548 398 7550
spec 7372 389 7551
spec 7195 545 7552
spec 6926 240 7553
spec 6614 127 7554
spec 6260 112 7555
spec 5881 17 7556
spec 5497 127 7557
* 5 400
s 7559
+ 7560 1
= 7561 455
imp 7562 89
all 7563
imp 7564 89
+ 460 7559
= 127 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7565 7571
imp 7572 89
imp 307 7573
imp 622 7574
all 7575
all 7576
= 3932 628
imp 7578 89
all 7579
imp 7580 89
+ 633 398
= 17 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 7581 7587
imp 7588 89
imp 7589 89
imp 7577 7590
imp 7591 89
imp 7592 89
imp 444 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
= 5082 393
imp 7602 89
all 7603
imp 7604 89
= 545 0
imp 7605 7606
= 1610 427
imp 7608 89
all 7609
imp 7610 89
= 1633 400
* 59 857
= 7613 17
imp 7614 89
imp 573 7615
imp 7616 89
imp 7617 89
imp 1669 7618
imp 7619 89
imp 7620 89
imp 5119 7621
imp 7622 89
imp 7623 89
imp 7612 7624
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
imp 7611 7638
imp 7639 89
imp 7607 7640
imp 7641 89
+ 398 389
= 7643 857
+ 393 398
= 7645 427
= 239 393
imp 7647 89
all 7648
imp 7649 89
= 1627 857
imp 7651 89
all 7652
imp 7653 89
= 389 0
imp 7654 7655
= 1699 604
imp 7657 89
all 7658
imp 7659 89
= 1704 616
* 59 427
= 7662 17
imp 7663 89
imp 573 7664
imp 7665 89
imp 7666 89
imp 1740 7667
imp 7668 89
imp 7669 89
imp 1658 7670
imp 7671 89
imp 7672 89
imp 7661 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7660 7687
imp 7688 89
imp 7656 7689
imp 7690 89
= 874 1789
imp 7692 89
all 7693
imp 7694 89
+ 1794 393
= 17 7696
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 7695 7701
imp 7702 89
imp 7703 89
imp 1787 7704
imp 7705 89
imp 7706 89
imp 444 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
+ 127 857
s 7716
+ 7717 1
= 7718 604
imp 7719 89
all 7720
imp 7721 89
= 1610 429
imp 7723 89
all 7724
imp 7725 89
= 1615 503
imp 7726 7727
= 1345 393
imp 7729 89
all 7730
imp 7731 89
imp 7732 414
imp 7733 89
imp 7728 7734
imp 7735 89
= 1355 393
imp 7737 89
all 7738
imp 7739 89
imp 7740 425
= 1633 474
imp 1397 1672
imp 7743 89
imp 7744 89
imp 7742 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7726 7759
imp 7760 89
imp 7741 7761
imp 7762 89
* 873 661
s 7764
= 7 7765
imp 7766 89
all 7767
imp 7768 89
* 1 7765
+ 7770 5
= 1145 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7769 7776
imp 7777 89
= 389 768
imp 7779 89
imp 7778 7780
imp 7781 89
imp 7782 89
imp 1527 7783
imp 7784 89
imp 7785 89
imp 1477 7786
imp 7787 89
imp 7788 89
imp 7763 7789
imp 7790 89
imp 7791 89
imp 7736 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7722 7809
imp 7722 89
imp 7811 609
imp 7812 89
imp 7810 7813
imp 7814 89
* 546 616
s 7816
= 169 7817
imp 7818 89
all 7819
imp 7820 89
* 1 7817
+ 7822 17
= 503 7823
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7821 7828
imp 7829 89
= 5082 545
imp 7831 89
all 7832
imp 7833 89
imp 7834 191
= 2098 427
imp 7836 89
all 7837
imp 7838 89
= 2103 400
imp 5119 2156
imp 7841 89
imp 7842 89
imp 7840 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7839 7857
imp 7858 89
imp 7835 7859
imp 7860 89
imp 7861 977
imp 7862 89
imp 7863 89
imp 7830 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
= 17 5153
imp 7872 7873
imp 7815 7874
imp 7715 7875
imp 7691 7876
imp 7650 7877
imp 7646 7878
= 3408 604
= 2560 427
imp 7881 89
all 7882
imp 7883 89
= 398 0
imp 7884 7885
+ 427 1
= 7887 406
imp 7888 89
all 7889
imp 7890 89
+ 400 112
= 7892 503
imp 5095 1516
imp 7894 89
imp 7895 89
imp 444 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
* 59 604
= 7905 17
imp 7906 89
imp 573 7907
imp 7908 89
imp 7909 89
imp 7904 7910
imp 7911 89
imp 7912 89
imp 2594 7913
imp 7914 89
imp 7915 89
imp 7893 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7891 7930
imp 7931 89
imp 7886 7932
imp 7933 89
* 5 503
s 7935
+ 7936 1
= 7937 455
imp 7938 89
all 7939
imp 7940 89
+ 460 7935
= 127 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7941 7947
imp 7948 89
imp 307 7949
imp 2108 7950
all 7951
all 7952
= 1902 2114
imp 7954 89
all 7955
imp 7956 89
+ 2119 857
= 17 7958
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
imp 7957 7963
imp 7964 89
imp 7965 89
imp 7953 7966
imp 7967 89
imp 7968 89
imp 444 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
+ 240 427
s 7978
+ 7979 1
= 7980 406
imp 7981 89
all 7982
imp 7983 89
= 1699 661
imp 7985 89
all 7986
imp 7987 89
= 3826 429
imp 7988 7989
= 4113 857
imp 7991 89
all 7992
imp 7993 89
imp 7994 414
imp 7995 89
imp 7990 7996
imp 7997 89
= 4122 857
imp 7999 89
all 8000
imp 8001 89
imp 8002 425
= 1704 1076
imp 4165 3845
imp 8005 89
imp 8006 89
imp 8004 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 7988 8021
imp 8022 89
imp 8003 8023
imp 8024 89
* 1901 1145
s 8026
= 7 8027
imp 8028 89
all 8029
imp 8030 89
* 1 8027
+ 8032 5
= 474 8033
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 8031 8038
imp 8039 89
imp 8040 2211
imp 8041 89
imp 8042 89
imp 4287 8043
imp 8044 89
imp 8045 89
imp 4257 8046
imp 8047 89
imp 8048 89
imp 8025 8049
imp 8050 89
imp 8051 89
imp 7998 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 7984 8069
imp 7984 89
imp 8071 2242
imp 8072 89
imp 8070 8073
imp 8074 89
* 2091 503
s 8076
= 169 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 17
= 429 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
= 1627 389
imp 8091 89
all 8092
imp 8093 89
imp 8094 191
= 3402 604
imp 8096 89
all 8097
imp 8098 89
= 3407 616
imp 1658 3969
imp 8101 89
imp 8102 89
imp 8100 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8099 8117
imp 8118 89
imp 8095 8119
imp 8120 89
imp 8121 977
imp 8122 89
imp 8123 89
imp 8090 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
* 398 389
* 8133 1
= 5 8134
imp 8132 8135
imp 8075 8136
imp 7977 8137
imp 7934 8138
imp 1697 8139
imp 7880 8140
all 8141
+ 427 857
= 8143 406
+ 546 1
= 8145 427
imp 8146 89
all 8147
imp 8148 89
= 420 604
imp 8150 89
all 8151
imp 8152 89
= 393 0
imp 8153 8154
= 611 400
imp 8156 89
all 8157
imp 8158 89
= 617 429
* 59 406
= 8161 17
imp 8162 89
imp 573 8163
imp 8164 89
imp 8165 89
imp 689 8166
imp 8167 89
imp 8168 89
imp 502 8169
imp 8170 89
imp 8171 89
imp 8160 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8159 8186
imp 8187 89
imp 8155 8188
imp 8189 89
imp 738 3955
imp 8191 89
imp 8192 89
imp 444 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
+ 545 604
s 8202
+ 8203 1
= 8204 400
imp 8205 89
all 8206
imp 8207 89
= 7887 1145
imp 8209 89
all 8210
imp 8211 89
+ 857 127
= 8213 661
imp 8212 8214
= 2296 427
imp 8216 89
all 8217
imp 8218 89
imp 8219 414
imp 8220 89
imp 8215 8221
imp 8222 89
= 2305 427
imp 8224 89
all 8225
imp 8226 89
imp 8227 425
= 7892 445
imp 7904 579
imp 8230 89
imp 8231 89
imp 2347 8232
imp 8233 89
imp 8234 89
imp 8229 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8212 8249
imp 8250 89
imp 8228 8251
imp 8252 89
* 626 474
s 8254
= 7 8255
imp 8256 89
all 8257
imp 8258 89
* 1 8255
+ 8260 5
= 1076 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8259 8266
imp 8267 89
imp 8268 2211
imp 8269 89
imp 8270 89
imp 2457 8271
imp 8272 89
imp 8273 89
imp 2427 8274
imp 8275 89
imp 8276 89
imp 8253 8277
imp 8278 89
imp 8279 89
imp 8223 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8208 8297
imp 8208 89
imp 8299 2242
imp 8300 89
imp 8298 8301
imp 8302 89
= 169 4952
imp 8304 89
all 8305
imp 8306 89
+ 4957 17
= 661 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8307 8313
imp 8314 89
= 2560 398
imp 8316 89
all 8317
imp 8318 89
imp 8319 191
= 399 406
imp 8321 89
all 8322
imp 8323 89
= 428 503
imp 2594 3588
imp 8326 89
imp 8327 89
imp 8325 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8324 8342
imp 8343 89
imp 8320 8344
imp 8345 89
imp 8346 977
imp 8347 89
imp 8348 89
imp 8315 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
* 393 17
* 8358 1
= 5 8359
imp 8357 8360
imp 8303 8361
imp 8201 8362
imp 8190 8363
imp 8149 8364
imp 8144 8365
all 8366
all 8367
+ 604 427
= 8369 400
= 2092 604
imp 8371 89
all 8372
imp 8373 89
= 1061 406
imp 8375 89
all 8376
imp 8377 89
imp 8378 425
= 1131 616
imp 8380 89
all 8381
imp 8382 89
= 1136 661
imp 1173 579
imp 8385 89
imp 8386 89
imp 1104 8387
imp 8388 89
imp 8389 89
imp 8384 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8383 8404
imp 8405 89
imp 8379 8406
imp 8407 89
imp 1216 910
imp 8409 89
imp 8410 89
imp 444 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
+ 389 406
s 8420
+ 8421 1
= 8422 616
imp 8423 89
all 8424
imp 8425 89
= 611 474
imp 8427 89
all 8428
imp 8429 89
+ 427 127
= 8431 1145
imp 8430 8432
= 4451 604
imp 8434 89
all 8435
imp 8436 89
imp 8437 414
imp 8438 89
imp 8433 8439
imp 8440 89
= 4460 604
imp 8442 89
all 8443
imp 8444 89
imp 8445 425
= 617 1068
imp 689 579
imp 8448 89
imp 8449 89
imp 4502 8450
imp 8451 89
imp 8452 89
imp 8447 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8430 8467
imp 8468 89
imp 8446 8469
imp 8470 89
* 1626 1076
s 8472
= 7 8473
imp 8474 89
all 8475
imp 8476 89
* 1 8473
+ 8478 5
= 445 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8477 8484
imp 8485 89
imp 8486 2211
imp 8487 89
imp 8488 89
imp 4625 8489
imp 8490 89
imp 8491 89
imp 4582 8492
imp 8493 89
imp 8494 89
imp 8471 8495
imp 8496 89
imp 8497 89
imp 8441 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8426 8515
imp 8426 89
imp 8517 2242
imp 8518 89
imp 8516 8519
imp 8520 89
= 169 7765
imp 8522 89
all 8523
imp 8524 89
+ 7770 17
= 1145 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8525 8531
imp 8532 89
= 420 393
imp 8534 89
all 8535
imp 8536 89
imp 8537 191
= 1610 400
imp 8539 89
all 8540
imp 8541 89
= 1633 429
imp 1669 951
imp 8544 89
imp 8545 89
imp 502 8546
imp 8547 89
imp 8548 89
imp 8543 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8542 8563
imp 8564 89
imp 8538 8565
imp 8566 89
imp 8567 977
imp 8568 89
imp 8569 89
imp 8533 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 4003
imp 8521 8579
imp 8419 8580
imp 8408 8581
imp 8374 8582
imp 8370 8583
all 8584
all 8585
all 8586
= 3418 616
= 4823 400
imp 8589 89
all 8590
imp 8591 89
imp 8592 425
= 409 503
imp 8594 89
all 8595
imp 8596 89
= 4884 1145
imp 4896 579
imp 8599 89
imp 8600 89
imp 4853 8601
imp 8602 89
imp 8603 89
imp 8598 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8597 8618
imp 8619 89
imp 8593 8620
imp 8621 89
imp 4939 1925
imp 8623 89
imp 8624 89
imp 444 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
+ 240 400
s 8634
+ 8635 1
= 8636 503
imp 8637 89
all 8638
imp 8639 89
= 1699 1076
imp 8641 89
all 8642
imp 8643 89
= 3826 474
imp 8644 8645
= 5174 857
imp 8647 89
all 8648
imp 8649 89
imp 8650 414
imp 8651 89
imp 8646 8652
imp 8653 89
= 5183 857
imp 8655 89
all 8656
imp 8657 89
imp 8658 425
= 1704 4137
imp 5225 3845
imp 8661 89
imp 8662 89
imp 8660 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8644 8677
imp 8678 89
imp 8659 8679
imp 8680 89
* 1901 445
s 8682
= 7 8683
imp 8684 89
all 8685
imp 8686 89
* 1 8683
+ 8688 5
= 1068 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 8687 8694
imp 8695 89
imp 8696 2211
imp 8697 89
imp 8698 89
imp 5335 8699
imp 8700 89
imp 8701 89
imp 5305 8702
imp 8703 89
imp 8704 89
imp 8681 8705
imp 8706 89
imp 8707 89
imp 8654 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8640 8725
imp 8640 89
imp 8727 2242
imp 8728 89
imp 8726 8729
imp 8730 89
* 2091 1145
s 8732
= 169 8733
imp 8734 89
all 8735
imp 8736 89
* 1 8733
+ 8738 17
= 474 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8737 8744
imp 8745 89
= 1061 389
imp 8747 89
all 8748
imp 8749 89
imp 8750 191
= 3402 616
imp 8752 89
all 8753
imp 8754 89
= 3407 661
imp 1104 3969
imp 8757 89
imp 8758 89
imp 8756 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 8755 8773
imp 8774 89
imp 8751 8775
imp 8776 89
imp 8777 977
imp 8778 89
imp 8779 89
imp 8746 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 4003
imp 8731 8789
imp 8633 8790
imp 8622 8791
imp 1129 8792
imp 8588 8793
all 8794
all 8795
all 8796
all 8797
+ 400 240
= 8799 503
= 1355 616
imp 8801 89
all 8802
imp 8803 89
imp 8804 425
= 1052 429
imp 8806 89
all 8807
imp 8808 89
= 1428 474
imp 1453 579
imp 8811 89
imp 8812 89
imp 1397 8813
imp 8814 89
imp 8815 89
imp 8810 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8809 8830
imp 8831 89
imp 8805 8832
imp 8833 89
imp 1500 5108
imp 8835 89
imp 8836 89
imp 444 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
+ 240 616
s 8846
+ 8847 1
= 8848 429
imp 8849 89
all 8850
imp 8851 89
= 1699 445
imp 8853 89
all 8854
imp 8855 89
= 3826 1076
imp 8856 8857
= 5554 857
imp 8859 89
all 8860
imp 8861 89
imp 8862 414
imp 8863 89
imp 8858 8864
imp 8865 89
= 5563 857
imp 8867 89
all 8868
imp 8869 89
imp 8870 425
= 1704 1362
imp 5605 3845
imp 8873 89
imp 8874 89
imp 8872 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8856 8889
imp 8890 89
imp 8871 8891
imp 8892 89
* 1901 1068
s 8894
= 7 8895
imp 8896 89
all 8897
imp 8898 89
* 1 8895
+ 8900 5
= 4137 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 8899 8906
imp 8907 89
imp 8908 2211
imp 8909 89
imp 8910 89
imp 5715 8911
imp 8912 89
imp 8913 89
imp 5685 8914
imp 8915 89
imp 8916 89
imp 8893 8917
imp 8918 89
imp 8919 89
imp 8866 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8852 8937
imp 8852 89
imp 8939 2242
imp 8940 89
imp 8938 8941
imp 8942 89
* 2091 474
s 8944
= 169 8945
imp 8946 89
all 8947
imp 8948 89
* 1 8945
+ 8950 17
= 1076 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8949 8956
imp 8957 89
imp 8958 3993
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 4003
imp 8943 8967
imp 8845 8968
imp 8834 8969
imp 3750 8970
imp 8800 8971
all 8972
all 8973
all 8974
all 8975
all 8976
= 3360 429
= 4122 389
imp 8979 89
all 8980
imp 8981 89
imp 8982 425
= 3402 661
imp 8984 89
all 8985
imp 8986 89
= 3407 1076
imp 4165 3763
imp 8989 89
imp 8990 89
imp 8988 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 8987 9005
imp 9006 89
imp 8983 9007
imp 9008 89
imp 3283 4273
all 9010
all 9011
imp 9012 3302
imp 9013 89
imp 9014 89
imp 444 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
= 3817 661
imp 9024 89
all 9025
imp 9026 89
= 1699 1068
imp 9028 89
all 9029
imp 9030 89
= 3826 445
imp 9031 9032
= 5935 857
imp 9034 89
all 9035
imp 9036 89
imp 9037 414
imp 9038 89
imp 9033 9039
imp 9040 89
= 5944 857
imp 9042 89
all 9043
imp 9044 89
imp 9045 425
= 1704 4129
imp 5986 3845
imp 9048 89
imp 9049 89
imp 9047 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9031 9064
imp 9065 89
imp 9046 9066
imp 9067 89
imp 507 6082
all 9069
all 9070
imp 9071 526
imp 9072 89
imp 9073 89
imp 444 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
* 1901 4137
s 9083
= 7 9084
imp 9085 89
all 9086
imp 9087 89
* 1 9084
+ 9089 5
= 1362 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 9088 9095
imp 9096 89
imp 9097 2211
imp 9098 89
imp 9099 89
imp 9082 9100
imp 9101 89
imp 9102 89
imp 719 9103
imp 9104 89
imp 9105 89
imp 9068 9106
imp 9107 89
imp 9108 89
imp 9041 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9027 9126
imp 9027 89
imp 9128 2242
imp 9129 89
imp 9127 9130
imp 9131 89
* 2091 1076
s 9133
= 169 9134
imp 9135 89
all 9136
imp 9137 89
* 1 9134
+ 9139 17
= 445 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9138 9145
imp 9146 89
imp 9147 3993
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 4003
imp 9132 9156
imp 9023 9157
imp 9009 9158
imp 3750 9159
imp 8978 9160
all 9161
all 9162
all 9163
all 9164
all 9165
all 9166
= 3360 661
= 2305 389
imp 9169 89
all 9170
imp 9171 89
imp 9172 425
= 3402 1145
imp 9174 89
all 9175
imp 9176 89
= 3407 445
imp 2347 3763
imp 9179 89
imp 9180 89
imp 9178 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
imp 9177 9195
imp 9196 89
imp 9173 9197
imp 9198 89
= 3817 1145
imp 9200 89
all 9201
imp 9202 89
= 1699 4137
imp 9204 89
all 9205
imp 9206 89
= 3826 1068
imp 9207 9208
= 6322 857
imp 9210 89
all 9211
imp 9212 89
imp 9213 414
imp 9214 89
imp 9209 9215
imp 9216 89
= 6331 857
imp 9218 89
all 9219
imp 9220 89
imp 9221 425
= 1704 2312
imp 6373 3845
imp 9224 89
imp 9225 89
imp 9223 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9207 9240
imp 9241 89
imp 9222 9242
imp 9243 89
* 1901 1362
s 9245
= 7 9246
imp 9247 89
all 9248
imp 9249 89
* 1 9246
+ 9251 5
= 4129 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9250 9257
imp 9258 89
imp 9259 2211
imp 9260 89
imp 9261 89
imp 749 9262
imp 9263 89
imp 9264 89
imp 719 9265
imp 9266 89
imp 9267 89
imp 9244 9268
imp 9269 89
imp 9270 89
imp 9217 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9203 9288
imp 9203 89
imp 9290 2242
imp 9291 89
imp 9289 9292
imp 9293 89
* 2091 445
s 9295
= 169 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 17
= 1068 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
imp 9309 3993
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 4003
imp 9294 9318
imp 3814 9319
imp 9199 9320
imp 3750 9321
imp 9168 9322
all 9323
all 9324
all 9325
all 9326
all 9327
all 9328
all 9329
* 1901 4129
s 9331
= 7 9332
imp 9333 89
all 9334
imp 9335 89
* 1 9332
+ 9337 5
= 2312 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 9336 9343
imp 9344 89
imp 9345 2211
imp 9346 89
imp 9347 89
imp 749 9348
imp 9349 89
imp 9350 89
imp 719 9351
imp 9352 89
imp 9353 89
imp 3866 9354
imp 9355 89
imp 9356 89
imp 3836 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 3821 9374
imp 9375 3914
imp 9376 89
* 2091 1068
s 9378
= 169 9379
imp 9380 89
all 9381
imp 9382 89
* 1 9379
+ 9384 17
= 4137 9385
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
imp 9383 9390
imp 9391 89
imp 9392 3993
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 4003
imp 9377 9401
imp 3814 9402
imp 3784 9403
imp 3750 9404
imp 3746 9405
all 9406
all 9407
all 9408
all 9409
all 9410
all 9411
all 9412
all 9413
= 4467 3874
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
imp 3872 9419
imp 9420 89
imp 9421 2211
imp 9422 89
imp 9423 89
imp 749 9424
imp 9425 89
imp 9426 89
imp 719 9427
imp 9428 89
imp 9429 89
imp 3866 9430
imp 9431 89
imp 9432 89
imp 3836 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 3821 9450
imp 9451 3914
imp 9452 89
= 1362 3924
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 3922 9458
imp 9459 89
imp 9460 3993
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 4003
imp 9453 9469
imp 3814 9470
imp 3784 9471
imp 3750 9472
imp 3746 9473
all 9474
all 9475
all 9476
all 9477
all 9478
all 9479
all 9480
all 9481
all 9482
spec 4019 604 7549
spec 9483 427 9484
spec 9414 857 9485
spec 9330 393 9486
spec 9167 398 9487
spec 8977 389 9488
spec 8798 17 9489
spec 8587 545 9490
spec 8368 240 9491
spec 8142 5 9492
spec 7879 1 9493
mp 7644 9494 7549
mp 4801 9495 7549
mp 7642 9496 7549
mp 7601 9497 7549
mp 5000 9498 7549
mp 5023 9499 7549
intro 9500
intro 9501
intro 9502
gen 9503
gen 9504
gen 9505
mp 5032 7558 9506
spec 4797 5 9507
spec 4421 1 9508
mp 4362 9509 7549
mp 4087 9510 7549
intro 9511
intro 9512
intro 9513
intro 9514
intro 9515
gen 9516
gen 9517
gen 9518
gen 9519
gen 9520
gen 9521
gen 9522
gen 9523
gen 9524
gen 9525
intro 9526
mp 3911 7549 7549
intro 9528
intro 9529
mp 3915 7549 9530
intro 9531
dne 9532
mp 3821 9533 7549
* 2652 5
= 17 9535
* 2255 17
= 112 9537
* 5024 112
= 127 9539
* 5152 127
= 240 9541
* 8133 240
= 545 9543
* 1626 429
s 9545
= 169 9546
imp 9547 89
all 9548
imp 9549 89
* 1 9546
+ 9551 17
= 661 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9550 9557
imp 9558 89
= 2560 604
imp 9560 89
all 9561
imp 9562 89
imp 9563 191
= 611 406
imp 9565 89
all 9566
imp 9567 89
= 617 503
imp 689 951
imp 9570 89
imp 9571 89
imp 2594 9572
imp 9573 89
imp 9574 89
imp 9569 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9568 9589
imp 9590 89
imp 9564 9591
imp 9592 89
= 389 59
imp 9594 89
imp 9593 9595
imp 9596 89
imp 9597 89
imp 9559 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
* 393 398
* 9606 545
= 389 9607
* 857 393
* 9609 389
= 398 9610
= 393 1
* 2255 112
* 9613 17
* 5024 127
* 9615 112
= 9616 1
* 857 1
* 9618 112
* 9619 17
* 427 5
* 9621 127
* 9622 112
= 9623 1
* 9609 59
* 427 857
* 9626 1
* 9626 398
= 9627 9628
= 1 69
= 1 398
refl 389
law 9632
subst 9631 389 59 7549 9633
refl 59
law 9635
subst 9630 59 389 9634 9636
refl 9610
law 9638
subst 9629 389 59 9637 9639
* 9621 1
* 9641 112
* 9626 69
= 9642 9643
= 1 127
= 1627 1715
imp 9646 89
all 9647
imp 9648 89
+ 1720 604
= 17 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9649 9655
imp 9656 89
imp 9657 89
imp 4939 9658
imp 9659 89
imp 9660 89
imp 444 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
= 8145 1715
imp 9670 89
all 9671
imp 9672 89
+ 1720 545
= 17 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9673 9679
imp 9680 89
imp 9681 89
imp 4939 9682
imp 9683 89
imp 9684 89
imp 444 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
= 2092 1502
imp 9694 89
all 9695
imp 9696 89
+ 1507 389
= 17 9698
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 9697 9703
imp 9704 89
imp 9705 89
imp 1500 9706
imp 9707 89
imp 9708 89
imp 444 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
= 372 1502
imp 9718 89
all 9719
imp 9720 89
+ 1507 112
= 17 9722
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9721 9727
imp 9728 89
imp 9729 89
imp 1500 9730
imp 9731 89
imp 9732 89
imp 444 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
= 127 1
imp 9741 9742
imp 9717 9743
= 372 664
imp 9745 89
all 9746
imp 9747 89
+ 669 112
= 17 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9748 9754
imp 9755 89
imp 9756 89
imp 4276 9757
imp 9758 89
imp 9759 89
imp 444 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 104
imp 4287 9769
all 9770
imp 3200 2443
all 9772
all 9773
imp 9774 3230
imp 9775 89
imp 9776 89
imp 444 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9774 3204
imp 9786 89
imp 9787 89
imp 444 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9796 104
imp 9785 9797
all 9798
all 9799
spec 3744 400 7549
spec 9800 406 9801
spec 9771 112 9802
spec 9744 393 9803
mp 9693 9804 7549
mp 9669 9805 7549
refl 112
law 9807
subst 9645 112 393 9806 9808
* 9621 857
* 9810 1
= 9811 9643
= 1 112
= 372 9546
imp 9814 89
all 9815
imp 9816 89
+ 9551 112
= 661 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
* 2112 661
s 9826
= 239 9827
imp 9828 89
all 9829
imp 9830 89
* 1 9827
+ 9832 127
= 1145 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9831 9838
imp 9839 89
= 7 9827
imp 9841 89
all 9842
imp 9843 89
+ 9832 5
= 1145 9845
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
imp 9844 9850
imp 9851 89
= 112 1
imp 9852 9853
imp 9840 9854
* 419 1145
s 9856
= 169 9857
imp 9858 89
all 9859
imp 9860 89
* 1 9857
+ 9862 17
= 474 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9861 9868
imp 9869 89
= 7 9857
imp 9871 89
all 9872
imp 9873 89
+ 9862 5
= 474 9875
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 9874 9880
imp 9881 89
imp 9882 104
imp 9870 9883
all 9884
* 261 474
s 9886
= 169 9887
imp 9888 89
all 9889
imp 9890 89
* 1 9887
+ 9892 17
= 1076 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9891 9898
imp 9899 89
= 7 9887
imp 9901 89
all 9902
imp 9903 89
+ 9892 5
= 1076 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9904 9910
imp 9911 89
imp 9912 104
imp 9900 9913
all 9914
all 9915
= 445 329
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 327 9921
imp 9922 89
= 445 341
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 340 9928
imp 9929 89
imp 9930 104
imp 9923 9931
all 9932
all 9933
all 9934
spec 354 429 7549
spec 9935 503 9936
spec 9916 427 9937
spec 9885 17 9938
spec 9855 5 9939
mp 9825 9940 7549
mp 9559 9941 7549
refl 17
law 9943
subst 9813 17 5 9942 9944
* 9810 17
= 9946 1
* 393 857
* 5 9948
* 1 9949
= 1 9643
= 9643 1
* 9948 64
* 857 427
* 5 17
* 9954 9955
= 9956 1
* 5 857
* 1 9958
* 393 9959
* 17 427
* 5 9961
* 857 9962
= 9963 1
* 393 9958
* 1 9965
* 857 9961
* 5 9967
= 9968 59
= 9967 1
* 5 393
* 9971 857
* 17 857
* 9973 1
* 17 9618
= 9974 9975
* 148 1
* 112 59
= 9977 9978
all 9979
spec 86 5 7549
spec 9980 393 9981
spec 9976 857 9982
* 393 5
* 9984 857
* 857 17
* 9986 427
* 1 427
= 9987 9988
* 1 857
= 9618 9990
spec 66 393 7549
spec 9991 5 9992
refl 9985
law 9994
subst 9989 9984 9971 9993 9995
= 1 9987
* 9986 1
* 857 70
= 9998 9999
* 427 59
= 9641 10001
all 10002
spec 86 393 7549
spec 10003 5 10004
spec 10000 857 10005
subst 9997 9985 9965 10006 9995
subst 9970 9985 9972 9996 10007
subst 9970 9972 9949 9983 10008
refl 9966
law 10010
subst 9969 9965 9949 10009 10011
* 1 393
* 10013 9958
* 9958 1
* 5 9618
= 10015 10016
spec 86 1 7549
spec 85 393 10018
spec 10017 9958 10019
* 393 1
* 10021 9958
* 857 5
* 10023 9961
* 1 9961
= 10024 10025
spec 9991 1 9992
refl 10022
law 10028
subst 10026 10021 10013 10027 10029
= 1 10024
* 10023 1
* 857 59
= 10032 10033
spec 10003 1 10004
spec 10034 9958 10035
subst 10031 10022 9960 10036 10029
subst 9964 10022 10014 10030 10037
subst 9964 10014 9966 10020 10038
subst 9964 9966 9950 10012 10039
* 857 64
* 393 10041
* 427 9955
* 857 10043
= 10044 9618
= 10043 1
* 1 10023
* 427 17
* 5 10048
= 10049 59
* 427 1
= 10051 9988
spec 66 857 7549
spec 10052 5 10053
refl 10047
law 10055
subst 10050 10023 9958 10054 10056
* 9990 5
* 5 427
* 10059 1
* 5 10051
= 10060 10061
spec 85 857 10018
spec 10062 5 10063
* 9618 5
* 9621 17
* 1 17
= 10066 10067
spec 10052 1 10053
refl 10065
law 10070
subst 10068 9618 9990 10069 10071
= 1 10066
* 604 5
* 10074 1
* 604 59
= 10075 10076
all 10077
spec 86 857 7549
spec 10078 1 10079
spec 10002 5 10080
subst 10073 10065 10041 10081 10071
subst 10046 10065 10058 10072 10082
subst 10046 10058 10047 10064 10083
subst 10046 10047 9959 10057 10084
refl 10042
law 10086
subst 10045 10041 9959 10085 10087
* 9954 1
* 857 10051
= 10089 10090
spec 10003 857 10004
spec 10091 64 10092
subst 9957 10042 9960 10088 10093
subst 9957 9960 9950 10040 10094
* 9948 59
* 9954 69
= 10097 10089
= 70 10067
spec 66 5 7549
spec 10099 1 10100
refl 10096
law 10102
subst 10098 59 64 10101 10103
* 1 69
= 9643 10105
spec 10052 393 10053
refl 9625
law 10108
subst 10106 9609 9948 10107 10109
subst 9952 10096 9953 10104 10110
subst 9952 9953 9950 10095 10111
subst 9951 9625 9950 10112 10109
* 1 9948
* 10114 5
* 5 9954
* 10116 17
= 10117 1
* 9948 5
* 1 10119
* 9954 17
* 5 10121
= 10122 59
= 10121 1
* 393 10023
* 857 10048
= 10126 9618
refl 10125
law 10128
subst 10127 10023 9958 10054 10129
spec 10091 5 10092
subst 10124 10125 9965 10130 10131
subst 10124 9965 9949 10009 10132
refl 10120
law 10134
subst 10123 10119 9949 10133 10135
* 10116 1
* 5 10089
= 10137 10138
spec 85 9948 10018
spec 10139 5 10140
subst 10118 10120 9950 10136 10141
= 9946 10067
* 9618 393
= 9810 1
* 9990 393
* 10059 857
= 10147 1
* 1 9609
* 5 9626
= 10150 59
refl 10149
law 10152
subst 10151 9609 9948 10107 10153
spec 10062 393 10063
subst 10148 10149 10114 10154 10155
= 9810 9990
refl 10144
law 10158
subst 10157 9618 9990 10069 10159
subst 10145 10146 10114 10156 10160
* 10144 5
refl 10162
law 10163
subst 10143 10144 10114 10161 10164
subst 9947 10115 9950 10142 10165
subst 9947 9950 9625 10113 10166
subst 9812 5 17 9945 10167
subst 9644 393 112 9809 10168
subst 9624 9625 9610 9640 10169
* 1 127
* 10171 112
= 10172 9623
= 1 5024
+ 604 400
+ 10175 1
= 10176 503
imp 10177 89
all 10178
s 10175
+ 10180 1
= 10181 503
imp 10182 89
all 10183
imp 10184 89
= 10176 10180
imp 10186 89
all 10187
imp 10188 89
+ 406 616
+ 10190 1
s 10190
= 10191 10192
imp 10193 89
all 10194
imp 10195 89
+ 10192 1
= 10197 5
imp 10198 89
all 10199
imp 10200 89
= 10191 5
imp 10202 89
all 10203
imp 10204 89
imp 10201 10205
imp 10196 10206
+ 400 503
+ 10208 1
= 10209 17
imp 10210 89
all 10211
imp 10212 89
= 10209 5
imp 10214 89
all 10215
imp 10216 89
imp 108 10217
imp 10213 10218
all 10219
+ 427 406
s 10221
spec 125 10221 7549
spec 10220 10222 10223
spec 10207 616 10224
spec 102 10221 7549
mp 10189 10225 10226
mp 10185 10227 7549
= 5024 9621
= 389 409
= 406 611
+ 406 5
s 10232
+ 10233 1
= 10234 406
imp 10235 89
all 10236
imp 10237 89
imp 10238 2242
= 1131 10232
imp 10240 89
all 10241
imp 10242 89
+ 503 127
= 1136 10244
+ 1076 393
= 169 10246
imp 10247 89
all 10248
imp 10249 89
imp 10250 469
all 10251
all 10252
+ 1145 389
s 10254
* 10255 5
s 10256
= 473 10257
imp 10258 89
all 10259
imp 10260 89
* 1 10257
+ 10262 240
= 17 10263
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10261 10268
imp 10269 89
imp 10270 89
imp 10253 10271
imp 10272 89
imp 10273 89
imp 444 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 1173 3510
imp 10283 89
imp 10284 89
imp 10282 10285
imp 10286 89
imp 10287 89
imp 10245 10288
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
imp 10299 89
all 10300
imp 10301 89
imp 10243 10302
imp 10303 89
imp 10239 10304
imp 10305 89
= 427 0
imp 8804 10307
* 59 616
= 10309 17
imp 10310 89
imp 573 10311
imp 10312 89
imp 10313 89
imp 1453 10314
imp 10315 89
imp 10316 89
imp 1397 10317
imp 10318 89
imp 10319 89
imp 8810 10320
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
imp 8809 10334
imp 10335 89
imp 10308 10336
imp 10337 89
+ 616 5
s 10339
+ 10340 1
= 10341 616
imp 10342 89
all 10343
imp 10344 89
= 240 0
imp 10345 10346
= 1052 10339
imp 10348 89
all 10349
imp 10350 89
+ 661 127
= 1428 10352
+ 1068 393
= 169 10354
imp 10355 89
all 10356
imp 10357 89
imp 10358 469
all 10359
all 10360
+ 1076 389
s 10362
* 10363 5
s 10364
= 473 10365
imp 10366 89
all 10367
imp 10368 89
* 1 10365
+ 10370 240
= 17 10371
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
imp 10369 10376
imp 10377 89
imp 10378 89
imp 10361 10379
imp 10380 89
imp 10381 89
imp 444 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
* 59 393
= 10391 17
imp 10392 89
imp 573 10393
imp 10394 89
imp 10395 89
imp 1453 10396
imp 10397 89
imp 10398 89
imp 10390 10399
imp 10400 89
imp 10401 89
imp 10353 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10351 10416
imp 10417 89
imp 10347 10418
imp 10419 89
= 1355 406
imp 10421 89
all 10422
imp 10423 89
imp 10424 7606
= 1131 429
imp 10426 89
all 10427
imp 10428 89
= 1136 474
imp 1173 7618
imp 10431 89
imp 10432 89
imp 1397 10433
imp 10434 89
imp 10435 89
imp 10430 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10429 10450
imp 10451 89
imp 10425 10452
imp 10453 89
+ 604 409
= 10455 503
+ 406 10339
= 10457 429
= 4122 400
imp 10459 89
all 10460
imp 10461 89
imp 10462 7655
= 409 661
imp 10464 89
all 10465
imp 10466 89
= 4884 1076
imp 4896 7667
imp 10469 89
imp 10470 89
imp 4165 10471
imp 10472 89
imp 10473 89
imp 10468 10474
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
imp 10467 10488
imp 10489 89
imp 10463 10490
imp 10491 89
+ 503 17
s 10493
+ 10494 1
= 10495 503
imp 10496 89
all 10497
imp 10498 89
imp 10499 7606
= 4192 10493
imp 10501 89
all 10502
imp 10503 89
+ 1145 240
= 4197 10505
+ 4137 857
= 169 10507
imp 10508 89
all 10509
imp 10510 89
imp 10511 469
all 10512
all 10513
+ 445 398
s 10515
* 10516 5
s 10517
= 473 10518
imp 10519 89
all 10520
imp 10521 89
* 1 10518
+ 10523 240
= 17 10524
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 10522 10529
imp 10530 89
imp 10531 89
imp 10514 10532
imp 10533 89
imp 10534 89
imp 444 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 4233 7618
imp 10544 89
imp 10545 89
imp 10543 10546
imp 10547 89
imp 10548 89
imp 10506 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10504 10563
imp 10564 89
imp 10500 10565
imp 10566 89
= 4122 503
imp 10568 89
all 10569
imp 10570 89
= 604 0
imp 10571 10572
= 4192 661
imp 10574 89
all 10575
imp 10576 89
= 4197 1076
* 59 503
= 10579 17
imp 10580 89
imp 573 10581
imp 10582 89
imp 10583 89
imp 4233 10584
imp 10585 89
imp 10586 89
imp 4165 10587
imp 10588 89
imp 10589 89
imp 10578 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10577 10604
imp 10605 89
imp 10573 10606
imp 10607 89
+ 400 17
s 10609
+ 10610 1
= 10611 400
imp 10612 89
all 10613
imp 10614 89
imp 10615 191
= 409 10609
imp 10617 89
all 10618
imp 10619 89
+ 429 240
= 4884 10621
+ 445 857
= 169 10623
imp 10624 89
all 10625
imp 10626 89
imp 10627 469
all 10628
all 10629
+ 474 398
s 10631
* 10632 5
s 10633
= 473 10634
imp 10635 89
all 10636
imp 10637 89
* 1 10634
+ 10639 240
= 17 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10638 10645
imp 10646 89
imp 10647 89
imp 10630 10648
imp 10649 89
imp 10650 89
imp 444 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 4896 951
imp 10660 89
imp 10661 89
imp 10659 10662
imp 10663 89
imp 10664 89
imp 10622 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10620 10679
imp 10680 89
imp 10616 10681
imp 10682 89
* 604 1
= 5152 10684
imp 10683 10685
imp 10608 10686
imp 10567 10687
imp 10492 10688
imp 10458 10689
+ 400 10493
= 10691 661
= 2305 616
imp 10693 89
all 10694
imp 10695 89
imp 10696 7885
= 1052 1145
imp 10698 89
all 10699
imp 10700 89
= 1428 445
imp 1453 7910
imp 10703 89
imp 10704 89
imp 2347 10705
imp 10706 89
imp 10707 89
imp 10702 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10701 10722
imp 10723 89
imp 10697 10724
imp 10725 89
s 4884
+ 10727 1
= 10728 429
imp 10729 89
all 10730
imp 10731 89
imp 10732 7655
= 1345 4884
imp 10734 89
all 10735
imp 10736 89
+ 474 545
= 2378 10738
+ 1362 427
= 169 10740
imp 10741 89
all 10742
imp 10743 89
imp 10744 469
all 10745
all 10746
s 10354
* 10748 5
s 10749
= 473 10750
imp 10751 89
all 10752
imp 10753 89
* 1 10750
+ 10755 240
= 17 10756
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 10754 10761
imp 10762 89
imp 10763 89
imp 10747 10764
imp 10765 89
imp 10766 89
imp 444 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 2403 7667
imp 10776 89
imp 10777 89
imp 10775 10778
imp 10779 89
imp 10780 89
imp 10739 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10737 10795
imp 10796 89
imp 10733 10797
imp 10798 89
= 2305 429
imp 10800 89
all 10801
imp 10802 89
imp 10803 2242
= 1345 1145
imp 10805 89
all 10806
imp 10807 89
= 2378 445
imp 2403 3510
imp 10810 89
imp 10811 89
imp 2347 10812
imp 10813 89
imp 10814 89
imp 10809 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 10808 10829
imp 10830 89
imp 10804 10831
imp 10832 89
s 617
+ 10834 1
= 10835 616
imp 10836 89
all 10837
imp 10838 89
imp 10839 191
= 1052 617
imp 10841 89
all 10842
imp 10843 89
+ 661 545
= 1428 10845
+ 1068 427
= 169 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 469
all 10852
all 10853
s 10246
* 10855 5
s 10856
= 473 10857
imp 10858 89
all 10859
imp 10860 89
* 1 10857
+ 10862 240
= 17 10863
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10861 10868
imp 10869 89
imp 10870 89
imp 10854 10871
imp 10872 89
imp 10873 89
imp 444 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 1453 951
imp 10883 89
imp 10884 89
imp 10882 10885
imp 10886 89
imp 10887 89
imp 10846 10888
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
imp 10899 89
all 10900
imp 10901 89
imp 10844 10902
imp 10903 89
imp 10840 10904
imp 10905 89
= 8133 59
imp 10906 10907
imp 10833 10908
imp 10799 10909
imp 10726 10910
imp 10692 10911
all 10912
+ 616 4884
= 10914 1145
= 4460 503
imp 10916 89
all 10917
imp 10918 89
imp 10919 8154
= 4192 474
imp 10921 89
all 10922
imp 10923 89
= 4197 1068
imp 4233 8166
imp 10926 89
imp 10927 89
imp 4502 10928
imp 10929 89
imp 10930 89
imp 10925 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10924 10945
imp 10946 89
imp 10920 10947
imp 10948 89
s 10352
+ 10950 1
= 10951 661
imp 10952 89
all 10953
imp 10954 89
imp 10955 609
= 4113 10352
imp 10957 89
all 10958
imp 10959 89
= 4533 10362
+ 4129 604
= 169 10962
imp 10963 89
all 10964
imp 10965 89
imp 10966 469
all 10967
all 10968
s 10507
* 10970 5
s 10971
= 473 10972
imp 10973 89
all 10974
imp 10975 89
* 1 10972
+ 10977 240
= 17 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10976 10983
imp 10984 89
imp 10985 89
imp 10969 10986
imp 10987 89
imp 10988 89
imp 444 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 4561
imp 10998 89
imp 10999 89
imp 10961 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 10960 11014
imp 11015 89
imp 10956 11016
imp 11017 89
= 4460 661
imp 11019 89
all 11020
imp 11021 89
imp 11022 2242
= 4113 474
imp 11024 89
all 11025
imp 11026 89
= 4533 1068
imp 4558 3510
imp 11029 89
imp 11030 89
imp 4502 11031
imp 11032 89
imp 11033 89
imp 11028 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11027 11048
imp 11049 89
imp 11023 11050
imp 11051 89
s 10244
+ 11053 1
= 11054 503
imp 11055 89
all 11056
imp 11057 89
imp 11058 191
= 4192 10244
imp 11060 89
all 11061
imp 11062 89
= 4197 10254
+ 4137 604
= 169 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 469
all 11070
all 11071
s 10623
* 11073 5
s 11074
= 473 11075
imp 11076 89
all 11077
imp 11078 89
* 1 11075
+ 11080 240
= 17 11081
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 11079 11086
imp 11087 89
imp 11088 89
imp 11072 11089
imp 11090 89
imp 11091 89
imp 444 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 4233 951
imp 11101 89
imp 11102 89
imp 11100 11103
imp 11104 89
imp 11105 89
imp 11064 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11063 11120
imp 11121 89
imp 11059 11122
imp 11123 89
= 8358 59
imp 11124 11125
imp 11052 11126
imp 11018 11127
imp 10949 11128
imp 10915 11129
all 11130
all 11131
+ 503 10352
= 11133 474
= 5183 429
imp 11135 89
all 11136
imp 11137 89
imp 11138 425
= 1345 1076
imp 11140 89
all 11141
imp 11142 89
= 2378 4137
imp 2403 579
imp 11145 89
imp 11146 89
imp 5225 11147
imp 11148 89
imp 11149 89
imp 11144 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11143 11164
imp 11165 89
imp 11139 11166
imp 11167 89
s 10505
+ 11169 1
= 11170 1145
imp 11171 89
all 11172
imp 11173 89
imp 11174 609
= 2296 10505
imp 11176 89
all 11177
imp 11178 89
= 5256 10515
+ 2312 406
= 169 11181
imp 11182 89
all 11183
imp 11184 89
imp 11185 469
all 11186
all 11187
s 10740
* 11189 5
s 11190
= 473 11191
imp 11192 89
all 11193
imp 11194 89
* 1 11191
+ 11196 240
= 17 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 11195 11202
imp 11203 89
imp 11204 89
imp 11188 11205
imp 11206 89
imp 11207 89
imp 444 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 5284
imp 11217 89
imp 11218 89
imp 11180 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 11179 11233
imp 11234 89
imp 11175 11235
imp 11236 89
= 5183 1145
imp 11238 89
all 11239
imp 11240 89
imp 11241 2242
= 2296 1076
imp 11243 89
all 11244
imp 11245 89
= 5256 4137
imp 5281 3510
imp 11248 89
imp 11249 89
imp 5225 11250
imp 11251 89
imp 11252 89
imp 11247 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11246 11267
imp 11268 89
imp 11242 11269
imp 11270 89
s 10621
+ 11272 1
= 11273 429
imp 11274 89
all 11275
imp 11276 89
imp 11277 191
= 1345 10621
imp 11279 89
all 11280
imp 11281 89
= 2378 10631
+ 1362 406
= 169 11284
imp 11285 89
all 11286
imp 11287 89
imp 11288 469
all 11289
all 11290
s 10847
* 11292 5
s 11293
= 473 11294
imp 11295 89
all 11296
imp 11297 89
* 1 11294
+ 11299 240
= 17 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11298 11305
imp 11306 89
imp 11307 89
imp 11291 11308
imp 11309 89
imp 11310 89
imp 444 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 2403 951
imp 11320 89
imp 11321 89
imp 11319 11322
imp 11323 89
imp 11324 89
imp 11283 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11282 11339
imp 11340 89
imp 11278 11341
imp 11342 89
imp 11343 3610
imp 11271 11344
imp 11237 11345
imp 11168 11346
imp 11134 11347
all 11348
all 11349
all 11350
+ 429 10505
= 11352 127
imp 4527 425
imp 4558 579
imp 11355 89
imp 11356 89
imp 653 11357
imp 11358 89
imp 11359 89
imp 4534 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 4532 11374
imp 11375 89
imp 11354 11376
imp 11377 89
s 10738
+ 11379 1
= 11380 474
imp 11381 89
all 11382
imp 11383 89
imp 11384 609
= 4451 10738
imp 11386 89
all 11387
imp 11388 89
= 5636 10354
+ 4467 400
= 169 11391
imp 11392 89
all 11393
imp 11394 89
imp 11395 469
all 11396
all 11397
s 10962
* 11399 5
s 11400
= 473 11401
imp 11402 89
all 11403
imp 11404 89
* 1 11401
+ 11406 240
= 17 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 11405 11412
imp 11413 89
imp 11414 89
imp 11398 11415
imp 11416 89
imp 11417 89
imp 444 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 5664
imp 11427 89
imp 11428 89
imp 11390 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11389 11443
imp 11444 89
imp 11385 11445
imp 11446 89
imp 5630 2242
imp 5661 3510
imp 11449 89
imp 11450 89
imp 653 11451
imp 11452 89
imp 11453 89
imp 5637 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 5635 11468
imp 11469 89
imp 11448 11470
imp 11471 89
s 10845
+ 11473 1
= 11474 661
imp 11475 89
all 11476
imp 11477 89
imp 11478 191
= 4113 10845
imp 11480 89
all 11481
imp 11482 89
= 4533 10246
+ 4129 400
= 169 11485
imp 11486 89
all 11487
imp 11488 89
imp 11489 469
all 11490
all 11491
s 11065
* 11493 5
s 11494
= 473 11495
imp 11496 89
all 11497
imp 11498 89
* 1 11495
+ 11500 240
= 17 11501
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 11499 11506
imp 11507 89
imp 11508 89
imp 11492 11509
imp 11510 89
imp 11511 89
imp 444 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 4558 951
imp 11521 89
imp 11522 89
imp 11520 11523
imp 11524 89
imp 11525 89
imp 11484 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11483 11540
imp 11541 89
imp 11479 11542
imp 11543 89
imp 11544 3610
imp 11472 11545
imp 11447 11546
imp 11378 11547
imp 11353 11548
all 11549
all 11550
all 11551
all 11552
+ 474 240
+ 661 11554
= 11555 127
imp 5250 425
imp 5281 579
imp 11558 89
imp 11559 89
imp 653 11560
imp 11561 89
imp 11562 89
imp 5257 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 5255 11577
imp 11578 89
imp 11557 11579
imp 11580 89
+ 1076 545
s 11582
+ 11583 1
= 11584 1076
imp 11585 89
all 11586
imp 11587 89
imp 11588 609
= 5174 11582
imp 11590 89
all 11591
imp 11592 89
+ 4137 393
= 6017 11594
+ 5190 400
= 169 11596
imp 11597 89
all 11598
imp 11599 89
imp 11600 469
all 11601
all 11602
+ 2312 604
s 11604
* 11605 5
s 11606
= 473 11607
imp 11608 89
all 11609
imp 11610 89
* 1 11607
+ 11612 240
= 17 11613
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 11611 11618
imp 11619 89
imp 11620 89
imp 11603 11621
imp 11622 89
imp 11623 89
imp 444 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 6045
imp 11633 89
imp 11634 89
imp 11595 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11593 11649
imp 11650 89
imp 11589 11651
imp 11652 89
imp 6011 2242
imp 6042 3510
imp 11655 89
imp 11656 89
imp 653 11657
imp 11658 89
imp 11659 89
imp 6018 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 6016 11674
imp 11675 89
imp 11654 11676
imp 11677 89
+ 1145 545
s 11679
+ 11680 1
= 11681 1145
imp 11682 89
all 11683
imp 11684 89
imp 11685 191
= 2296 11679
imp 11687 89
all 11688
imp 11689 89
+ 445 393
= 5256 11691
+ 2312 400
= 169 11693
imp 11694 89
all 11695
imp 11696 89
imp 11697 469
all 11698
all 11699
+ 1362 604
s 11701
* 11702 5
s 11703
= 473 11704
imp 11705 89
all 11706
imp 11707 89
* 1 11704
+ 11709 240
= 17 11710
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 11708 11715
imp 11716 89
imp 11717 89
imp 11700 11718
imp 11719 89
imp 11720 89
imp 444 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 5281 951
imp 11730 89
imp 11731 89
imp 11729 11732
imp 11733 89
imp 11734 89
imp 11692 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11690 11749
imp 11750 89
imp 11686 11751
imp 11752 89
imp 11753 3610
imp 11678 11754
imp 11653 11755
imp 11581 11756
imp 11556 11757
all 11758
all 11759
all 11760
all 11761
all 11762
+ 1145 3360
= 11764 127
imp 5630 425
imp 5661 579
imp 11767 89
imp 11768 89
imp 653 11769
imp 11770 89
imp 11771 89
imp 5637 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 5635 11786
imp 11787 89
imp 11766 11788
imp 11789 89
imp 11384 191
imp 5661 951
imp 11792 89
imp 11793 89
imp 11426 11794
imp 11795 89
imp 11796 89
imp 11390 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11389 11811
imp 11812 89
imp 11791 11813
imp 11814 89
imp 11815 3610
imp 3534 11816
imp 3494 11817
imp 11790 11818
imp 11765 11819
all 11820
all 11821
all 11822
all 11823
all 11824
all 11825
spec 3622 604 7549
spec 11826 400 11827
spec 11763 1 11828
spec 11553 503 11829
spec 11351 545 11830
spec 11132 240 11831
spec 10913 427 11832
spec 10690 5 11833
= 10457 1
+ 1 10175
+ 10190 5
= 1 11837
= 11837 1
+ 1 400
+ 604 11840
+ 406 8
+ 5 1131
= 11842 11843
+ 400 8
+ 5 409
= 11845 11846
all 11847
spec 34 604 7549
spec 11848 1 11849
spec 11844 400 11850
= 10457 1131
+ 1 616
= 1052 11853
spec 15 400 7549
spec 11854 1 11855
refl 10455
law 11857
subst 11852 409 11840 11856 11858
+ 406 1052
= 10191 11860
+ 400 5
+ 11862 1
= 11863 11845
all 11864
spec 23 604 7549
spec 11865 400 11866
spec 11861 1 11867
subst 11839 10455 11841 11859 11868
subst 11839 11841 11836 11851 11869
refl 10176
law 11871
subst 11838 10176 11836 11870 11872
subst 11835 11841 11836 11851 11859
subst 11835 11836 10176 11873 11874
subst 11835 10176 503 7549 11875
mp 10456 11834 11876
mp 10454 11877 7549
= 7 503
imp 11879 89
all 11880
imp 11881 89
imp 11882 7606
= 4192 5
imp 11884 89
all 11885
imp 11886 89
= 4197 127
= 169 393
imp 11889 89
all 11890
imp 11891 89
imp 11892 469
all 11893
all 11894
= 473 4022
imp 11896 89
all 11897
imp 11898 89
+ 4027 240
= 17 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11899 11905
imp 11906 89
imp 11907 89
imp 11895 11908
imp 11909 89
imp 11910 89
imp 444 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 11919 10546
imp 11920 89
imp 11921 89
imp 11888 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11887 11936
imp 11937 89
imp 11883 11938
imp 11939 89
subst 11940 389 409 7549 7549
mp 10420 11878 11941
mp 10338 11942 7549
= 7 400
imp 11944 89
all 11945
imp 11946 89
imp 11947 609
= 409 5
imp 11949 89
all 11950
imp 11951 89
= 4884 127
imp 11919 4899
imp 11954 89
imp 11955 89
imp 11953 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11952 11970
imp 11971 89
imp 11948 11972
imp 11973 89
subst 11974 406 611 7549 7549
mp 10306 11943 11975
intro 11976
+ 400 406
+ 400 611
= 11978 11979
+ 1 10232
= 11840 11981
= 400 10232
imp 11982 11983
= 11853 13
= 616 5
imp 11985 11986
all 11987
spec 46 406 7549
spec 11988 611 11989
spec 11984 400 11990
= 3410 1
= 429 1
+ 616 10232
= 1 11994
= 11994 1
+ 1 604
+ 400 11997
+ 5 406
+ 616 11999
= 12000 1
+ 1 3557
+ 616 406
+ 5 12003
= 12004 8
spec 11854 604 11855
refl 12002
law 12007
subst 12005 3557 10175 12006 12008
+ 616 8
+ 5 1052
= 12010 12011
+ 503 8
+ 5 4192
= 12013 12014
all 12015
spec 34 400 7549
spec 12016 1 12017
spec 12012 604 12018
subst 12001 12002 11836 12009 12019
= 11994 1052
+ 1 406
= 1131 12022
spec 15 604 7549
spec 12023 1 12024
refl 11979
law 12026
subst 12021 611 11997 12025 12027
subst 11996 11998 11836 12020 12028
subst 11995 11979 11836 12029 12027
subst 11839 11836 11979 12030 11870
subst 11838 10176 503 7549 11872
subst 11993 10176 11979 12031 12032
subst 11992 503 11979 12033 7549
mp 11980 11991 12034
mp 10231 11977 12035
intro 12036
+ 604 389
= 12038 10455
+ 1 398
+ 1 10339
= 12040 12041
= 398 10339
imp 12042 12043
+ 1 393
= 12045 13
= 393 5
imp 12046 12047
all 12048
spec 46 389 7549
spec 12049 409 12050
spec 12044 604 12051
+ 406 398
= 12053 1
= 1 10457
subst 12055 10455 11836 11874 11858
subst 11839 11836 10455 12056 11870
subst 11993 10176 10455 12057 12032
= 12038 503
imp 10429 12059
= 1345 406
imp 12061 89
all 12062
imp 12063 89
imp 12064 7655
imp 12065 89
imp 12060 12066
mp 12060 7549 7549
intro 12068
intro 12069
mp 12067 7549 12070
intro 12071
dne 12072
= 2560 429
imp 12074 89
all 12075
imp 12076 89
= 1131 2112
imp 12078 89
all 12079
imp 12080 89
= 409 419
imp 12082 89
all 12083
imp 12084 89
= 420 5
imp 12086 89
all 12087
imp 12088 89
imp 12089 11952
imp 12085 12090
= 1052 17
imp 12092 89
all 12093
imp 12094 89
= 1052 5
imp 12096 89
all 12097
imp 12098 89
imp 108 12099
imp 12095 12100
all 12101
spec 125 604 7549
spec 12102 1626 12103
spec 12091 503 12104
spec 102 604 7549
mp 12081 12105 12106
= 10197 429
imp 12108 89
all 12109
imp 12110 89
= 2560 10192
imp 12112 89
all 12113
imp 12114 89
s 10208
= 420 12116
imp 12117 89
all 12118
imp 12119 89
+ 12116 1
= 12121 5
imp 12122 89
all 12123
imp 12124 89
imp 12125 12089
imp 12120 12126
= 1061 17
imp 12128 89
all 12129
imp 12130 89
= 1061 5
imp 12132 89
all 12133
imp 12134 89
imp 108 12135
imp 12131 12136
all 12137
spec 125 1626 7549
spec 12138 10180 12139
spec 12127 503 12140
= 1131 10190
imp 12142 89
all 12143
imp 12144 89
= 420 6
imp 12146 89
all 12147
imp 12148 89
imp 11952 12149
spec 175 604 7549
spec 12150 10175 12151
= 10175 10175
spec 12143 400 7549
refl 10175
law 12155
mp 12153 12154 12156
intro 12157
mp 12145 12152 12158
mp 12115 12141 12159
mp 12111 12160 7549
mp 12077 12107 12161
mp 10429 12073 12162
subst 12054 503 10455 12058 12163
mp 12039 12052 12164
mp 10230 12037 12165
mp 10229 7549 12166
intro 12167
gen 12168
mp 10179 10228 12169
intro 12170
dne 12171
refl 2255
law 12173
subst 10174 2255 9618 12172 12174
refl 9620
law 12176
subst 10173 9618 2255 12175 12177
subst 9617 9620 9610 10170 12178
subst 9612 9614 9610 12179 7549
intro 12180
mp 9594 7549 7549
intro 12182
intro 12183
mp 9596 7549 12184
intro 12185
dne 12186
mp 9594 12181 12187
intro 12188
mp 9593 7549 7549
intro 12190
intro 12191
mp 9596 7549 12192
intro 12193
dne 12194
mp 9593 12189 12195
intro 12196
mp 9597 7549 7549
intro 12198
intro 12199
mp 9599 7549 12200
intro 12201
dne 12202
mp 9597 12197 12203
intro 12204
mp 9559 7549 7549
intro 12206
intro 12207
mp 9599 7549 12208
intro 12209
dne 12210
mp 9559 12205 12211
intro 12212
mp 9600 12213 7549
mp 9611 7549 12214
intro 12215
gen 12216
mp 9602 7549 12217
intro 12218
dne 12219
mp 9608 7549 12220
intro 12221
gen 12222
mp 9605 7549 12223
intro 12224
dne 12225
intro 12226
mp 2210 7549 7549
intro 12228
intro 12229
mp 3882 7549 12230
intro 12231
dne 12232
mp 2210 12227 12233
intro 12234
mp 3881 7549 7549
intro 12236
intro 12237
mp 3882 7549 12238
intro 12239
dne 12240
mp 3881 12235 12241
intro 12242
mp 3883 7549 7549
intro 12244
intro 12245
mp 3885 7549 12246
intro 12247
dne 12248
mp 3883 12243 12249
intro 12250
mp 749 7549 7549
intro 12252
intro 12253
mp 3885 7549 12254
intro 12255
dne 12256
mp 749 12251 12257
intro 12258
mp 3886 7549 7549
intro 12260
intro 12261
mp 3888 7549 12262
intro 12263
dne 12264
mp 3886 12259 12265
intro 12266
mp 719 7549 7549
intro 12268
intro 12269
mp 3888 7549 12270
intro 12271
dne 12272
mp 719 12267 12273
intro 12274
mp 3889 7549 7549
intro 12276
intro 12277
mp 3891 7549 12278
intro 12279
dne 12280
mp 3889 12275 12281
intro 12282
mp 3866 7549 7549
intro 12284
intro 12285
mp 3891 7549 12286
intro 12287
dne 12288
mp 3866 12283 12289
intro 12290
mp 3892 7549 7549
intro 12292
intro 12293
mp 3894 7549 12294
intro 12295
dne 12296
mp 3892 12291 12297
intro 12298
mp 3836 7549 7549
intro 12300
intro 12301
mp 3894 7549 12302
intro 12303
dne 12304
mp 3836 12299 12305
intro 12306
mp 3895 12307 7549
mp 9544 7549 12308
intro 12309
gen 12310
mp 3897 7549 12311
intro 12312
dne 12313
mp 9542 7549 12314
intro 12315
gen 12316
mp 3900 7549 12317
intro 12318
dne 12319
mp 9540 7549 12320
intro 12321
gen 12322
mp 3903 7549 12323
intro 12324
dne 12325
mp 9538 7549 12326
intro 12327
gen 12328
mp 3906 7549 12329
intro 12330
dne 12331
mp 9536 7549 12332
intro 12333
gen 12334
mp 3909 9534 12335
intro 12336
dne 12337
intro 12338
+ 545 398
s 12340
+ 12341 1
= 12342 5
imp 12343 89
all 12344
imp 12345 89
+ 240 545
+ 545 389
= 12348 1
= 1 3394
+ 1 389
= 3402 12351
spec 15 545 7549
spec 12352 240 12353
refl 3360
law 12355
subst 12350 3360 12347 12354 12356
subst 12349 3360 398 7549 12357
= 3402 389
imp 12359 89
all 12360
imp 12361 89
= 8145 389
imp 12363 89
all 12364
imp 12365 89
= 399 5
imp 12367 89
all 12368
imp 12369 89
+ 389 5
= 12342 12371
imp 12372 89
all 12373
imp 12374 89
imp 12370 12375
imp 12366 12376
= 2092 398
imp 12378 89
all 12379
imp 12380 89
+ 389 17
s 12382
+ 12383 1
+ 398 5
= 12384 12385
imp 12386 89
all 12387
imp 12388 89
imp 108 12389
imp 12381 12390
all 12391
= 3932 112
imp 12393 89
all 12394
imp 12395 89
+ 398 17
s 12397
+ 12398 1
= 12399 135
imp 12400 89
all 12401
imp 12402 89
imp 108 12403
imp 12396 12404
all 12405
all 12406
spec 2683 127 7549
spec 12407 240 12408
spec 12392 545 12409
spec 12377 545 12410
mp 3750 12411 7549
spec 92 545 7549
mp 12362 12412 12413
subst 12346 12347 398 12358 12414
mp 3821 12339 12415
intro 12416
intro 12417
intro 12418
intro 12419
intro 12420
intro 12421
gen 12422
gen 12423
gen 12424
gen 12425
gen 12426
gen 12427
gen 12428
gen 12429
gen 12430
gen 12431
gen 12432
mp 4020 9527 12433
intro 12434
= 169 2091
imp 12436 89
all 12437
imp 12438 89
imp 12439 3702
all 12440
all 12441
s 241
* 12443 5
s 12444
= 239 12445
imp 12446 89
all 12447
imp 12448 89
* 1 12445
+ 12450 127
= 17 12451
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 12449 12456
imp 12457 89
imp 12458 89
imp 12442 12459
imp 12460 89
imp 12461 89
imp 444 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
= 372 12445
imp 12471 89
all 12472
imp 12473 89
+ 12450 112
= 17 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12474 12480
imp 12481 89
imp 12482 89
imp 12442 12483
imp 12484 89
imp 12485 89
imp 444 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 104
imp 12470 12495
all 12496
all 12497
imp 3743 12498
all 12499
imp 2688 3672
all 12501
all 12502
= 239 358
imp 12504 89
all 12505
imp 12506 89
+ 363 127
= 17 12508
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
imp 12507 12513
imp 12514 89
imp 12515 89
imp 12503 12516
imp 12517 89
imp 12518 89
imp 444 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12503 3170
imp 12528 89
imp 12529 89
imp 444 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12538 104
imp 12527 12539
all 12540
all 12541
ind 3743
= 17 1
= 1 5
imp 2688 3702
all 12546
all 12547
imp 12548 3170
imp 12549 89
imp 12550 89
imp 444 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 12559 3182
spec 3655 17 7549
spec 12560 1 12561
mp 12538 12562 7549
refl 1
law 12564
subst 12545 1 51 12563 12565
spec 12560 5 12561
mp 12527 12567 7549
subst 12544 51 1 12566 12568
intro 12569
intro 12570
gen 12571
gen 12572
mp 12542 12543 12573
s 9971
+ 12575 1
= 12576 455
imp 12577 89
all 12578
imp 12579 89
+ 460 9971
= 127 12581
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
imp 12580 12586
imp 12587 89
imp 307 12588
imp 541 12589
all 12590
all 12591
imp 12592 562
imp 12593 89
imp 12594 89
imp 444 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
= 17 10171
imp 12604 89
imp 12603 12605
imp 12606 89
imp 12607 89
all 12608
= 169 750
imp 12610 89
all 12611
imp 12612 89
imp 12613 12589
all 12614
all 12615
s 546
* 12617 5
s 12618
= 372 12619
imp 12620 89
all 12621
imp 12622 89
* 1 12619
+ 12624 112
= 17 12625
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 12623 12630
imp 12631 89
imp 12632 89
imp 12616 12633
imp 12634 89
imp 12635 89
imp 444 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
s 9958
+ 12645 1
= 12646 455
imp 12647 89
all 12648
imp 12649 89
+ 460 9958
= 127 12651
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
imp 12650 12656
imp 12657 89
imp 307 12658
imp 11892 12659
all 12660
all 12661
imp 4035 89
imp 12662 12663
imp 12664 89
imp 12665 89
imp 444 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
* 1 240
= 5 12675
imp 12676 89
imp 12674 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12644 12682
imp 3132 12659
all 12684
all 12685
imp 12686 3185
imp 12687 89
imp 12688 89
imp 444 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
s 10059
+ 12698 1
= 12699 455
imp 12700 89
all 12701
imp 12702 89
+ 460 10059
= 127 12704
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
imp 12703 12709
imp 12710 89
imp 307 12711
imp 3200 12712
all 12713
all 12714
imp 12715 3204
imp 12716 89
imp 12717 89
imp 444 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
* 1 545
= 5 12727
imp 12728 89
imp 12726 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12697 12734
all 12735
spec 3727 112 7549
spec 12736 17 12737
spec 12683 5 12738
mp 12470 12739 7549
= 17 12675
imp 12741 89
imp 12674 12742
imp 12743 89
imp 12744 89
all 12745
= 239 12619
imp 12747 89
all 12748
imp 12749 89
+ 12624 127
= 17 12751
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 12750 12756
imp 12757 89
imp 12758 89
imp 12616 12759
imp 12760 89
imp 12761 89
imp 444 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
= 169 873
imp 12771 89
all 12772
imp 12773 89
imp 12774 12659
all 12775
all 12776
s 2091
* 12778 5
s 12779
= 372 12780
imp 12781 89
all 12782
imp 12783 89
* 1 12780
+ 12785 112
= 17 12786
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
imp 12784 12791
imp 12792 89
imp 12793 89
imp 12777 12794
imp 12795 89
imp 12796 89
imp 444 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 3317 12712
all 12806
all 12807
imp 4404 89
imp 12808 12809
imp 12810 89
imp 12811 89
imp 444 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 12820 12729
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 12805 12825
imp 3132 12712
all 12827
all 12828
imp 12829 3185
imp 12830 89
imp 12831 89
imp 444 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 3200 3800
all 12841
all 12842
imp 12843 3204
imp 12844 89
imp 12845 89
imp 444 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
* 1 389
= 5 12855
imp 12856 89
imp 12854 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 12840 12862
all 12863
spec 3727 127 7549
spec 12864 112 12865
spec 12826 5 12866
mp 12770 12867 7549
= 112 17
* 5 240
* 17 545
= 12871 1
mp 12741 7549 7549
intro 12873
intro 12874
mp 12743 7549 12875
intro 12876
dne 12877
subst 9813 17 12675 12878 9944
= 12871 12727
imp 4099 89
imp 12662 12881
imp 12882 89
imp 12883 89
imp 444 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 4374 89
imp 12808 12893
imp 12894 89
imp 12895 89
imp 444 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12820 12544
imp 12904 12905
imp 4433 89
imp 3803 12907
imp 12908 89
imp 12909 89
imp 444 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 4712 89
imp 3803 12919
imp 12920 89
imp 12921 89
imp 444 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 12930 104
imp 12918 12931
all 12932
spec 12933 5 7549
spec 12906 1 12934
= 112 12870
imp 12936 89
imp 12892 12937
mp 12892 7549 7549
intro 12939
intro 12940
mp 12938 7549 12941
intro 12942
dne 12943
mp 12892 12935 12944
mp 12674 7549 7549
intro 12946
intro 12947
mp 12743 7549 12948
intro 12949
dne 12950
mp 12674 12945 12951
refl 12870
law 12953
subst 12880 5 1 12952 12954
subst 12872 12675 17 12879 12955
mp 12936 7549 7549
intro 12957
intro 12958
mp 12938 7549 12959
intro 12960
dne 12961
subst 9742 12870 17 12956 12962
mp 12869 7549 12963
intro 12964
gen 12965
mp 12746 12868 12966
intro 12967
dne 12968
mp 37 7549 12969
intro 12970
gen 12971
mp 12609 12740 12972
intro 12973
dne 12974
intro 12975
intro 12976
gen 12977
gen 12978
intro 12979
gen 12980
mp 12500 12574 12981
gen 12982
mp 3745 12435 12983
intro 12984
imp 12609 89
= 112 12675
imp 12987 89
imp 12674 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
* 241 17
s 12994
= 7 12995
imp 12996 89
all 12997
imp 12998 89
* 1 12995
+ 13000 5
= 112 13001
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 12999 13006
imp 13007 89
imp 13008 89
all 13009
= 240 300
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
imp 298 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
all 13020
spec 2791 5 7549
spec 13021 1 13022
spec 2789 112 13023
= 127 12727
imp 13025 89
imp 12820 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
spec 13029 1 7549
= 127 437
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 436 13037
imp 13038 89
= 545 300
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 298 13044
imp 13045 89
= 545 12581
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
imp 12580 13051
imp 13052 89
imp 13046 13053
imp 541 13054
all 13055
all 13056
= 169 548
imp 13058 89
all 13059
imp 13060 89
+ 553 17
= 127 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 13061 13067
imp 13068 89
imp 13069 89
imp 13057 13070
imp 13071 89
imp 13072 89
imp 13039 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
spec 12672 17 7549
* 51 17
s 13080
= 432 13081
imp 13082 89
all 13083
imp 13084 89
* 1 13081
+ 13086 51
= 112 13087
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
imp 13085 13092
imp 13093 89
* 453 127
s 13095
= 3689 13096
imp 13097 89
all 13098
imp 13099 89
* 1 13096
+ 13101 3687
= 240 13102
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
imp 13100 13107
imp 13108 89
imp 3103 13109
imp 3200 13110
all 13111
all 13112
imp 13113 13009
imp 13114 89
imp 13115 89
imp 13094 13116
imp 13117 89
spec 13076 5 7549
mp 13094 7549 7549
= 372 750
imp 13121 89
all 13122
imp 13123 89
= 7 2834
imp 13125 89
all 13126
imp 13127 89
* 1 2834
+ 13129 5
= 545 13130
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
imp 13128 13135
imp 13136 89
* 808 240
s 13138
= 12576 13139
imp 13140 89
all 13141
imp 13142 89
* 1 13139
+ 13144 9971
= 545 13145
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
imp 13143 13150
imp 13151 89
imp 13137 13152
imp 13124 13153
* 453 545
s 13155
= 12646 13156
imp 13157 89
all 13158
imp 13159 89
* 1 13156
+ 13161 9958
= 389 13162
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
imp 13160 13167
imp 13168 89
imp 2961 13169
imp 12774 13170
all 13171
spec 13172 5 7549
spec 13154 1 13173
= 3402 2091
imp 13175 89
all 13176
imp 13177 89
= 372 5
imp 13179 89
all 13180
imp 13181 89
imp 12370 13182
imp 4801 13183
= 239 17
imp 13185 89
all 13186
imp 13187 89
= 239 5
imp 13189 89
all 13190
imp 13191 89
imp 108 13192
imp 13188 13193
all 13194
spec 125 6 7549
spec 13195 545 13196
spec 13184 546 13197
mp 3200 13198 7549
spec 102 545 7549
mp 13178 13199 13200
mp 12439 13174 13201
mp 3103 13202 7549
intro 13203
intro 13204
gen 13205
gen 13206
mp 13113 7549 13207
mp 13008 13208 7549
intro 13209
mp 13115 13120 13210
intro 13211
mp 13118 13119 13212
intro 13213
mp 13078 13079 13214
intro 13215
mp 12674 7549 13216
* 12443 17
s 13218
= 3626 13219
imp 13220 89
all 13221
imp 13222 89
* 1 13219
+ 13224 3624
= 112 13225
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 13223 13230
imp 13231 89
= 239 13219
imp 13233 89
all 13234
imp 13235 89
+ 13224 127
= 112 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
imp 13236 13242
imp 13243 89
* 12617 112
s 13245
= 473 13246
imp 13247 89
all 13248
imp 13249 89
* 1 13246
+ 13251 240
= 127 13252
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 13250 13257
imp 13258 89
= 7 13246
imp 13260 89
all 13261
imp 13262 89
+ 13251 5
= 127 13264
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
imp 13263 13269
imp 13270 89
imp 13271 9742
imp 13259 13272
* 12778 127
s 13274
= 169 13275
imp 13276 89
all 13277
imp 13278 89
* 1 13275
+ 13280 17
= 240 13281
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 13279 13286
imp 13287 89
= 7 13275
imp 13289 89
all 13290
imp 13291 89
+ 13280 5
= 240 13293
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 13292 13298
imp 13299 89
imp 13300 104
imp 13288 13301
all 13302
= 169 2834
imp 13304 89
all 13305
imp 13306 89
+ 13129 17
= 545 13308
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 13307 13313
imp 13314 89
imp 13137 104
imp 13315 13316
all 13317
all 13318
= 389 329
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 327 13324
imp 13325 89
= 389 341
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
imp 340 13331
imp 13332 89
imp 13333 104
imp 13326 13334
all 13335
all 13336
all 13337
spec 354 17 7549
spec 13338 5 13339
spec 13319 238 13340
spec 13303 112 13341
spec 13273 12675 13342
mp 13244 13343 7549
= 473 241
imp 13345 89
all 13346
imp 13347 89
= 8145 546
imp 13349 89
all 13350
imp 13351 89
* 546 112
s 13353
= 7 13354
imp 13355 89
all 13356
imp 13357 89
* 1 13354
+ 13359 5
= 127 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13358 13365
imp 13366 89
= 3659 13246
imp 13368 89
all 13369
imp 13370 89
+ 13251 3657
= 127 13372
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13371 13377
imp 13378 89
imp 13367 13379
imp 13352 13380
imp 12439 13110
all 13382
spec 13383 127 7549
spec 13381 1 13384
spec 92 238 7549
mp 13348 13385 13386
mp 13008 13387 7549
mp 13232 13344 13388
mp 12987 13217 13389
intro 13390
mp 12990 13032 13391
intro 13392
mp 13031 7549 13393
intro 13394
gen 13395
mp 13010 13024 13396
intro 13397
dne 13398
intro 13399
mp 1034 7549 7549
intro 13401
intro 13402
mp 3676 7549 13403
intro 13404
dne 13405
mp 1034 13400 13406
intro 13407
mp 3675 7549 7549
intro 13409
intro 13410
mp 3676 7549 13411
intro 13412
dne 13413
mp 3675 13408 13414
intro 13415
mp 3677 7549 7549
intro 13417
intro 13418
mp 3679 7549 13419
intro 13420
dne 13421
mp 3677 13416 13422
intro 13423
mp 444 7549 7549
intro 13425
intro 13426
mp 3679 7549 13427
intro 13428
dne 13429
mp 444 13424 13430
intro 13431
mp 3680 13432 7549
mp 12993 7549 13433
intro 13434
gen 13435
mp 3682 7549 13436
intro 13437
dne 13438
mp 12986 7549 13439
intro 13440
gen 13441
mp 3685 7549 13442
intro 13443
dne 13444
intro 13445
gen 13446
gen 13447
gen 13448
mp 3728 12985 13449
intro 13450
= 5 51
= 17 51
= 239 13081
imp 13454 89
all 13455
imp 13456 89
+ 13086 127
= 112 13458
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 13457 13463
imp 13464 89
= 7 13081
imp 13466 89
all 13467
imp 13468 89
+ 13086 5
= 112 13470
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 13469 13475
imp 13476 89
imp 13477 9853
imp 13465 13478
* 51 112
s 13480
= 169 13481
imp 13482 89
all 13483
imp 13484 89
* 1 13481
+ 13486 17
= 127 13487
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
imp 13485 13492
imp 13493 89
= 7 13481
imp 13495 89
all 13496
imp 13497 89
+ 13486 5
= 127 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13498 13504
imp 13505 89
imp 13506 104
imp 13494 13507
all 13508
= 545 329
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 327 13514
imp 13515 89
= 545 341
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
imp 340 13521
imp 13522 89
imp 13523 104
imp 13516 13524
all 13525
all 13526
all 13527
spec 354 5 7549
spec 13528 1 13529
spec 352 0 13530
spec 13509 17 13531
spec 13479 51 13532
mp 384 13533 7549
mp 444 13534 7549
intro 13535
mp 384 7549 7549
intro 13537
intro 13538
mp 3643 7549 13539
intro 13540
dne 13541
mp 384 13536 13542
intro 13543
mp 3642 7549 7549
intro 13545
intro 13546
mp 3643 7549 13547
intro 13548
dne 13549
mp 3642 13544 13550
intro 13551
mp 3644 7549 7549
intro 13553
intro 13554
mp 3646 7549 13555
intro 13556
dne 13557
mp 3644 13552 13558
intro 13559
mp 3646 7549 13427
intro 13561
dne 13562
mp 444 13560 13563
intro 13564
mp 3647 13565 7549
mp 13453 7549 13566
intro 13567
gen 13568
mp 3649 7549 13569
intro 13570
dne 13571
mp 13452 7549 13572
intro 13573
gen 13574
mp 3652 7549 13575
intro 13576
dne 13577
intro 13578
gen 13579
gen 13580
mp 3656 13451 13581
intro 13582
imp 3320 12809
imp 13584 89
imp 13585 89
imp 444 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
spec 3168 127 7549
= 2652 69
= 169 3418
imp 13599 89
all 13600
imp 13601 89
imp 13602 469
all 13603
all 13604
s 8143
* 13606 5
s 13607
= 372 13608
imp 13609 89
all 13610
imp 13611 89
* 1 13608
+ 13613 112
= 17 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13612 13619
imp 13620 89
imp 13621 89
imp 13605 13622
imp 13623 89
imp 13624 89
imp 444 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
all 13634
spec 3168 3394 7549
= 2255 766
= 169 12003
imp 13638 89
all 13639
imp 13640 89
imp 13641 469
all 13642
all 13643
+ 406 427
s 13645
* 13646 5
s 13647
= 372 13648
imp 13649 89
all 13650
imp 13651 89
* 1 13648
+ 13653 112
= 17 13654
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
imp 13652 13659
imp 13660 89
imp 13661 89
imp 13644 13662
imp 13663 89
imp 13664 89
imp 444 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
all 13674
+ 393 389
spec 3168 13676 7549
= 5024 2652
= 372 512
imp 13679 89
all 13680
imp 13681 89
+ 517 112
= 17 13683
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 13682 13688
imp 13689 89
imp 13690 89
imp 510 13691
imp 13692 89
imp 13693 89
imp 444 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
all 13703
spec 3168 857 7549
= 5152 2255
= 8133 5024
= 9606 5152
= 767 193
imp 13709 89
all 13710
= 82 0
imp 13712 89
spec 198 82 7549
= 0 82
= 356 767
imp 13716 89
all 13717
imp 13718 89
= 0 1
imp 13720 89
imp 2716 13721
spec 189 0 7549
spec 13722 82 13723
= 356 766
imp 13725 89
all 13726
imp 13727 89
= 356 2652
imp 13729 89
all 13730
imp 13731 89
= 356 9535
imp 13733 89
all 13734
imp 13735 89
imp 2716 13736
imp 13732 13737
spec 2723 69 7549
spec 13738 1 13739
* 127 5
= 356 13741
imp 13742 89
all 13743
imp 13744 89
imp 2716 13745
imp 2814 13746
spec 2723 17 7549
spec 13747 5 13748
imp 5095 9730
imp 13750 89
imp 13751 89
imp 444 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 13760 2716
spec 3228 406 7549
spec 13761 17 13762
mp 1936 13763 7549
mp 2928 13749 13764
= 372 1715
imp 13766 89
all 13767
imp 13768 89
+ 1720 112
= 17 13770
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
imp 13769 13775
imp 13776 89
imp 13777 89
imp 1712 13778
imp 13779 89
imp 13780 89
imp 444 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13789 2716
spec 3228 604 7549
spec 13790 5 13791
mp 1669 13792 7549
mp 2712 13765 13793
mp 13728 13740 13794
= 372 896
imp 13796 89
all 13797
imp 13798 89
+ 901 112
= 17 13800
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 13799 13805
imp 13806 89
imp 13807 89
imp 893 13808
imp 13809 89
imp 13810 89
imp 444 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 13819 2716
spec 3228 427 7549
spec 13820 1 13821
mp 13702 13822 7549
mp 2716 13795 13823
mp 13719 13724 13824
= 1 767
refl 82
law 13827
subst 13826 82 0 7549 13828
mp 13715 13825 13829
intro 13830
mp 13713 13714 13831
= 9609 8133
* 9609 193
* 8133 193
= 13834 13835
* 9626 193
* 9606 193
= 13837 13838
= 9626 9606
imp 13839 13840
* 604 427
* 13842 193
= 13843 221
= 13842 5
imp 13844 13845
all 13846
spec 229 9609 7549
spec 13847 8133 13848
spec 13841 1 13849
* 9606 1
= 9627 13851
* 2652 17
* 9626 13853
= 13854 1
* 8133 767
* 9606 13853
= 1 13857
= 13857 1
* 148 389
* 17 13860
* 13861 398
* 146 398
* 112 13863
* 13864 393
= 13865 1
* 17 127
* 13867 398
+ 1145 429
= 169 13869
imp 13870 89
all 13871
imp 13872 89
imp 13873 469
all 13874
all 13875
+ 429 616
s 13877
* 13878 5
s 13879
= 2092 13880
imp 13881 89
all 13882
imp 13883 89
* 1 13880
+ 13885 389
= 17 13886
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 13884 13891
imp 13892 89
imp 13893 89
imp 13876 13894
imp 13895 89
imp 13896 89
imp 444 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
= 874 512
imp 13906 89
all 13907
imp 13908 89
+ 517 393
= 17 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13909 13915
imp 13916 89
imp 13917 89
imp 510 13918
imp 13919 89
imp 13920 89
imp 444 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
+ 406 3557
= 13930 427
= 1627 400
imp 13932 89
all 13933
imp 13934 89
imp 13935 7885
= 409 604
imp 13937 89
all 13938
imp 13939 89
= 4884 616
imp 4896 7910
imp 13942 89
imp 13943 89
imp 1658 13944
imp 13945 89
imp 13946 89
imp 13941 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 13940 13961
imp 13962 89
imp 13936 13963
imp 13964 89
= 2560 616
imp 13966 89
all 13967
imp 13968 89
imp 13969 8154
= 1052 406
imp 13971 89
all 13972
imp 13973 89
= 1428 503
imp 1453 8166
imp 13976 89
imp 13977 89
imp 2594 13978
imp 13979 89
imp 13980 89
imp 13975 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13974 13995
imp 13996 89
imp 13970 13997
imp 13998 89
+ 400 12003
= 14000 604
= 1902 896
imp 14002 89
all 14003
imp 14004 89
+ 901 857
= 17 14006
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
imp 14005 14011
imp 14012 89
imp 14013 89
imp 893 14014
imp 14015 89
imp 14016 89
imp 444 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
= 8145 1502
imp 14026 89
all 14027
imp 14028 89
+ 1507 545
= 17 14030
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 14029 14035
imp 14036 89
imp 14037 89
imp 5095 14038
imp 14039 89
imp 14040 89
imp 444 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
+ 474 661
= 169 14050
imp 14051 89
all 14052
imp 14053 89
imp 14054 469
all 14055
all 14056
+ 661 503
s 14058
* 14059 5
s 14060
= 372 14061
imp 14062 89
all 14063
imp 14064 89
* 1 14061
+ 14066 112
= 17 14067
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
imp 14065 14072
imp 14073 89
imp 14074 89
imp 14057 14075
imp 14076 89
imp 14077 89
imp 444 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
* 2725 393
= 14087 389
imp 14086 14088
imp 14049 14089
imp 14025 14090
imp 14001 14091
imp 13999 14092
= 420 503
imp 14094 89
all 14095
imp 14096 89
= 857 0
imp 14097 14098
= 4192 400
imp 14100 89
all 14101
imp 14102 89
= 4197 429
* 59 400
= 14105 17
imp 14106 89
imp 573 14107
imp 14108 89
imp 14109 89
imp 4233 14110
imp 14111 89
imp 14112 89
imp 502 14113
imp 14114 89
imp 14115 89
imp 14104 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14103 14130
imp 14131 89
imp 14099 14132
imp 14133 89
+ 616 3549
= 14135 406
= 5082 1715
imp 14137 89
all 14138
imp 14139 89
+ 1720 427
= 17 14141
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
imp 14140 14146
imp 14147 89
imp 14148 89
imp 1712 14149
imp 14150 89
imp 14151 89
imp 444 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
+ 1076 1145
= 169 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 469
all 14166
all 14167
s 13869
* 14169 5
s 14170
= 372 14171
imp 14172 89
all 14173
imp 14174 89
* 1 14171
+ 14176 112
= 17 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 14175 14182
imp 14183 89
imp 14184 89
imp 14168 14185
imp 14186 89
imp 14187 89
imp 444 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
= 7613 398
imp 14196 14197
imp 689 14198
imp 14160 14199
imp 14136 14200
imp 14134 14201
all 14202
= 1061 429
imp 14204 89
all 14205
imp 14206 89
imp 14207 10307
= 1345 616
imp 14209 89
all 14210
imp 14211 89
= 2378 661
imp 2403 10314
imp 14214 89
imp 14215 89
imp 1104 14216
imp 14217 89
imp 14218 89
imp 14213 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 14212 14233
imp 14234 89
imp 14208 14235
imp 14236 89
+ 503 13877
= 14238 400
+ 445 474
= 169 14240
imp 14241 89
all 14242
imp 14243 89
imp 14244 469
all 14245
all 14246
s 14050
* 14248 5
s 14249
= 372 14250
imp 14251 89
all 14252
imp 14253 89
* 1 14250
+ 14255 112
= 17 14256
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
imp 14254 14261
imp 14262 89
imp 14263 89
imp 14247 14264
imp 14265 89
imp 14266 89
imp 444 14267
imp 14268 89
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14275 7663
imp 1173 14276
imp 5119 14277
imp 14239 14278
imp 14237 14279
all 14280
all 14281
= 4823 661
imp 14283 89
all 14284
imp 14285 89
imp 14286 10572
= 4113 503
imp 14288 89
all 14289
imp 14290 89
= 4533 1145
imp 4558 10584
imp 14293 89
imp 14294 89
imp 4853 14295
imp 14296 89
imp 14297 89
imp 14292 14298
imp 14299 89
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14291 14312
imp 14313 89
imp 14287 14314
imp 14315 89
imp 573 7906
imp 4896 14317
imp 1658 14318
imp 13941 14319
imp 14316 14320
all 14321
all 14322
all 14323
= 1355 1145
imp 14325 89
all 14326
imp 14327 89
imp 14328 414
= 2296 429
imp 14330 89
all 14331
imp 14332 89
= 5256 474
imp 5281 3253
imp 14335 89
imp 14336 89
imp 1397 14337
imp 14338 89
imp 14339 89
imp 14334 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14333 14354
imp 14355 89
imp 14329 14356
imp 14357 89
imp 1453 3348
imp 2594 14359
imp 13975 14360
imp 14358 14361
all 14362
all 14363
all 14364
all 14365
= 4122 545
imp 14367 89
all 14368
imp 14369 89
imp 14370 414
= 2098 661
imp 14372 89
all 14373
imp 14374 89
= 2103 1076
imp 4165 3256
imp 14377 89
imp 14378 89
imp 14376 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14375 14393
imp 14394 89
imp 14371 14395
imp 14396 89
= 3278 429
imp 502 3349
imp 14398 14399
imp 14397 14400
all 14401
all 14402
all 14403
all 14404
all 14405
spec 3358 427 7549
spec 14406 406 14407
spec 14366 398 14408
spec 14324 3557 14409
spec 14282 545 14410
spec 14203 17 14411
spec 14093 127 14412
mp 13965 14413 7549
= 14000 1
+ 400 3418
+ 406 400
+ 604 14417
+ 616 11978
= 1 14419
= 14419 1
+ 604 406
+ 400 14422
+ 616 14417
= 14424 1
+ 604 11978
+ 406 3410
= 14427 1131
spec 11854 406 11855
refl 14426
law 14430
subst 14428 11978 14417 14429 14431
+ 616 1131
= 14433 11860
spec 12016 604 12017
spec 14434 406 14435
subst 14425 14426 14418 14432 14436
= 14419 1052
= 409 11840
spec 15 406 7549
spec 14439 604 14440
refl 14416
law 14442
subst 14438 3418 14422 14441 14443
subst 14421 14423 14418 14437 14444
subst 14420 14416 14418 14445 14443
+ 406 10175
+ 400 1131
+ 406 409
= 14448 14449
all 12012
spec 34 406 7549
spec 14451 604 14452
spec 14450 400 14453
= 14000 409
refl 13930
law 14456
subst 14455 3557 10175 12006 14457
subst 14415 14447 14418 14454 14458
subst 14415 14418 14416 14446 14459
subst 14415 14416 427 7549 14460
mp 13931 14414 14461
mp 13929 14462 7549
mp 1936 14463 7549
mp 13905 14464 7549
* 112 240
* 14466 393
= 14087 14467
= 1 13863
= 3557 3557
s 12003
+ 14471 1
= 14472 616
imp 14473 89
all 14474
imp 14475 89
imp 14476 7655
= 1052 12003
imp 14478 89
all 14479
imp 14480 89
= 1428 14058
+ 1068 1076
= 169 14483
imp 14484 89
all 14485
imp 14486 89
imp 14487 469
all 14488
all 14489
s 14161
* 14491 5
s 14492
= 473 14493
imp 14494 89
all 14495
imp 14496 89
* 1 14493
+ 14498 240
= 17 14499
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 14497 14504
imp 14505 89
imp 14506 89
imp 14490 14507
imp 14508 89
imp 14509 89
imp 444 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 1453 7667
imp 14519 89
imp 14520 89
imp 14518 14521
imp 14522 89
imp 14523 89
imp 14482 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14481 14538
imp 14539 89
imp 14477 14540
imp 14541 89
s 3549
+ 14543 1
= 14544 503
imp 14545 89
all 14546
imp 14547 89
imp 14548 7885
= 4192 3549
imp 14550 89
all 14551
imp 14552 89
= 4197 13869
+ 4137 445
= 169 14555
imp 14556 89
all 14557
imp 14558 89
imp 14559 469
all 14560
all 14561
s 14240
* 14563 5
s 14564
= 473 14565
imp 14566 89
all 14567
imp 14568 89
* 1 14565
+ 14570 240
= 17 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14569 14576
imp 14577 89
imp 14578 89
imp 14562 14579
imp 14580 89
imp 14581 89
imp 444 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 4233 7910
imp 14591 89
imp 14592 89
imp 14590 14593
imp 14594 89
imp 14595 89
imp 14554 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 14553 14610
imp 14611 89
imp 14549 14612
imp 14613 89
= 12003 12003
= 3932 14061
imp 14616 89
all 14617
imp 14618 89
+ 14066 398
= 17 14620
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 14619 14625
imp 14626 89
imp 14627 89
imp 14057 14628
imp 14629 89
imp 14630 89
imp 444 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
= 2092 664
imp 14640 89
all 14641
imp 14642 89
+ 669 389
= 17 14644
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
imp 14643 14649
imp 14650 89
imp 14651 89
imp 660 14652
imp 14653 89
imp 14654 89
imp 444 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
* 127 1
* 14664 398
= 14665 240
imp 13789 14666
imp 14663 14667
imp 14639 14668
imp 14615 14669
imp 14614 14670
+ 13878 1
= 14672 429
imp 14673 89
all 14674
imp 14675 89
imp 14676 8154
= 1345 13877
imp 14678 89
all 14679
imp 14680 89
= 2378 14050
+ 1362 1068
= 169 14683
imp 14684 89
all 14685
imp 14686 89
imp 14687 469
all 14688
all 14689
s 14483
* 14691 5
s 14692
= 473 14693
imp 14694 89
all 14695
imp 14696 89
* 1 14693
+ 14698 240
= 17 14699
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
imp 14697 14704
imp 14705 89
imp 14706 89
imp 14690 14707
imp 14708 89
imp 14709 89
imp 444 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 2403 8166
imp 14719 89
imp 14720 89
imp 14718 14721
imp 14722 89
imp 14723 89
imp 14682 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14681 14738
imp 14739 89
imp 14677 14740
imp 14741 89
= 3549 3549
= 874 14171
imp 14744 89
all 14745
imp 14746 89
+ 14176 393
= 17 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14747 14753
imp 14754 89
imp 14755 89
imp 14168 14756
imp 14757 89
imp 14758 89
imp 444 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
= 10391 545
imp 13760 14768
imp 1173 14769
imp 14767 14770
imp 14743 14771
imp 14742 14772
all 14773
+ 14059 1
= 14775 661
imp 14776 89
all 14777
imp 14778 89
imp 14779 14098
= 4113 14058
imp 14781 89
all 14782
imp 14783 89
= 4533 14161
+ 4129 4137
= 169 14786
imp 14787 89
all 14788
imp 14789 89
imp 14790 469
all 14791
all 14792
s 14555
* 14794 5
s 14795
= 473 14796
imp 14797 89
all 14798
imp 14799 89
* 1 14796
+ 14801 240
= 17 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 14800 14807
imp 14808 89
imp 14809 89
imp 14793 14810
imp 14811 89
imp 14812 89
imp 444 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
imp 4558 14110
imp 14822 89
imp 14823 89
imp 14821 14824
imp 14825 89
imp 14826 89
imp 14785 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14784 14841
imp 14842 89
imp 14780 14843
imp 14844 89
= 13877 13877
= 473 14250
imp 14847 89
all 14848
imp 14849 89
+ 14255 240
= 17 14851
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
imp 14850 14856
imp 14857 89
imp 14858 89
imp 14247 14859
imp 14860 89
imp 14861 89
imp 444 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 660 9757
imp 14871 89
imp 14872 89
imp 444 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 7614
imp 4896 14882
imp 14870 14883
imp 14846 14884
imp 14845 14885
all 14886
all 14887
+ 14169 1
= 14889 1145
imp 14890 89
all 14891
imp 14892 89
imp 14893 10307
= 2296 13869
imp 14895 89
all 14896
imp 14897 89
= 5256 14240
+ 2312 1362
= 169 14900
imp 14901 89
all 14902
imp 14903 89
imp 14904 469
all 14905
all 14906
s 14683
* 14908 5
s 14909
= 473 14910
imp 14911 89
all 14912
imp 14913 89
* 1 14910
+ 14915 240
= 17 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 14914 14921
imp 14922 89
imp 14923 89
imp 14907 14924
imp 14925 89
imp 14926 89
imp 444 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
imp 5281 10314
imp 14936 89
imp 14937 89
imp 14935 14938
imp 14939 89
imp 14940 89
imp 14899 14941
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
imp 14898 14955
imp 14956 89
imp 14894 14957
imp 14958 89
imp 573 7663
imp 1453 14960
imp 14518 14961
imp 14482 14962
imp 14959 14963
all 14964
all 14965
all 14966
+ 14248 1
= 14968 474
imp 14969 89
all 14970
imp 14971 89
imp 14972 414
= 4451 14050
imp 14974 89
all 14975
imp 14976 89
= 5636 14483
+ 4467 4129
= 169 14979
imp 14980 89
all 14981
imp 14982 89
imp 14983 469
all 14984
all 14985
s 14786
* 14987 5
s 14988
= 473 14989
imp 14990 89
all 14991
imp 14992 89
* 1 14989
+ 14994 240
= 17 14995
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14993 15000
imp 15001 89
imp 15002 89
imp 14986 15003
imp 15004 89
imp 15005 89
imp 444 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 5661 3253
imp 15015 89
imp 15016 89
imp 15014 15017
imp 15018 89
imp 15019 89
imp 14978 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
imp 14977 15034
imp 15035 89
imp 14973 15036
imp 15037 89
imp 4233 3348
imp 14590 15039
imp 14554 15040
imp 15038 15041
all 15042
all 15043
all 15044
all 15045
+ 14491 1
= 15047 545
imp 15048 89
all 15049
imp 15050 89
imp 15051 414
= 2098 14161
imp 15053 89
all 15054
imp 15055 89
= 2103 14555
+ 5190 2312
= 169 15058
imp 15059 89
all 15060
imp 15061 89
imp 15062 469
all 15063
all 15064
s 14900
* 15066 5
s 15067
= 473 15068
imp 15069 89
all 15070
imp 15071 89
* 1 15068
+ 15073 240
= 17 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15072 15079
imp 15080 89
imp 15081 89
imp 15065 15082
imp 15083 89
imp 15084 89
imp 444 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15093 3256
imp 15094 89
imp 15095 89
imp 15057 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
imp 15056 15110
imp 15111 89
imp 15052 15112
imp 15113 89
= 3278 14050
imp 14718 3349
imp 15115 15116
imp 15114 15117
all 15118
all 15119
all 15120
all 15121
all 15122
spec 3358 3557 7549
spec 15123 400 15124
spec 15046 389 15125
spec 14967 604 15126
spec 14888 127 15127
spec 14774 112 15128
spec 14671 5 15129
mp 14542 15130 7549
refl 3557
law 15132
mp 14470 15131 15133
mp 13905 15134 7549
mp 14049 15135 7549
mp 1669 15136 7549
refl 13860
law 15138
subst 14469 13860 127 15137 15139
refl 13868
law 15141
subst 14468 127 13860 15140 15142
subst 13866 13868 545 14465 15143
* 389 398
* 112 15145
* 17 15146
* 5 15147
= 1 13865
* 112 389
* 17 15150
* 5 15151
* 15152 398
* 127 398
* 112 15154
* 17 15155
* 15156 393
= 15157 1
* 15151 398
* 5 15159
* 15155 393
* 17 15161
= 15162 70
= 15161 1
* 15150 398
* 17 15165
* 15154 393
* 112 15167
= 15168 2725
* 15154 1
* 398 1
* 127 15171
= 15170 15172
* 240 5
* 15174 1
* 240 59
= 15175 15176
all 15177
spec 86 112 7549
spec 15178 389 15179
spec 15173 398 15180
refl 15166
law 15182
subst 15169 15165 15146 15181 15183
* 15155 1
* 112 15170
= 15185 15186
* 13741 1
* 127 59
= 15188 15189
all 15190
spec 86 17 7549
spec 15191 15150 15192
spec 15187 398 15193
subst 15164 15166 15147 15184 15194
refl 15160
law 15196
subst 15163 15159 15147 15195 15197
* 15156 1
* 17 15185
= 15199 15200
spec 9980 15151 9981
spec 15201 398 15202
subst 15158 15160 15148 15198 15203
= 13865 10013
= 13864 1
* 5 15150
* 17 15207
* 17 15154
* 112 15209
= 15210 1
* 9955 15150
* 17 112
* 15213 1
* 17 2725
= 15214 15215
spec 9980 17 9981
spec 15216 15150 15217
* 69 15150
* 766 15154
* 1 15154
= 15220 15221
= 2725 3717
spec 66 17 7549
spec 15223 5 15224
refl 15219
law 15226
subst 15222 69 9955 15225 15227
= 1 15220
* 112 70
= 4002 15230
spec 15191 5 15192
spec 15231 15150 15232
subst 15229 15219 15208 15233 15227
subst 15211 15219 15212 15228 15234
subst 15211 15212 15152 15218 15235
= 13864 2725
= 13863 1
* 5 112
* 15239 389
* 13867 1
* 17 14664
= 15241 15242
spec 9980 112 9981
spec 15243 389 15244
* 1 398
= 13863 15246
= 14664 10171
spec 66 112 7549
spec 15248 5 15249
subst 15247 148 15239 15250 15139
subst 15238 15240 15207 15245 15251
refl 13861
law 15253
subst 15237 13860 15207 15252 15254
subst 15206 15208 15152 15236 15255
refl 13862
law 15257
subst 15205 13861 15152 15256 15258
subst 13866 15153 15148 15204 15259
subst 15149 13862 15148 15260 15258
* 5 15213
* 15145 15262
* 398 393
* 112 127
* 17 15265
* 15264 15266
= 15267 1
* 112 398
* 17 15269
* 5 15270
* 389 15271
* 127 393
* 112 15273
* 17 15274
* 398 15275
= 15276 1
* 389 15270
* 5 15278
* 398 15274
* 17 15280
= 15281 70
= 15280 1
* 389 15269
* 17 15284
* 398 15273
* 112 15286
= 15287 2725
= 15286 1
* 5873 398
* 5532 393
= 15291 10013
= 15171 15246
spec 66 389 7549
spec 15293 112 15294
refl 15290
law 15296
subst 15292 5873 15150 15295 15297
= 1 15291
* 398 14664
= 5533 15300
* 9984 1
* 393 59
= 15302 15303
all 15304
spec 86 389 7549
spec 15305 112 15306
spec 15301 398 15307
subst 15299 15290 15284 15308 15297
subst 15289 15290 15165 15298 15309
subst 15289 15165 15146 15181 15310
refl 15285
law 15312
subst 15288 15284 15146 15311 15313
* 17 389
* 15315 15269
* 15269 1
* 112 15171
= 15317 15318
spec 15191 389 15192
spec 15319 15269 15320
* 389 17
* 15322 15269
* 398 112
* 15324 15273
* 1 15273
= 15325 15326
spec 15293 17 15294
refl 15323
law 15329
subst 15327 15322 15315 15328 15330
= 1 15325
* 15324 1
* 398 2725
= 15333 15334
spec 15305 17 15306
spec 15335 15269 15336
subst 15332 15323 15278 15337 15330
subst 15283 15323 15316 15331 15338
subst 15283 15316 15285 15321 15339
subst 15283 15285 15147 15314 15340
refl 15279
law 15342
subst 15282 15278 15147 15341 15343
* 3657 15270
* 17 398
* 15346 1
* 17 15171
= 15347 15348
spec 9980 389 9981
spec 15349 15270 15350
* 389 5
* 15352 15270
* 398 17
* 15354 15274
* 1 15274
= 15355 15356
spec 15293 5 15294
refl 15353
law 15359
subst 15357 15352 3657 15358 15360
= 1 15355
* 15354 1
* 398 70
= 15363 15364
spec 15305 5 15306
spec 15365 15270 15366
subst 15362 15353 15272 15367 15360
subst 15277 15353 15345 15361 15368
subst 15277 15345 15279 15351 15369
subst 15277 15279 15148 15344 15370
* 398 15262
* 389 15372
* 393 15266
* 398 15374
= 15375 15171
= 15374 1
* 398 15213
* 5 15378
* 393 15265
* 17 15380
= 15381 70
= 15380 1
* 17 15324
* 393 127
* 112 15385
= 15386 2725
= 10021 10013
spec 66 398 7549
spec 15388 112 15389
refl 15384
law 15391
subst 15387 15324 15269 15390 15392
* 15346 112
* 112 393
* 15395 1
* 112 10021
= 15396 15397
spec 15191 398 15192
spec 15398 112 15399
* 15354 112
* 393 112
* 15402 127
= 15403 10171
spec 15388 17 15389
refl 15401
law 15406
subst 15404 15354 15346 15405 15407
= 1 15403
* 15402 1
* 393 2725
= 15410 15411
all 10034
spec 86 398 7549
spec 15413 17 15414
spec 15412 112 15415
subst 15409 15401 15378 15416 15407
subst 15383 15401 15394 15408 15417
subst 15383 15394 15384 15400 15418
subst 15383 15384 15270 15393 15419
refl 15379
law 15421
subst 15382 15378 15270 15420 15422
* 3687 15213
* 17 393
* 15425 1
* 17 10021
= 15426 15427
spec 9980 398 9981
spec 15428 15213 15429
* 398 5
* 15431 15213
* 8358 15265
* 1 15265
= 15433 15434
spec 15388 5 15389
refl 15432
law 15437
subst 15435 15431 3687 15436 15438
= 1 15433
* 393 70
= 8359 15441
spec 15413 5 15414
spec 15442 15213 15443
subst 15440 15432 15372 15444 15438
subst 15377 15432 15424 15439 15445
subst 15377 15424 15379 15430 15446
subst 15377 15379 15271 15423 15447
refl 15373
law 15449
subst 15376 15372 15271 15448 15450
* 15264 1
* 398 10021
= 15452 15453
spec 15305 398 15306
spec 15454 15262 15455
subst 15268 15373 15272 15451 15456
subst 15268 15272 15148 15371 15457
* 15145 767
* 15264 13853
= 15460 15452
= 13853 1
* 15213 5
* 15265 17
= 15464 1
* 17 15239
* 112 13867
= 15467 1
* 9955 112
spec 15216 112 15217
* 69 112
* 766 127
= 15472 10171
refl 15471
law 15474
subst 15473 69 9955 15225 15475
= 1 15472
spec 15231 112 15232
subst 15477 15471 15466 15478 15475
subst 15468 15471 15469 15476 15479
subst 15468 15469 15262 15470 15480
* 17 148
* 112 146
= 15483 2725
refl 15482
law 15485
subst 15484 148 15239 15250 15486
* 15265 1
* 112 14664
= 15488 15489
spec 15191 112 15192
spec 15490 5 15491
subst 15465 15482 15466 15487 15492
subst 15465 15466 15262 15481 15493
= 13853 10067
spec 15248 17 15249
refl 767
law 15497
subst 15495 766 15213 15496 15498
subst 15462 15463 15262 15494 15499
refl 15459
law 15501
subst 15461 767 15262 15500 15502
* 1 13853
= 13857 15504
spec 15388 389 15389
refl 13856
law 15507
subst 15505 8133 15145 15506 15508
subst 13859 15459 15263 15503 15509
subst 13859 15263 15148 15458 15510
subst 13859 15148 13862 15261 15511
subst 13859 13862 545 15144 15512
subst 13858 13856 545 15513 15508
* 69 393
* 112 15515
* 15516 857
* 766 857
* 127 15518
* 15519 427
= 15520 1
* 14466 857
+ 661 429
= 169 15523
imp 15524 89
all 15525
imp 15526 89
imp 15527 469
all 15528
all 15529
+ 503 616
s 15531
* 15532 5
s 15533
= 3932 15534
imp 15535 89
all 15536
imp 15537 89
* 1 15534
+ 15539 398
= 17 15540
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
imp 15538 15545
imp 15546 89
imp 15547 89
imp 15530 15548
imp 15549 89
imp 15550 89
imp 444 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
= 14416 427
= 1627 616
imp 15561 89
all 15562
imp 15563 89
imp 15564 14098
= 1052 604
imp 15566 89
all 15567
imp 15568 89
= 1428 616
imp 1453 14110
imp 15571 89
imp 15572 89
imp 1658 15573
imp 15574 89
imp 15575 89
imp 15570 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
imp 15569 15590
imp 15591 89
imp 15565 15592
imp 15593 89
= 2560 503
imp 15595 89
all 15596
imp 15597 89
imp 15598 10307
= 4192 406
imp 15600 89
all 15601
imp 15602 89
= 4197 503
imp 4233 10314
imp 15605 89
imp 15606 89
imp 2594 15607
imp 15608 89
imp 15609 89
imp 15604 15610
imp 15611 89
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
imp 15603 15624
imp 15625 89
imp 15599 15626
imp 15627 89
= 14419 604
+ 1145 661
= 169 15630
imp 15631 89
all 15632
imp 15633 89
imp 15634 469
all 15635
all 15636
+ 429 503
s 15638
* 15639 5
s 15640
= 372 15641
imp 15642 89
all 15643
imp 15644 89
* 1 15641
+ 15646 112
= 17 15647
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
imp 15645 15652
imp 15653 89
imp 15654 89
imp 15637 15655
imp 15656 89
imp 15657 89
imp 444 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
all 15664
imp 15665 89
* 14664 427
= 15667 389
imp 15666 15668
imp 14663 15669
imp 14025 15670
imp 15629 15671
imp 15628 15672
= 420 429
imp 15674 89
all 15675
imp 15676 89
imp 15677 10572
= 1345 400
imp 15679 89
all 15680
imp 15681 89
= 2378 429
imp 2403 10584
imp 15684 89
imp 15685 89
imp 502 15686
imp 15687 89
imp 15688 89
imp 15683 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
all 15701
imp 15702 89
imp 15682 15703
imp 15704 89
imp 15678 15705
imp 15706 89
+ 503 3410
= 15708 406
+ 474 1145
= 169 15710
imp 15711 89
all 15712
imp 15713 89
imp 15714 469
all 15715
all 15716
s 15523
* 15718 5
s 15719
= 372 15720
imp 15721 89
all 15722
imp 15723 89
* 1 15720
+ 15725 112
= 17 15726
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
imp 15724 15731
imp 15732 89
imp 15733 89
imp 15717 15734
imp 15735 89
imp 15736 89
imp 444 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
= 7905 398
imp 15745 15746
imp 1173 15747
imp 14160 15748
imp 15709 15749
imp 15707 15750
all 15751
= 1061 661
imp 15753 89
all 15754
imp 15755 89
= 406 0
imp 15756 15757
= 4113 616
imp 15759 89
all 15760
imp 15761 89
= 4533 661
* 59 429
= 15764 17
imp 15765 89
imp 573 15766
imp 15767 89
imp 15768 89
imp 4558 15769
imp 15770 89
imp 15771 89
imp 1104 15772
imp 15773 89
imp 15774 89
imp 15763 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
imp 15762 15789
imp 15790 89
imp 15758 15791
imp 15792 89
+ 429 15531
= 15794 400
+ 1076 474
= 169 15796
imp 15797 89
all 15798
imp 15799 89
imp 15800 469
all 15801
all 15802
s 15630
* 15804 5
s 15805
= 372 15806
imp 15807 89
all 15808
imp 15809 89
* 1 15806
+ 15811 112
= 17 15812
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
imp 15810 15817
imp 15818 89
imp 15819 89
imp 15803 15820
imp 15821 89
imp 15822 89
imp 444 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 8162
imp 4896 15832
imp 5119 15833
imp 15795 15834
imp 15793 15835
all 15836
all 15837
= 4823 1145
imp 15839 89
all 15840
imp 15841 89
= 400 0
imp 15842 15843
= 2296 503
imp 15845 89
all 15846
imp 15847 89
= 5256 1145
* 59 661
= 15850 17
imp 15851 89
imp 573 15852
imp 15853 89
imp 15854 89
imp 5281 15855
imp 15856 89
imp 15857 89
imp 4853 15858
imp 15859 89
imp 15860 89
imp 15849 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 15848 15875
imp 15876 89
imp 15844 15877
imp 15878 89
imp 573 14106
imp 1453 15880
imp 1658 15881
imp 15570 15882
imp 15879 15883
all 15884
all 15885
all 15886
= 1355 474
imp 15888 89
all 15889
imp 15890 89
imp 15891 414
= 4451 429
imp 15893 89
all 15894
imp 15895 89
= 5636 474
imp 1397 15017
imp 15898 89
imp 15899 89
imp 15897 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
imp 15896 15914
imp 15915 89
imp 15892 15916
imp 15917 89
imp 2594 15039
imp 15604 15919
imp 15918 15920
all 15921
all 15922
all 15923
all 15924
spec 14406 400 14407
spec 15925 857 15926
spec 15887 3418 15927
spec 15838 545 15928
spec 15752 112 15929
spec 15673 240 15930
mp 15594 15931 7549
mp 15560 15932 7549
mp 13929 15933 7549
mp 14049 15934 7549
mp 15559 15935 7549
* 127 545
* 15937 427
= 15667 15938
= 1 15518
= 3418 3418
s 11978
+ 15942 1
= 15943 400
imp 15944 89
all 15945
imp 15946 89
imp 15947 8154
= 409 11978
imp 15949 89
all 15950
imp 15951 89
= 4884 15638
+ 445 1076
= 169 15954
imp 15955 89
all 15956
imp 15957 89
imp 15958 469
all 15959
all 15960
s 15710
* 15962 5
s 15963
= 473 15964
imp 15965 89
all 15966
imp 15967 89
* 1 15964
+ 15969 240
= 17 15970
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
imp 15968 15975
imp 15976 89
imp 15977 89
imp 15961 15978
imp 15979 89
imp 15980 89
imp 444 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
imp 4896 8166
imp 15990 89
imp 15991 89
imp 15989 15992
imp 15993 89
imp 15994 89
imp 15953 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
imp 15952 16009
imp 16010 89
imp 15948 16011
imp 16012 89
s 3410
+ 16014 1
= 16015 616
imp 16016 89
all 16017
imp 16018 89
imp 16019 14098
= 1052 3410
imp 16021 89
all 16022
imp 16023 89
= 1428 15523
+ 1068 445
= 169 16026
imp 16027 89
all 16028
imp 16029 89
imp 16030 469
all 16031
all 16032
s 15796
* 16034 5
s 16035
= 473 16036
imp 16037 89
all 16038
imp 16039 89
* 1 16036
+ 16041 240
= 17 16042
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
imp 16040 16047
imp 16048 89
imp 16049 89
imp 16033 16050
imp 16051 89
imp 16052 89
imp 444 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 16061 15573
imp 16062 89
imp 16063 89
imp 16025 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
all 16076
imp 16077 89
imp 16024 16078
imp 16079 89
imp 16020 16080
imp 16081 89
= 11978 11978
= 874 15641
imp 16084 89
all 16085
imp 16086 89
+ 15646 393
= 17 16088
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
imp 16087 16093
imp 16094 89
imp 16095 89
imp 15637 16096
imp 16097 89
imp 16098 89
imp 444 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
* 2725 857
= 16108 545
imp 13789 16109
imp 14049 16110
imp 16107 16111
imp 16083 16112
imp 16082 16113
+ 15532 1
= 16115 503
imp 16116 89
all 16117
imp 16118 89
imp 16119 10307
= 4192 15531
imp 16121 89
all 16122
imp 16123 89
= 4197 15630
+ 4137 1068
= 169 16126
imp 16127 89
all 16128
imp 16129 89
imp 16130 469
all 16131
all 16132
s 15954
* 16134 5
s 16135
= 473 16136
imp 16137 89
all 16138
imp 16139 89
* 1 16136
+ 16141 240
= 17 16142
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
imp 16140 16147
imp 16148 89
imp 16149 89
imp 16133 16150
imp 16151 89
imp 16152 89
imp 444 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
imp 16161 15607
imp 16162 89
imp 16163 89
imp 16125 16164
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16124 16178
imp 16179 89
imp 16120 16180
imp 16181 89
= 3410 3410
= 1902 15720
imp 16184 89
all 16185
imp 16186 89
+ 15725 857
= 17 16188
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
imp 16187 16193
imp 16194 89
imp 16195 89
imp 15717 16196
imp 16197 89
imp 16198 89
imp 444 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
= 7662 389
imp 13760 16208
imp 689 16209
imp 16207 16210
imp 16183 16211
imp 16182 16212
all 16213
+ 15639 1
= 16215 429
imp 16216 89
all 16217
imp 16218 89
imp 16219 10572
= 1345 15638
imp 16221 89
all 16222
imp 16223 89
= 2378 15710
+ 1362 4137
= 169 16226
imp 16227 89
all 16228
imp 16229 89
imp 16230 469
all 16231
all 16232
s 16026
* 16234 5
s 16235
= 473 16236
imp 16237 89
all 16238
imp 16239 89
* 1 16236
+ 16241 240
= 17 16242
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
imp 16240 16247
imp 16248 89
imp 16249 89
imp 16233 16250
imp 16251 89
imp 16252 89
imp 444 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
imp 16261 15686
imp 16262 89
imp 16263 89
imp 16225 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16224 16278
imp 16279 89
imp 16220 16280
imp 16281 89
= 15531 15531
= 473 15806
imp 16284 89
all 16285
imp 16286 89
+ 15811 240
= 17 16288
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
imp 16287 16293
imp 16294 89
imp 16295 89
imp 15803 16296
imp 16297 89
imp 16298 89
imp 444 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 14881 7906
imp 1173 16308
imp 16307 16309
imp 16283 16310
imp 16282 16311
all 16312
all 16313
+ 15718 1
= 16315 661
imp 16316 89
all 16317
imp 16318 89
imp 16319 15757
= 4113 15523
imp 16321 89
all 16322
imp 16323 89
= 4533 15796
+ 4129 1362
= 169 16326
imp 16327 89
all 16328
imp 16329 89
imp 16330 469
all 16331
all 16332
s 16126
* 16334 5
s 16335
= 473 16336
imp 16337 89
all 16338
imp 16339 89
* 1 16336
+ 16341 240
= 17 16342
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
imp 16340 16347
imp 16348 89
imp 16349 89
imp 16333 16350
imp 16351 89
imp 16352 89
imp 444 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 16361 15772
imp 16362 89
imp 16363 89
imp 16325 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16324 16378
imp 16379 89
imp 16320 16380
imp 16381 89
imp 573 8162
imp 4896 16383
imp 15989 16384
imp 15953 16385
imp 16382 16386
all 16387
all 16388
all 16389
+ 15804 1
= 16391 1145
imp 16392 89
all 16393
imp 16394 89
imp 16395 414
= 2296 15630
imp 16397 89
all 16398
imp 16399 89
= 5256 15954
+ 2312 4129
= 169 16402
imp 16403 89
all 16404
imp 16405 89
imp 16406 469
all 16407
all 16408
s 16226
* 16410 5
s 16411
= 473 16412
imp 16413 89
all 16414
imp 16415 89
* 1 16412
+ 16417 240
= 17 16418
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
imp 16416 16423
imp 16424 89
imp 16425 89
imp 16409 16426
imp 16427 89
imp 16428 89
imp 444 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
imp 16437 14337
imp 16438 89
imp 16439 89
imp 16401 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
all 16452
imp 16453 89
imp 16400 16454
imp 16455 89
imp 16396 16456
imp 16457 89
imp 16061 14359
imp 16025 16459
imp 16458 16460
all 16461
all 16462
all 16463
all 16464
+ 15962 1
= 16466 545
imp 16467 89
all 16468
imp 16469 89
imp 16470 414
= 2098 15710
imp 16472 89
all 16473
imp 16474 89
= 2103 16026
+ 4467 2312
= 169 16477
imp 16478 89
all 16479
imp 16480 89
imp 16481 469
all 16482
all 16483
s 16326
* 16485 5
s 16486
= 473 16487
imp 16488 89
all 16489
imp 16490 89
* 1 16487
+ 16492 240
= 17 16493
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
imp 16491 16498
imp 16499 89
imp 16500 89
imp 16484 16501
imp 16502 89
imp 16503 89
imp 444 16504
imp 16505 89
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
all 16510
imp 16511 89
imp 16512 3256
imp 16513 89
imp 16514 89
imp 16476 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16475 16529
imp 16530 89
imp 16471 16531
imp 16532 89
= 3278 15630
imp 16161 3349
imp 16534 16535
imp 16533 16536
all 16537
all 16538
all 16539
all 16540
all 16541
spec 3358 3418 7549
spec 16542 406 16543
spec 16465 393 16544
spec 16390 604 16545
spec 16314 240 16546
spec 16214 17 16547
spec 16114 5 16548
mp 16013 16549 7549
refl 3418
law 16551
mp 15941 16550 16552
mp 15559 16553 7549
mp 1936 16554 7549
mp 1669 16555 7549
refl 15515
law 16557
subst 15940 15515 240 16556 16558
refl 15522
law 16560
subst 15939 240 15515 16559 16561
subst 15521 15522 545 15936 16562
* 112 9948
* 17 16564
* 5 16565
= 1 15520
* 17 15395
* 5 16568
* 16569 857
* 127 857
* 112 16571
* 17 16572
* 16573 427
= 16574 1
* 16568 857
* 5 16576
* 16572 427
* 17 16578
= 16579 70
= 16578 1
* 15395 857
* 17 16582
* 16571 427
* 112 16584
= 16585 2725
* 16571 1
* 127 9618
= 16587 16588
spec 15178 393 15179
spec 16589 857 16590
refl 16583
law 16592
subst 16586 16582 16564 16591 16593
* 16572 1
* 112 16587
= 16595 16596
spec 15191 15395 15192
spec 16597 857 16598
subst 16581 16583 16565 16594 16599
refl 16577
law 16601
subst 16580 16576 16565 16600 16602
* 16573 1
* 17 16595
= 16604 16605
spec 9980 16568 9981
spec 16606 857 16607
subst 16575 16577 16566 16603 16608
= 15520 9988
= 15519 1
* 5 15425
* 112 16612
* 112 857
* 17 16614
* 127 16615
= 16616 1
* 112 15425
* 5 16618
* 127 16614
* 17 16620
= 16621 70
= 16620 1
* 15213 393
spec 15490 393 15491
* 766 393
* 2652 857
= 16627 9990
refl 16626
law 16629
subst 16628 766 15213 15496 16630
= 1 16627
* 127 2725
= 2653 16633
spec 15178 17 15179
spec 16634 393 16635
subst 16632 16626 16618 16636 16630
subst 16623 16626 16624 16631 16637
subst 16623 16624 16568 16625 16638
refl 16619
law 16640
subst 16622 16618 16568 16639 16641
* 15239 15425
spec 15243 15425 15244
* 148 15425
* 146 16614
* 1 16614
= 16646 16647
refl 16645
law 16649
subst 16648 148 15239 15250 16650
= 1 16646
* 146 1
* 127 70
= 16653 16654
spec 15178 5 15179
spec 16655 15425 16656
subst 16652 16645 16613 16657 16650
subst 16617 16645 16643 16651 16658
subst 16617 16643 16619 16644 16659
subst 16617 16619 16569 16642 16660
= 15519 14664
= 15518 1
* 9955 393
spec 15216 393 15217
= 15518 9990
subst 16666 69 9955 15225 16558
subst 16663 16664 16612 16665 16667
refl 15516
law 16669
subst 16662 15515 16612 16668 16670
subst 16611 16613 16569 16661 16671
refl 15517
law 16673
subst 16610 15516 16569 16672 16674
subst 15521 16570 16566 16609 16675
subst 16567 15517 16566 16676 16674
* 9948 15262
* 9954 15266
= 16679 1
* 5 16615
* 393 16681
* 127 427
* 112 16683
* 17 16684
* 857 16685
= 16686 1
* 393 16615
* 5 16688
* 857 16684
* 17 16690
= 16691 70
= 16690 1
* 393 16614
* 17 16694
* 857 16683
* 112 16696
= 16697 2725
= 16696 1
* 15402 857
* 857 127
* 16701 427
= 16702 9988
spec 9991 112 9992
refl 16700
law 16705
subst 16703 15402 15395 16704 16706
= 1 16702
* 16701 1
* 857 14664
= 16709 16710
spec 10003 112 10004
spec 16711 857 16712
subst 16708 16700 16694 16713 16706
subst 16699 16700 16582 16707 16714
subst 16699 16582 16564 16591 16715
refl 16695
law 16717
subst 16698 16694 16564 16716 16718
* 15425 16614
* 16614 1
* 112 9618
= 16721 16722
spec 15191 393 15192
spec 16723 16614 16724
* 8358 16614
* 857 112
* 16727 16683
* 1 16683
= 16728 16729
spec 9991 17 9992
refl 16726
law 16732
subst 16730 8358 15425 16731 16733
= 1 16728
* 16727 1
* 857 2725
= 16736 16737
spec 10003 17 10004
spec 16738 16614 16739
subst 16735 16726 16688 16740 16733
subst 16693 16726 16720 16734 16741
subst 16693 16720 16695 16725 16742
subst 16693 16695 16565 16719 16743
refl 16689
law 16745
subst 16692 16688 16565 16744 16746
* 9971 16615
spec 9976 16615 9982
* 9984 16615
* 9986 16684
* 1 16684
= 16751 16752
refl 16750
law 16754
subst 16753 9984 9971 9993 16755
= 1 16751
spec 10000 16615 10005
subst 16757 16750 16682 16758 16755
subst 16687 16750 16748 16756 16759
subst 16687 16748 16689 16749 16760
subst 16687 16689 16566 16747 16761
* 857 15262
* 393 16763
* 427 15266
* 857 16765
= 16766 9618
= 16765 1
* 857 15213
* 5 16769
* 427 15265
* 17 16771
= 16772 70
= 16771 1
* 17 16727
* 427 127
* 112 16776
= 16777 2725
spec 10052 112 10053
refl 16775
law 16780
subst 16778 16727 16614 16779 16781
* 9973 112
* 112 427
* 16784 1
* 112 10051
= 16785 16786
spec 15191 857 15192
spec 16787 112 16788
* 9986 112
* 427 112
* 16791 127
= 16792 10171
spec 10052 17 10053
refl 16790
law 16795
subst 16793 9986 9973 16794 16796
= 1 16792
* 16791 1
* 427 2725
= 16799 16800
spec 10078 17 10079
spec 16801 112 16802
subst 16798 16790 16769 16803 16796
subst 16774 16790 16783 16797 16804
subst 16774 16783 16775 16789 16805
subst 16774 16775 16615 16782 16806
refl 16770
law 16808
subst 16773 16769 16615 16807 16809
* 9958 15213
* 9961 1
* 17 10051
= 16812 16813
spec 9980 857 9981
spec 16814 15213 16815
* 10023 15213
* 10048 15265
= 16818 15434
refl 16817
law 16820
subst 16819 10023 9958 10054 16821
= 1 16818
* 10048 1
* 427 70
= 16824 16825
spec 10078 5 10079
spec 16826 15213 16827
subst 16823 16817 16763 16828 16821
subst 16768 16817 16811 16822 16829
subst 16768 16811 16770 16816 16830
subst 16768 16770 16681 16810 16831
refl 16764
law 16833
subst 16767 16763 16681 16832 16834
spec 10091 15262 10092
subst 16680 16764 16682 16835 16836
subst 16680 16682 16566 16762 16837
* 9948 767
* 9954 13853
= 16840 10089
refl 16839
law 16842
subst 16841 767 15262 15500 16843
= 13854 15504
* 9609 767
refl 16846
law 16847
subst 16845 9609 9948 10107 16848
subst 13855 16839 16678 16844 16849
subst 13855 16678 16566 16838 16850
subst 13855 16566 15517 16677 16851
subst 13855 15517 545 16563 16852
subst 13855 545 13856 15514 16853
subst 13852 767 193 7549 16854
mp 13836 13850 16855
mp 13833 7549 16856
intro 16857
gen 16858
mp 13711 13832 16859
intro 16860
dne 16861
mp 13708 7549 16862
intro 16863
gen 16864
mp 13704 13705 16865
intro 16866
dne 16867
mp 13707 7549 16868
intro 16869
gen 16870
mp 13704 13705 16871
intro 16872
dne 16873
mp 13706 7549 16874
intro 16875
gen 16876
mp 13704 13705 16877
intro 16878
dne 16879
mp 13678 7549 16880
intro 16881
gen 16882
mp 13675 13677 16883
intro 16884
dne 16885
mp 13637 7549 16886
intro 16887
gen 16888
mp 13635 13636 16889
intro 16890
dne 16891
mp 13598 7549 16892
intro 16893
gen 16894
mp 13596 13597 16895
intro 16896
dne 16897
intro 16898
intro 16899
intro 16900
intro 16901
intro 16902
gen 16903
gen 16904
gen 16905
gen 16906
gen 16907
gen 16908
gen 16909
gen 16910
mp 3623 13583 16911
intro 16912
mp 3274 7549 7549
intro 16914
intro 16915
mp 3276 7549 16916
intro 16917
dne 16918
spec 2100 112 7549
mp 3279 16920 7549
intro 16921
mp 2102 16919 16922
* 69 240
= 16924 112
* 766 545
= 16926 127
* 2652 389
= 16928 240
* 2255 398
= 16930 545
* 5024 393
= 16932 1
= 1 389
= 874 2114
imp 16935 89
all 16936
imp 16937 89
+ 2119 393
= 17 16939
imp 16940 89
all 16941
imp 16942 89
imp 16943 89
imp 16938 16944
imp 16945 89
imp 16946 89
imp 2111 16947
imp 16948 89
imp 16949 89
imp 444 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
= 1902 512
imp 16959 89
all 16960
imp 16961 89
+ 517 857
= 17 16963
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
imp 16962 16968
imp 16969 89
imp 16970 89
imp 510 16971
imp 16972 89
imp 16973 89
imp 444 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
= 389 1
imp 13702 16983
imp 16982 16984
imp 13819 104
imp 1669 16986
all 16987
spec 3245 857 7549
spec 16988 545 16989
spec 16985 17 16990
mp 16958 16991 7549
mp 2139 16992 7549
refl 545
law 16994
subst 16934 545 17 16993 16995
* 12675 393
= 16997 112
= 1 545
= 3932 1789
imp 17000 89
all 17001
imp 17002 89
+ 1794 398
= 17 17004
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
imp 17003 17009
imp 17010 89
imp 17011 89
imp 2142 17012
imp 17013 89
imp 17014 89
imp 444 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
= 372 2114
imp 17024 89
all 17025
imp 17026 89
+ 2119 112
= 17 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 17027 17033
imp 17034 89
imp 17035 89
imp 2111 17036
imp 17037 89
imp 17038 89
imp 444 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
= 545 1
imp 17047 17048
imp 16958 17049
imp 13702 104
imp 537 17051
all 17052
spec 3245 393 7549
spec 17053 240 17054
spec 17050 5 17055
mp 17023 17056 7549
mp 2153 17057 7549
refl 240
law 17059
subst 16999 240 5 17058 17060
* 70 393
= 17062 112
= 1 240
= 169 604
imp 17065 89
all 17066
imp 17067 89
imp 17068 469
all 17069
all 17070
* 1901 5
s 17072
= 372 17073
imp 17074 89
all 17075
imp 17076 89
* 1 17073
+ 17078 112
= 17 17079
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 17077 17084
imp 17085 89
imp 17086 89
imp 17071 17087
imp 17088 89
imp 17089 89
imp 444 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
= 2092 17073
imp 17099 89
all 17100
imp 17101 89
+ 17078 389
= 17 17103
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
imp 17102 17108
imp 17109 89
imp 17110 89
imp 17071 17111
imp 17112 89
imp 17113 89
imp 444 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 625 7590
imp 17123 89
imp 17124 89
imp 444 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
= 372 628
imp 17134 89
all 17135
imp 17136 89
+ 633 112
= 17 17138
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
imp 17137 17143
imp 17144 89
imp 17145 89
imp 625 17146
imp 17147 89
imp 17148 89
imp 444 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
all 17155
imp 17156 89
= 240 1
imp 17157 17158
imp 17133 17159
= 372 1789
imp 17161 89
all 17162
imp 17163 89
+ 1794 112
= 17 17165
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
imp 17164 17170
imp 17171 89
imp 17172 89
imp 2142 17173
imp 17174 89
imp 17175 89
imp 444 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
imp 17184 104
imp 2153 17185
all 17186
spec 3245 389 7549
spec 17187 127 17188
spec 17160 1 17189
mp 17122 17190 7549
imp 2946 469
all 17192
all 17193
* 261 5
s 17195
= 239 17196
imp 17197 89
all 17198
imp 17199 89
* 1 17196
+ 17201 127
= 17 17202
imp 17203 89
all 17204
imp 17205 89
imp 17206 89
imp 17200 17207
imp 17208 89
imp 17209 89
imp 17194 17210
imp 17211 89
imp 17212 89
imp 444 17213
imp 17214 89
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
= 2103 13676
+ 1 127
= 17223 12040
= 127 398
imp 17224 17225
+ 1 240
= 17227 13
= 240 5
imp 17228 17229
all 17230
spec 46 112 7549
spec 17231 389 17232
spec 17226 393 17233
= 8213 1
+ 857 398
= 1 17236
refl 13676
law 17238
subst 17237 13676 857 7549 17239
subst 17235 857 13676 17240 7549
mp 17222 17234 17241
subst 17221 112 389 17242 7549
mp 17098 17191 17243
refl 127
law 17245
subst 17064 127 1 17244 17246
subst 17063 1 127 17247 7549
subst 16998 5 240 17061 17248
subst 16933 17 545 16996 17249
intro 17250
mp 3249 7549 7549
intro 17252
intro 17253
mp 3251 7549 17254
intro 17255
dne 17256
mp 3249 17251 17257
intro 17258
mp 573 7549 7549
intro 17260
intro 17261
mp 3251 7549 17262
intro 17263
dne 17264
mp 573 17259 17265
intro 17266
mp 3252 7549 7549
intro 17268
intro 17269
mp 3254 7549 17270
intro 17271
dne 17272
mp 3252 17267 17273
intro 17274
mp 2153 7549 7549
intro 17276
intro 17277
mp 3254 7549 17278
intro 17279
dne 17280
mp 2153 17275 17281
intro 17282
mp 3255 7549 7549
intro 17284
intro 17285
mp 3257 7549 17286
intro 17287
dne 17288
mp 3255 17283 17289
intro 17290
mp 2139 7549 7549
intro 17292
intro 17293
mp 3257 7549 17294
intro 17295
dne 17296
mp 2139 17291 17297
intro 17298
mp 3258 7549 7549
intro 17300
intro 17301
mp 3260 7549 17302
intro 17303
dne 17304
mp 3258 17299 17305
intro 17306
mp 2104 7549 7549
intro 17308
intro 17309
mp 3260 7549 17310
intro 17311
dne 17312
mp 2104 17307 17313
intro 17314
mp 3261 17315 7549
mp 16931 7549 17316
intro 17317
gen 17318
mp 3263 7549 17319
intro 17320
dne 17321
mp 16929 7549 17322
intro 17323
gen 17324
mp 3266 7549 17325
intro 17326
dne 17327
mp 16927 7549 17328
intro 17329
gen 17330
mp 3269 7549 17331
intro 17332
dne 17333
mp 16925 7549 17334
intro 17335
gen 17336
mp 3272 16923 17337
intro 17338
dne 17339
intro 17340
intro 17341
intro 17342
intro 17343
intro 17344
gen 17345
gen 17346
gen 17347
gen 17348
gen 17349
gen 17350
gen 17351
mp 3359 16913 17352
intro 17353
imp 12439 469
all 17355
all 17356
imp 17357 12459
imp 17358 89
imp 17359 89
imp 444 17360
imp 17361 89
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
all 17366
imp 17367 89
imp 17357 12483
imp 17369 89
imp 17370 89
imp 444 17371
imp 17372 89
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 17379 104
imp 17368 17380
all 17381
all 17382
imp 3245 17383
all 17384
imp 2691 12516
imp 17386 89
imp 17387 89
imp 444 17388
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
imp 3181 104
imp 17396 17397
all 17398
all 17399
ind 3245
spec 3183 1 7549
mp 3181 17402 7549
subst 12545 1 51 17403 12565
spec 3183 5 7549
mp 17396 17405 7549
subst 12544 51 1 17404 17406
intro 17407
intro 17408
gen 17409
gen 17410
mp 17400 17401 17411
= 17 266
imp 17413 89
imp 573 17414
imp 17415 89
imp 17416 89
all 17417
imp 12613 469
all 17419
all 17420
imp 17421 12633
imp 17422 89
imp 17423 89
imp 444 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 11895 12663
imp 17433 89
imp 17434 89
imp 444 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
= 5 249
imp 17444 89
imp 17443 17445
imp 17446 89
imp 17447 89
all 17448
imp 17449 89
imp 17432 17450
spec 3225 17 7549
spec 17451 5 17452
mp 17368 17453 7549
= 17 249
imp 17455 89
imp 17443 17456
imp 17457 89
imp 17458 89
all 17459
imp 17421 12759
imp 17461 89
imp 17462 89
imp 444 17463
imp 17464 89
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
all 17469
imp 17470 89
imp 12774 469
all 17472
all 17473
imp 17474 12794
imp 17475 89
imp 17476 89
imp 444 17477
imp 17478 89
imp 17479 89
all 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
* 241 1
= 5 17486
imp 17487 89
imp 13594 17488
imp 17489 89
imp 17490 89
all 17491
imp 17492 89
imp 17485 17493
spec 3225 112 7549
spec 17494 5 17495
mp 17471 17496 7549
= 12994 1
mp 17455 7549 7549
intro 17499
intro 17500
mp 17457 7549 17501
intro 17502
dne 17503
subst 9813 17 249 17504 9944
= 12994 17486
imp 11895 12881
imp 17507 89
imp 17508 89
imp 444 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
imp 3320 12893
imp 17518 89
imp 17519 89
imp 444 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 13594 12544
imp 17528 17529
imp 3286 12907
imp 17531 89
imp 17532 89
imp 444 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 3286 12919
imp 17542 89
imp 17543 89
imp 444 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17552 104
imp 17541 17553
all 17554
spec 17555 5 7549
spec 17530 1 17556
= 112 246
imp 17558 89
imp 17517 17559
mp 17517 7549 7549
intro 17561
intro 17562
mp 17560 7549 17563
intro 17564
dne 17565
mp 17517 17557 17566
mp 17443 7549 7549
intro 17568
intro 17569
mp 17457 7549 17570
intro 17571
dne 17572
mp 17443 17567 17573
refl 246
law 17575
subst 17506 5 1 17574 17576
subst 17498 249 17 17505 17577
mp 17558 7549 7549
intro 17579
intro 17580
mp 17560 7549 17581
intro 17582
dne 17583
subst 9742 246 17 17578 17584
mp 12869 7549 17585
intro 17586
gen 17587
mp 17460 17497 17588
intro 17589
dne 17590
mp 37 7549 17591
intro 17592
gen 17593
mp 17418 17454 17594
intro 17595
dne 17596
intro 17597
intro 17598
gen 17599
gen 17600
intro 17601
gen 17602
mp 17385 17412 17603
mp 3246 17354 17604
intro 17605
imp 3196 2716
all 17607
imp 3228 17608
all 17609
imp 3181 2716
all 17611
ind 3228
spec 2707 0 7549
subst 2716 51 1 17404 17614
intro 17615
gen 17616
mp 17612 17613 17617
= 5 266
imp 17619 89
imp 573 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
imp 17379 17625
spec 3225 5 7549
spec 17626 1 17627
mp 3196 17628 7549
= 1 17
refl 5
law 17631
subst 17630 5 3216 7549 17632
= 356 261
imp 17634 89
all 17635
imp 17636 89
= 356 238
imp 17638 89
all 17639
imp 17640 89
= 356 246
imp 17642 89
all 17643
imp 17644 89
imp 2716 17645
imp 17641 17646
spec 2723 168 7549
spec 17647 1 17648
spec 2707 17 7549
mp 17637 17649 17650
imp 573 2716
spec 17652 1 7549
mp 3215 17653 7549
mp 2716 17651 17654
subst 2716 3216 5 17633 17655
intro 17656
mp 3217 7549 7549
intro 17658
intro 17659
mp 3219 7549 17660
intro 17661
dne 17662
mp 3217 17657 17663
intro 17664
mp 3215 7549 7549
intro 17666
intro 17667
mp 3219 7549 17668
intro 17669
dne 17670
mp 3215 17665 17671
intro 17672
mp 3220 17673 7549
mp 2712 7549 17674
intro 17675
gen 17676
mp 3222 17629 17677
intro 17678
dne 17679
intro 17680
gen 17681
intro 17682
gen 17683
mp 17610 17618 17684
mp 3229 17606 17685
intro 17686
imp 17418 89
= 112 249
imp 17689 89
imp 17443 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
= 127 17486
imp 17696 89
imp 13594 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
spec 17700 1 7549
= 545 461
imp 17704 89
all 17705
imp 17706 89
imp 17707 89
imp 459 17708
imp 17709 89
imp 13046 17710
imp 541 17711
all 17712
all 17713
imp 17714 13070
imp 17715 89
imp 17716 89
imp 13039 17717
imp 17718 89
imp 17719 89
all 17720
imp 17721 89
spec 17441 17 7549
= 452 13096
imp 17724 89
all 17725
imp 17726 89
+ 13101 450
= 240 17728
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 17727 17733
imp 17734 89
imp 3103 17735
imp 3200 17736
all 17737
all 17738
imp 17739 13009
imp 17740 89
imp 17741 89
imp 13094 17742
imp 17743 89
spec 17720 5 7549
+ 17196 1
= 17746 13139
imp 17747 89
all 17748
imp 17749 89
+ 13144 17195
= 545 17751
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 17750 17756
imp 17757 89
imp 13137 17758
imp 13124 17759
= 452 13156
imp 17761 89
all 17762
imp 17763 89
+ 13161 450
= 389 17765
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
imp 17764 17770
imp 17771 89
imp 2961 17772
imp 12774 17773
all 17774
spec 17775 5 7549
spec 17760 1 17776
mp 12439 17777 13201
mp 3103 17778 7549
intro 17779
intro 17780
gen 17781
gen 17782
mp 17739 7549 17783
mp 13008 17784 7549
intro 17785
mp 17741 13120 17786
intro 17787
mp 17744 17745 17788
intro 17789
mp 17722 17723 17790
intro 17791
mp 17443 7549 17792
+ 2265 1
= 17794 13219
imp 17795 89
all 17796
imp 17797 89
+ 13224 2264
= 112 17799
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
imp 17798 17804
imp 17805 89
spec 13273 249 13342
mp 13244 17807 7549
+ 548 1
= 17809 13246
imp 17810 89
all 17811
imp 17812 89
+ 13251 547
= 127 17814
imp 17815 89
all 17816
imp 17817 89
imp 17818 89
imp 17813 17819
imp 17820 89
imp 13367 17821
imp 13352 17822
imp 12439 17736
all 17824
spec 17825 127 7549
spec 17823 1 17826
mp 13348 17827 13386
mp 13008 17828 7549
mp 17806 17808 17829
mp 17689 17793 17830
intro 17831
mp 17692 17703 17832
intro 17833
mp 17702 7549 17834
intro 17835
gen 17836
mp 13010 13024 17837
intro 17838
dne 17839
intro 17840
mp 3186 7549 13403
intro 17842
dne 17843
mp 1034 17841 17844
intro 17845
mp 3135 7549 7549
intro 17847
intro 17848
mp 3186 7549 17849
intro 17850
dne 17851
mp 3135 17846 17852
intro 17853
mp 3187 7549 7549
intro 17855
intro 17856
mp 3189 7549 17857
intro 17858
dne 17859
mp 3187 17854 17860
intro 17861
mp 3189 7549 13427
intro 17863
dne 17864
mp 444 17862 17865
intro 17866
mp 3190 17867 7549
mp 17695 7549 17868
intro 17869
gen 17870
mp 3192 7549 17871
intro 17872
dne 17873
mp 17688 7549 17874
intro 17875
gen 17876
mp 3195 7549 17877
intro 17878
dne 17879
intro 17880
gen 17881
gen 17882
mp 3226 17687 17883
intro 17884
mp 3171 7549 13539
intro 17886
dne 17887
mp 384 13536 17888
intro 17889
mp 2691 7549 7549
intro 17891
intro 17892
mp 3171 7549 17893
intro 17894
dne 17895
mp 2691 17890 17896
intro 17897
mp 3172 7549 7549
intro 17899
intro 17900
mp 3174 7549 17901
intro 17902
dne 17903
mp 3172 17898 17904
intro 17905
mp 3174 7549 13427
intro 17907
dne 17908
mp 444 17906 17909
intro 17910
mp 3175 17911 7549
mp 13453 7549 17912
intro 17913
gen 17914
mp 3177 7549 17915
intro 17916
dne 17917
mp 13452 7549 17918
intro 17919
gen 17920
mp 3180 7549 17921
intro 17922
dne 17923
intro 17924
gen 17925
mp 3184 17885 17926
intro 17927
imp 3196 89
all 17929
imp 17930 89
imp 3168 17931
all 17932
imp 3181 89
all 17934
imp 17935 89
ind 3168
spec 17934 51 7549
mp 2703 17938 7549
intro 17939
mp 17936 17937 17940
imp 17379 89
all 17942
imp 17943 89
spec 17942 58 7549
* 241 112
s 17946
+ 17947 1
= 17948 12445
imp 17949 89
all 17950
imp 17951 89
+ 12450 17946
= 17 17953
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
imp 17952 17958
imp 17959 89
imp 17960 89
imp 17357 17961
imp 17962 89
imp 17963 89
imp 444 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 3215 17972
spec 3164 5 7549
spec 17973 1 17974
mp 3128 17975 7549
mp 3162 17945 17976
intro 17977
mp 17944 7549 17978
intro 17979
gen 17980
mp 3167 7549 17981
intro 17982
dne 17983
intro 17984
gen 17985
mp 17933 17941 17986
mp 3169 17928 17987
intro 17988
* 241 127
s 17990
+ 17991 1
= 17992 12445
imp 17993 89
all 17994
imp 17995 89
+ 12450 17990
= 17 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17996 18002
imp 18003 89
imp 18004 89
imp 17357 18005
imp 18006 89
imp 18007 89
imp 444 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
* 546 240
s 18017
+ 18018 1
= 18019 12619
imp 18020 89
all 18021
imp 18022 89
+ 12624 18017
= 17 18024
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
imp 18023 18029
imp 18030 89
imp 18031 89
imp 17421 18032
imp 18033 89
imp 18034 89
imp 444 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
= 7 2831
imp 18044 89
all 18045
imp 18046 89
* 1 2831
+ 18048 5
= 545 18049
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
imp 18047 18054
imp 18055 89
imp 18056 307
imp 12613 18057
all 18058
all 18059
imp 18060 89
imp 18031 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
all 18067
imp 2961 307
imp 12774 18069
all 18070
all 18071
imp 18072 89
imp 12793 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
* 261 17
= 393 3049
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
imp 3047 18087
imp 18088 89
imp 18089 307
imp 3041 18090
all 18091
all 18092
imp 18093 89
imp 3037 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
all 18102
all 18103
spec 3072 5 7549
spec 18104 1 18105
spec 3070 261 18106
spec 18081 18082 18107
* 2091 545
s 18109
+ 18110 1
= 18111 12780
imp 18112 89
all 18113
imp 18114 89
+ 12785 18109
= 17 18116
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
imp 18115 18121
imp 18122 89
imp 18123 89
imp 17474 18124
imp 18125 89
imp 18126 89
imp 444 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
all 18133
imp 18134 89
= 169 1901
imp 18136 89
all 18137
imp 18138 89
imp 18139 469
all 18140
all 18141
* 750 389
s 18143
+ 18144 1
s 750
* 18146 5
s 18147
= 18145 18148
imp 18149 89
all 18150
imp 18151 89
* 1 18148
+ 18153 18143
= 17 18154
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
imp 18152 18159
imp 18160 89
imp 18161 89
imp 18142 18162
imp 18163 89
imp 18164 89
imp 444 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
all 18171
imp 18172 89
= 112 437
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
imp 436 18178
imp 18179 89
= 240 461
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
imp 459 18185
imp 18186 89
imp 13017 18187
imp 12774 18188
all 18189
all 18190
= 112 18116
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
imp 18115 18196
imp 18197 89
imp 18198 89
imp 18191 18199
imp 18200 89
imp 18201 89
imp 18180 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
spec 18171 5 7549
spec 18205 1 7549
= 432 13481
imp 18210 89
all 18211
imp 18212 89
+ 13486 51
= 127 18214
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
imp 18213 18219
imp 18220 89
= 356 546
imp 18222 89
all 18223
imp 18224 89
= 356 2091
imp 18226 89
all 18227
imp 18228 89
* 51 127
s 18230
= 7 18231
imp 18232 89
all 18233
imp 18234 89
* 1 18231
+ 18236 5
= 240 18237
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
imp 18235 18242
imp 18243 89
imp 18244 13477
imp 18229 18245
spec 18059 0 7549
spec 18246 51 18247
spec 2707 240 7549
mp 18225 18248 18249
mp 18221 18250 7549
mp 444 7549 18251
= 5 389
imp 18253 89
* 453 240
s 18255
= 452 18256
imp 18257 89
all 18258
imp 18259 89
* 1 18256
+ 18261 450
= 545 18262
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
imp 18260 18267
imp 18268 89
+ 453 1
= 18270 750
imp 18271 89
all 18272
imp 18273 89
+ 808 1
= 18275 873
imp 18276 89
all 18277
imp 18278 89
* 808 545
s 18280
= 7 18281
imp 18282 89
all 18283
imp 18284 89
* 1 18281
+ 18286 5
= 389 18287
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
imp 18285 18292
imp 18293 89
= 7 810
imp 18295 89
all 18296
imp 18297 89
+ 815 5
= 240 18299
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
imp 18298 18304
imp 18305 89
imp 18294 18306
imp 18279 18307
imp 3056 18056
imp 18139 18309
all 18310
spec 18311 6 7549
spec 18308 58 18312
= 18275 6
imp 18314 89
all 18315
imp 18316 89
imp 13182 18317
spec 175 6 7549
spec 18318 389 18319
mp 541 18320 7549
mp 18274 18313 18321
= 372 393
imp 18323 89
all 18324
imp 18325 89
* 261 545
s 18327
= 7 18328
imp 18329 89
all 18330
imp 18331 89
* 1 18328
+ 18333 5
= 389 18334
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
imp 18332 18339
imp 18340 89
= 17746 18281
imp 18342 89
all 18343
imp 18344 89
+ 18286 17195
= 389 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18345 18351
imp 18352 89
imp 18341 18353
imp 18326 18354
* 453 389
s 18356
= 452 18357
imp 18358 89
all 18359
imp 18360 89
* 1 18357
+ 18362 450
= 398 18363
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
imp 18361 18368
imp 18369 89
imp 3056 18370
imp 3317 18371
all 18372
spec 18373 5 7549
spec 18355 1 18374
mp 541 18375 7549
all 18311
= 169 626
imp 18378 89
all 18379
imp 18380 89
imp 18381 3089
all 18382
all 18383
= 372 873
imp 18385 89
all 18386
imp 18387 89
imp 348 18341
imp 18388 18389
imp 18384 18390
= 169 1626
imp 18392 89
all 18393
imp 18394 89
* 168 393
s 18396
= 7 18397
imp 18398 89
all 18399
imp 18400 89
* 1 18397
+ 18402 5
= 857 18403
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
imp 18401 18408
imp 18409 89
imp 18410 3056
imp 18395 18411
all 18412
all 18413
imp 18056 3056
imp 18139 18415
imp 18414 18416
all 18417
* 168 857
s 18419
= 7 18420
imp 18421 89
all 18422
imp 18423 89
* 1 18420
+ 18425 5
= 427 18426
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
imp 18424 18431
imp 18432 89
imp 18433 3088
imp 2946 18434
all 18435
all 18436
imp 2961 3088
imp 3096 18438
imp 18437 18439
all 18440
all 18441
* 168 427
s 18443
= 7 18444
imp 18445 89
all 18446
imp 18447 89
* 1 18444
+ 18449 5
= 604 18450
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
imp 18448 18455
imp 18456 89
= 857 2954
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
imp 2952 18462
imp 18463 89
imp 18457 18464
imp 2946 18465
all 18466
all 18467
= 398 3002
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
imp 3000 18473
imp 18474 89
imp 18475 18410
imp 3096 18476
imp 18468 18477
all 18478
all 18479
all 18480
* 168 604
s 18482
= 7 18483
imp 18484 89
all 18485
imp 18486 89
* 1 18483
+ 18488 5
= 406 18489
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
imp 18487 18494
imp 18495 89
imp 18496 2961
imp 2946 18497
all 18498
all 18499
imp 3103 18433
imp 3096 18501
imp 18500 18502
all 18503
all 18504
all 18505
all 18506
= 400 3081
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
imp 3079 18512
imp 18513 89
imp 18514 2961
imp 2946 18515
all 18516
all 18517
= 604 2954
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 2952 18523
imp 18524 89
imp 3103 18525
imp 3096 18526
imp 18518 18527
all 18528
all 18529
all 18530
all 18531
all 18532
spec 3112 240 7549
spec 18533 127 18534
spec 18507 112 18535
spec 18481 17 18536
spec 18442 2091 18537
spec 18418 5 18538
spec 18391 1 18539
mp 18377 18540 7549
mp 12613 18541 7549
mp 307 18542 7549
mp 18056 18376 18543
mp 18269 18322 18544
intro 18545
= 25 398
imp 18547 89
all 18548
imp 18549 89
imp 12544 89
imp 18551 13182
imp 121 18552
spec 210 5 7549
spec 18553 389 18554
= 372 6
imp 18556 89
all 18557
imp 18558 89
imp 18559 121
spec 2739 5 7549
spec 18560 389 18561
mp 12613 18562 7549
mp 18550 18555 18563
mp 18254 18564 7549
mp 541 18546 18565
mp 468 7549 18566
intro 18567
* 6 17
s 18569
+ 18570 1
s 6
* 18572 127
s 18573
= 18571 18574
imp 18575 89
all 18576
imp 18577 89
* 1 18574
+ 18579 18569
= 240 18580
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
imp 18578 18585
imp 18586 89
subst 17630 5 389 7549 17632
+ 3288 1
s 873
* 18590 127
s 18591
= 18589 18592
imp 18593 89
all 18594
imp 18595 89
* 1 18592
+ 18597 3287
= 240 18598
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
imp 18596 18603
imp 18604 89
* 750 112
s 18606
= 7 18607
imp 18608 89
all 18609
imp 18610 89
* 1 18607
+ 18612 5
= 127 18613
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
imp 18611 18618
imp 18619 89
= 2092 18607
imp 18621 89
all 18622
imp 18623 89
+ 18612 389
= 127 18625
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
imp 18624 18630
imp 18631 89
* 873 127
s 18633
= 3932 18634
imp 18635 89
all 18636
imp 18637 89
* 1 18634
+ 18639 398
= 240 18640
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 18638 18645
imp 18646 89
= 7 18634
imp 18648 89
all 18649
imp 18650 89
+ 18639 5
= 240 18652
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
imp 18651 18657
imp 18658 89
imp 18659 16983
imp 18647 18660
* 1901 240
s 18662
= 169 18663
imp 18664 89
all 18665
imp 18666 89
* 1 18663
+ 18668 17
= 545 18669
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
imp 18667 18674
imp 18675 89
= 7 18663
imp 18677 89
all 18678
imp 18679 89
+ 18668 5
= 545 18681
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
imp 18680 18686
imp 18687 89
imp 18688 104
imp 18676 18689
all 18690
= 169 18328
imp 18692 89
all 18693
imp 18694 89
+ 18333 17
= 389 18696
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 18695 18701
imp 18702 89
imp 18341 104
imp 18703 18704
all 18705
all 18706
= 398 329
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
imp 327 18712
imp 18713 89
= 398 341
imp 18715 89
all 18716
imp 18717 89
imp 18718 89
imp 340 18719
imp 18720 89
imp 18721 104
imp 18714 18722
all 18723
all 18724
all 18725
spec 354 112 7549
spec 18726 17 18727
spec 18707 389 18728
spec 18691 545 18729
spec 18661 1 18730
* 750 240
s 18732
= 2092 18733
imp 18734 89
all 18735
imp 18736 89
* 1 18733
+ 18738 389
= 545 18739
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
imp 18737 18744
imp 18745 89
= 3932 750
imp 18747 89
all 18748
imp 18749 89
= 874 873
imp 18751 89
all 18752
imp 18753 89
* 873 545
s 18755
= 7 18756
imp 18757 89
all 18758
imp 18759 89
* 1 18756
+ 18761 5
= 389 18762
imp 18763 89
all 18764
imp 18765 89
imp 18766 89
imp 18760 18767
imp 18768 89
imp 18769 18659
imp 18754 18770
spec 18311 389 7549
spec 18771 545 18772
spec 92 2091 7549
mp 18750 18773 18774
mp 18746 18775 7549
mp 18632 18731 18776
= 169 2875
imp 18778 89
all 18779
imp 18780 89
* 1 2875
+ 18782 17
= 240 18783
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
imp 18781 18788
imp 18789 89
subst 18790 5 389 7549 7549
mp 18620 18777 18791
subst 18605 545 1 18792 7549
subst 18587 389 5 18588 18793
mp 468 7549 18794
intro 18795
mp 18254 18568 18796
intro 18797
dne 18798
intro 18799
intro 18800
gen 18801
gen 18802
mp 17421 7549 18803
mp 18031 18804 7549
intro 18805
mp 18034 18252 18806
intro 18807
mp 18037 18209 18808
intro 18809
mp 18207 18208 18810
intro 18811
intro 18812
mp 18060 7549 7549
intro 18814
intro 18815
mp 18062 7549 18816
intro 18817
dne 18818
mp 18060 18813 18819
intro 18820
mp 18031 7549 7549
intro 18822
intro 18823
mp 18062 7549 18824
intro 18825
dne 18826
mp 18031 18821 18827
intro 18828
mp 18063 18829 7549
mp 18173 7549 18830
intro 18831
gen 18832
mp 18065 7549 18833
intro 18834
dne 18835
mp 18135 7549 18836
intro 18837
gen 18838
mp 18068 18108 18839
intro 18840
dne 18841
intro 18842
mp 3037 7549 7549
intro 18844
intro 18845
mp 3118 7549 18846
intro 18847
dne 18848
mp 3037 18843 18849
intro 18850
mp 3116 7549 7549
intro 18852
intro 18853
mp 3118 7549 18854
intro 18855
dne 18856
mp 3116 18851 18857
intro 18858
mp 3119 7549 7549
intro 18860
intro 18861
mp 3121 7549 18862
intro 18863
dne 18864
mp 3119 18859 18865
intro 18866
mp 3121 7549 13427
intro 18868
dne 18869
mp 444 18867 18870
intro 18871
mp 3122 18872 7549
mp 18043 7549 18873
intro 18874
gen 18875
mp 3124 7549 18876
intro 18877
dne 18878
mp 18016 7549 18879
intro 18880
gen 18881
mp 3127 7549 18882
intro 18883
dne 18884
intro 18885
gen 18886
gen 18887
mp 3165 17989 18888
intro 18889
* 261 389
s 18891
= 7 18892
imp 18893 89
all 18894
imp 18895 89
* 1 18892
+ 18897 5
= 398 18898
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
imp 18896 18903
imp 18904 89
imp 18905 89
all 18906
imp 3088 89
all 18908
imp 18909 89
= 857 300
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
imp 298 18915
imp 18916 89
imp 18917 89
all 18918
imp 18919 89
all 18920
spec 2791 545 7549
spec 18921 240 18922
spec 18910 5 18923
= 169 18892
imp 18925 89
all 18926
imp 18927 89
+ 18897 17
= 398 18929
imp 18930 89
all 18931
imp 18932 89
imp 18933 89
imp 18928 18934
imp 18935 89
* 238 398
s 18937
= 7 18938
imp 18939 89
all 18940
imp 18941 89
* 1 18938
+ 18943 5
= 393 18944
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
imp 18942 18949
imp 18950 89
* 238 545
s 18952
= 169 18953
imp 18954 89
all 18955
imp 18956 89
* 1 18953
+ 18958 17
= 389 18959
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
imp 18957 18964
imp 18965 89
= 7 18953
imp 18967 89
all 18968
imp 18969 89
+ 18958 5
= 389 18971
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
imp 18970 18976
imp 18977 89
imp 18978 104
imp 18966 18979
* 241 389
s 18981
= 169 18982
imp 18983 89
all 18984
imp 18985 89
* 1 18982
+ 18987 17
= 398 18988
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
imp 18986 18993
imp 18994 89
= 7 18982
imp 18996 89
all 18997
imp 18998 89
+ 18987 5
= 398 19000
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
imp 18999 19005
imp 19006 89
imp 19007 104
imp 18995 19008
all 19009
* 261 398
s 19011
= 169 19012
imp 19013 89
all 19014
imp 19015 89
* 1 19012
+ 19017 17
= 393 19018
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
imp 19016 19023
imp 19024 89
= 7 19012
imp 19026 89
all 19027
imp 19028 89
+ 19017 5
= 393 19030
imp 19031 89
all 19032
imp 19033 89
imp 19034 89
imp 19029 19035
imp 19036 89
imp 19037 104
imp 19025 19038
all 19039
all 19040
= 857 329
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
imp 327 19046
imp 19047 89
= 857 341
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 340 19053
imp 19054 89
imp 19055 104
imp 19048 19056
all 19057
all 19058
all 19059
spec 354 240 7549
spec 19060 127 19061
spec 19041 17 19062
spec 19010 1 19063
spec 18980 5 19064
= 239 240
imp 19066 89
all 19067
imp 19068 89
imp 18951 18978
imp 19069 19070
imp 3041 18411
all 19072
spec 19073 17 7549
spec 19071 1 19074
mp 2209 19075 7549
mp 18905 19076 7549
mp 13137 19065 19077
mp 13315 19078 7549
subst 18951 1 5 19079 7549
mp 18936 7549 19080
intro 19081
gen 19082
mp 18907 18924 19083
intro 19084
dne 19085
intro 19086
intro 19087
intro 19088
gen 19089
gen 19090
gen 19091
gen 19092
gen 19093
gen 19094
gen 19095
mp 3113 18890 19096
intro 19097
imp 2818 2755
imp 2716 19099
all 19100
+ 240 17
+ 19102 1
= 19103 5
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
imp 19101 19108
imp 19109 89
imp 19110 89
imp 2716 19111
imp 19112 89
imp 19113 89
all 19114
+ 545 112
+ 19116 1
= 19117 5
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
imp 2758 19122
imp 19123 89
imp 19124 89
imp 2716 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
spec 2768 113 7549
spec 19130 5 19131
imp 3088 307
imp 3200 19133
all 19134
all 19135
imp 19136 89
imp 2278 19137
imp 19138 89
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 3056 3009
imp 3041 19146
all 19147
all 19148
imp 19149 89
all 19150
= 880 5
imp 19152 89
all 19153
imp 19154 89
= 8 240
imp 19156 89
all 19157
imp 19158 89
imp 19159 2755
imp 2716 19160
all 19161
= 2098 5
imp 19163 89
all 19164
imp 19165 89
imp 3088 3009
imp 3200 19167
all 19168
all 19169
imp 19170 89
all 19171
imp 19172 89
imp 19166 19173
imp 19162 19174
imp 2716 19175
= 3402 5
imp 19177 89
all 19178
imp 19179 89
imp 18410 3009
imp 2946 19181
all 19182
all 19183
imp 19184 89
all 19185
imp 19186 89
imp 19180 19187
imp 2758 19188
imp 2716 19189
all 19190
= 427 2954
imp 19192 89
all 19193
imp 19194 89
imp 19195 89
imp 2952 19196
imp 19197 89
imp 19198 3009
imp 2946 19199
all 19200
all 19201
imp 19202 89
all 19203
imp 19204 89
imp 12370 19205
imp 2758 19206
imp 2716 19207
all 19208
all 19209
spec 3022 127 7549
spec 19210 112 19211
spec 19191 17 19212
spec 19176 1 19213
mp 2716 19214 7549
mp 19101 19215 7549
= 880 19102
imp 19217 89
all 19218
imp 19219 89
= 2098 19116
imp 19221 89
all 19222
imp 19223 89
imp 19121 19166
imp 19224 19225
= 3402 17
imp 19227 89
all 19228
imp 19229 89
imp 108 19180
imp 19230 19231
all 19232
+ 127 5
spec 125 127 7549
spec 19233 19234 19235
spec 19226 1 19236
= 19234 19234
spec 19218 5 7549
refl 19234
law 19240
mp 19238 19239 19241
intro 19242
mp 19220 19237 19243
mp 19107 19244 7549
mp 19155 19216 19245
= 473 548
imp 19247 89
all 19248
imp 19249 89
+ 553 240
= 17 19251
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
imp 19250 19256
imp 19257 89
imp 18410 307
imp 541 19259
all 19260
all 19261
imp 19262 89
imp 19258 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
= 239 17947
imp 19272 89
all 19273
imp 19274 89
* 1 17947
+ 19276 127
= 5 19277
imp 19278 89
all 19279
imp 19280 89
imp 19281 89
imp 19275 19282
imp 19283 89
= 127 18049
imp 19285 89
all 19286
imp 19287 89
imp 19288 89
imp 18047 19289
imp 19290 89
= 112 18049
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
imp 18047 19296
imp 19297 89
imp 19291 19298
imp 3200 19299
all 19300
all 19301
imp 19302 89
imp 19284 19303
imp 19304 89
imp 19305 89
all 19306
imp 19159 2866
imp 2716 19308
all 19309
= 8 545
imp 19311 89
all 19312
imp 19313 89
imp 19314 2932
imp 2716 19315
all 19316
* 546 127
s 19318
= 169 19319
imp 19320 89
all 19321
imp 19322 89
* 1 19319
+ 19324 17
= 5 19325
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 19323 19330
imp 19331 89
= 240 2954
imp 19333 89
all 19334
imp 19335 89
imp 19336 89
imp 2952 19337
imp 19338 89
imp 19339 2968
imp 541 19340
all 19341
all 19342
imp 19343 89
imp 19332 19344
imp 19345 89
imp 19346 89
all 19347
imp 19348 89
imp 2751 19349
imp 19317 19350
imp 2928 19351
imp 2751 2822
imp 2716 19353
all 19354
= 5 13308
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 13307 19360
imp 19361 89
= 545 3049
imp 19363 89
all 19364
imp 19365 89
imp 19366 89
imp 3047 19367
imp 19368 89
= 112 3049
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
imp 3047 19374
imp 19375 89
imp 19369 19376
imp 2946 19377
all 19378
all 19379
imp 19380 89
imp 19362 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
imp 2818 19386
imp 19355 19387
imp 2814 19388
all 19389
spec 2984 1 7549
spec 2983 5 19391
spec 19390 112 19392
spec 19352 17 19393
mp 2712 19394 7549
mp 19310 19395 7549
= 19117 17
imp 19397 89
all 19398
imp 19399 89
= 113 19116
imp 19401 89
all 19402
imp 19403 89
= 128 405
imp 19405 89
all 19406
imp 19407 89
+ 405 1
= 19409 5
imp 19410 89
all 19411
imp 19412 89
imp 19413 2994
imp 19408 19414
= 880 17
imp 19416 89
all 19417
imp 19418 89
imp 108 19155
imp 19419 19420
all 19421
spec 125 17 7549
spec 19422 19102 19423
spec 19415 5 19424
+ 17 240
= 19426 19102
spec 19402 240 7549
+ 1 112
= 113 19429
spec 15 17 7549
spec 19430 240 19431
mp 19427 19428 19432
intro 19433
mp 19404 19425 19434
mp 19400 19435 7549
mp 117 19396 19436
= 8145 4022
imp 19438 89
all 19439
imp 19440 89
+ 4027 545
= 17 19442
imp 19443 89
all 19444
imp 19445 89
imp 19446 89
imp 19441 19447
imp 19448 89
imp 18433 307
imp 11892 19450
all 19451
all 19452
imp 19453 89
imp 19449 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 19459 89
all 19460
imp 19461 89
spec 19460 1 7549
imp 3088 19298
imp 3200 19464
all 19465
all 19466
imp 19467 89
imp 19284 19468
imp 19469 89
spec 19266 17 7549
mp 19284 7549 7549
= 240 18334
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
imp 18332 19477
imp 19478 89
= 127 18334
imp 19480 89
all 19481
imp 19482 89
imp 19483 89
imp 18332 19484
imp 19485 89
imp 19479 19486
imp 4801 19487
= 240 3049
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
imp 3047 19493
imp 19494 89
imp 19369 19495
imp 11892 19496
all 19497
spec 19498 5 7549
spec 19488 1 19499
mp 3200 19500 7549
* 261 393
s 19502
= 7 19503
imp 19504 89
all 19505
imp 19506 89
* 1 19503
+ 19508 5
= 857 19509
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
imp 19507 19514
imp 19515 89
imp 19516 19479
imp 4801 19517
imp 18433 19369
imp 11892 19519
all 19520
spec 19521 5 7549
spec 19518 1 19522
mp 3200 19523 7549
mp 3088 19524 7549
mp 19291 19501 19525
intro 19526
intro 19527
gen 19528
gen 19529
mp 19467 19472 19530
intro 19531
mp 19470 19471 19532
intro 19533
mp 19268 19463 19534
intro 19535
intro 19536
mp 19302 7549 7549
intro 19538
intro 19539
mp 19304 7549 19540
intro 19541
dne 19542
mp 19302 19537 19543
intro 19544
intro 19472
intro 19546
mp 19304 7549 19547
intro 19548
dne 19549
mp 19284 19545 19550
intro 19551
mp 19305 19552 7549
mp 19462 7549 19553
intro 19554
gen 19555
mp 19307 19437 19556
intro 19557
dne 19558
mp 19271 7549 19559
intro 19560
gen 19561
mp 19151 19246 19562
intro 19563
dne 19564
intro 19565
mp 19107 7549 7549
intro 19567
intro 19568
mp 19109 7549 19569
intro 19570
dne 19571
mp 19107 19566 19572
intro 19573
mp 19101 7549 7549
intro 19575
intro 19576
mp 19109 7549 19577
intro 19578
dne 19579
mp 19101 19574 19580
intro 19581
mp 19110 7549 7549
intro 19583
intro 19584
mp 19112 7549 19585
intro 19586
dne 19587
mp 19110 19582 19588
intro 19589
mp 2716 7549 7549
intro 19591
intro 19592
mp 19112 7549 19593
intro 19594
dne 19595
mp 2716 19590 19596
intro 19597
mp 19113 19598 7549
mp 19145 7549 19599
intro 19600
gen 19601
mp 19115 19132 19602
intro 19603
dne 19604
gen 19605
gen 19606
gen 19607
gen 19608
mp 3073 19098 19609
intro 19610
= 169 127
imp 19612 89
all 19613
imp 19614 89
imp 3056 19298
imp 19615 19616
all 19617
all 19618
imp 19619 89
all 19620
imp 19621 89
imp 2751 19622
all 19623
= 25 17
imp 19625 89
all 19626
imp 19627 89
spec 19623 5 7549
spec 92 5 7549
mp 19628 19629 19630
intro 19631
= 169 238
imp 19633 89
all 19634
imp 19635 89
imp 19636 19616
all 19637
all 19638
imp 19639 89
all 19640
imp 19641 89
imp 2873 19642
imp 19623 19643
all 19644
= 2 17
imp 19646 89
all 19647
imp 19648 89
imp 2688 3010
all 19650
all 19651
imp 19652 89
all 19653
imp 19654 89
imp 19649 19655
ind 19623
= 0 300
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
imp 298 19662
imp 19663 89
imp 18056 19664
imp 2688 19665
all 19666
all 19667
spec 19653 0 7549
= 169 17
imp 19670 89
all 19671
imp 19672 89
spec 181 5 7549
= 372 0
imp 19675 89
all 19676
imp 19677 89
imp 97 13182
imp 19678 19679
spec 13195 0 13196
spec 19680 5 19681
mp 2688 19682 7549
spec 97 5 7549
mp 19649 19683 19684
mp 19673 19674 19685
intro 19686
dne 19687
intro 19688
intro 19689
gen 19690
gen 19691
mp 19668 19669 19692
intro 19693
intro 19694
mp 19656 19657 19695
mp 2751 7549 7549
= 169 241
imp 19698 89
all 19699
imp 19700 89
imp 3088 2968
imp 19701 19702
all 19703
all 19704
imp 19705 89
all 19706
imp 19707 89
imp 18341 89
all 19709
imp 3056 89
all 19711
imp 19712 89
= 393 300
imp 19714 89
all 19715
imp 19716 89
imp 19717 89
imp 298 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
all 19723
spec 2791 240 7549
spec 19724 127 19725
spec 19713 5 19726
imp 18410 19376
imp 3132 19728
all 19729
all 19730
imp 19731 89
all 19732
imp 19733 89
* 238 240
s 19735
= 169 19736
imp 19737 89
all 19738
imp 19739 89
* 1 19736
+ 19741 17
= 5 19742
imp 19743 89
all 19744
imp 19745 89
imp 19746 89
imp 19740 19747
imp 19748 89
imp 19495 19376
imp 3041 19750
all 19751
all 19752
imp 19753 89
imp 19749 19754
imp 19755 89
imp 19756 89
all 19757
= 356 240
imp 19759 89
all 19760
imp 19761 89
= 59 545
imp 19763 89
all 19764
imp 19765 89
imp 19159 19766
imp 2716 19767
all 19768
* 241 545
s 19770
= 169 19771
imp 19772 89
all 19773
imp 19774 89
* 1 19771
+ 19776 17
= 5 19777
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
imp 19775 19782
imp 19783 89
= 545 3081
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
imp 3079 19789
imp 19790 89
= 112 3081
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 3079 19796
imp 19797 89
imp 19791 19798
imp 3200 19799
all 19800
all 19801
imp 19802 89
imp 19784 19803
imp 19804 89
imp 19805 89
all 19806
imp 19807 89
imp 19159 19808
imp 19769 19809
imp 19762 19810
= 356 545
imp 19812 89
all 19813
imp 19814 89
= 59 389
imp 19816 89
all 19817
imp 19818 89
imp 2751 19819
imp 2716 19820
all 19821
= 5 18929
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
imp 18928 19827
imp 19828 89
= 389 18403
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
imp 18401 19834
imp 19835 89
= 112 18403
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
imp 18401 19841
imp 19842 89
imp 19836 19843
imp 2946 19844
all 19845
all 19846
imp 19847 89
imp 19829 19848
imp 19849 89
imp 19850 89
all 19851
imp 19852 89
imp 19314 19853
imp 19822 19854
imp 19815 19855
all 19856
= 398 2954
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
imp 2952 19862
imp 19863 89
imp 19864 2968
imp 2946 19865
all 19866
all 19867
imp 19868 89
imp 2942 19869
imp 19870 89
imp 19871 89
all 19872
imp 19873 89
imp 2751 19874
imp 2935 19875
imp 2928 19876
all 19877
all 19878
spec 2984 5 7549
spec 19879 112 19880
spec 19857 17 19881
spec 19811 1 19882
mp 2814 19883 7549
= 8 389
imp 19885 89
all 19886
imp 19887 89
imp 19888 19766
imp 2716 19889
spec 19890 1 7549
mp 2716 19891 7549
= 128 545
imp 19893 89
all 19894
imp 19895 89
= 25 240
imp 19897 89
all 19898
imp 19899 89
imp 19155 108
imp 19900 19901
spec 125 1 7549
spec 124 112 19903
spec 19902 240 19904
mp 2818 19905 7549
mp 19896 19906 7549
mp 19314 19892 19907
intro 19908
intro 19909
gen 19910
mp 2825 19884 19911
= 3402 127
imp 19913 89
all 19914
imp 19915 89
imp 12370 108
imp 18550 19917
spec 124 545 19903
spec 19918 112 19919
* 238 389
s 19921
= 7 19922
imp 19923 89
all 19924
imp 19925 89
* 1 19922
+ 19927 5
= 398 19928
imp 19929 89
all 19930
imp 19931 89
imp 19932 89
imp 19926 19933
imp 19934 89
= 8 398
imp 19936 89
all 19937
imp 19938 89
imp 19935 19939
= 8 393
imp 19941 89
all 19942
imp 19943 89
imp 3088 19944
all 19945
= 8 857
imp 19947 89
all 19948
imp 19949 89
imp 18917 19950
all 19951
all 19952
spec 2989 545 7549
spec 19953 240 19954
spec 19946 17 19955
spec 19940 1 19956
mp 18341 19957 7549
mp 19888 19920 19958
mp 19916 19959 7549
mp 2818 19912 19960
imp 18433 19798
imp 12439 19962
all 19963
all 19964
imp 19965 89
all 19966
imp 19967 89
spec 19966 1 7549
= 5 240
imp 19970 89
= 372 389
imp 19972 89
all 19973
imp 19974 89
= 545 19030
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
imp 19029 19980
imp 19981 89
= 127 19030
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
imp 19029 19987
imp 19988 89
imp 19982 19989
imp 19975 19990
= 240 18403
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
imp 18401 19996
imp 19997 89
imp 19836 19998
imp 541 19999
all 20000
spec 20001 5 7549
spec 19991 1 20002
mp 3041 20003 7549
* 261 857
s 20005
= 7 20006
imp 20007 89
all 20008
imp 20009 89
* 1 20006
+ 20011 5
= 427 20012
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 20010 20017
imp 20018 89
imp 20019 19982
imp 19975 20020
imp 18457 19836
imp 541 20022
all 20023
spec 20024 5 7549
spec 20021 1 20025
mp 3041 20026 7549
mp 18410 20027 7549
mp 19495 20004 20028
intro 20029
= 25 545
imp 20031 89
all 20032
imp 20033 89
spec 18553 240 18554
spec 18560 240 18561
mp 3132 20036 7549
mp 20034 20035 20037
mp 19971 20038 7549
mp 3041 20030 20039
mp 19376 7549 20040
intro 20041
* 6 398
s 20043
= 169 20044
imp 20045 89
all 20046
imp 20047 89
* 1 20044
+ 20049 17
= 127 20050
imp 20051 89
all 20052
imp 20053 89
imp 20054 89
imp 20048 20055
imp 20056 89
subst 17630 5 240 7549 17632
* 546 393
s 20059
= 7 20060
imp 20061 89
all 20062
imp 20063 89
* 1 20060
+ 20065 5
= 857 20066
imp 20067 89
all 20068
imp 20069 89
imp 20070 89
imp 20064 20071
imp 20072 89
* 2091 398
s 20074
= 7 20075
imp 20076 89
all 20077
imp 20078 89
* 1 20075
+ 20080 5
= 127 20081
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
imp 20079 20086
imp 20087 89
= 239 20060
imp 20089 89
all 20090
imp 20091 89
+ 20065 127
= 857 20093
imp 20094 89
all 20095
imp 20096 89
imp 20097 89
imp 20092 20098
imp 20099 89
* 2091 857
s 20101
= 473 20102
imp 20103 89
all 20104
imp 20105 89
* 1 20102
+ 20107 240
= 427 20108
imp 20109 89
all 20110
imp 20111 89
imp 20112 89
imp 20106 20113
imp 20114 89
= 7 20102
imp 20116 89
all 20117
imp 20118 89
+ 20107 5
= 427 20120
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
imp 20119 20125
imp 20126 89
imp 20127 9742
imp 20115 20128
* 750 427
s 20130
= 169 20131
imp 20132 89
all 20133
imp 20134 89
* 1 20131
+ 20136 17
= 604 20137
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
imp 20135 20142
imp 20143 89
= 7 20131
imp 20145 89
all 20146
imp 20147 89
+ 20136 5
= 604 20149
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
imp 20148 20154
imp 20155 89
imp 20156 104
imp 20144 20157
all 20158
* 261 604
s 20160
= 169 20161
imp 20162 89
all 20163
imp 20164 89
* 1 20161
+ 20166 17
= 406 20167
imp 20168 89
all 20169
imp 20170 89
imp 20171 89
imp 20165 20172
imp 20173 89
= 7 20161
imp 20175 89
all 20176
imp 20177 89
+ 20166 5
= 406 20179
imp 20180 89
all 20181
imp 20182 89
imp 20183 89
imp 20178 20184
imp 20185 89
imp 20186 104
imp 20174 20187
all 20188
all 20189
= 400 329
imp 20191 89
all 20192
imp 20193 89
imp 20194 89
imp 327 20195
imp 20196 89
= 400 341
imp 20198 89
all 20199
imp 20200 89
imp 20201 89
imp 340 20202
imp 20203 89
imp 20204 104
imp 20197 20205
all 20206
all 20207
all 20208
spec 354 393 7549
spec 20209 398 20210
spec 20190 240 20211
spec 20159 112 20212
spec 20129 1 20213
mp 20100 20214 7549
mp 20073 20215 7549
subst 20088 112 1 20216 7549
intro 20217
* 6 857
s 20219
= 169 20220
imp 20221 89
all 20222
imp 20223 89
* 1 20220
+ 20225 17
= 427 20226
imp 20227 89
all 20228
imp 20229 89
imp 20230 89
imp 20224 20231
imp 20232 89
subst 16999 240 5 20058 17060
subst 20233 5 240 20234 7549
mp 20073 20218 20235
subst 20057 240 5 20058 20236
mp 19376 7549 20237
intro 20238
mp 19971 20042 20239
intro 20240
dne 20241
intro 20242
intro 20243
gen 20244
gen 20245
mp 19731 19969 20246
intro 20247
intro 20248
mp 19753 7549 7549
intro 20250
intro 20251
mp 19755 7549 20252
intro 20253
dne 20254
mp 19753 20249 20255
intro 20256
mp 19749 7549 7549
intro 20258
intro 20259
mp 19755 7549 20260
intro 20261
dne 20262
mp 19749 20257 20263
intro 20264
mp 19756 20265 7549
mp 19968 7549 20266
intro 20267
gen 20268
mp 19758 19961 20269
intro 20270
dne 20271
mp 19734 7549 20272
intro 20273
gen 20274
mp 19710 19727 20275
intro 20276
dne 20277
mp 19708 7549 20278
intro 20279
gen 20280
mp 19621 19697 20281
intro 20282
dne 20283
intro 20284
= 25 168
imp 20286 89
all 20287
imp 20288 89
imp 186 108
imp 20289 20290
spec 124 193 19903
spec 20291 17 20292
spec 102 1 7549
mp 102 20293 20294
mp 2873 20295 7549
mp 2751 20285 20296
intro 20297
intro 20298
gen 20299
mp 19645 19696 20300
mp 19624 19632 20301
intro 20302
intro 20303
intro 20304
gen 20305
gen 20306
gen 20307
gen 20308
mp 3023 19611 20309
intro 20310
mp 304 7549 7549
intro 20312
intro 20313
mp 306 7549 20314
intro 20315
dne 20316
+ 5 299
= 20318 127
spec 19898 299 7549
* 5 323
+ 17 20321
= 20322 1
subst 17064 127 300 7549 17246
= 25 42
spec 15 5 7549
spec 20325 299 20326
subst 20323 300 127 20324 20327
mp 20319 20320 20328
intro 20329
mp 19900 7549 20330
intro 20331
gen 20332
mp 303 20317 20333
intro 20334
dne 20335
intro 20336
gen 20337
gen 20338
gen 20339
gen 20340
mp 2990 20311 20341
intro 20342
= 7 127
imp 20344 89
all 20345
imp 20346 89
* 6 240
s 20348
* 20349 1
* 19736 17
s 20351
= 20350 20352
imp 20353 89
all 20354
imp 20355 89
imp 20347 20356
all 20357
imp 20358 89
all 20359
imp 204 2822
imp 2716 20361
all 20362
* 6 545
s 20364
* 20365 1
* 18328 17
s 20367
= 20366 20368
imp 20369 89
all 20370
imp 20371 89
imp 2873 20372
all 20373
imp 20374 89
all 20375
imp 20376 89
imp 20363 20377
imp 2814 20378
spec 2890 17 7549
spec 20379 5 20380
mp 2928 20381 7549
mp 2935 20382 7549
= 372 19736
imp 20384 89
all 20385
imp 20386 89
+ 19741 112
= 5 20388
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
imp 20387 20393
imp 20394 89
imp 3056 19376
imp 3041 20396
all 20397
all 20398
imp 20399 89
imp 20395 20400
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
* 323 5
s 20406
* 322 240
+ 20408 17
* 20407 20409
+ 240 20410
= 20411 329
imp 20412 89
all 20413
imp 20414 89
imp 20415 89
imp 327 20416
imp 20417 89
* 19771 112
s 20419
* 19770 389
+ 20421 127
* 20420 20422
+ 389 20423
= 20424 2954
imp 20425 89
all 20426
imp 20427 89
imp 20428 89
imp 2952 20429
imp 20430 89
imp 2961 20431
imp 2946 20432
all 20433
all 20434
imp 20435 89
imp 20418 20436
imp 20437 89
s 308
* 293 127
+ 20440 5
* 20439 20441
+ 127 20442
spec 20403 20443 7549
= 25 322
imp 20445 89
all 20446
imp 20447 89
imp 121 18559
spec 175 5 7549
spec 20449 293 20450
= 128 322
imp 20452 89
all 20453
imp 20454 89
= 25 127
imp 20456 89
all 20457
imp 20458 89
= 113 240
imp 20460 89
all 20461
imp 20462 89
imp 19155 121
imp 20463 20464
= 128 17
imp 20466 89
all 20467
imp 20468 89
imp 108 2994
imp 20469 20470
all 20471
spec 125 5 7549
spec 20472 112 20473
spec 20465 293 20474
mp 20459 20475 7549
+ 18230 1
= 20477 322
imp 20478 89
all 20479
imp 20480 89
= 128 18230
imp 20482 89
all 20483
imp 20484 89
* 51 240
= 880 20486
imp 20487 89
all 20488
imp 20489 89
+ 20486 1
= 20491 5
imp 20492 89
all 20493
imp 20494 89
imp 20495 19155
imp 20490 20496
= 2098 17
imp 20498 89
all 20499
imp 20500 89
imp 108 19166
imp 20501 20502
all 20503
spec 125 112 7549
spec 20504 13480 20505
spec 20497 293 20506
= 112 13480
imp 9742 19155
spec 110 112 7549
spec 20509 13480 20510
= 1 18230
spec 56 112 7549
refl 13480
law 20514
subst 20512 13480 112 20513 20515
mp 20508 20511 20516
mp 20485 20507 20517
= 128 127
imp 20519 89
all 20520
imp 20521 89
= 20491 246
imp 20523 89
all 20524
imp 20525 89
imp 19155 20526
imp 17641 20527
= 356 241
imp 20529 89
all 20530
imp 20531 89
+ 13080 1
= 20533 2264
imp 20534 89
all 20535
imp 20536 89
imp 108 20537
imp 20532 20538
all 20539
= 20533 148
imp 20541 89
all 20542
imp 20543 89
imp 108 20544
imp 2928 20545
all 20546
all 20547
spec 157 51 7549
spec 20548 168 20549
spec 20540 112 20550
spec 20528 112 20551
mp 17637 20552 17650
spec 92 112 7549
mp 20522 20553 20554
mp 20481 20518 20555
mp 20455 20476 20556
mp 20448 20451 20557
mp 327 7549 20558
* 1 20441
+ 20560 127
* 20561 294
+ 20562 5
= 20443 20563
spec 20413 20561 7549
s 2905
* 20566 20409
+ 240 20567
* 1 20409
+ 20569 240
* 20570 323
+ 20571 17
= 20568 20572
* 19736 1
s 20574
* 19735 545
+ 20576 5
* 20575 20577
+ 545 20578
* 1 20577
+ 20580 545
* 20581 19736
+ 20582 5
= 20579 20583
all 20584
* 19771 1
s 20586
* 19770 17
+ 20588 5
* 20587 20589
+ 17 20590
* 1 20589
+ 20592 17
* 20593 19771
+ 20594 5
= 20591 20595
all 20596
all 20597
spec 2903 293 7549
spec 20598 127 20599
spec 20585 5 20600
spec 20573 1 20601
mp 20564 20565 20602
intro 20603
mp 20415 20559 20604
intro 20605
mp 20418 7549 20606
* 2948 1
= 20608 20423
imp 20609 89
all 20610
imp 20611 89
* 18892 1
= 20613 5
imp 20614 89
all 20615
imp 20616 89
= 12385 18929
imp 20618 89
all 20619
imp 20620 89
imp 20621 89
imp 18928 20622
imp 20623 89
imp 20617 20624
imp 18936 20625
+ 20576 112
* 20352 20627
= 169 18938
imp 20629 89
all 20630
imp 20631 89
+ 18943 17
= 393 20633
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
imp 20632 20638
imp 20639 89
* 18938 1
= 20641 5
imp 20642 89
all 20643
imp 20644 89
+ 393 5
= 20646 20633
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
imp 20632 20651
imp 20652 89
imp 20645 20653
imp 20640 20654
all 20655
= 169 19503
imp 20657 89
all 20658
imp 20659 89
+ 19508 17
= 857 20661
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
imp 20660 20666
imp 20667 89
* 19503 1
= 20669 5
imp 20670 89
all 20671
imp 20672 89
+ 857 5
= 20674 20661
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
imp 20660 20679
imp 20680 89
imp 20673 20681
imp 20668 20682
all 20683
all 20684
= 427 329
imp 20686 89
all 20687
imp 20688 89
imp 20689 89
imp 327 20690
imp 20691 89
+ 427 5
= 20693 329
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
imp 327 20698
imp 20699 89
imp 2909 20700
imp 20692 20701
all 20702
all 20703
all 20704
spec 2923 545 7549
spec 20705 240 20706
spec 20685 5 20707
spec 20656 1 20708
spec 20626 20628 20709
mp 2961 20710 7549
= 20608 20420
imp 20712 89
all 20713
imp 20714 89
* 546 389
s 20716
* 20717 127
s 20718
= 20613 20719
imp 20720 89
all 20721
imp 20722 89
* 20719 5
= 20613 20724
imp 20725 89
all 20726
imp 20727 89
imp 20723 20728
= 20641 17
imp 20730 89
all 20731
imp 20732 89
= 20641 69
imp 20734 89
all 20735
imp 20736 89
imp 20733 20737
all 20738
spec 2736 20349 7549
spec 20739 20352 20740
spec 20729 20627 20741
* 6 389
s 20743
* 20744 1
= 20745 20719
imp 20746 89
all 20747
imp 20748 89
imp 2282 20749
spec 20750 5 7549
mp 2946 20751 7549
mp 20715 20742 20752
mp 20612 20711 20753
intro 20754
intro 20755
gen 20756
gen 20757
mp 20435 20607 20758
intro 20759
mp 20438 20444 20760
intro 20761
mp 20405 7549 20762
intro 20763
gen 20764
mp 20360 20383 20765
intro 20766
dne 20767
intro 20768
intro 20769
intro 20770
gen 20771
gen 20772
gen 20773
gen 20774
mp 2985 20343 20775
intro 20776
mp 327 7549 7549
intro 20778
intro 20779
mp 335 7549 20780
intro 20781
dne 20782
mp 327 7549 20783
mp 333 7549 7549
intro 20785
intro 20786
mp 335 7549 20787
intro 20788
dne 20789
+ 545 17
= 20791 20388
imp 20792 89
all 20793
imp 20794 89
= 20574 17
imp 20796 89
all 20797
+ 389 112
+ 19776 127
= 20799 20800
imp 20801 89
all 20802
imp 20803 89
* 8 19736
+ 20805 112
= 20791 20806
spec 20802 8 7549
* 18 19771
+ 20809 127
= 19429 20810
* 5 19736
+ 20812 112
subst 16934 545 20813 7549 16995
* 17 19771
+ 20815 127
+ 20816 1
= 20817 20810
* 19771 5
= 1 20819
refl 20574
law 20821
subst 20820 20574 17 7549 20822
subst 9813 17 20574 20823 9944
+ 20816 20819
= 20825 1
* 127 240
* 1 20827
* 5 20827
+ 12870 112
+ 20829 20830
+ 5 20831
+ 12675 20832
+ 20828 20833
+ 1 20834
= 1 20810
= 20810 1
+ 20829 12870
+ 5 20838
+ 12675 20839
+ 20828 20840
+ 1 20841
+ 20842 112
* 240 545
* 5 20844
* 17 20844
+ 20846 12871
+ 17 20847
+ 3624 20848
+ 20845 20849
+ 5 20850
+ 20851 127
= 20852 1
+ 20841 112
+ 1 20854
+ 20850 127
+ 5 20856
= 20857 8
= 20856 1
+ 20840 112
+ 20828 20860
+ 20849 127
+ 20845 20862
+ 20845 1
= 20863 20864
= 20862 1
+ 20839 112
+ 12675 20867
+ 20848 127
+ 3624 20869
+ 3624 1
= 20870 20871
= 20869 1
+ 20838 112
+ 5 20874
+ 20847 127
+ 17 20876
= 20877 25
+ 20847 1
+ 12871 1
+ 20846 20880
= 20879 20881
* 545 389
* 112 20883
+ 20884 5
+ 20885 1
+ 20884 8
= 20886 20887
all 20888
spec 23 20829 7549
spec 20889 12870 20890
spec 20882 112 20891
refl 20875
law 20893
subst 20878 20874 20831 20892 20894
+ 20848 1
+ 17 20879
= 20896 20897
+ 112 8
= 159 20899
all 20900
spec 23 5 7549
spec 20901 20838 20902
spec 20898 112 20903
subst 20873 20875 20832 20895 20904
refl 20868
law 20906
subst 20872 20867 20832 20905 20907
+ 20849 1
+ 3624 20896
= 20909 20910
+ 15315 5
+ 20912 1
+ 15315 8
= 20913 20914
all 20915
spec 23 12675 7549
spec 20916 20839 20917
spec 20911 112 20918
subst 20866 20868 20833 20908 20919
refl 20861
law 20921
subst 20865 20860 20833 20920 20922
+ 20850 1
+ 20845 20909
= 20924 20925
* 17 20883
+ 20927 5
+ 20928 1
+ 20927 8
= 20929 20930
all 20931
spec 23 20828 7549
spec 20932 20840 20933
spec 20926 112 20934
subst 20859 20861 20834 20923 20935
refl 20855
law 20937
subst 20858 20854 20834 20936 20938
+ 20851 1
+ 5 20924
= 20940 20941
spec 23 1 7549
spec 22 20841 20943
spec 20942 112 20944
subst 20853 20855 20835 20939 20945
= 20810 17223
= 20809 1
+ 20827 240
+ 51 20949
* 13 20950
+ 5 17
+ 20844 545
+ 51 20953
* 20952 20954
= 20955 1
+ 20828 12675
+ 1 20957
+ 20958 20839
+ 20845 3624
+ 5 20960
+ 20961 20848
= 20962 1
+ 20957 20839
+ 1 20964
+ 20960 20848
+ 5 20966
= 20967 8
+ 20960 1
+ 20845 20871
= 20969 20970
spec 20932 12675 20933
spec 20971 20839 20972
refl 20965
law 20974
subst 20968 20964 20841 20973 20975
+ 20961 1
+ 5 20969
= 20977 20978
spec 22 20957 20943
spec 20979 20839 20980
subst 20963 20965 20842 20976 20981
* 1 20950
* 5 20950
+ 20983 20984
* 5 20954
* 17 20954
+ 20986 20987
= 20988 1
+ 20958 20984
+ 20961 20987
= 20991 20977
= 20987 1
* 5 51
* 5 20949
+ 20994 20995
* 17 51
* 17 20953
+ 20997 20998
= 20999 1
+ 5 20995
+ 17 20998
= 21002 25
+ 20844 1
* 17 21004
+ 20846 70
= 21005 21006
* 112 8
+ 148 2725
= 21008 21009
all 21010
spec 74 5 7549
spec 21011 20827 21012
spec 21007 240 21013
refl 21001
law 21015
subst 21003 20995 20838 21014 21016
+ 1 20998
= 20999 21018
spec 53 5 7549
refl 20996
law 21021
subst 21019 20994 5 21020 21022
subst 21000 21001 20839 21017 21023
* 17 356
+ 20997 70
= 21025 21026
spec 21011 51 21012
spec 21027 20949 21028
subst 20993 20996 20839 21024 21029
refl 20990
law 21031
subst 20992 20984 20839 21030 21032
+ 1 20987
= 20988 21034
= 20986 1
* 1 20949
+ 52 21037
* 5 20953
+ 20994 21039
= 21040 1
+ 1 21037
+ 5 21039
= 21043 8
* 5 21004
+ 20845 59
= 21045 21046
spec 74 1 7549
spec 73 20827 21048
spec 21047 240 21049
refl 21042
law 21051
subst 21044 21037 20957 21050 21052
+ 1 21039
= 21040 21054
spec 53 1 7549
refl 21038
law 21057
subst 21055 52 1 21056 21058
subst 21041 21042 20958 21053 21059
* 5 356
+ 20994 59
= 21061 21062
spec 73 51 21048
spec 21063 20949 21064
subst 21036 21038 20958 21060 21065
refl 20985
law 21067
subst 21035 20983 20958 21066 21068
subst 20989 20990 20959 21033 21069
* 20952 1
+ 59 70
= 21071 21072
spec 80 1 7549
spec 79 5 21074
spec 21073 20950 21075
subst 20956 20985 20959 21070 21076
subst 20956 20959 20842 20982 21077
* 13 19736
* 20952 19771
= 21080 21071
= 19771 1
+ 20949 51
+ 20953 51
= 21084 1
+ 51 240
+ 20827 21086
+ 20844 356
+ 51 21004
= 21088 21089
+ 20883 8
+ 20883 1
+ 5 21092
= 21091 21093
all 21094
spec 34 20827 7549
spec 21095 51 21096
spec 21090 240 21097
+ 240 51
+ 20827 21099
+ 545 51
+ 20844 21101
= 21102 21004
+ 1 545
= 2098 21104
spec 15 240 7549
spec 21105 51 21106
refl 21100
law 21108
subst 21103 21099 21086 21107 21109
+ 20953 1
+ 20844 2098
= 21111 21112
+ 20883 5
+ 21114 1
= 21115 21091
all 21116
spec 23 20827 7549
spec 21117 240 21118
spec 21113 51 21119
subst 21085 21100 21087 21110 21120
subst 21085 21087 20950 21098 21121
s 20949
= 1 21084
+ 20949 0
s 21125
+ 20953 0
s 21127
= 21128 193
add0 20949
law 21130
refl 21126
law 21132
subst 21129 21125 20949 21131 21133
addS 20949 0
law 21135
subst 21085 21126 21123 21134 21136
refl 21083
law 21138
subst 21124 21083 21123 21137 21139
= 19771 193
= 19770 1
+ 51 127
* 21143 240
* 21086 545
= 21145 1
+ 240 20827
spec 21105 20827 21106
+ 20486 20827
* 51 545
+ 21150 20844
+ 1 20844
= 21151 21152
spec 56 240 7549
refl 21149
law 21155
subst 21153 20486 240 21154 21156
* 21086 1
* 240 1
+ 55 21159
= 21158 21160
+ 51 5
* 21162 1
+ 55 59
= 21163 21164
all 21165
spec 80 51 7549
spec 21166 127 21167
spec 21161 240 21168
subst 21146 21149 21147 21157 21169
subst 21146 21147 20949 21148 21170
= 19770 12727
= 241 1
+ 127 51
= 880 17227
spec 15 127 7549
spec 21175 51 21176
= 1 21099
= 21099 1
+ 127 0
s 21180
+ 240 0
s 21182
= 21183 193
add0 127
law 21185
refl 21181
law 21187
subst 21184 21180 127 21186 21188
addS 127 0
law 21190
subst 21179 21181 238 21189 21191
refl 21174
law 21193
subst 21178 21174 238 21192 21194
subst 21173 21174 21143 21177 21195
refl 19735
law 21197
subst 21172 238 21143 21196 21198
subst 21142 21144 20949 21171 21199
refl 19736
law 21201
subst 21141 19735 20949 21200 21202
subst 21082 21123 21083 21140 21203
subst 21082 21083 20950 21122 21204
refl 21079
law 21206
subst 21081 19736 20950 21205 21207
= 20809 19776
spec 20325 1 20326
refl 20805
law 21211
subst 21209 8 13 21210 21212
subst 20948 21079 20951 21208 21213
subst 20948 20951 20842 21078 21214
refl 20806
law 21216
subst 20947 20805 20842 21215 21217
subst 20837 20843 20835 20946 21218
subst 20836 20806 20835 21219 21217
+ 20832 20958
+ 12871 127
+ 20846 21222
+ 17 21223
+ 21224 20961
= 21225 1
+ 12675 20831
+ 20828 21227
+ 1 21228
+ 5 21229
+ 3624 21223
+ 20845 21231
+ 5 21232
+ 17 21233
= 21234 1
+ 5 21228
+ 1 21236
+ 17 21232
+ 5 21238
= 21239 8
= 21238 1
+ 5 21227
+ 20828 21242
+ 17 21231
+ 20845 21244
= 21245 20864
+ 17 20871
+ 3624 25
= 21247 21248
+ 5 113
= 20899 21250
all 21251
spec 34 5 7549
spec 21252 12675 21253
spec 21249 20831 21254
refl 21243
law 21256
subst 21246 21242 20833 21255 21257
+ 17 20864
+ 20845 25
= 21259 21260
spec 21252 20828 21253
spec 21261 21227 21262
subst 21241 21243 20834 21258 21263
refl 21237
law 21265
subst 21240 21236 20834 21264 21266
spec 21252 1 21253
spec 32 21228 21268
subst 21235 21237 20835 21267 21269
+ 20831 20958
+ 5 21271
+ 21223 20961
+ 17 21273
= 21274 25
= 21273 1
+ 12675 20830
+ 20828 21277
+ 1 21278
+ 20829 21279
+ 3624 21222
+ 20845 21281
+ 5 21282
+ 20846 21283
= 21284 1
+ 20829 21278
+ 1 21286
+ 20846 21282
+ 5 21288
= 21289 8
= 21288 1
+ 20829 21277
+ 20828 21292
+ 20846 21281
+ 20845 21294
= 21295 20864
+ 20846 20871
+ 20846 1
+ 3624 21298
= 21297 21299
+ 20884 1
+ 5 21301
= 20887 21302
all 21303
spec 34 20829 7549
spec 21304 12675 21305
spec 21300 20830 21306
refl 21293
law 21308
subst 21296 21292 21227 21307 21309
+ 20846 20864
+ 20845 21298
= 21311 21312
spec 21304 20828 21305
spec 21313 21277 21314
subst 21291 21293 21228 21310 21315
refl 21287
law 21317
subst 21290 21286 21228 21316 21318
+ 20846 8
+ 5 21298
= 21320 21321
spec 21304 1 21305
spec 21322 21278 21323
subst 21285 21287 21229 21319 21324
+ 20830 20958
+ 20829 21326
+ 21222 20961
+ 20846 21328
= 21329 21298
= 21328 1
+ 12675 112
+ 20828 21332
+ 1 21333
+ 12870 21334
+ 3624 127
+ 20845 21336
+ 5 21337
+ 12871 21338
= 21339 1
+ 12870 21333
+ 1 21341
+ 12871 21337
+ 5 21343
= 21344 8
= 21343 1
+ 12870 21332
+ 20828 21347
+ 12871 21336
+ 20845 21349
= 21350 20864
+ 12871 20871
+ 3624 20880
= 21352 21353
+ 15150 8
+ 15150 1
+ 5 21356
= 21355 21357
all 21358
spec 34 12870 7549
spec 21359 12675 21360
spec 21354 112 21361
refl 21348
law 21363
subst 21351 21347 21277 21362 21364
+ 12871 20864
+ 20845 20880
= 21366 21367
spec 21359 20828 21360
spec 21368 21332 21369
subst 21346 21348 21278 21365 21370
refl 21342
law 21372
subst 21345 21341 21278 21371 21373
+ 12871 8
+ 5 20880
= 21375 21376
spec 21359 1 21360
spec 21377 21333 21378
subst 21340 21342 21279 21374 21379
+ 112 20958
+ 12870 21381
+ 127 20961
+ 12871 21383
= 21384 20880
= 21383 1
+ 112 20957
+ 1 21387
+ 127 20960
+ 5 21389
= 21390 8
= 21389 1
+ 112 12675
+ 20828 21393
+ 127 3624
+ 20845 21395
= 21396 20864
= 128 17223
spec 15 112 7549
spec 21398 12675 21399
refl 21394
law 21401
subst 21397 21393 21332 21400 21402
+ 127 20864
+ 20845 128
= 21404 21405
+ 240 8
+ 5 880
= 21407 21408
all 21409
spec 34 112 7549
spec 21410 20828 21411
spec 21406 12675 21412
subst 21392 21394 21333 21403 21413
refl 21388
law 21415
subst 21391 21387 21333 21414 21416
+ 127 8
+ 5 128
= 21418 21419
spec 21410 1 21411
spec 21420 20957 21421
subst 21386 21388 21334 21417 21422
refl 21382
law 21424
subst 21385 21381 21334 21423 21425
+ 21222 1
+ 12871 128
= 21427 21428
+ 15150 5
+ 21430 1
= 21431 21355
all 21432
spec 23 12870 7549
spec 21433 112 21434
spec 21429 20958 21435
subst 21331 21382 21335 21426 21436
subst 21331 21335 21279 21380 21437
refl 21327
law 21439
subst 21330 21326 21279 21438 21440
+ 21223 1
+ 20846 21427
= 21442 21443
spec 20889 20830 20890
spec 21444 20958 21445
subst 21276 21327 21280 21441 21446
subst 21276 21280 21229 21325 21447
refl 21272
law 21449
subst 21275 21271 21229 21448 21450
+ 21224 1
+ 17 21442
= 21452 21453
spec 20901 20831 20902
spec 21454 20958 21455
subst 21226 21272 21230 21451 21456
subst 21226 21230 20835 21270 21457
+ 20832 20574
+ 21224 20819
= 21460 21452
= 20819 1
* 20950 1
* 20954 5
= 21464 1
* 20949 1
+ 55 21466
* 20953 5
+ 357 21468
= 21469 1
+ 1 21466
+ 5 21468
= 21472 8
= 21468 1
* 20827 1
+ 21475 21159
* 20844 5
* 545 5
+ 21477 21478
= 21479 1
+ 20828 21159
+ 20845 21478
= 21482 20864
* 545 1
= 21484 12727
spec 66 240 7549
spec 21485 1 21486
refl 21481
law 21488
subst 21483 21159 12675 21487 21489
+ 1 21478
= 21479 21491
= 21477 1
* 127 12675
* 240 3624
= 21495 1
* 10171 240
* 12870 1
* 5 21159
= 21498 21499
spec 85 127 10018
spec 21500 240 21501
* 14664 240
* 15174 545
= 21504 12727
= 21159 12675
spec 66 127 7549
spec 21506 1 21507
refl 21503
law 21509
subst 21505 14664 10171 21508 21510
= 1 21504
* 21478 1
* 545 59
= 21513 21514
all 21515
spec 86 127 7549
spec 21516 1 21517
spec 15177 240 21518
subst 21512 21503 21494 21519 21510
subst 21496 21503 21497 21511 21520
subst 21496 21497 20828 21502 21521
* 127 21159
* 240 21478
= 21524 21159
refl 21523
law 21526
subst 21525 21159 12675 21487 21527
* 20844 1
* 240 21484
= 21529 21530
spec 21516 240 21517
spec 21531 1 21532
subst 21493 21523 21494 21528 21533
subst 21493 21494 20828 21522 21534
refl 21476
law 21536
subst 21492 21475 20828 21535 21537
subst 21480 21481 20957 21490 21538
* 20953 1
+ 21529 21484
= 21540 21541
* 21114 1
* 20883 1
+ 21544 59
= 21543 21545
all 21546
spec 80 20827 7549
spec 21547 240 21548
spec 21542 1 21549
subst 21474 21476 20957 21539 21550
refl 21471
law 21552
subst 21473 21466 20957 21551 21553
+ 1 21468
= 21469 21555
spec 56 1 7549
refl 21467
law 21558
subst 21556 55 1 21557 21559
subst 21470 21471 20958 21554 21560
* 20954 1
+ 55 21540
= 21562 21563
spec 21166 20949 21167
spec 21564 1 21565
subst 21465 21467 20958 21561 21566
= 20819 64
subst 21568 19736 20950 21205 20822
subst 21462 21463 20958 21567 21569
refl 21459
law 21571
subst 21461 20574 20958 21570 21572
+ 1 20819
= 20825 21574
= 20816 1
= 20816 17223
= 20815 1
= 20815 70
refl 20812
law 21580
subst 21579 19736 20950 21205 21581
subst 21578 20984 20839 21030 21582
refl 20813
law 21584
subst 21577 20812 20839 21583 21585
subst 21576 20867 20832 20905 21586
+ 20813 20574
refl 21588
law 21589
subst 21575 20813 20832 21587 21590
subst 20826 21459 21221 21573 21591
subst 20826 21221 20835 21458 21592
subst 20826 20835 20806 21220 21593
subst 20818 20574 17 20824 21594
subst 20811 20813 545 20814 21595
mp 20807 20808 21596
intro 21597
mp 20804 7549 21598
intro 21599
gen 21600
mp 20798 7549 21601
intro 21602
dne 21603
mp 20795 7549 21604
intro 21605
gen 21606
mp 332 20790 21607
intro 21608
dne 21609
mp 2914 20784 21610
intro 21611
intro 21612
intro 21613
gen 21614
gen 21615
gen 21616
gen 21617
gen 21618
mp 2924 20777 21619
intro 21620
+ 2652 17
* 3024 21622
+ 112 21623
= 21624 1
* 1 15239
* 1 15213
* 112 112
* 17 21628
* 1 21629
+ 17 15213
+ 5 21631
+ 21630 21632
+ 21627 21633
+ 21626 21634
+ 64 21635
* 5 21622
+ 21637 112
* 21638 238
+ 21639 17
= 1 21640
= 21640 1
+ 21630 21631
+ 21627 21643
+ 21626 21644
+ 64 21645
+ 21646 5
* 5 13867
* 5 15265
* 127 127
* 112 21650
* 5 21651
+ 112 15265
+ 21652 21653
+ 21649 21654
+ 21648 21655
+ 9955 21656
+ 21657 17
= 21658 1
+ 21645 5
+ 64 21660
+ 21656 17
+ 9955 21662
+ 9955 1
= 21663 21664
= 21662 1
+ 21644 5
+ 21626 21667
+ 21655 17
+ 21648 21669
+ 21648 1
= 21670 21671
= 21669 1
+ 21643 5
+ 21627 21674
+ 21654 17
+ 21649 21676
+ 21649 1
= 21677 21678
= 21676 1
+ 21631 5
+ 21630 21681
+ 21653 17
+ 21652 21683
+ 21652 1
= 21684 21685
= 21683 1
+ 5 15213
+ 17 21688
+ 112 25
+ 17 113
= 21690 21691
all 21420
spec 34 17 7549
spec 21693 5 21694
spec 21692 15213 21695
+ 15213 5
+ 17 21697
+ 15265 17
+ 112 21699
= 21700 113
+ 15265 1
+ 1 15265
= 21702 21703
spec 15 15213 7549
spec 21704 5 21705
refl 21698
law 21707
subst 21701 21697 21688 21706 21708
+ 21653 1
+ 112 21702
= 21710 21711
+ 19234 1
= 21713 21418
all 21714
spec 23 17 7549
spec 21715 15213 21716
spec 21712 5 21717
subst 21687 21698 21689 21709 21718
subst 21687 21689 21632 21696 21719
refl 21682
law 21721
subst 21686 21681 21632 21720 21722
+ 21654 1
+ 21652 21710
= 21724 21725
* 240 240
* 127 21727
* 17 21728
+ 21729 5
+ 21730 1
+ 21729 8
= 21731 21732
all 21733
spec 23 21630 7549
spec 21734 21631 21735
spec 21726 5 21736
subst 21680 21682 21633 21723 21737
refl 21675
law 21739
subst 21679 21674 21633 21738 21740
+ 21655 1
+ 21649 21724
= 21742 21743
* 17 20827
+ 21745 5
+ 21746 1
+ 21745 8
= 21747 21748
all 21749
spec 23 21627 7549
spec 21750 21643 21751
spec 21744 5 21752
subst 21673 21675 21634 21741 21753
refl 21668
law 21755
subst 21672 21667 21634 21754 21756
+ 21656 1
+ 21648 21742
= 21758 21759
* 17 14466
+ 21761 5
+ 21762 1
+ 21761 8
= 21763 21764
all 21765
spec 23 21626 7549
spec 21766 21644 21767
spec 21760 5 21768
subst 21666 21668 21635 21757 21769
refl 21661
law 21771
subst 21665 21660 21635 21770 21772
+ 21657 1
+ 9955 21758
= 21774 21775
+ 21697 1
+ 15213 8
= 21777 21778
all 21779
spec 23 64 7549
spec 21780 21645 21781
spec 21776 5 21782
subst 21659 21661 21636 21773 21783
= 21640 42
= 21639 1
+ 21627 17
+ 64 21787
+ 51 112
* 21788 21789
+ 21649 112
+ 9955 21791
* 21792 21143
= 21793 1
+ 64 21626
+ 21795 21644
+ 9955 21648
+ 21797 1
+ 9955 21671
= 21798 21799
spec 21780 21626 21781
spec 21800 21644 21801
* 64 21789
* 21787 21789
+ 21803 21804
* 9955 21143
* 21791 21143
+ 21806 21807
= 21808 1
+ 21795 21804
+ 21797 21807
= 21811 21798
= 21807 1
+ 21627 21630
+ 21814 21631
+ 21649 21652
+ 21816 1
+ 21649 21685
= 21817 21818
spec 21750 21630 21751
spec 21819 21631 21820
* 21627 21789
* 17 21789
+ 21822 21823
* 21649 21143
* 112 21143
+ 21825 21826
= 21827 1
+ 21814 21823
+ 21816 21826
= 21830 21817
= 21826 1
+ 20997 15213
* 112 51
+ 21834 15265
= 21835 21703
spec 53 17 7549
refl 21833
law 21838
subst 21836 20997 17 21837 21839
* 112 356
+ 21834 2725
= 21841 21842
* 127 8
+ 13741 14664
= 21844 21845
all 21846
spec 74 17 7549
spec 21847 51 21848
spec 21843 112 21849
subst 21832 21833 21631 21840 21850
refl 21829
law 21852
subst 21831 21823 21631 21851 21853
+ 1 21826
= 21827 21855
= 21825 1
* 21627 51
* 21627 112
+ 21858 21859
* 21649 51
* 21649 127
+ 21861 21862
= 21863 1
+ 21627 21859
+ 21649 21862
= 21866 21678
= 21862 1
* 15213 112
* 1 21869
* 15265 127
* 5 21871
= 21872 59
spec 15490 112 15491
refl 21870
law 21875
subst 21873 21869 21629 21874 21876
* 21649 1
* 5 15488
= 21878 21879
spec 85 15213 10018
spec 21880 112 21881
subst 21868 21870 21630 21877 21882
refl 21865
law 21884
subst 21867 21859 21630 21883 21885
+ 1 21862
= 21863 21887
spec 53 21627 7549
refl 21860
law 21890
subst 21888 21858 21627 21889 21891
subst 21864 21865 21814 21886 21892
* 21649 356
+ 21861 21878
= 21894 21895
* 21745 8
* 21745 5
* 21745 1
+ 21898 21899
= 21897 21900
all 21901
spec 74 21627 7549
spec 21902 51 21903
spec 21896 112 21904
subst 21857 21860 21814 21893 21905
refl 21824
law 21907
subst 21856 21822 21814 21906 21908
subst 21828 21829 21815 21854 21909
* 21791 1
+ 21878 2725
= 21911 21912
* 21746 1
+ 21899 59
= 21914 21915
all 21916
spec 80 21627 7549
spec 21917 17 21918
spec 21913 21789 21919
subst 21813 21824 21815 21910 21920
subst 21813 21815 21644 21821 21921
refl 21810
law 21923
subst 21812 21804 21644 21922 21924
+ 1 21807
= 21808 21926
= 21806 1
* 64 51
* 64 112
+ 21929 21930
* 9955 51
* 9955 127
+ 21932 21933
= 21934 1
+ 64 21930
+ 9955 21933
= 21937 21664
* 9955 1
* 5 70
= 21939 21940
spec 85 5 10018
spec 21941 112 21942
refl 21936
law 21944
subst 21938 21930 21626 21943 21945
+ 1 21933
= 21934 21947
spec 53 64 7549
refl 21931
law 21950
subst 21948 21929 64 21949 21951
subst 21935 21936 21795 21946 21952
* 9955 356
+ 21932 21939
= 21954 21955
* 15213 8
+ 15463 15214
= 21957 21958
all 21959
spec 74 64 7549
spec 21960 51 21961
spec 21956 112 21962
subst 21928 21931 21795 21953 21963
refl 21805
law 21965
subst 21927 21803 21795 21964 21966
subst 21809 21810 21796 21925 21967
* 21792 1
+ 21939 21911
= 21969 21970
* 21697 1
+ 15214 59
= 21972 21973
all 21974
spec 80 64 7549
spec 21975 21787 21976
spec 21971 21789 21977
subst 21794 21805 21796 21968 21978
subst 21794 21796 21646 21802 21979
* 21788 261
* 21792 238
= 21982 21969
= 238 1
+ 112 51
spec 21398 51 21399
= 1 21174
= 21174 1
+ 112 0
s 21989
= 21181 193
add0 112
law 21992
refl 21990
law 21994
subst 21991 21989 112 21993 21995
addS 112 0
law 21997
subst 21988 21990 261 21996 21998
refl 21985
law 22000
subst 21987 21985 261 21999 22001
subst 21984 21985 21789 21986 22002
refl 21981
law 22004
subst 21983 261 21789 22003 22005
* 1 238
= 21639 22007
= 21638 1
+ 64 21627
+ 22010 17
+ 9955 21649
+ 22012 1
+ 9955 21678
= 22013 22014
spec 21780 21627 21781
spec 22015 17 22016
= 21638 19429
= 21637 1
* 1 21688
* 5 25
+ 9955 59
= 22021 22022
spec 73 5 21048
spec 22023 15213 22024
= 21637 59
= 21622 1
= 21622 42
refl 2893
law 22029
subst 22028 766 15213 15496 22030
subst 22027 21697 21688 21706 22031
refl 2896
law 22033
subst 22026 2893 21688 22032 22034
subst 22019 22020 22010 22025 22035
refl 2897
law 22037
subst 22018 2896 22010 22036 22038
subst 22009 22011 21788 22017 22039
refl 2898
law 22041
subst 22008 2897 21788 22040 22042
subst 21786 21981 21790 22006 22043
subst 21786 21790 21646 21980 22044
refl 2899
law 22046
subst 21785 2898 21646 22045 22047
subst 21642 21647 21636 21784 22048
subst 21641 2899 21636 22049 22047
+ 21630 21688
+ 21627 22051
+ 21626 22052
+ 64 22053
+ 17 22054
+ 17 15265
+ 21652 22056
+ 21649 22057
+ 21648 22058
+ 9955 22059
+ 112 22060
= 22061 1
+ 17 22053
+ 64 22063
+ 112 22059
+ 9955 22065
= 22066 21664
= 22065 1
+ 17 22052
+ 21626 22069
+ 112 22058
+ 21648 22071
= 22072 21671
= 22071 1
+ 17 22051
+ 21627 22075
+ 112 22057
+ 21649 22077
= 22078 21678
= 22077 1
+ 21630 21689
+ 112 22056
+ 21652 22082
= 22083 21685
refl 22081
law 22085
subst 22084 21689 21632 21696 22086
+ 112 21685
+ 21652 113
= 22088 22089
spec 21693 21630 21694
spec 22090 21688 22091
subst 22080 22081 21633 22087 22092
refl 22076
law 22094
subst 22079 22075 21633 22093 22095
+ 112 21678
+ 21649 113
= 22097 22098
spec 21693 21627 21694
spec 22099 22051 22100
subst 22074 22076 21634 22096 22101
refl 22070
law 22103
subst 22073 22069 21634 22102 22104
+ 112 21671
+ 21648 113
= 22106 22107
spec 21693 21626 21694
spec 22108 22052 22109
subst 22068 22070 21635 22105 22110
refl 22064
law 22112
subst 22067 22063 21635 22111 22113
+ 112 21664
+ 9955 113
= 22115 22116
spec 21693 64 21694
spec 22117 22053 22118
subst 22062 22064 21636 22114 22119
= 21624 113
= 21623 1
+ 1 3717
+ 51 22123
* 22124 21688
* 5 127
+ 5 22126
+ 51 22127
* 22128 22056
= 22129 1
+ 21626 21814
+ 64 22131
+ 21688 22132
+ 21648 21816
+ 9955 22134
+ 22056 22135
= 22136 1
+ 21630 15213
+ 21627 22138
+ 21626 22139
+ 64 22140
+ 5 22141
+ 21652 15265
+ 21649 22143
+ 21648 22144
+ 9955 22145
+ 17 22146
= 22147 1
+ 5 22140
+ 64 22149
+ 17 22145
+ 9955 22151
= 22152 21664
= 22151 1
+ 5 22139
+ 21626 22155
+ 17 22144
+ 21648 22157
= 22158 21671
= 22157 1
+ 5 22138
+ 21627 22161
+ 17 22143
+ 21649 22163
= 22164 21678
+ 17 21685
+ 21652 25
= 22166 22167
spec 21252 21630 21253
spec 22168 15213 22169
refl 22162
law 22171
subst 22165 22161 22051 22170 22172
+ 17 21678
+ 21649 25
= 22174 22175
spec 21252 21627 21253
spec 22176 22138 22177
subst 22160 22162 22052 22173 22178
refl 22156
law 22180
subst 22159 22155 22052 22179 22181
+ 17 21671
+ 21648 25
= 22183 22184
spec 21252 21626 21253
spec 22185 22139 22186
subst 22154 22156 22053 22182 22187
refl 22150
law 22189
subst 22153 22149 22053 22188 22190
+ 17 21664
+ 9955 25
= 22192 22193
spec 21252 64 21253
spec 22194 22140 22195
subst 22148 22150 22054 22191 22196
+ 15213 22132
+ 5 22198
+ 15265 22135
+ 17 22200
= 22201 25
= 22200 1
+ 15213 22131
+ 64 22204
+ 15265 22134
+ 9955 22206
= 22207 21664
= 22206 1
+ 15213 21814
+ 21626 22210
+ 15265 21816
+ 21648 22212
= 22213 21671
= 22212 1
+ 15213 21630
+ 21627 22216
+ 15265 21652
+ 21649 22218
= 22219 21678
spec 21704 21630 21705
refl 22217
law 22222
subst 22220 22216 22138 22221 22223
+ 15265 21678
+ 21649 21702
= 22225 22226
+ 20827 8
+ 20827 1
+ 5 22229
= 22228 22230
all 22231
spec 34 15213 7549
spec 22232 21627 22233
spec 22227 21630 22234
subst 22215 22217 22139 22224 22235
refl 22211
law 22237
subst 22214 22210 22139 22236 22238
+ 15265 21671
+ 21648 21702
= 22240 22241
spec 22232 21626 22233
spec 22242 21814 22243
subst 22209 22211 22140 22239 22244
refl 22205
law 22246
subst 22208 22204 22140 22245 22247
+ 15265 21664
+ 9955 21702
= 22249 22250
spec 22232 64 22233
spec 22251 22131 22252
subst 22203 22205 22141 22248 22253
refl 22199
law 22255
subst 22202 22198 22141 22254 22256
+ 22056 1
+ 17 21702
= 22258 22259
spec 20901 15213 20902
spec 22260 22132 22261
subst 22137 22199 22142 22257 22262
subst 22137 22142 22054 22197 22263
* 51 21688
* 22123 21688
+ 22265 22266
* 51 22056
* 22127 22056
+ 22268 22269
= 22270 1
+ 21688 22266
+ 22056 22269
= 22273 22258
= 22269 1
+ 21626 21630
+ 22010 22276
+ 21648 21652
+ 22012 22278
= 22279 1
+ 21627 22276
+ 64 22281
+ 21649 22278
+ 9955 22283
= 22284 21664
+ 21649 21671
+ 21648 21678
= 22286 22287
+ 21745 1
+ 5 22289
= 21748 22290
all 22291
spec 34 21627 7549
spec 22292 21626 22293
spec 22288 21630 22294
refl 22282
law 22296
subst 22285 22281 22131 22295 22297
spec 22015 22276 22016
subst 22280 22282 22132 22298 22299
* 3717 21688
+ 22020 22301
* 5 22056
* 22126 22056
+ 22303 22304
= 22305 1
+ 22010 22301
+ 22012 22304
= 22308 22013
= 22304 1
* 3717 5
* 3717 15213
+ 22311 22312
* 22126 17
* 22126 15265
+ 22314 22315
= 22316 1
+ 21626 22312
+ 21648 22315
= 22319 21671
= 22315 1
* 112 15213
* 1 22322
* 127 15265
* 5 22324
= 22325 59
= 22324 1
* 766 112
* 2652 127
= 22329 10171
refl 22328
law 22331
subst 22330 766 15213 15496 22332
= 1 22329
spec 16634 112 16635
subst 22334 22328 22322 22335 22332
subst 22327 22328 21869 22333 22336
subst 22327 21869 21629 21874 22337
refl 22323
law 22339
subst 22326 22322 21629 22338 22340
* 22126 1
* 5 14664
= 22342 22343
spec 85 112 10018
spec 22344 15213 22345
subst 22321 22323 21630 22341 22346
refl 22318
law 22348
subst 22320 22312 21630 22347 22349
+ 1 22315
= 22316 22351
= 22314 1
* 1 148
* 5 146
= 22355 59
refl 22354
law 22357
subst 22356 148 15239 15250 22358
spec 22344 5 22345
subst 22353 22354 21626 22359 22360
refl 22313
law 22362
subst 22352 22311 21626 22361 22363
subst 22317 22318 22276 22350 22364
* 22126 25
+ 22314 22342
= 22366 22367
* 17 240
* 22369 8
* 22369 5
* 22369 1
+ 22371 22372
= 22370 22373
all 22374
spec 74 3717 7549
spec 22375 5 22376
spec 22368 15213 22377
subst 22310 22313 22276 22365 22378
refl 22307
law 22380
subst 22309 22301 22276 22379 22381
+ 1 22304
= 22305 22383
refl 22302
law 22385
subst 22384 22020 22010 22025 22386
subst 22306 22307 22277 22382 22387
* 22127 1
+ 59 22342
= 22389 22390
spec 79 3717 21074
spec 22391 21688 22392
subst 22275 22302 22277 22388 22393
subst 22275 22277 22132 22300 22394
refl 22272
law 22396
subst 22274 22266 22132 22395 22397
+ 1 22269
= 22270 22399
= 22268 1
* 51 15213
+ 357 22402
* 51 15265
+ 13080 22404
= 22405 1
+ 5 22402
+ 17 22404
= 22408 25
spec 56 15213 7549
refl 22407
law 22411
subst 22409 22402 15213 22410 22412
+ 1 22404
= 22405 22414
spec 56 5 7549
refl 22403
law 22417
subst 22415 357 5 22416 22418
subst 22406 22407 21688 22413 22419
* 51 25
+ 13080 55
= 22421 22422
* 51 8
+ 357 55
= 22424 22425
all 22426
spec 74 51 7549
spec 22427 5 22428
spec 22423 15213 22429
subst 22401 22403 21688 22420 22430
refl 22267
law 22432
subst 22400 22265 21688 22431 22433
subst 22271 22272 22133 22398 22434
* 22128 1
+ 55 22389
= 22436 22437
spec 21166 22123 21167
spec 22438 21688 22439
subst 22130 22267 22133 22435 22440
subst 22130 22133 22054 22264 22441
* 22124 2893
* 22128 21622
= 22444 22436
refl 22443
law 22446
subst 22445 2893 21688 22032 22447
* 1 21622
= 21623 22449
= 3024 1
+ 22123 51
+ 22127 51
= 22453 1
+ 51 3717
+ 1 22455
+ 5 356
+ 51 8
= 22457 22458
spec 34 1 7549
spec 33 51 22460
spec 22459 3717 22461
+ 3717 51
+ 1 22463
+ 22126 51
+ 5 22465
= 22466 8
+ 22126 1
+ 1 22126
= 22468 22469
spec 15 3717 7549
spec 22470 51 22471
refl 22464
law 22473
subst 22467 22463 22455 22472 22474
+ 22127 1
+ 5 22468
= 22476 22477
spec 22 3717 20943
spec 22478 51 22479
subst 22454 22464 22456 22475 22480
subst 22454 22456 22124 22462 22481
s 22123
= 1 22453
+ 22123 0
s 22485
+ 22127 0
s 22487
= 22488 193
add0 22123
law 22490
refl 22486
law 22492
subst 22489 22485 22123 22491 22493
addS 22123 0
law 22495
subst 22454 22486 22483 22494 22496
refl 22452
law 22498
subst 22484 22452 22483 22497 22499
= 3024 193
= 246 1
* 21789 1
* 21143 5
= 22504 1
+ 55 2725
+ 357 13741
= 22507 1
+ 1 2725
+ 5 13741
= 22510 8
spec 15248 1 15249
refl 22509
law 22513
subst 22511 2725 3717 22512 22514
+ 1 13741
= 22507 22516
refl 22506
law 22518
subst 22517 55 1 21557 22519
subst 22508 22509 22123 22515 22520
* 21143 1
+ 55 14664
= 22522 22523
spec 21166 112 21167
spec 22524 1 22525
subst 22505 22506 22123 22521 22526
= 246 64
refl 266
law 22529
subst 22528 261 21789 22003 22530
subst 22502 22503 22123 22527 22531
refl 2892
law 22533
subst 22501 266 22123 22532 22534
subst 22451 22483 22452 22500 22535
subst 22451 22452 22124 22482 22536
refl 2894
law 22538
subst 22450 2892 22124 22537 22539
subst 22122 22443 22125 22448 22540
subst 22122 22125 22054 22442 22541
refl 2895
law 22543
subst 22121 2894 22054 22542 22544
subst 21625 22055 21636 22120 22545
subst 21625 21636 2899 22050 22546
gen 22547
gen 22548
gen 22549
gen 22550
mp 2904 21621 22551
intro 22552
imp 2873 20356
all 22554
imp 22555 89
all 22556
imp 22557 89
imp 204 22558
all 22559
spec 22559 1 7549
spec 92 1 7549
mp 92 22561 22562
intro 22563
imp 278 20356
all 22565
imp 22566 89
all 22567
imp 22568 89
imp 234 22569
imp 22559 22570
all 22571
imp 388 2882
all 22573
imp 22574 89
all 22575
imp 22576 89
imp 97 22577
ind 22559
* 6 112
s 22580
* 22581 1
* 294 0
s 22583
= 22582 22584
imp 22585 89
all 22586
imp 22587 89
imp 388 22588
all 22589
spec 22575 0 7549
spec 181 1 7549
imp 97 186
imp 2688 22593
= 372 17
imp 22595 89
all 22596
imp 22597 89
imp 108 13182
imp 22598 22599
all 22600
spec 125 193 7549
spec 22601 0 22602
spec 22594 1 22603
mp 388 22604 7549
spec 97 1 7549
mp 97 22605 22606
mp 180 22592 22607
intro 22608
dne 22609
intro 22610
gen 22611
mp 22590 22591 22612
intro 22613
intro 22614
mp 22578 22579 22615
spec 20291 5 20292
mp 102 22617 20294
mp 234 22618 7549
mp 204 7549 22619
= 7 238
imp 22621 89
all 22622
imp 22623 89
* 19771 17
s 22625
= 20366 22626
imp 22627 89
all 22628
imp 22629 89
imp 22624 22630
all 22631
imp 22632 89
all 22633
imp 22634 89
* 2834 5
= 22636 20575
imp 22637 89
all 22638
imp 22639 89
imp 22640 89
all 22641
= 113 112
imp 22643 89
all 22644
imp 22645 89
* 2948 5
= 22647 20587
imp 22648 89
all 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
imp 20347 22654
imp 20522 22655
imp 19769 22656
imp 19762 22657
imp 19314 19819
imp 2716 22659
all 22660
* 3043 5
s 20613
= 22662 22663
imp 22664 89
all 22665
imp 22666 89
imp 22667 89
all 22668
imp 22669 89
imp 234 22670
imp 19900 22671
imp 22661 22672
imp 19815 22673
all 22674
= 356 389
imp 22676 89
all 22677
imp 22678 89
= 59 398
imp 22680 89
all 22681
imp 22682 89
imp 2818 22683
imp 2716 22684
all 22685
* 3075 5
* 19012 1
s 22688
= 22687 22689
imp 22690 89
all 22691
imp 22692 89
imp 22693 89
all 22694
imp 22695 89
imp 234 22696
imp 2829 22697
imp 22686 22698
imp 22679 22699
all 22700
all 22701
spec 2850 112 7549
spec 22702 17 22703
spec 22675 17 22704
spec 22658 5 22705
mp 2814 22706 7549
mp 2825 22707 7549
spec 92 17 7549
mp 22646 22708 22709
mp 3096 22710 7549
* 20717 17
s 22712
= 20745 22713
imp 22714 89
all 22715
imp 22716 89
imp 1038 22717
all 22718
imp 22719 89
all 22720
imp 22721 89
= 7 546
imp 22723 89
all 22724
imp 22725 89
* 20044 1
* 20075 17
s 22728
= 22727 22729
imp 22730 89
all 22731
imp 22732 89
imp 22726 22733
all 22734
imp 22735 89
all 22736
imp 22737 89
* 127 22713
+ 22739 17
* 20717 22740
s 22741
= 20745 22742
imp 22743 89
all 22744
imp 22745 89
imp 1038 22746
all 22747
* 17 20575
+ 22749 1
spec 22736 22750 7549
* 3075 1
= 22752 5
imp 22753 89
all 22754
imp 22755 89
s 20819
* 20420 22757
* 112 22757
+ 22759 5
* 19771 22760
s 22761
= 1 22742
* 20717 1
s 22764
* 127 22765
+ 22766 1
* 20717 22767
s 22768
* 20719 22765
= 22769 22770
* 20075 1
s 22772
* 5 22773
+ 22774 1
* 20075 22775
s 22776
* 20075 5
s 22778
* 22779 22773
= 22777 22780
all 22781
spec 2861 19771 7549
spec 22782 112 22783
spec 22771 5 22784
refl 22762
law 22786
subst 22763 22762 22758 22785 22787
imp 9645 89
* 20719 22713
= 20745 22790
imp 22791 89
all 22792
imp 22793 89
* 20075 240
s 22795
= 22752 22796
imp 22797 89
all 22798
imp 22799 89
* 22796 5
= 22752 22801
imp 22802 89
all 22803
imp 22804 89
imp 22800 22805
= 20669 17
imp 22807 89
all 22808
imp 22809 89
= 20669 69
imp 22811 89
all 22812
imp 22813 89
imp 22810 22814
all 22815
* 193 545
s 22817
spec 2736 22818 7549
spec 22816 20420 22819
spec 22806 22757 22820
= 7 240
imp 22822 89
all 22823
imp 22824 89
= 22727 22796
imp 22826 89
all 22827
imp 22828 89
imp 2282 22829
spec 22830 1 7549
spec 210 1 7549
spec 209 127 22832
spec 2739 1 7549
spec 2738 127 22834
mp 1038 22835 7549
mp 19159 22833 22836
mp 22789 22837 7549
mp 22825 22831 22838
mp 20749 22821 22839
mp 22794 7549 22840
intro 22841
* 20075 112
s 22843
* 22796 22844
= 22727 22845
imp 22846 89
all 22847
imp 22848 89
subst 12545 1 127 7549 12565
* 2077 1
= 22851 5
imp 22852 89
all 22853
imp 22854 89
* 22757 20420
= 1 22790
* 20719 1
* 1 20719
= 22858 22859
spec 66 20420 7549
spec 22860 22757 22861
refl 22758
law 22863
subst 22857 22758 22856 22862 22864
* 18982 1
= 22866 22713
imp 22867 89
all 22868
imp 22869 89
= 22851 22844
imp 22871 89
all 22872
imp 22873 89
* 22844 5
= 22851 22875
imp 22876 89
all 22877
imp 22878 89
imp 22874 22879
* 2091 393
s 22881
* 22882 1
= 22883 17
imp 22884 89
all 22885
imp 22886 89
= 22883 69
imp 22888 89
all 22889
imp 22890 89
imp 22887 22891
all 22892
spec 2736 18953 7549
spec 22893 22757 22894
spec 22880 20420 22895
* 18953 17
= 22897 22757
spec 22868 17 7549
mp 22898 22899 7549
intro 22900
mp 22870 22896 22901
subst 22855 22856 22758 22865 22902
subst 22849 127 1 22850 22903
mp 22794 7549 22904
intro 22905
mp 22789 22842 22906
intro 22907
dne 22908
subst 22756 22758 22762 22788 22909
intro 22910
gen 22911
mp 22748 22751 22912
intro 22913
mp 22738 7549 22914
intro 22915
gen 22916
mp 22639 7549 22917
intro 22918
dne 22919
mp 22722 7549 22920
intro 22921
gen 22922
mp 22642 22711 22923
intro 22924
dne 22925
mp 22635 7549 22926
intro 22927
gen 22928
mp 22557 22620 22929
intro 22930
dne 22931
intro 22932
intro 22933
gen 22934
mp 22572 22616 22935
mp 22560 22564 22936
intro 22937
intro 22938
gen 22939
gen 22940
mp 2891 22553 22941
intro 22942
s 148
* 17 22944
+ 22945 5
* 112 22946
s 22947
= 22948 1
* 17 17
* 5 22950
* 1 22951
+ 10067 9955
+ 22952 22953
+ 51 22954
s 766
* 22956 22944
= 1 22957
= 22957 1
+ 51 9955
+ 51 10067
* 22960 22961
+ 51 15213
+ 51 15239
* 22963 22964
= 22965 1
+ 22952 9955
+ 22961 22967
* 5 21629
+ 22969 15213
+ 22964 22970
= 22971 1
+ 10067 22967
+ 51 22973
+ 15239 22970
+ 51 22975
= 22976 356
+ 22969 1
+ 15239 22978
+ 15239 1
+ 22969 22980
= 22979 22981
+ 13867 8
+ 13867 1
+ 5 22984
= 22983 22985
all 22986
spec 34 10067 7549
spec 22987 22952 22988
spec 22982 9955 22989
refl 22974
law 22991
subst 22977 22973 22954 22990 22992
+ 22964 1
+ 51 22980
= 22994 22995
+ 21162 1
= 22997 22458
all 22998
spec 23 51 7549
spec 22999 10067 23000
spec 22996 22967 23001
subst 22972 22974 22955 22993 23002
* 51 22961
* 9955 22961
+ 23004 23005
* 51 22964
* 15213 22964
+ 23007 23008
= 23009 1
+ 22961 23005
+ 22964 23008
= 23012 22994
= 23008 1
+ 9955 22952
+ 15213 1
+ 1 15213
= 23016 23017
spec 15 9955 7549
spec 23018 22952 23019
* 9955 10067
+ 21932 23021
* 15213 51
* 15213 15239
+ 23023 23024
= 23025 1
+ 9955 23021
+ 15213 23024
= 23028 23016
= 23024 1
* 1 22950
* 5 23031
* 5 21628
* 17 23033
= 23034 1
* 64 22950
spec 21941 22950 21942
* 59 22950
* 69 21628
* 1 21628
= 23039 23040
refl 23038
law 23042
subst 23041 59 64 10101 23043
= 1 23039
spec 9980 1 9981
spec 84 22950 23046
subst 23045 23038 23032 23047 23043
subst 23035 23038 23036 23044 23048
subst 23035 23036 22952 23037 23049
* 17 10067
* 5 23051
* 112 15239
* 17 23053
= 23054 70
= 23053 1
* 10067 17
* 15239 1
* 5 2725
= 23058 23059
spec 85 17 10018
spec 23060 17 23061
* 70 17
* 148 112
= 23064 3717
spec 15223 1 15224
refl 23063
law 23067
subst 23065 70 10067 23066 23068
= 1 23064
spec 15191 1 15192
spec 9979 17 23071
subst 23070 23063 23051 23072 23068
subst 23056 23063 23057 23069 23073
subst 23056 23057 23031 23062 23074
refl 23052
law 23076
subst 23055 23051 23031 23075 23077
spec 15216 10067 15217
subst 23030 23052 23032 23078 23079
subst 23030 23032 22952 23050 23080
refl 23027
law 23082
subst 23029 23021 22952 23081 23083
+ 1 23024
= 23025 23085
spec 53 9955 7549
refl 23022
law 23088
subst 23086 21932 9955 23087 23089
subst 23026 23027 23015 23084 23090
* 15213 356
+ 23023 15214
= 23092 23093
* 15265 8
* 15265 5
+ 23096 15488
= 23095 23097
all 23098
spec 74 9955 7549
spec 23099 51 23100
spec 23094 10067 23101
subst 23014 23022 23015 23091 23102
subst 23014 23015 22967 23020 23103
refl 23011
law 23105
subst 23013 23005 22967 23104 23106
+ 1 23008
= 23009 23108
= 23007 1
* 51 51
* 51 10067
+ 23111 23112
* 51 15239
+ 23111 23114
= 23115 1
+ 51 23112
+ 51 23114
= 23118 356
spec 56 10067 7549
refl 23117
law 23121
subst 23119 23112 10067 23120 23122
+ 1 23114
= 23115 23124
spec 56 51 7549
refl 23113
law 23127
subst 23125 23111 51 23126 23128
subst 23116 23117 22961 23123 23129
* 51 356
+ 23111 55
= 23131 23132
spec 22427 51 22428
spec 23133 10067 23134
subst 23110 23113 22961 23130 23135
refl 23006
law 23137
subst 23109 23004 22961 23136 23138
subst 23010 23011 22968 23107 23139
* 22963 1
+ 55 15214
= 23141 23142
spec 21166 9955 21167
spec 23143 22961 23144
subst 22966 23006 22968 23140 23145
subst 22966 22968 22955 23003 23146
* 22960 2852
* 22963 22944
= 23149 23141
= 22944 1
+ 10067 51
+ 1 15239
= 22980 23153
spec 15 10067 7549
spec 23154 51 23155
s 10067
+ 15239 51
= 1 23158
= 23158 1
+ 10067 0
s 23161
+ 15239 0
s 23163
= 23164 193
add0 10067
law 23166
refl 23162
law 23168
subst 23165 23161 10067 23167 23169
addS 10067 0
law 23171
subst 23160 23162 23157 23170 23172
refl 23152
law 23174
subst 23159 23152 23157 23173 23175
= 22944 193
refl 2852
law 23178
subst 23177 70 10067 23066 23179
subst 23151 23157 23152 23176 23180
subst 23151 23152 22961 23156 23181
refl 23148
law 23183
subst 23150 2852 22961 23182 23184
* 1 22944
= 22957 23186
= 22956 1
+ 9955 51
spec 23018 51 23019
s 9955
+ 15213 51
= 1 23192
= 23192 1
+ 9955 0
s 23195
+ 15213 0
s 23197
= 23198 193
add0 9955
law 23200
refl 23196
law 23202
subst 23199 23195 9955 23201 23203
addS 9955 0
law 23205
subst 23194 23196 23191 23204 23206
refl 23189
law 23208
subst 23193 23189 23191 23207 23209
= 22956 193
refl 2857
law 23212
subst 23211 69 9955 15225 23213
subst 23188 23191 23189 23210 23214
subst 23188 23189 22960 23190 23215
refl 2858
law 23217
subst 23187 2857 22960 23216 23218
subst 22959 23148 22962 23185 23219
subst 22959 22962 22955 23147 23220
subst 22958 2858 22955 23221 23218
+ 22954 51
+ 15239 15213
+ 22969 23224
+ 23225 51
= 23226 1
+ 51 22953
+ 22952 23228
+ 22969 356
+ 51 22978
= 23230 23231
* 17 21651
+ 23233 8
+ 23233 1
+ 5 23235
= 23234 23236
all 23237
spec 34 22952 7549
spec 23238 51 23239
spec 23232 22953 23240
+ 22953 51
+ 22952 23242
+ 23224 51
+ 22969 23244
= 23245 22978
= 23244 1
+ 10067 22960
+ 15239 356
= 23249 22995
spec 22987 51 22988
spec 23250 9955 23251
+ 10067 23189
+ 15239 23192
= 23254 22980
refl 23253
law 23256
subst 23255 23189 22960 23190 23257
+ 23224 1
+ 15239 23016
= 23259 23260
+ 13867 5
+ 23262 1
= 23263 22983
all 23264
spec 23 10067 7549
spec 23265 9955 23266
spec 23261 51 23267
subst 23247 23253 23248 23258 23268
subst 23247 23248 23228 23252 23269
refl 23243
law 23271
subst 23246 23242 23228 23270 23272
+ 23225 1
+ 22969 23259
= 23274 23275
+ 23233 5
+ 23277 1
= 23278 23234
all 23279
spec 23 22952 7549
spec 23280 22953 23281
spec 23276 51 23282
subst 23227 23243 23229 23273 23283
subst 23227 23229 22955 23241 23284
s 22954
= 1 23226
+ 22954 0
s 23288
+ 23225 0
s 23290
= 23291 193
add0 22954
law 23293
refl 23289
law 23295
subst 23292 23288 22954 23294 23296
addS 22954 0
law 23298
subst 23227 23289 23286 23297 23299
refl 23223
law 23301
subst 23287 23223 23286 23300 23302
= 22948 193
= 22947 1
* 1 9955
+ 23306 5
+ 1 23307
* 17 23308
+ 15262 17
+ 5 23310
* 112 23311
= 23312 1
* 17 23307
+ 70 23314
* 112 23310
+ 148 23316
= 23317 1
+ 10067 23314
+ 15239 23316
= 23320 22980
= 23316 1
* 17 23306
+ 23323 69
* 112 15262
+ 23325 766
= 23326 1
+ 22952 69
+ 22969 766
= 23329 22978
refl 23328
law 23331
subst 23330 69 9955 15225 23332
+ 1 766
= 23326 23334
= 23325 1
* 17 9955
* 1 23337
* 5 22322
= 23339 59
= 22322 1
* 9955 17
spec 15216 17 15217
* 69 17
= 22328 3717
refl 23344
law 23346
subst 23345 69 9955 15225 23347
= 1 22328
spec 15231 17 15232
subst 23349 23344 23337 23350 23347
subst 23341 23344 23342 23348 23351
subst 23341 23342 22951 23343 23352
refl 23338
law 23354
subst 23340 23337 22951 23353 23355
* 10067 9955
spec 23060 9955 23061
* 70 9955
* 148 15213
= 23360 21627
refl 23359
law 23362
subst 23361 70 10067 23066 23363
= 1 23360
spec 9979 9955 23071
subst 23365 23359 23323 23366 23363
subst 23336 23359 23357 23364 23367
subst 23336 23357 23338 23358 23368
subst 23336 23338 22952 23356 23369
refl 23324
law 23371
subst 23335 23323 22952 23370 23372
subst 23327 23328 22967 23333 23373
+ 15262 1
* 112 23375
+ 23325 2725
= 23376 23377
spec 21847 23306 21848
spec 23378 5 23379
subst 23322 23324 22967 23374 23380
refl 23319
law 23382
subst 23321 23314 22967 23381 23383
+ 1 23316
= 23317 23385
refl 23315
law 23387
subst 23386 70 10067 23066 23388
subst 23318 23319 22973 23384 23389
spec 21847 1 21848
spec 21010 23307 23391
subst 23313 23315 22973 23390 23392
subst 23313 22973 22954 22990 23393
= 22947 2725
= 22946 1
+ 23307 1
+ 23310 5
= 23398 1
+ 23306 13
+ 15262 8
+ 5 23375
= 23401 23402
+ 15266 8
+ 15266 1
+ 5 23405
= 23404 23406
all 23407
spec 34 23306 7549
spec 23408 1 23409
spec 23403 5 23410
+ 23306 8
+ 15262 18
= 23413 23375
refl 23412
law 23415
subst 23414 8 13 21210 23416
+ 23310 1
+ 15262 25
= 23418 23419
+ 15266 5
+ 23421 1
= 23422 23404
all 23423
spec 23 23306 7549
spec 23424 5 23425
spec 23420 1 23426
subst 23399 23412 23400 23417 23427
subst 23399 23400 23308 23411 23428
= 22946 13
= 22945 1
* 5 22961
* 17 22964
= 23433 1
+ 5 23306
spec 20325 23306 20326
* 5 10067
+ 20994 23437
+ 20997 15466
= 23439 1
+ 5 23437
+ 17 15466
= 23442 25
= 15466 1
* 64 17
spec 21941 17 21942
* 59 17
= 15471 3717
refl 23447
law 23449
subst 23448 59 64 10101 23450
= 1 15471
spec 84 17 23046
subst 23452 23447 23437 23453 23450
subst 23444 23447 23445 23451 23454
subst 23444 23445 23306 23446 23455
refl 23441
law 23457
subst 23443 23437 23306 23456 23458
+ 1 15466
= 23439 23460
refl 23438
law 23462
subst 23461 20994 5 21020 23463
subst 23440 23441 23435 23459 23464
spec 21027 10067 21028
subst 23434 23438 23435 23465 23466
subst 23434 23435 23307 23436 23467
= 22945 70
refl 2853
law 23470
subst 23469 2852 22961 23182 23471
subst 23431 23432 23307 23468 23472
refl 2854
law 23474
subst 23430 2853 23307 23473 23475
subst 23396 23397 23308 23429 23476
refl 2855
law 23478
subst 23395 2854 23308 23477 23479
subst 23305 23309 22954 23394 23480
refl 2856
law 23482
subst 23304 2855 22954 23481 23483
subst 22949 23286 23223 23303 23484
subst 22949 23223 22955 23285 23485
subst 22949 22955 2858 23222 23486
gen 23487
gen 23488
gen 23489
mp 2862 22943 23490
intro 23491
* 18328 5
* 18953 1
s 23494
= 23493 23495
imp 23496 89
all 23497
imp 23498 89
imp 23499 89
all 23500
imp 23501 89
= 58 240
imp 23503 89
all 23504
spec 19768 193 7549
spec 2707 1 7549
mp 2707 23506 23507
= 113 127
imp 23509 89
all 23510
imp 23511 89
imp 2994 186
imp 19615 23513
spec 22601 17 22602
spec 23514 112 23515
+ 193 5
= 23517 17
spec 2871 5 7549
+ 6 17
= 23520 1
+ 51 13
+ 168 5
= 1 23523
= 23523 1
+ 51 17
+ 23526 5
= 23527 1
+ 51 18
= 23529 356
refl 22458
law 23531
subst 23530 8 13 21210 23532
+ 23526 1
+ 51 25
= 23534 23535
spec 22999 5 23000
spec 23536 1 23537
subst 23528 22458 23522 23533 23538
= 23523 13
= 168 1
+ 5 51
spec 20325 51 20326
+ 17 51
= 1 23544
= 23544 1
+ 5 0
s 23547
+ 17 0
s 23549
= 23550 193
add0 5
law 23552
refl 23548
law 23554
subst 23551 23547 5 23553 23555
addS 5 0
law 23557
subst 23546 23548 6 23556 23558
refl 23542
law 23560
subst 23545 23542 6 23559 23561
subst 23541 23542 21162 23543 23562
refl 7
law 23564
subst 23540 6 21162 23563 23565
subst 23525 22997 23522 23539 23566
subst 23524 7 23522 23567 23565
+ 356 5
spec 22999 1 23000
spec 22998 5 23570
= 23520 42
= 6 1
+ 1 51
spec 15 1 7549
spec 14 51 23575
= 1 23542
= 23542 1
+ 1 0
s 23579
= 23548 193
add0 1
law 23582
refl 23580
law 23584
subst 23581 23579 1 23583 23585
addS 1 0
law 23587
subst 23578 23580 193 23586 23588
refl 23574
law 23590
subst 23577 23574 193 23589 23591
subst 23573 23574 356 23576 23592
refl 23517
law 23594
subst 23572 193 356 23593 23595
subst 23521 23569 23522 23571 23596
subst 23521 23522 7 23568 23597
subst 23521 7 17 7549 23598
mp 23518 23519 23599
intro 23600
mp 2873 23516 23601
mp 23512 23602 7549
mp 20347 23508 23603
* 19922 5
s 22866
= 23605 23606
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
all 23611
imp 23612 89
* 18328 1
* 18327 18327
* 18327 23615
s 23616
= 23614 23617
imp 23618 89
all 23619
= 356 18327
imp 23621 89
all 23622
imp 23623 89
spec 2802 2830 7549
spec 17647 240 17648
mp 17637 23626 17650
mp 19815 23627 7549
mp 23624 23625 23628
* 241 398
s 23630
* 23631 5
s 22851
= 23632 23633
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
* 238 17
* 238 19921
* 23641 23642
+ 23643 5
* 19922 23644
= 23645 23606
imp 23646 89
all 23647
imp 23648 89
* 261 18327
* 17195 23650
+ 23651 1
spec 23638 23652 7549
* 18328 23652
* 18953 23651
s 23655
= 23654 23656
spec 23647 23651 7549
= 23645 1
* 18328 23651
+ 23660 23614
* 19922 23643
+ 23662 23605
= 23663 1
+ 23660 23617
* 19921 19921
* 19921 23666
s 23667
+ 23662 23668
= 23669 1
* 2947 23651
s 23671
+ 23660 23672
* 18891 23643
s 23674
+ 23662 23675
= 23676 1
+ 18328 2947
* 23678 23651
s 23679
+ 19922 18891
* 23681 23643
s 23682
* 1 23643
s 23684
= 23683 23685
= 1 18982
= 18982 1
+ 261 168
* 23689 545
s 23690
+ 238 261
* 23692 389
s 23693
= 23694 1
+ 18327 2947
s 23696
= 1 23681
+ 19922 1
+ 19921 1
s 23700
= 23699 23701
spec 11 18327 7549
spec 23702 2947 23703
refl 23678
law 23705
subst 23698 23678 23697 23704 23706
= 23694 193
* 23692 1
+ 249 266
= 23709 23710
+ 241 5
* 23712 1
+ 17486 59
= 23713 23714
all 23715
spec 80 261 7549
spec 23716 168 23717
spec 23711 545 23718
refl 23691
law 23720
subst 23708 23690 23696 23719 23721
subst 23695 23697 23678 23707 23722
s 12855
= 18982 23724
+ 261 17
s 23726
= 1 23692
addS 261 17
law 23729
refl 23689
law 23731
subst 23728 23689 23727 23730 23732
= 241 193
+ 238 112
= 1 23735
refl 23726
law 23737
subst 23736 23726 127 7549 23738
refl 238
law 23740
subst 23734 127 23726 23739 23741
subst 21173 23727 23689 23733 23742
refl 18953
law 23744
subst 23725 238 23689 23743 23745
subst 23688 23691 23678 23723 23746
subst 23687 18953 23678 23747 23745
refl 23680
law 23749
subst 23686 23678 18953 23748 23750
+ 23660 23671
s 23752
+ 23662 23674
s 23754
= 23755 193
= 1 23682
* 23681 1
* 19922 1
* 18891 1
+ 23759 23760
= 23758 23761
+ 23631 5
* 23763 1
* 23631 1
+ 23765 59
= 23764 23766
all 23767
spec 80 18328 7549
spec 23768 2947 23769
spec 23762 23651 23770
refl 23679
law 23772
subst 23757 23679 23752 23771 23773
refl 23753
law 23775
subst 23756 23752 23679 23774 23776
addS 23660 23671
law 23778
subst 23677 23753 23680 23777 23779
subst 23677 23680 23656 23751 23780
+ 23662 193
= 23669 23782
= 1 23674
= 23674 1
* 168 17195
* 545 23650
* 23786 23787
* 389 23642
* 1 23789
= 23790 23667
* 261 23641
= 1 23792
= 23792 1
* 261 450
* 238 18082
= 23796 249
refl 23795
law 23798
subst 23797 450 545 7549 23799
+ 15262 15239
+ 9955 23801
+ 5 23802
= 1 23796
= 23796 1
+ 5 9955
* 21789 23806
* 21143 21631
= 23808 1
+ 23806 23801
+ 21631 1
+ 17 23016
= 23811 23812
spec 20901 9955 20902
spec 23813 23801 23814
* 51 23806
* 112 23806
+ 23816 23817
* 51 21631
* 127 21631
+ 23819 23820
= 23821 1
+ 23806 23817
+ 21631 23820
= 23824 23811
= 23820 1
+ 15239 15262
+ 1 13867
= 22984 23828
spec 15 15239 7549
spec 23829 15262 23830
* 112 9955
+ 148 23832
* 127 15213
+ 146 23834
= 23835 1
+ 15239 23832
+ 13867 23834
= 23838 22984
= 23834 1
* 5 766
* 17 2652
= 23842 70
refl 23841
law 23844
subst 23843 766 15213 15496 23845
* 15239 17
spec 15243 17 15244
* 148 17
* 146 112
= 23850 3717
refl 23849
law 23852
subst 23851 148 15239 15250 23853
= 1 23850
spec 16655 17 16656
subst 23855 23849 23832 23856 23853
subst 23840 23849 23847 23854 23857
subst 23840 23847 23841 23848 23858
subst 23840 23841 15262 23846 23859
refl 23837
law 23861
subst 23839 23832 15262 23860 23862
+ 1 23834
= 23835 23864
refl 23833
law 23866
subst 23865 148 15239 15250 23867
subst 23836 23837 23827 23863 23868
* 127 25
+ 146 14664
= 23870 23871
* 240 8
+ 15174 21159
= 23873 23874
all 23875
spec 74 112 7549
spec 23876 5 23877
spec 23872 9955 23878
subst 23826 23833 23827 23869 23879
subst 23826 23827 23801 23831 23880
refl 23823
law 23882
subst 23825 23817 23801 23881 23883
+ 1 23820
= 23821 23885
= 23819 1
* 51 9955
+ 357 23888
+ 13080 22402
= 23890 1
+ 5 23888
+ 17 22402
= 23893 25
spec 56 9955 7549
refl 23892
law 23896
subst 23894 23888 9955 23895 23897
+ 1 22402
= 23890 23899
refl 23889
law 23901
subst 23900 357 5 22416 23902
subst 23891 23892 23806 23898 23903
spec 22423 9955 22429
subst 23887 23889 23806 23904 23905
refl 23818
law 23907
subst 23886 23816 23806 23906 23908
subst 23822 23823 23810 23884 23909
spec 22524 23806 22525
subst 23809 23818 23810 23910 23911
subst 23809 23810 23803 23815 23912
* 21789 450
* 21143 18082
= 23915 22522
= 18082 1
* 23526 5
* 21789 17
= 23919 1
+ 357 69
+ 13080 766
= 23922 1
+ 5 69
+ 17 766
= 23925 25
refl 23924
law 23927
subst 23926 69 9955 15225 23928
= 23922 23334
refl 23921
law 23931
subst 23930 357 5 22416 23932
subst 23923 23924 23806 23929 23933
= 22503 22506
spec 21166 17 21167
spec 23935 5 23936
subst 23920 23921 23806 23934 23937
= 18082 10067
= 261 1
spec 19430 51 19431
= 1 21985
= 21985 1
= 21990 193
add0 17
law 23945
refl 23550
law 23947
subst 23944 23549 17 23946 23948
addS 17 0
law 23950
subst 23943 23550 168 23949 23951
refl 23544
law 23953
subst 23942 23544 168 23952 23954
subst 23940 23544 23526 23941 23955
refl 450
law 23957
subst 23939 168 23526 23956 23958
subst 23917 23918 23806 23938 23959
refl 23914
law 23961
subst 23916 450 23806 23960 23962
* 1 18082
= 23796 23964
subst 23965 261 21789 22003 23799
subst 23805 23914 23807 23963 23966
subst 23805 23807 23803 23913 23967
subst 23804 23795 23803 23968 23799
+ 5 15239
* 23526 23970
+ 17 13867
* 21789 23972
= 23973 1
+ 9955 15262
+ 23970 23975
+ 15213 15266
+ 23972 23977
= 23978 1
+ 15239 23975
+ 5 23980
+ 13867 23977
+ 17 23982
= 23983 25
= 23982 1
+ 9955 23827
+ 13867 15266
+ 15213 23987
= 23988 23016
refl 23986
law 23990
subst 23989 23827 23801 23831 23991
+ 13867 23016
+ 15213 22984
= 23993 23994
+ 14466 8
+ 14466 1
+ 5 23997
= 23996 23998
all 23999
spec 34 15239 7549
spec 24000 9955 24001
spec 23995 15262 24002
subst 23985 23986 23802 23992 24003
refl 23981
law 24005
subst 23984 23980 23802 24004 24006
+ 23972 1
+ 17 22984
= 24008 24009
spec 20901 15239 20902
spec 24010 23975 24011
subst 23979 23981 23803 24007 24012
* 51 23970
* 17 23970
+ 24014 24015
* 51 23972
* 112 23972
+ 24017 24018
= 24019 1
+ 23970 24015
+ 23972 24018
= 24022 24008
= 24018 1
+ 69 15466
+ 766 15467
= 24026 1
+ 9955 15466
+ 15213 15467
= 24029 23016
refl 24028
law 24031
subst 24030 15466 15262 15481 24032
+ 1 15467
= 24026 24034
refl 24025
law 24036
subst 24035 69 9955 15225 24037
subst 24027 24028 23975 24033 24038
* 112 25
+ 766 2725
= 24040 24041
spec 21847 5 21848
spec 24042 15239 24043
subst 24024 24025 23975 24039 24044
refl 24021
law 24046
subst 24023 24015 23975 24045 24047
+ 1 24018
= 24019 24049
= 24017 1
+ 357 23114
* 51 13867
+ 13080 24053
= 24054 1
+ 5 23114
+ 17 24053
= 24057 25
spec 56 15239 7549
refl 24056
law 24060
subst 24058 23114 15239 24059 24061
+ 1 24053
= 24054 24063
refl 24052
law 24065
subst 24064 357 5 22416 24066
subst 24055 24056 23970 24062 24067
spec 22423 15239 22429
subst 24051 24052 23970 24068 24069
refl 24016
law 24071
subst 24050 24014 23970 24070 24072
subst 24020 24021 23976 24048 24073
spec 23935 23970 23936
subst 23974 24016 23976 24074 24075
subst 23974 23976 23803 24013 24076
* 23526 17195
* 21789 23641
= 24079 22503
= 23641 1
* 21789 5
* 21143 17
= 24083 1
+ 357 148
+ 13080 146
= 24086 1
+ 5 148
+ 17 146
= 24089 25
refl 24088
law 24091
subst 24090 148 15239 15250 24092
+ 1 146
= 24086 24094
refl 24085
law 24096
subst 24095 357 5 22416 24097
subst 24087 24088 23970 24093 24098
spec 22524 5 22525
subst 24084 24085 23970 24099 24100
= 23641 10067
refl 17195
law 24103
subst 24102 261 21789 22003 24104
subst 24081 24082 23970 24101 24105
refl 24078
law 24107
subst 24080 17195 23970 24106 24108
* 1 23641
= 23792 24110
refl 23786
law 24112
subst 24111 168 23526 23956 24113
subst 23794 24078 23971 24109 24114
subst 23794 23971 23803 24077 24115
subst 23794 23803 23795 23969 24116
subst 23794 23795 18327 23800 24117
subst 23793 23786 18327 24118 24113
* 19921 1
= 24120 23667
= 1 23789
= 23789 1
* 545 261
* 24124 18327
* 389 238
* 24126 19921
* 1 19921
= 24127 24128
* 389 1
= 24130 12855
spec 66 545 7549
spec 24131 261 24132
refl 24125
law 24134
subst 24129 24124 18327 24133 24135
= 1 24127
* 24126 1
* 389 249
= 24138 24139
* 15431 1
* 398 59
= 24141 24142
all 24143
spec 86 545 7549
spec 24144 261 24145
spec 24140 18327 24146
subst 24137 24125 23787 24147 24135
subst 24123 24125 23615 24136 24148
refl 23787
law 24150
subst 24122 23787 23615 24149 24151
refl 23616
law 24153
subst 24121 23615 23787 24152 24154
subst 23791 18327 23786 24119 24155
* 23641 1
* 18891 24157
* 23792 24130
= 24158 24159
* 18937 59
* 246 15171
= 24161 24162
all 24163
* 12994 59
* 2264 70
= 24165 24166
all 24167
all 24168
spec 2809 168 7549
spec 24169 545 24170
spec 24164 17195 24171
spec 24160 23650 24172
subst 23785 23788 23616 24156 24173
refl 23671
law 24175
subst 23784 23671 23616 24174 24176
refl 23665
law 24178
subst 23783 23616 23671 24177 24179
subst 23670 23673 23656 23781 24180
+ 23662 1
= 23663 24182
refl 23661
law 24184
subst 24183 23614 23617 7549 24185
subst 23664 23665 23656 24181 24186
+ 23643 1
* 19922 24188
+ 23662 23759
= 24189 24190
* 23631 8
+ 23632 23765
= 24192 24193
all 24194
spec 74 18328 7549
spec 24195 23651 24196
spec 24191 1 24197
subst 23659 23661 23656 24187 24198
mp 23657 23658 24199
intro 24200
mp 23649 23653 24201
intro 24202
mp 23640 7549 24203
intro 24204
gen 24205
mp 23620 23629 24206
intro 24207
dne 24208
mp 23613 7549 24209
intro 24210
gen 24211
mp 23505 23604 24212
intro 24213
dne 24214
mp 23502 7549 24215
intro 24216
gen 24217
mp 233 7549 24218
intro 24219
dne 24220
intro 24221
intro 24222
intro 24223
intro 24224
gen 24225
gen 24226
gen 24227
gen 24228
mp 2851 23492 24229
intro 24230
* 2652 69
= 24232 1
* 112 83
* 112 69
* 127 24235
= 24236 1
* 112 21940
* 146 148
= 1 24239
spec 16655 70 16656
refl 2805
law 24242
subst 24240 2805 24238 24241 24243
= 24236 14664
= 24235 1
= 1 15482
= 15482 1
= 15482 70
refl 21940
law 24250
subst 24249 70 10067 23066 24251
subst 24248 23437 23306 23456 24252
subst 24247 21940 23306 24253 24251
* 17 64
= 23832 1
= 23841 59
refl 10105
law 24258
subst 24257 69 9955 15225 24259
* 10067 5
spec 23060 5 23061
* 70 5
= 23849 10067
refl 24263
law 24265
subst 24264 70 10067 23066 24266
= 1 23849
spec 9979 5 23071
subst 24268 24263 24255 24269 24266
subst 24256 24263 24261 24267 24270
subst 24256 24261 10105 24262 24271
subst 24256 10105 23306 24260 24272
= 24235 2725
refl 83
law 24275
subst 24274 59 64 10101 24276
subst 24246 24255 23306 24273 24277
subst 24246 23306 21940 24254 24278
refl 24234
law 24280
subst 24245 83 21940 24279 24281
subst 24237 24238 2805 24244 24282
spec 16634 59 16635
subst 24233 24234 2805 24283 24284
gen 24285
gen 24286
gen 24287
gen 24288
mp 2810 24231 24289
intro 24290
spec 2793 1 7549
mp 2716 24292 7549
* 17 22950
s 24294
= 3216 24295
imp 24296 89
all 24297
imp 24298 89
s 59
* 6 24300
= 24301 2797
spec 24297 24300 7549
s 64
* 193 24304
* 1 1
* 1 24306
s 24307
= 24305 24308
subst 17630 5 193 7549 17632
* 6 5
s 24311
* 18572 24312
= 24313 1
+ 24306 24307
+ 24306 24315
+ 24306 24316
+ 1 24317
+ 1 24318
+ 1 24319
+ 51 24320
+ 51 24321
* 193 193
* 193 24323
s 24324
* 6 6
* 6 24326
s 24327
= 1 24328
= 24328 1
+ 24321 51
+ 2795 2796
+ 2795 24332
+ 2795 24333
+ 5 24334
+ 5 24335
+ 5 24336
+ 51 24337
+ 24338 51
= 24339 1
+ 24320 51
+ 51 24341
+ 24337 51
+ 51 24343
= 24344 356
= 24343 1
+ 51 24319
+ 1 24347
spec 22459 24319 22461
+ 24319 51
+ 1 24350
+ 24336 51
+ 5 24352
= 24353 8
= 24352 1
+ 51 24318
+ 1 24356
spec 22459 24318 22461
+ 24318 51
+ 1 24359
+ 24335 51
+ 5 24361
= 24362 8
= 24361 1
+ 51 24317
+ 1 24365
spec 22459 24317 22461
+ 24317 51
+ 1 24368
+ 24334 51
+ 5 24370
= 24371 8
= 24370 1
+ 51 24316
+ 24306 24374
+ 2795 356
+ 2795 1
+ 51 24377
= 24376 24378
+ 22950 8
+ 22950 1
+ 5 24381
= 24380 24382
all 24383
spec 34 24306 7549
spec 24384 51 24385
spec 24379 24316 24386
+ 24316 51
+ 24306 24388
+ 24333 51
+ 2795 24390
= 24391 24377
= 24390 1
+ 51 24315
+ 24306 24394
spec 24379 24315 24386
+ 24315 51
+ 24306 24397
+ 24332 51
+ 2795 24399
= 24400 24377
= 24399 1
+ 51 24307
+ 24306 24403
spec 24379 24307 24386
+ 24307 51
+ 24306 24406
+ 2796 51
+ 2795 24408
= 24409 24377
+ 2796 1
+ 1 2796
= 24411 24412
spec 15 24307 7549
spec 24413 51 24414
refl 24407
law 24416
subst 24410 24406 24403 24415 24417
+ 24332 1
+ 2795 24411
= 24419 24420
+ 22950 5
+ 24422 1
= 24423 24380
all 24424
spec 23 24306 7549
spec 24425 24307 24426
spec 24421 51 24427
subst 24402 24407 24404 24418 24428
subst 24402 24404 24394 24405 24429
refl 24398
law 24431
subst 24401 24397 24394 24430 24432
+ 24333 1
+ 2795 24419
= 24434 24435
spec 24425 24315 24426
spec 24436 51 24437
subst 24393 24398 24395 24433 24438
subst 24393 24395 24374 24396 24439
refl 24389
law 24441
subst 24392 24388 24374 24440 24442
+ 24334 1
+ 2795 24434
= 24444 24445
spec 24425 24316 24426
spec 24446 51 24447
subst 24373 24389 24375 24443 24448
subst 24373 24375 24365 24387 24449
refl 24369
law 24451
subst 24372 24368 24365 24450 24452
+ 24335 1
+ 5 24444
= 24454 24455
spec 22 24317 20943
spec 24456 51 24457
subst 24364 24369 24366 24453 24458
subst 24364 24366 24356 24367 24459
refl 24360
law 24461
subst 24363 24359 24356 24460 24462
+ 24336 1
+ 5 24454
= 24464 24465
spec 22 24318 20943
spec 24466 51 24467
subst 24355 24360 24357 24463 24468
subst 24355 24357 24347 24358 24469
refl 24351
law 24471
subst 24354 24350 24347 24470 24472
+ 24337 1
+ 5 24464
= 24474 24475
spec 22 24319 20943
spec 24476 51 24477
subst 24346 24351 24348 24473 24478
subst 24346 24348 24321 24349 24479
refl 24342
law 24481
subst 24345 24341 24321 24480 24482
+ 24338 1
+ 51 24474
= 24484 24485
spec 22999 24320 23000
spec 24486 51 24487
subst 24340 24342 24322 24483 24488
s 24321
= 1 24339
+ 24321 0
s 24492
+ 24338 0
s 24494
= 24495 193
add0 24321
law 24497
refl 24493
law 24499
subst 24496 24492 24321 24498 24500
addS 24321 0
law 24502
subst 24340 24493 24490 24501 24503
refl 24331
law 24505
subst 24491 24331 24490 24504 24506
= 24328 193
= 24327 1
+ 1 24306
+ 1 24510
+ 51 24511
* 356 24512
+ 5 2795
+ 5 24514
+ 51 24515
* 21162 24516
= 24517 1
+ 1 24316
+ 24512 24519
+ 5 24333
+ 24516 24521
= 24522 1
+ 24511 24519
+ 51 24524
+ 24515 24521
+ 51 24526
= 24527 356
= 24526 1
+ 24510 24519
+ 1 24530
+ 24514 24521
+ 5 24532
= 24533 8
= 24532 1
+ 24306 24519
+ 1 24536
+ 2795 24521
+ 5 24538
= 24539 8
+ 2795 8
+ 5 24377
= 24541 24542
spec 24384 1 24385
spec 24543 24316 24544
refl 24537
law 24546
subst 24540 24536 24318 24545 24547
+ 24514 1
= 24549 24542
spec 22 24306 20943
spec 24550 24519 24551
subst 24535 24537 24319 24548 24552
refl 24531
law 24554
subst 24534 24530 24319 24553 24555
+ 24515 1
+ 5 24549
= 24557 24558
spec 22 24510 20943
spec 24559 24519 24560
subst 24529 24531 24320 24556 24561
refl 24525
law 24563
subst 24528 24524 24320 24562 24564
+ 24516 1
+ 51 24557
= 24566 24567
spec 22999 24511 23000
spec 24568 24519 24569
subst 24523 24525 24321 24565 24570
* 51 24512
* 1 24512
+ 24572 24573
* 51 24516
* 5 24516
+ 24575 24576
= 24577 1
+ 24512 24573
+ 24516 24576
= 24580 24566
= 24576 1
* 1 24511
+ 52 24583
* 5 24515
+ 20994 24585
= 24586 1
+ 1 24583
+ 5 24585
= 24589 8
= 24585 1
* 1 24510
+ 24306 24592
* 5 24514
+ 2795 24594
= 24595 24377
* 5 8
+ 2795 59
= 24597 24598
spec 73 1 21048
spec 24599 24306 24600
refl 24593
law 24602
subst 24596 24592 24315 24601 24603
spec 24599 24510 24600
subst 24591 24593 24316 24604 24605
refl 24588
law 24607
subst 24590 24583 24316 24606 24608
+ 1 24585
= 24586 24610
refl 24584
law 24612
subst 24611 52 1 21056 24613
subst 24587 24588 24519 24609 24614
spec 21063 24511 21064
subst 24582 24584 24519 24615 24616
refl 24579
law 24618
subst 24581 24573 24519 24617 24619
+ 1 24576
= 24577 24621
= 24575 1
* 51 24511
+ 23111 24624
* 51 24515
+ 23111 24626
= 24627 1
+ 51 24624
+ 51 24626
= 24630 356
= 24626 1
* 51 24510
+ 55 24633
* 51 24514
+ 357 24635
= 24636 1
+ 1 24633
+ 5 24635
= 24639 8
= 24635 1
* 51 24306
+ 55 24642
* 51 2795
+ 357 24644
= 24645 1
+ 1 24642
+ 5 24644
= 24648 8
spec 56 24306 7549
refl 24647
law 24651
subst 24649 24642 24306 24650 24652
+ 1 24644
= 24645 24654
refl 24643
law 24656
subst 24655 55 1 21557 24657
subst 24646 24647 24510 24653 24658
spec 22427 1 22428
spec 22426 24306 24660
subst 24641 24643 24510 24659 24661
refl 24638
law 24663
subst 24640 24633 24510 24662 24664
+ 1 24635
= 24636 24666
refl 24634
law 24668
subst 24667 55 1 21557 24669
subst 24637 24638 24511 24665 24670
spec 22426 24510 24660
subst 24632 24634 24511 24671 24672
refl 24629
law 24674
subst 24631 24624 24511 24673 24675
+ 1 24626
= 24627 24677
refl 24625
law 24679
subst 24678 23111 51 23126 24680
subst 24628 24629 24512 24676 24681
spec 23133 24511 23134
subst 24623 24625 24512 24682 24683
refl 24574
law 24685
subst 24622 24572 24512 24684 24686
subst 24578 24579 24520 24620 24687
spec 21166 1 21167
spec 21165 24512 24689
subst 24518 24574 24520 24688 24690
subst 24518 24520 24321 24571 24691
* 356 24323
* 21162 24326
= 24694 21163
= 24326 1
* 356 356
* 21162 21162
= 24698 1
+ 356 24510
spec 22998 24510 23570
* 1 356
+ 23131 24702
* 51 21162
* 5 21162
+ 24704 24705
= 24706 1
+ 356 24702
+ 21162 24705
= 24709 22997
= 24705 1
+ 52 24306
+ 20994 2795
+ 1 2795
= 24713 24714
refl 24712
law 24716
subst 24715 52 1 21056 24717
spec 21063 1 21064
subst 24711 24712 24510 24718 24719
refl 24708
law 24721
subst 24710 24702 24510 24720 24722
+ 1 24705
= 24706 24724
= 24704 1
+ 23111 357
= 24727 1
+ 51 55
+ 51 357
= 24730 356
refl 24729
law 24732
subst 24731 55 1 21557 24733
+ 1 357
= 24727 24735
refl 23132
law 24737
subst 24736 23111 51 23126 24738
subst 24728 24729 356 24734 24739
spec 23133 1 23134
subst 24726 23132 356 24740 24741
refl 24703
law 24743
subst 24725 23131 356 24742 24744
subst 24707 24708 24700 24723 24745
spec 21165 356 24689
subst 24699 24703 24700 24746 24747
subst 24699 24700 24512 24701 24748
* 356 193
* 21162 6
= 24751 21163
refl 24750
law 24753
subst 24752 193 356 23593 24754
* 1 6
= 24326 24756
refl 24323
law 24758
subst 24757 193 356 23593 24759
subst 24696 24750 24697 24755 24760
subst 24696 24697 24512 24749 24761
refl 24693
law 24763
subst 24695 24323 24512 24762 24764
* 1 24326
= 24327 24766
refl 24324
law 24768
subst 24767 193 356 23593 24769
subst 24509 24693 24513 24765 24770
subst 24509 24513 24321 24692 24771
refl 24325
law 24773
subst 24508 24324 24321 24772 24774
subst 24330 24490 24331 24507 24775
subst 24330 24331 24322 24489 24776
subst 24329 24325 24322 24777 24774
+ 51 356
+ 51 24510
* 24779 24780
+ 51 21162
+ 51 24514
* 24782 24783
= 24784 1
+ 1 24519
+ 51 24786
+ 24780 24787
+ 5 24521
+ 51 24789
+ 24783 24790
= 24791 1
+ 24510 24787
+ 51 24793
+ 24514 24790
+ 51 24795
= 24796 356
= 24795 1
+ 24306 24787
+ 1 24799
+ 2795 24790
+ 5 24801
= 24802 8
= 24801 1
+ 24306 24786
+ 51 24805
+ 2795 24789
+ 51 24807
= 24808 356
= 24807 1
spec 24543 24519 24544
subst 24810 24537 24319 24548 24811
refl 24806
law 24813
subst 24809 24805 24319 24812 24814
spec 24379 24786 24386
subst 24804 24806 24347 24815 24816
refl 24800
law 24818
subst 24803 24799 24347 24817 24819
spec 24550 24787 24551
subst 24798 24800 24348 24820 24821
subst 24798 24348 24321 24349 24822
refl 24794
law 24824
subst 24797 24793 24321 24823 24825
+ 24783 1
+ 51 24549
= 24827 24828
spec 22999 24510 23000
spec 24829 24787 24830
subst 24792 24794 24322 24826 24831
* 51 24780
* 356 24780
+ 24833 24834
* 51 24783
* 21162 24783
+ 24836 24837
= 24838 1
+ 24780 24834
+ 24783 24837
= 24841 24827
= 24837 1
+ 1 24315
+ 24780 24844
+ 5 24332
+ 24783 24846
= 24847 1
+ 24510 24844
+ 51 24849
+ 24514 24846
+ 51 24851
= 24852 356
= 24851 1
+ 24306 24844
+ 1 24855
+ 2795 24846
+ 5 24857
= 24858 8
spec 24543 24315 24544
refl 24856
law 24861
subst 24859 24855 24519 24860 24862
spec 24550 24844 24551
subst 24854 24856 24786 24863 24864
refl 24850
law 24866
subst 24853 24849 24786 24865 24867
spec 24829 24844 24830
subst 24848 24850 24787 24868 24869
* 1 24780
+ 24833 24871
* 5 24783
+ 24836 24873
= 24874 1
+ 24780 24871
+ 24783 24873
= 24877 24827
= 24873 1
+ 52 24592
+ 20994 24594
= 24881 1
+ 1 24592
+ 5 24594
= 24884 8
refl 24883
law 24886
subst 24885 24592 24315 24601 24887
+ 1 24594
= 24881 24889
refl 24880
law 24891
subst 24890 52 1 21056 24892
subst 24882 24883 24844 24888 24893
spec 21063 24510 21064
subst 24879 24880 24844 24894 24895
refl 24876
law 24897
subst 24878 24871 24844 24896 24898
+ 1 24873
= 24874 24900
= 24836 1
+ 23111 24633
+ 23111 24635
= 24904 1
+ 51 24633
+ 51 24635
= 24907 356
refl 24906
law 24909
subst 24908 24633 24510 24662 24910
= 24904 24666
refl 24903
law 24913
subst 24912 23111 51 23126 24914
subst 24905 24906 24780 24911 24915
spec 23133 24510 23134
subst 24902 24903 24780 24916 24917
refl 24872
law 24919
subst 24901 24833 24780 24918 24920
subst 24875 24876 24845 24899 24921
spec 21165 24780 24689
subst 24843 24872 24845 24922 24923
subst 24843 24845 24787 24870 24924
refl 24840
law 24926
subst 24842 24834 24787 24925 24927
+ 1 24837
= 24838 24929
refl 24835
law 24931
subst 24930 24833 24780 24918 24932
subst 24839 24840 24788 24928 24933
* 24782 1
+ 55 21163
= 24935 24936
spec 21166 356 21167
spec 24937 24780 24938
subst 24785 24835 24788 24934 24939
subst 24785 24788 24322 24832 24940
* 193 1
s 24942
* 24779 24943
* 24782 24312
= 24945 24935
= 24312 1
+ 24510 51
+ 24514 51
= 24949 1
+ 51 24306
+ 1 24951
spec 22459 24306 22461
+ 24306 51
+ 1 24954
+ 2795 51
+ 5 24956
= 24957 8
= 24377 24714
spec 15 24306 7549
spec 24959 51 24960
refl 24955
law 24962
subst 24958 24954 24951 24961 24963
spec 24550 51 24551
subst 24950 24955 24952 24964 24965
subst 24950 24952 24780 24953 24966
s 24510
= 1 24949
+ 24510 0
s 24970
+ 24514 0
s 24972
= 24973 193
add0 24510
law 24975
refl 24971
law 24977
subst 24974 24970 24510 24976 24978
addS 24510 0
law 24980
subst 24950 24971 24968 24979 24981
refl 24948
law 24983
subst 24969 24948 24968 24982 24984
= 24312 193
= 24311 1
* 356 1
* 21162 5
= 24989 1
+ 55 24306
+ 357 2795
= 24992 24714
refl 24991
law 24994
subst 24993 55 1 21557 24995
spec 21165 1 24689
subst 24990 24991 24510 24996 24997
= 24311 64
refl 24942
law 25000
subst 24999 193 356 23593 25001
subst 24987 24988 24510 24998 25002
refl 24943
law 25004
subst 24986 24942 24510 25003 25005
subst 24947 24968 24948 24985 25006
subst 24947 24948 24780 24967 25007
refl 24944
law 25009
subst 24946 24943 24780 25008 25010
* 1 24312
= 24313 25012
s 193
= 18572 1
+ 356 51
+ 21162 51
= 25017 1
+ 51 23574
+ 51 23542
= 25020 356
refl 25019
law 25022
subst 25021 23574 356 23576 25023
spec 22998 51 23570
subst 25018 25019 24779 25024 25025
s 356
= 1 25017
+ 356 0
s 25029
+ 21162 0
s 25031
= 25032 193
add0 356
law 25034
refl 25030
law 25036
subst 25033 25029 356 25035 25037
addS 356 0
law 25039
subst 25018 25030 25027 25038 25040
refl 25016
law 25042
subst 25028 25016 25027 25041 25043
= 18572 193
refl 25014
law 25046
subst 25045 193 356 23593 25047
subst 25015 25027 25016 25044 25048
subst 25015 25016 24779 25026 25049
* 25014 24943
refl 25051
law 25052
subst 25013 25014 24779 25050 25053
subst 24314 24944 24781 25011 25054
subst 24314 24781 24322 24941 25055
subst 24314 24322 24325 24778 25056
subst 24309 193 5 24310 25057
mp 24302 24303 25058
intro 25059
mp 24299 7549 25060
intro 25061
gen 25062
mp 196 24293 25063
intro 25064
dne 25065
intro 25066
gen 25067
mp 2803 24291 25068
intro 25069
spec 198 1 7549
spec 13722 1 13723
mp 2716 25072 7549
subst 12545 1 0 7549 12565
mp 13720 25073 25074
intro 25075
mp 192 25071 25076
intro 25077
gen 25078
mp 2794 25070 25079
intro 25080
imp 316 89
all 25082
+ 2905 5
= 25084 17
imp 25085 89
all 25086
imp 25087 89
imp 25088 89
imp 340 25089
imp 25090 89
imp 25091 89
all 25092
imp 25093 89
* 193 5
spec 2780 25095 7549
spec 25094 17 25096
imp 348 89
all 25098
imp 25099 89
spec 25098 1 7549
= 25084 240
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
imp 340 25106
imp 25107 89
imp 25108 348
* 2831 1
+ 25110 5
= 25111 545
imp 25112 89
all 25113
imp 25114 89
imp 25115 89
imp 18047 25116
imp 25117 89
imp 25118 18056
all 25119
= 309 389
imp 25121 89
all 25122
imp 25123 89
imp 25124 89
imp 298 25125
imp 25126 89
= 389 300
imp 25128 89
all 25129
imp 25130 89
imp 25131 89
imp 298 25132
imp 25133 89
imp 25127 25134
all 25135
all 25136
spec 2785 112 7549
spec 25137 17 25138
spec 25120 5 25139
spec 25109 1 25140
mp 316 25141 7549
mp 307 25101 25142
intro 25143
mp 25100 7549 25144
intro 25145
gen 25146
mp 25083 25097 25147
intro 25148
dne 25149
gen 25150
gen 25151
gen 25152
mp 2792 25081 25153
intro 25154
mp 298 7549 7549
intro 25156
intro 25157
mp 315 7549 25158
intro 25159
dne 25160
mp 298 7549 25161
mp 313 7549 7549
intro 25163
intro 25164
mp 315 7549 25165
intro 25166
dne 25167
spec 331 1 7549
+ 20406 17
= 25170 42
= 2905 328
spec 66 294 7549
spec 25172 1 25173
refl 309
law 25175
subst 25171 308 299 25174 25176
= 1 25170
subst 25178 309 127 7549 25176
subst 17158 309 300 25177 25179
mp 301 25169 25180
intro 25181
mp 333 7549 25182
intro 25183
gen 25184
mp 312 25168 25185
intro 25186
dne 25187
mp 304 25162 25188
intro 25189
intro 25190
gen 25191
gen 25192
gen 25193
gen 25194
mp 2786 25155 25195
intro 25196
= 279 168
imp 25198 89
all 25199
imp 25200 89
imp 25201 89
imp 278 25202
imp 25203 89
imp 25204 89
all 25205
imp 25206 89
imp 2779 25207
all 25208
= 7 168
imp 25210 89
all 25211
imp 25212 89
+ 3216 5
= 25214 0
imp 25215 89
all 25216
imp 25217 89
imp 25218 89
imp 25213 25219
imp 25220 89
imp 25221 89
all 25222
imp 25223 89
ind 2779
+ 58 0
= 25226 0
imp 25227 89
all 25228
imp 25229 89
imp 25230 89
imp 2707 25231
imp 25232 89
spec 25222 0 7549
mp 2707 7549 23507
* 193 0
+ 25236 0
= 25237 0
spec 25228 0 7549
* 6 0
+ 25240 0
= 25241 1
mul0 193
law 25243
add0 25236
law 25245
subst 25242 25236 0 25244 25246
mp 25238 25239 25247
intro 25248
mp 25230 25235 25249
intro 25250
mp 25233 25234 25251
intro 25252
mp 25224 25225 25253
+ 249 5
= 25255 261
imp 25256 89
all 25257
imp 25258 89
imp 25259 89
imp 22624 25260
imp 25261 89
imp 25262 89
all 25263
imp 25264 89
mp 2773 7549 7549
intro 25266
intro 25267
mp 2775 7549 25268
intro 25269
dne 25270
+ 17486 5
= 25272 238
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
imp 1038 25277
imp 25278 89
imp 25279 89
all 25280
imp 25281 89
= 6 261
imp 25283 89
= 18270 238
imp 25285 89
all 25286
imp 25287 89
+ 249 168
= 25289 261
imp 25290 89
all 25291
imp 25292 89
imp 25293 89
imp 25288 25294
imp 25295 89
spec 25280 6 7549
imp 23541 89
= 18275 5
imp 25299 89
all 25300
imp 25301 89
imp 25298 25302
imp 13182 25303
spec 210 6 7549
spec 25304 261 25305
mp 19636 25306 7549
mp 25284 25307 7549
mp 25288 7549 25308
+ 266 6
= 25310 168
spec 25291 1 7549
+ 246 168
= 25313 1
s 279
+ 246 17
s 25316
= 25317 193
refl 25315
law 25319
subst 25318 279 17 7549 25320
addS 266 5
law 25322
subst 25314 25315 168 25321 25323
mp 25311 25312 25324
intro 25325
mp 25293 25309 25326
intro 25327
mp 25296 25297 25328
intro 25329
mp 25282 7549 25330
intro 25331
+ 249 0
= 25333 261
imp 25334 89
all 25335
imp 25336 89
imp 25337 89
imp 17641 25338
imp 25339 89
spec 25280 0 7549
spec 2707 112 7549
mp 17641 7549 25342
* 261 193
+ 25344 0
= 25345 168
spec 25335 193 7549
* 238 6
+ 25348 0
= 25349 1
+ 266 261
+ 246 238
= 25352 1
+ 64 1
+ 64 168
= 25354 25355
= 1 238
= 1 168
refl 6
law 25359
subst 25358 6 261 7549 25360
refl 261
law 25362
subst 25357 261 6 25361 25363
+ 58 6
refl 25365
law 25366
subst 25356 6 261 25364 25367
subst 25353 25310 168 25324 25368
mulS 261 1
law 25370
add0 25344
law 25372
subst 25350 25344 25351 25371 25373
subst 25350 25351 168 25369 25374
mp 25346 25347 25375
intro 25376
mp 25337 25343 25377
intro 25378
mp 25340 25341 25379
intro 25380
mp 25282 7549 25381
intro 25382
mp 25284 25332 25383
intro 25384
dne 25385
mp 25282 7549 25386
intro 25387
gen 25388
mp 2772 25271 25389
intro 25390
dne 25391
intro 25392
mp 278 7549 7549
intro 25394
intro 25395
mp 2775 7549 25396
intro 25397
dne 25398
mp 278 25393 25399
mp 25265 7549 25400
intro 25401
gen 25402
mp 2778 7549 25403
intro 25404
dne 25405
intro 25406
gen 25407
mp 25209 25254 25408
gen 25409
mp 2781 25197 25410
intro 25411
= 8 261
imp 25413 89
all 25414
imp 25415 89
imp 25416 2755
imp 2716 25417
all 25418
imp 25419 2759
imp 25420 89
imp 25421 89
imp 2716 25422
imp 25423 89
imp 25424 89
all 25425
imp 25426 89
imp 2767 25427
all 25428
imp 216 89
all 25430
imp 25431 89
imp 25432 2755
imp 2716 25433
all 25434
imp 25435 200
imp 25436 89
imp 25437 89
imp 2716 25438
imp 25439 89
imp 25440 89
all 25441
imp 25442 89
ind 2767
= 59 168
imp 25445 89
all 25446
imp 25447 89
imp 25432 25448
imp 2716 25449
all 25450
imp 102 89
imp 25451 25452
imp 25453 89
imp 25454 89
imp 2707 25455
imp 25456 89
spec 25441 193 7549
= 356 0
imp 25459 89
all 25460
imp 25461 89
spec 181 0 7549
imp 108 2716
imp 2712 25464
all 25465
spec 125 51 7549
spec 25466 1 25467
spec 25465 0 25468
mp 2716 25469 7549
mp 25432 25470 7549
mp 25462 25463 25471
intro 25472
dne 25473
intro 25474
intro 25475
gen 25476
mp 25451 7549 25477
mp 102 25478 20294
intro 25479
mp 25454 25235 25480
intro 25481
mp 25457 25458 25482
intro 25483
mp 25443 25444 25484
= 8 238
imp 25486 89
all 25487
imp 25488 89
imp 25489 2755
imp 2716 25490
all 25491
imp 2994 89
imp 25492 25493
imp 25494 89
imp 25495 89
imp 2716 25496
imp 25497 89
imp 25498 89
all 25499
imp 25500 89
* 5 168
= 356 25502
imp 25503 89
all 25504
imp 25505 89
* 17 261
= 59 25507
imp 25508 89
all 25509
imp 25510 89
imp 25416 25511
imp 2716 25512
all 25513
= 113 25502
imp 25515 89
all 25516
imp 25517 89
imp 25518 89
imp 25514 25519
imp 25520 89
imp 25521 89
imp 25506 25522
imp 25523 89
spec 25499 24756 7549
= 356 168
imp 25526 89
all 25527
imp 25528 89
spec 2723 1 7549
spec 2722 6 25530
mp 2716 25531 7549
spec 2707 5 7549
mp 25529 25532 25533
mp 25506 7549 25534
imp 25358 89
= 70 112
imp 25537 89
all 25538
imp 25539 89
= 70 148
imp 25541 89
all 25542
imp 25543 89
imp 25540 25544
spec 2736 1 7549
spec 2735 5 25546
spec 25545 168 25547
imp 2818 2866
imp 2716 25549
spec 25550 1 7549
mp 2716 25551 7549
spec 2738 17 22834
spec 209 168 22832
mp 25416 25554 7549
mp 25536 25555 7549
mp 278 25553 25556
mp 2751 25552 25557
mp 2755 25548 25558
mp 25511 7549 25559
intro 25560
= 64 25502
spec 25509 5 7549
= 10067 25507
subst 12545 1 168 7549 12565
* 1 261
= 266 25566
spec 66 168 7549
spec 25567 5 25568
subst 25564 168 1 25565 25569
mp 25562 25563 25570
intro 25571
mp 25511 7549 25572
intro 25573
mp 25536 25561 25574
intro 25575
dne 25576
intro 25577
intro 25578
gen 25579
mp 25514 7549 25580
= 8 25502
imp 25582 89
all 25583
imp 25584 89
spec 19422 1 19423
spec 20471 24756 25586
mp 121 25587 7549
spec 2746 1 7549
spec 2745 6 25589
mp 25529 25590 25533
mp 25585 25588 25591
mp 25518 25581 25592
intro 25593
mp 25521 25535 25594
intro 25595
mp 25524 25525 25596
intro 25597
intro 25598
mp 121 7549 7549
intro 25600
intro 25601
mp 2760 7549 25602
intro 25603
dne 25604
mp 121 25599 25605
intro 25606
mp 2758 7549 7549
intro 25608
intro 25609
mp 2760 7549 25610
intro 25611
dne 25612
mp 2758 25607 25613
intro 25614
mp 2761 7549 7549
intro 25616
intro 25617
mp 2763 7549 25618
intro 25619
dne 25620
mp 2761 25615 25621
intro 25622
mp 2763 7549 19593
intro 25624
dne 25625
mp 2716 25623 25626
intro 25627
mp 2764 25628 7549
mp 25501 7549 25629
intro 25630
gen 25631
mp 2766 7549 25632
intro 25633
dne 25634
intro 25635
gen 25636
mp 25429 25485 25637
gen 25638
mp 2769 25412 25639
intro 25640
+ 20997 1
= 25642 69
imp 25643 89
all 25644
imp 25645 89
= 25 20997
imp 25647 89
all 25648
imp 25649 89
= 113 21834
imp 25651 89
all 25652
imp 25653 89
+ 21834 1
= 25655 5
imp 25656 89
all 25657
imp 25658 89
imp 25659 121
imp 25654 25660
spec 20472 20994 20473
spec 25661 59 25662
= 5 20994
imp 12544 121
spec 110 5 7549
spec 25665 20994 25666
= 1 20997
refl 20994
law 25669
subst 25668 20994 5 21020 25670
mp 25664 25667 25671
mp 25650 25663 25672
= 25655 148
imp 25674 89
all 25675
imp 25676 89
imp 2716 25677
imp 22646 25678
= 147 13741
imp 25680 89
all 25681
imp 25682 89
imp 108 25683
imp 20522 25684
all 25685
= 880 112
imp 25687 89
all 25688
imp 25689 89
* 240 17
+ 25691 1
= 25692 148
imp 25693 89
all 25694
imp 25695 89
imp 108 25696
imp 25690 25697
all 25698
all 25699
spec 157 5 7549
spec 25700 5 25701
spec 25686 51 25702
spec 25679 1 25703
mp 19628 25704 19630
mp 2716 25705 7549
mp 25646 25673 25706
intro 25707
gen 25708
gen 25709
mp 2747 25641 25710
intro 25711
+ 23544 1
= 25713 23542
imp 25714 89
all 25715
imp 25716 89
= 21713 18
imp 25718 89
all 25719
imp 25720 89
imp 25721 20469
all 25722
spec 166 5 7549
spec 25723 1 25724
spec 164 51 25725
= 169 23542
imp 25727 89
all 25728
imp 25729 89
= 25713 168
imp 25731 89
all 25732
imp 25733 89
+ 21985 1
= 25735 261
imp 25736 89
all 25737
imp 25738 89
= 25735 5
imp 25740 89
all 25741
imp 25742 89
imp 13182 25743
imp 25739 25744
+ 21174 1
= 25746 17
imp 25747 89
all 25748
imp 25749 89
= 25746 5
imp 25751 89
all 25752
imp 25753 89
imp 108 25754
imp 25750 25755
all 25756
spec 125 23542 7549
spec 25757 6 25758
spec 25745 23574 25759
= 23542 6
imp 23546 25743
spec 110 23542 7549
spec 25762 6 25763
subst 25358 6 21162 23563 25360
subst 23546 21162 6 25765 23543
mp 25761 25764 25766
mp 25734 25760 25767
= 7 23542
imp 25769 89
all 25770
imp 25771 89
= 372 168
imp 25773 89
all 25774
imp 25775 89
imp 186 13182
imp 25776 25777
spec 13195 193 13196
spec 25778 23574 25779
mp 173 25780 7549
= 193 23574
imp 23573 186
spec 110 193 7549
spec 25783 23574 25784
subst 23577 23574 356 23576 23591
subst 23573 356 23574 25786 23593
mp 25782 25785 25787
mp 25772 25781 25788
mp 25730 25768 25789
mp 25717 25726 25790
intro 25791
gen 25792
gen 25793
mp 2740 25712 25794
intro 25795
= 14664 766
imp 25797 89
all 25798
imp 25799 89
* 112 64
= 25801 69
spec 25798 64 7549
* 127 9955
= 25804 1
* 2725 5
* 13741 17
= 25807 10067
refl 25806
law 25809
subst 25808 2725 17 7549 25810
= 1 25807
spec 15178 1 15179
spec 15190 5 25813
subst 25812 25806 25801 25814 25810
subst 25805 25806 69 25811 25815
mp 25802 25803 25816
intro 25817
mp 25800 7549 25818
intro 25819
gen 25820
mp 2728 7549 25821
intro 25822
dne 25823
intro 25824
gen 25825
gen 25826
gen 25827
mp 2737 25796 25828
intro 25829
+ 23111 1
= 25831 69
imp 25832 89
all 25833
imp 25834 89
= 356 23111
imp 25836 89
all 25837
imp 25838 89
= 25831 5
imp 25840 89
all 25841
imp 25842 89
imp 25843 2716
imp 25839 25844
spec 25466 23111 25467
spec 25845 59 25846
= 51 23111
= 51 1
imp 25849 2716
spec 110 51 7549
spec 25850 23111 25851
= 1 23111
refl 23111
law 25854
subst 25853 23111 51 23126 25855
mp 25848 25852 25856
mp 25839 25847 25857
= 25831 148
imp 25859 89
all 25860
imp 25861 89
imp 2716 25862
imp 2928 25863
= 20533 13741
imp 25865 89
all 25866
imp 25867 89
imp 108 25868
imp 2814 25869
all 25870
spec 20548 5 20549
spec 25871 51 25872
spec 25864 1 25873
mp 2712 25874 7549
mp 2716 25875 7549
mp 25835 25858 25876
intro 25877
intro 25878
gen 25879
gen 25880
mp 2724 25830 25881
intro 25882
imp 97 2707
spec 175 0 7549
spec 25884 1 25885
mp 97 25886 22606
gen 25887
mp 2708 25883 25888
intro 25889
= 51 437
imp 25891 89
all 25892
imp 25893 89
imp 25894 89
imp 436 25895
imp 25896 89
= 51 300
imp 25898 89
all 25899
imp 25900 89
imp 25901 89
imp 298 25902
imp 25903 89
= 51 461
imp 25905 89
all 25906
imp 25907 89
imp 25908 89
imp 459 25909
imp 25910 89
imp 25904 25911
imp 2688 25912
all 25913
all 25914
imp 25897 89
imp 25915 25916
imp 25917 89
imp 25918 89
imp 25897 25919
imp 25920 89
imp 25921 89
all 25922
imp 25923 89
spec 2701 51 7549
s 23111
= 432 25926
imp 25927 89
all 25928
imp 25929 89
* 1 25926
+ 25931 51
= 51 25932
imp 25933 89
all 25934
imp 25935 89
imp 25936 89
imp 25930 25937
imp 25938 89
* 168 51
s 25940
= 7 25941
imp 25942 89
all 25943
imp 25944 89
* 1 25941
+ 25946 5
= 51 25947
imp 25948 89
all 25949
imp 25950 89
imp 25951 89
imp 25945 25952
imp 25953 89
* 453 51
s 25955
= 452 25956
imp 25957 89
all 25958
imp 25959 89
* 1 25956
+ 25961 450
= 51 25962
imp 25963 89
all 25964
imp 25965 89
imp 25966 89
imp 25960 25967
imp 25968 89
imp 25954 25969
imp 2688 25970
all 25971
all 25972
imp 25939 89
imp 25973 25974
imp 25975 89
imp 25976 89
imp 25939 25977
imp 25978 89
spec 25922 51 7549
+ 431 0
= 25981 25926
spec 25928 0 7549
= 25981 1
+ 51 51
= 1 25926
= 25926 1
= 1 25985
= 25985 1
+ 51 0
s 25990
= 25991 193
add0 51
law 25993
refl 25991
law 25995
subst 25992 25990 51 25994 25996
addS 51 0
law 25998
subst 25989 25991 431 25997 25999
refl 25985
law 26001
subst 25988 25985 431 26000 26002
= 25926 193
refl 25926
law 26005
subst 26004 23111 51 23126 26006
subst 25987 431 25985 26003 26007
subst 25986 25926 25985 26008 26006
+ 25985 0
add0 25985
law 26011
= 25981 23579
refl 25981
law 26014
subst 26013 431 25985 26003 26015
subst 25984 26010 25985 26012 26016
subst 25984 25985 25926 26009 26017
mp 25982 25983 26018
intro 26019
mp 25930 7549 26020
* 0 25926
+ 26022 51
= 51 26023
spec 25934 0 7549
= 1 26023
= 26023 1
+ 0 51
spec 3 51 7549
= 26023 23574
= 26022 1
* 0 25985
spec 49 25985 7549
= 26022 48
refl 26022
law 26035
subst 26034 25926 25985 26008 26036
subst 26031 26032 0 26033 26037
refl 26023
law 26039
subst 26030 26022 0 26038 26040
subst 26027 26028 51 26029 26041
subst 26026 26023 51 26042 26040
mp 26024 26025 26043
intro 26044
mp 25936 26021 26045
intro 26046
mp 25939 7549 26047
mp 25973 7549 19692
mp 25939 26049 26047
intro 26050
mp 25976 26048 26051
intro 26052
mp 25979 25980 26053
intro 26054
mp 25924 25925 26055
intro 26056
mp 2703 25890 26057
intro 26058
+ 238 17
+ 26060 1
= 26061 135
imp 26062 89
all 26063
imp 26064 89
= 2674 26060
imp 26066 89
all 26067
imp 26068 89
s 3278
+ 26070 1
+ 241 112
= 26071 26072
imp 26073 89
all 26074
imp 26075 89
+ 26072 1
= 26077 5
imp 26078 89
all 26079
imp 26080 89
= 26071 5
imp 26082 89
all 26083
imp 26084 89
imp 26081 26085
imp 26076 26086
+ 545 127
s 26088
+ 26089 1
= 26090 17
imp 26091 89
all 26092
imp 26093 89
= 26090 5
imp 26095 89
all 26096
imp 26097 89
imp 108 26098
imp 26094 26099
all 26100
+ 261 5
s 135
spec 125 26103 7549
spec 26101 26102 26104
spec 26087 25 26105
= 26103 26102
= 2673 1
imp 26108 26085
spec 110 26103 7549
spec 26109 26102 26110
= 1 26060
s 128
= 239 26113
spec 11 112 7549
spec 26114 5 26115
refl 26102
law 26117
subst 26112 26102 26103 26116 26118
mp 26107 26111 26119
mp 26069 26106 26120
= 473 127
imp 26122 89
all 26123
imp 26124 89
= 26077 19234
imp 26126 89
all 26127
imp 26128 89
imp 121 26129
imp 26125 26130
= 8145 240
imp 26132 89
all 26133
imp 26134 89
+ 546 17
+ 26136 1
= 26137 2910
imp 26138 89
all 26139
imp 26140 89
imp 108 26141
imp 26135 26142
all 26143
= 2092 112
imp 26145 89
all 26146
imp 26147 89
+ 2091 17
+ 26149 1
= 26150 135
imp 26151 89
all 26152
imp 26153 89
imp 108 26154
imp 26148 26155
all 26156
all 26157
spec 144 261 7549
spec 26158 17 26159
spec 26144 5 26160
spec 26131 1 26161
mp 2672 26162 7549
mp 108 26163 7549
mp 26065 26121 26164
intro 26165
intro 26166
gen 26167
gen 26168
gen 26169
gen 26170
mp 2684 26059 26171
intro 26172
= 372 238
imp 26174 89
all 26175
imp 26176 89
imp 26177 2259
all 26178
all 26179
all 26180
imp 22726 2518
all 26182
imp 26183 89
imp 12458 26184
imp 26185 89
imp 26186 89
imp 371 26187
imp 26188 89
imp 26189 89
all 26190
imp 26191 89
imp 26192 89
all 26193
imp 26194 89
imp 22726 2637
all 26196
imp 26197 89
imp 12482 26198
imp 26199 89
imp 26200 89
imp 371 26201
imp 26202 89
imp 26203 89
all 26204
imp 26205 89
imp 26206 89
all 26207
imp 26208 89
imp 26209 2654
imp 26195 26210
all 26211
all 26212
imp 26181 26213
imp 2659 26214
all 26215
imp 765 2211
imp 26217 89
imp 26218 89
imp 749 26219
imp 26220 89
imp 26221 89
imp 719 26222
imp 26223 89
imp 26224 89
imp 603 26225
imp 26226 89
imp 26227 89
imp 418 26228
imp 26229 89
imp 26230 89
all 26231
imp 26232 89
imp 26233 89
all 26234
imp 26235 89
imp 26236 89
all 26237
imp 26238 89
imp 26239 89
all 26240
imp 26241 89
imp 26242 89
all 26243
imp 26244 89
imp 397 26245
imp 801 2242
imp 26247 89
imp 26246 26248
imp 26249 89
* 241 604
s 26251
= 169 26252
imp 26253 89
all 26254
imp 26255 89
* 1 26252
+ 26257 17
= 406 26258
imp 26259 89
all 26260
imp 26261 89
imp 26262 89
imp 26256 26263
imp 26264 89
= 3932 240
imp 26266 89
all 26267
imp 26268 89
imp 26269 191
= 880 398
imp 26271 89
all 26272
imp 26273 89
= 885 427
imp 3966 954
imp 26276 89
imp 26277 89
imp 26275 26278
imp 26279 89
imp 26280 89
all 26281
imp 26282 89
imp 26283 89
all 26284
imp 26285 89
imp 26286 89
all 26287
imp 26288 89
imp 26289 89
all 26290
imp 26291 89
imp 26274 26292
imp 26293 89
imp 26270 26294
imp 26295 89
imp 26296 977
imp 26297 89
imp 26298 89
imp 26265 26299
imp 26300 89
imp 26301 89
all 26302
imp 26303 89
imp 26304 89
all 26305
imp 26306 89
imp 26307 2654
imp 26250 26308
imp 19678 26309
all 26310
all 26311
all 26312
imp 388 4348
all 26314
imp 26315 89
imp 12515 26316
imp 26317 89
imp 26318 89
imp 371 26319
imp 26320 89
imp 26321 89
all 26322
imp 26323 89
imp 26324 89
all 26325
imp 26326 89
imp 388 4073
all 26328
imp 26329 89
imp 384 26330
imp 26331 89
imp 26332 89
imp 371 26333
imp 26334 89
imp 26335 89
all 26336
imp 26337 89
imp 26338 89
all 26339
imp 26340 89
imp 26341 4003
imp 26327 26342
all 26343
all 26344
imp 26313 26345
ind 2659
= 1 9535
imp 388 2518
all 26349
imp 26350 89
imp 384 26351
imp 26352 89
imp 26353 89
imp 371 26354
imp 26355 89
imp 26356 89
all 26357
imp 26358 89
imp 26359 89
all 26360
imp 26361 89
imp 26362 191
= 392 616
imp 26364 89
all 26365
imp 26366 89
imp 507 4598
all 26368
all 26369
imp 26370 526
imp 26371 89
imp 26372 89
imp 444 26373
imp 26374 89
imp 26375 89
all 26376
imp 26377 89
imp 26378 89
all 26379
imp 26380 89
imp 26381 4643
imp 26382 89
imp 26383 89
imp 719 26384
imp 26385 89
imp 26386 89
imp 4523 26387
imp 26388 89
imp 26389 89
imp 4459 26390
imp 26391 89
imp 26392 89
all 26393
imp 26394 89
imp 26395 89
all 26396
imp 26397 89
imp 26398 89
all 26399
imp 26400 89
imp 26401 89
all 26402
imp 26403 89
imp 26404 89
all 26405
imp 26406 89
imp 26367 26407
imp 26367 89
imp 26409 191
imp 26410 89
imp 26408 26411
imp 26412 89
imp 26413 824
imp 26414 89
imp 26415 89
imp 336 26416
imp 26417 89
imp 26418 89
all 26419
imp 26420 89
imp 26421 89
all 26422
imp 26423 89
imp 388 26424
all 26425
imp 26426 89
imp 384 26427
imp 26428 89
imp 26429 89
imp 371 26430
imp 26431 89
imp 26432 89
all 26433
imp 26434 89
imp 26435 89
all 26436
imp 26437 89
imp 26438 191
all 26439
= 392 503
imp 26441 89
all 26442
imp 26443 89
imp 749 5353
imp 26445 89
imp 26446 89
imp 719 26447
imp 26448 89
imp 26449 89
imp 5246 26450
imp 26451 89
imp 26452 89
imp 5182 26453
imp 26454 89
imp 26455 89
all 26456
imp 26457 89
imp 26458 89
all 26459
imp 26460 89
imp 26461 89
all 26462
imp 26463 89
imp 26464 89
all 26465
imp 26466 89
imp 26467 89
all 26468
imp 26469 89
imp 26444 26470
imp 26444 89
imp 26472 191
imp 26473 89
imp 26471 26474
imp 26475 89
imp 26476 824
imp 26477 89
imp 26478 89
imp 336 26479
imp 26480 89
imp 26481 89
all 26482
imp 26483 89
imp 26484 89
all 26485
imp 26486 89
imp 388 26487
all 26488
imp 26489 89
imp 384 26490
imp 26491 89
imp 26492 89
imp 371 26493
imp 26494 89
imp 26495 89
all 26496
imp 26497 89
imp 26498 89
all 26499
imp 26500 89
imp 26501 191
all 26502
all 26503
imp 749 5733
imp 26505 89
imp 26506 89
imp 719 26507
imp 26508 89
imp 26509 89
imp 603 26510
imp 26511 89
imp 26512 89
imp 418 26513
imp 26514 89
imp 26515 89
all 26516
imp 26517 89
imp 26518 89
all 26519
imp 26520 89
imp 26521 89
all 26522
imp 26523 89
imp 26524 89
all 26525
imp 26526 89
imp 26527 89
all 26528
imp 26529 89
imp 397 26530
imp 26531 803
imp 26532 89
imp 26533 824
imp 26534 89
imp 26535 89
imp 336 26536
imp 26537 89
imp 26538 89
all 26539
imp 26540 89
imp 26541 89
all 26542
imp 26543 89
imp 388 26544
all 26545
imp 26546 89
imp 384 26547
imp 26548 89
imp 26549 89
imp 371 26550
imp 26551 89
imp 26552 89
all 26553
imp 26554 89
imp 26555 89
all 26556
imp 26557 89
imp 26558 191
all 26559
all 26560
all 26561
= 1362 758
imp 26563 89
all 26564
imp 26565 89
imp 26566 89
imp 756 26567
imp 26568 89
imp 26569 770
imp 26570 89
imp 26571 89
imp 749 26572
imp 26573 89
imp 26574 89
imp 719 26575
imp 26576 89
imp 26577 89
imp 603 26578
imp 26579 89
imp 26580 89
imp 418 26581
imp 26582 89
imp 26583 89
all 26584
imp 26585 89
imp 26586 89
all 26587
imp 26588 89
imp 26589 89
all 26590
imp 26591 89
imp 26592 89
all 26593
imp 26594 89
imp 26595 89
all 26596
imp 26597 89
imp 397 26598
imp 26599 803
imp 26600 89
imp 26601 824
imp 26602 89
imp 26603 89
imp 336 26604
imp 26605 89
imp 26606 89
all 26607
imp 26608 89
imp 26609 89
all 26610
imp 26611 89
imp 388 26612
all 26613
imp 26614 89
imp 384 26615
imp 26616 89
imp 26617 89
imp 371 26618
imp 26619 89
imp 26620 89
all 26621
imp 26622 89
imp 26623 89
all 26624
imp 26625 89
imp 26626 191
all 26627
all 26628
all 26629
all 26630
spec 855 393 7549
spec 26631 398 26632
spec 26562 389 26633
spec 26504 545 26634
spec 26440 240 26635
spec 26363 5 26636
mp 26327 26637 7549
subst 17630 5 0 26638 17632
= 0 2653
imp 388 2637
all 26641
imp 26642 89
imp 384 26643
imp 26644 89
imp 26645 89
imp 371 26646
imp 26647 89
imp 26648 89
all 26649
imp 26650 89
imp 26651 89
all 26652
imp 26653 89
imp 26654 191
imp 6302 824
imp 26656 89
imp 26657 89
imp 336 26658
imp 26659 89
imp 26660 89
all 26661
imp 26662 89
imp 26663 89
all 26664
imp 26665 89
imp 388 26666
all 26667
imp 26668 89
imp 384 26669
imp 26670 89
imp 26671 89
imp 371 26672
imp 26673 89
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
all 26678
imp 26679 89
imp 26680 191
all 26681
= 474 865
imp 26683 89
all 26684
imp 26685 89
imp 26686 89
imp 863 26687
imp 26688 89
imp 26689 980
imp 26690 89
imp 26691 89
all 26692
imp 26693 89
imp 26694 89
all 26695
imp 26696 89
imp 26697 824
imp 26698 89
imp 26699 89
imp 336 26700
imp 26701 89
imp 26702 89
all 26703
imp 26704 89
imp 26705 89
all 26706
imp 26707 89
imp 388 26708
all 26709
imp 26710 89
imp 384 26711
imp 26712 89
imp 26713 89
imp 371 26714
imp 26715 89
imp 26716 89
all 26717
imp 26718 89
imp 26719 89
all 26720
imp 26721 89
imp 26722 191
all 26723
all 26724
spec 1017 393 7549
spec 26725 398 26726
spec 26682 127 26727
spec 26655 1 26728
mp 26341 26729 7549
subst 12545 1 0 26730 12565
* 2652 0
= 1 26732
* 766 0
= 26732 1
* 15213 0
mul0 15213
law 26737
* 1 0
= 26732 26739
refl 26734
law 26741
subst 26740 766 15213 15496 26742
subst 26735 26736 0 26738 26743
subst 26733 26734 0 26744 26742
subst 26640 0 1 26731 26745
subst 26348 0 5 26639 26746
intro 26747
intro 26748
gen 26749
gen 26750
intro 26751
mp 26346 26347 26752
imp 4039 5396
all 26754
imp 26755 89
imp 4099 26756
imp 26757 89
imp 26758 89
imp 371 26759
imp 26760 89
imp 26761 89
all 26762
imp 26763 89
imp 26764 89
all 26765
imp 26766 89
+ 240 393
s 26768
+ 26769 1
= 26770 427
imp 26771 89
all 26772
imp 26773 89
= 1699 503
imp 26775 89
all 26776
imp 26777 89
= 3826 616
imp 26778 26779
= 4192 857
imp 26781 89
all 26782
imp 26783 89
imp 26784 414
imp 26785 89
imp 26780 26786
imp 26787 89
= 4823 857
imp 26789 89
all 26790
imp 26791 89
imp 26792 425
= 1704 1145
imp 4853 3845
imp 26795 89
imp 26796 89
imp 26794 26797
imp 26798 89
imp 26799 89
all 26800
imp 26801 89
imp 26802 89
all 26803
imp 26804 89
imp 26805 89
all 26806
imp 26807 89
imp 26808 89
all 26809
imp 26810 89
imp 26778 26811
imp 26812 89
imp 26793 26813
imp 26814 89
* 1901 429
s 26816
= 7 26817
imp 26818 89
all 26819
imp 26820 89
* 1 26817
+ 26822 5
= 661 26823
imp 26824 89
all 26825
imp 26826 89
imp 26827 89
imp 26821 26828
imp 26829 89
imp 26830 770
imp 26831 89
imp 26832 89
imp 4950 26833
imp 26834 89
imp 26835 89
imp 4920 26836
imp 26837 89
imp 26838 89
imp 26815 26839
imp 26840 89
imp 26841 89
imp 26788 26842
imp 26843 89
imp 26844 89
all 26845
imp 26846 89
imp 26847 89
all 26848
imp 26849 89
imp 26850 89
all 26851
imp 26852 89
imp 26853 89
all 26854
imp 26855 89
imp 26856 89
all 26857
imp 26858 89
imp 26774 26859
imp 26774 89
imp 26861 191
imp 26862 89
imp 26860 26863
imp 26864 89
= 112 8
imp 26866 89
imp 26865 26867
imp 26868 89
imp 26869 89
imp 26767 26870
imp 26871 89
imp 26872 89
all 26873
imp 26874 89
imp 26875 89
all 26876
= 7 2091
imp 26878 89
all 26879
imp 26880 89
imp 26881 4686
all 26882
imp 26883 89
imp 12632 26884
imp 26885 89
imp 26886 89
imp 371 26887
imp 26888 89
imp 26889 89
all 26890
imp 26891 89
imp 26892 89
all 26893
imp 26894 89
imp 4378 5776
all 26896
imp 26897 89
imp 3335 26898
imp 26899 89
imp 26900 89
imp 371 26901
imp 26902 89
imp 26903 89
all 26904
imp 26905 89
imp 26906 89
all 26907
imp 26908 89
+ 545 857
s 26910
+ 26911 1
= 26912 604
imp 26913 89
all 26914
imp 26915 89
= 7887 429
imp 26917 89
all 26918
imp 26919 89
= 8213 503
imp 26920 26921
= 1345 427
imp 26923 89
all 26924
imp 26925 89
imp 26926 414
imp 26927 89
imp 26922 26928
imp 26929 89
= 1355 427
imp 26931 89
all 26932
imp 26933 89
imp 26934 425
= 7892 474
imp 1397 8232
imp 26937 89
imp 26938 89
imp 26936 26939
imp 26940 89
imp 26941 89
all 26942
imp 26943 89
imp 26944 89
all 26945
imp 26946 89
imp 26947 89
all 26948
imp 26949 89
imp 26950 89
all 26951
imp 26952 89
imp 26920 26953
imp 26954 89
imp 26935 26955
imp 26956 89
* 626 661
s 26958
= 7 26959
imp 26960 89
all 26961
imp 26962 89
* 1 26959
+ 26964 5
= 1145 26965
imp 26966 89
all 26967
imp 26968 89
imp 26969 89
imp 26963 26970
imp 26971 89
imp 26972 770
imp 26973 89
imp 26974 89
imp 1527 26975
imp 26976 89
imp 26977 89
imp 1477 26978
imp 26979 89
imp 26980 89
imp 26957 26981
imp 26982 89
imp 26983 89
imp 26930 26984
imp 26985 89
imp 26986 89
all 26987
imp 26988 89
imp 26989 89
all 26990
imp 26991 89
imp 26992 89
all 26993
imp 26994 89
imp 26995 89
all 26996
imp 26997 89
imp 26998 89
all 26999
imp 27000 89
imp 26916 27001
imp 26916 89
imp 27003 191
imp 27004 89
imp 27002 27005
imp 27006 89
imp 27007 1866
imp 27008 89
imp 27009 89
imp 26909 27010
imp 27011 89
imp 27012 89
all 27013
imp 27014 89
imp 27015 89
all 27016
imp 27017 89
imp 26895 27018
imp 1038 5396
all 27020
imp 27021 89
imp 1034 27022
imp 27023 89
imp 27024 89
imp 371 27025
imp 27026 89
imp 27027 89
all 27028
imp 27029 89
imp 27030 89
all 27031
imp 27032 89
imp 1331 6157
all 27034
imp 27035 89
imp 1327 27036
imp 27037 89
imp 27038 89
imp 371 27039
imp 27040 89
imp 27041 89
all 27042
imp 27043 89
imp 27044 89
all 27045
imp 27046 89
+ 127 427
s 27048
+ 27049 1
= 27050 406
imp 27051 89
all 27052
imp 27053 89
= 1610 661
imp 27055 89
all 27056
imp 27057 89
= 1615 429
imp 27058 27059
= 4113 393
imp 27061 89
all 27062
imp 27063 89
imp 27064 414
imp 27065 89
imp 27060 27066
imp 27067 89
= 4122 393
imp 27069 89
all 27070
imp 27071 89
imp 27072 425
= 1633 1076
imp 4165 1672
imp 27075 89
imp 27076 89
imp 27074 27077
imp 27078 89
imp 27079 89
all 27080
imp 27081 89
imp 27082 89
all 27083
imp 27084 89
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
all 27089
imp 27090 89
imp 27058 27091
imp 27092 89
imp 27073 27093
imp 27094 89
* 873 1145
s 27096
= 7 27097
imp 27098 89
all 27099
imp 27100 89
* 1 27097
+ 27102 5
= 474 27103
imp 27104 89
all 27105
imp 27106 89
imp 27107 89
imp 27101 27108
imp 27109 89
imp 27110 770
imp 27111 89
imp 27112 89
imp 4287 27113
imp 27114 89
imp 27115 89
imp 4257 27116
imp 27117 89
imp 27118 89
imp 27095 27119
imp 27120 89
imp 27121 89
imp 27068 27122
imp 27123 89
imp 27124 89
all 27125
imp 27126 89
imp 27127 89
all 27128
imp 27129 89
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
all 27134
imp 27135 89
imp 27136 89
all 27137
imp 27138 89
imp 27054 27139
imp 27054 89
imp 27141 191
imp 27142 89
imp 27140 27143
imp 27144 89
imp 27145 1866
imp 27146 89
imp 27147 89
imp 27047 27148
imp 27149 89
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
all 27154
imp 27155 89
imp 27033 27156
all 27157
imp 890 5701
all 27159
all 27160
imp 27161 1229
imp 27162 89
imp 27163 89
imp 444 27164
imp 27165 89
imp 27166 89
all 27167
imp 27168 89
imp 27169 89
all 27170
imp 27171 89
imp 27172 5733
imp 27173 89
imp 27174 89
imp 1197 27175
imp 27176 89
imp 27177 89
imp 5626 27178
imp 27179 89
imp 27180 89
imp 5562 27181
imp 27182 89
imp 27183 89
all 27184
imp 27185 89
imp 27186 89
all 27187
imp 27188 89
imp 27189 89
all 27190
imp 27191 89
imp 27192 89
all 27193
imp 27194 89
imp 27195 89
all 27196
imp 27197 89
imp 6930 27198
imp 6961 191
imp 27200 89
imp 27199 27201
imp 27202 89
imp 27203 824
imp 27204 89
imp 27205 89
imp 336 27206
imp 27207 89
imp 27208 89
all 27209
imp 27210 89
imp 27211 89
all 27212
imp 27213 89
imp 1038 27214
all 27215
imp 27216 89
imp 1034 27217
imp 27218 89
imp 27219 89
imp 371 27220
imp 27221 89
imp 27222 89
all 27223
imp 27224 89
imp 27225 89
all 27226
imp 27227 89
= 1334 1145
imp 27229 89
all 27230
imp 27231 89
imp 1481 6469
all 27233
all 27234
imp 27235 1516
imp 27236 89
imp 27237 89
imp 444 27238
imp 27239 89
imp 27240 89
all 27241
imp 27242 89
imp 27243 89
all 27244
imp 27245 89
imp 27246 6501
imp 27247 89
imp 27248 89
imp 1477 27249
imp 27250 89
imp 27251 89
imp 6394 27252
imp 27253 89
imp 27254 89
imp 6330 27255
imp 27256 89
imp 27257 89
all 27258
imp 27259 89
imp 27260 89
all 27261
imp 27262 89
imp 27263 89
all 27264
imp 27265 89
imp 27266 89
all 27267
imp 27268 89
imp 27269 89
all 27270
imp 27271 89
imp 27232 27272
imp 27232 89
imp 27274 191
imp 27275 89
imp 27273 27276
imp 27277 89
imp 27278 824
imp 27279 89
imp 27280 89
imp 336 27281
imp 27282 89
imp 27283 89
all 27284
imp 27285 89
imp 27286 89
all 27287
imp 27288 89
imp 1331 27289
all 27290
imp 27291 89
imp 1327 27292
imp 27293 89
imp 27294 89
imp 371 27295
imp 27296 89
imp 27297 89
all 27298
imp 27299 89
imp 27300 89
all 27301
imp 27302 89
= 1605 400
imp 27304 89
all 27305
imp 27306 89
= 1610 1145
imp 27308 89
all 27309
imp 27310 89
= 1615 661
imp 27311 27312
= 2296 393
imp 27314 89
all 27315
imp 27316 89
imp 27317 414
imp 27318 89
imp 27313 27319
imp 27320 89
= 2305 393
imp 27322 89
all 27323
imp 27324 89
imp 27325 425
= 1633 445
imp 2347 1672
imp 27328 89
imp 27329 89
imp 27327 27330
imp 27331 89
imp 27332 89
all 27333
imp 27334 89
imp 27335 89
all 27336
imp 27337 89
imp 27338 89
all 27339
imp 27340 89
imp 27341 89
all 27342
imp 27343 89
imp 27311 27344
imp 27345 89
imp 27326 27346
imp 27347 89
imp 1768 2443
all 27349
all 27350
imp 27351 1803
imp 27352 89
imp 27353 89
imp 444 27354
imp 27355 89
imp 27356 89
all 27357
imp 27358 89
imp 27359 89
all 27360
imp 27361 89
* 873 474
s 27363
= 7 27364
imp 27365 89
all 27366
imp 27367 89
* 1 27364
+ 27369 5
= 1076 27370
imp 27371 89
all 27372
imp 27373 89
imp 27374 89
imp 27368 27375
imp 27376 89
imp 27377 770
imp 27378 89
imp 27379 89
imp 27362 27380
imp 27381 89
imp 27382 89
imp 1764 27383
imp 27384 89
imp 27385 89
imp 27348 27386
imp 27387 89
imp 27388 89
imp 27321 27389
imp 27390 89
imp 27391 89
all 27392
imp 27393 89
imp 27394 89
all 27395
imp 27396 89
imp 27397 89
all 27398
imp 27399 89
imp 27400 89
all 27401
imp 27402 89
imp 27403 89
all 27404
imp 27405 89
imp 27307 27406
imp 27307 89
imp 27408 191
imp 27409 89
imp 27407 27410
imp 27411 89
imp 27412 1866
imp 27413 89
imp 27414 89
imp 27303 27415
imp 27416 89
imp 27417 89
all 27418
imp 27419 89
imp 27420 89
all 27421
imp 27422 89
imp 27228 27423
all 27424
all 27425
= 1041 661
imp 27427 89
all 27428
imp 27429 89
imp 1240 6114
imp 27431 89
imp 27432 89
imp 1197 27433
imp 27434 89
imp 27435 89
imp 6007 27436
imp 27437 89
imp 27438 89
imp 5943 27439
imp 27440 89
imp 27441 89
all 27442
imp 27443 89
imp 27444 89
all 27445
imp 27446 89
imp 27447 89
all 27448
imp 27449 89
imp 27450 89
all 27451
imp 27452 89
imp 27453 89
all 27454
imp 27455 89
imp 27430 27456
imp 27430 89
imp 27458 191
imp 27459 89
imp 27457 27460
imp 27461 89
imp 27462 824
imp 27463 89
imp 27464 89
imp 336 27465
imp 27466 89
imp 27467 89
all 27468
imp 27469 89
imp 27470 89
all 27471
imp 27472 89
imp 1038 27473
all 27474
imp 27475 89
imp 1034 27476
imp 27477 89
imp 27478 89
imp 371 27479
imp 27480 89
imp 27481 89
all 27482
imp 27483 89
imp 27484 89
all 27485
imp 27486 89
= 1334 474
imp 27488 89
all 27489
imp 27490 89
imp 1527 6812
imp 27492 89
imp 27493 89
imp 1477 27494
imp 27495 89
imp 27496 89
imp 6764 27497
imp 27498 89
imp 27499 89
imp 6700 27500
imp 27501 89
imp 27502 89
all 27503
imp 27504 89
imp 27505 89
all 27506
imp 27507 89
imp 27508 89
all 27509
imp 27510 89
imp 27511 89
all 27512
imp 27513 89
imp 27514 89
all 27515
imp 27516 89
imp 27491 27517
imp 27491 89
imp 27519 191
imp 27520 89
imp 27518 27521
imp 27522 89
imp 27523 824
imp 27524 89
imp 27525 89
imp 336 27526
imp 27527 89
imp 27528 89
all 27529
imp 27530 89
imp 27531 89
all 27532
imp 27533 89
imp 1331 27534
all 27535
imp 27536 89
imp 1327 27537
imp 27538 89
imp 27539 89
imp 371 27540
imp 27541 89
imp 27542 89
all 27543
imp 27544 89
imp 27545 89
all 27546
imp 27547 89
= 1605 616
imp 27549 89
all 27550
imp 27551 89
= 1610 474
imp 27553 89
all 27554
imp 27555 89
= 1615 1145
imp 27556 27557
= 4451 393
imp 27559 89
all 27560
imp 27561 89
imp 27562 414
imp 27563 89
imp 27558 27564
imp 27565 89
= 4460 393
imp 27567 89
all 27568
imp 27569 89
imp 27570 425
= 1633 1068
imp 4502 1672
imp 27573 89
imp 27574 89
imp 27572 27575
imp 27576 89
imp 27577 89
all 27578
imp 27579 89
imp 27580 89
all 27581
imp 27582 89
imp 27583 89
all 27584
imp 27585 89
imp 27586 89
all 27587
imp 27588 89
imp 27556 27589
imp 27590 89
imp 27571 27591
imp 27592 89
* 873 1076
s 27594
= 7 27595
imp 27596 89
all 27597
imp 27598 89
* 1 27595
+ 27600 5
= 445 27601
imp 27602 89
all 27603
imp 27604 89
imp 27605 89
imp 27599 27606
imp 27607 89
imp 27608 770
imp 27609 89
imp 27610 89
imp 1814 27611
imp 27612 89
imp 27613 89
imp 1764 27614
imp 27615 89
imp 27616 89
imp 27593 27617
imp 27618 89
imp 27619 89
imp 27566 27620
imp 27621 89
imp 27622 89
all 27623
imp 27624 89
imp 27625 89
all 27626
imp 27627 89
imp 27628 89
all 27629
imp 27630 89
imp 27631 89
all 27632
imp 27633 89
imp 27634 89
all 27635
imp 27636 89
imp 27552 27637
imp 27552 89
imp 27639 191
imp 27640 89
imp 27638 27641
imp 27642 89
imp 27643 1866
imp 27644 89
imp 27645 89
imp 27548 27646
imp 27647 89
imp 27648 89
all 27649
imp 27650 89
imp 27651 89
all 27652
imp 27653 89
imp 27487 27654
all 27655
all 27656
all 27657
imp 1240 6501
imp 27659 89
imp 27660 89
imp 1197 27661
imp 27662 89
imp 27663 89
imp 1125 27664
imp 27665 89
imp 27666 89
imp 1060 27667
imp 27668 89
imp 27669 89
all 27670
imp 27671 89
imp 27672 89
all 27673
imp 27674 89
imp 27675 89
all 27676
imp 27677 89
imp 27678 89
all 27679
imp 27680 89
imp 27681 89
all 27682
imp 27683 89
imp 1045 27684
imp 27685 1288
imp 27686 89
imp 27687 824
imp 27688 89
imp 27689 89
imp 336 27690
imp 27691 89
imp 27692 89
all 27693
imp 27694 89
imp 27695 89
all 27696
imp 27697 89
imp 1038 27698
all 27699
imp 27700 89
imp 1034 27701
imp 27702 89
imp 27703 89
imp 371 27704
imp 27705 89
imp 27706 89
all 27707
imp 27708 89
imp 27709 89
all 27710
imp 27711 89
imp 1527 7080
imp 27713 89
imp 27714 89
imp 1477 27715
imp 27716 89
imp 27717 89
imp 1418 27718
imp 27719 89
imp 27720 89
imp 1353 27721
imp 27722 89
imp 27723 89
all 27724
imp 27725 89
imp 27726 89
all 27727
imp 27728 89
imp 27729 89
all 27730
imp 27731 89
imp 27732 89
all 27733
imp 27734 89
imp 27735 89
all 27736
imp 27737 89
imp 1338 27738
imp 27739 1575
imp 27740 89
imp 27741 824
imp 27742 89
imp 27743 89
imp 336 27744
imp 27745 89
imp 27746 89
all 27747
imp 27748 89
imp 27749 89
all 27750
imp 27751 89
imp 1331 27752
all 27753
imp 27754 89
imp 1327 27755
imp 27756 89
imp 27757 89
imp 371 27758
imp 27759 89
imp 27760 89
all 27761
imp 27762 89
imp 27763 89
all 27764
imp 27765 89
* 873 445
s 27767
= 7 27768
imp 27769 89
all 27770
imp 27771 89
* 1 27768
+ 27773 5
= 1068 27774
imp 27775 89
all 27776
imp 27777 89
imp 27778 89
imp 27772 27779
imp 27780 89
imp 27781 770
imp 27782 89
imp 27783 89
imp 1814 27784
imp 27785 89
imp 27786 89
imp 1764 27787
imp 27788 89
imp 27789 89
imp 1693 27790
imp 27791 89
imp 27792 89
imp 1625 27793
imp 27794 89
imp 27795 89
all 27796
imp 27797 89
imp 27798 89
all 27799
imp 27800 89
imp 27801 89
all 27802
imp 27803 89
imp 27804 89
all 27805
imp 27806 89
imp 27807 89
all 27808
imp 27809 89
imp 1609 27810
imp 27811 1862
imp 27812 89
imp 27813 1866
imp 27814 89
imp 27815 89
imp 27766 27816
imp 27817 89
imp 27818 89
all 27819
imp 27820 89
imp 27821 89
all 27822
imp 27823 89
imp 27712 27824
all 27825
all 27826
all 27827
all 27828
= 2312 1248
imp 27830 89
all 27831
imp 27832 89
imp 27833 89
imp 1246 27834
imp 27835 89
imp 27836 770
imp 27837 89
imp 27838 89
imp 1240 27839
imp 27840 89
imp 27841 89
imp 1197 27842
imp 27843 89
imp 27844 89
imp 1125 27845
imp 27846 89
imp 27847 89
imp 1060 27848
imp 27849 89
imp 27850 89
all 27851
imp 27852 89
imp 27853 89
all 27854
imp 27855 89
imp 27856 89
all 27857
imp 27858 89
imp 27859 89
all 27860
imp 27861 89
imp 27862 89
all 27863
imp 27864 89
imp 1045 27865
imp 27866 1288
imp 27867 89
imp 27868 824
imp 27869 89
imp 27870 89
imp 336 27871
imp 27872 89
imp 27873 89
all 27874
imp 27875 89
imp 27876 89
all 27877
imp 27878 89
imp 1038 27879
all 27880
imp 27881 89
imp 1034 27882
imp 27883 89
imp 27884 89
imp 371 27885
imp 27886 89
imp 27887 89
all 27888
imp 27889 89
imp 27890 89
all 27891
imp 27892 89
= 5190 1535
imp 27894 89
all 27895
imp 27896 89
imp 27897 89
imp 1533 27898
imp 27899 89
imp 27900 770
imp 27901 89
imp 27902 89
imp 1527 27903
imp 27904 89
imp 27905 89
imp 1477 27906
imp 27907 89
imp 27908 89
imp 1418 27909
imp 27910 89
imp 27911 89
imp 1353 27912
imp 27913 89
imp 27914 89
all 27915
imp 27916 89
imp 27917 89
all 27918
imp 27919 89
imp 27920 89
all 27921
imp 27922 89
imp 27923 89
all 27924
imp 27925 89
imp 27926 89
all 27927
imp 27928 89
imp 1338 27929
imp 27930 1575
imp 27931 89
imp 27932 824
imp 27933 89
imp 27934 89
imp 336 27935
imp 27936 89
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
all 27941
imp 27942 89
imp 1331 27943
all 27944
imp 27945 89
imp 1327 27946
imp 27947 89
imp 27948 89
imp 371 27949
imp 27950 89
imp 27951 89
all 27952
imp 27953 89
imp 27954 89
all 27955
imp 27956 89
= 4137 1822
imp 27958 89
all 27959
imp 27960 89
imp 27961 89
imp 1820 27962
imp 27963 89
imp 27964 770
imp 27965 89
imp 27966 89
imp 1814 27967
imp 27968 89
imp 27969 89
imp 1764 27970
imp 27971 89
imp 27972 89
imp 1693 27973
imp 27974 89
imp 27975 89
imp 1625 27976
imp 27977 89
imp 27978 89
all 27979
imp 27980 89
imp 27981 89
all 27982
imp 27983 89
imp 27984 89
all 27985
imp 27986 89
imp 27987 89
all 27988
imp 27989 89
imp 27990 89
all 27991
imp 27992 89
imp 1609 27993
imp 27994 1862
imp 27995 89
imp 27996 1866
imp 27997 89
imp 27998 89
imp 27957 27999
imp 28000 89
imp 28001 89
all 28002
imp 28003 89
imp 28004 89
all 28005
imp 28006 89
imp 27893 28007
all 28008
all 28009
all 28010
all 28011
all 28012
spec 1884 857 7549
spec 28013 393 28014
spec 27829 398 28015
spec 27658 389 28016
spec 27426 545 28017
spec 27158 17 28018
spec 27019 5 28019
mp 26195 28020 7549
* 2255 5
= 17 28022
* 5024 17
= 112 28024
imp 4437 6239
all 28026
imp 28027 89
imp 4433 28028
imp 28029 89
imp 28030 89
imp 371 28031
imp 28032 89
imp 28033 89
all 28034
imp 28035 89
imp 28036 89
all 28037
imp 28038 89
* 873 503
s 28040
= 169 28041
imp 28042 89
all 28043
imp 28044 89
* 1 28041
+ 28046 17
= 429 28047
imp 28048 89
all 28049
imp 28050 89
imp 28051 89
imp 28045 28052
imp 28053 89
imp 1631 191
imp 1658 8546
imp 28056 89
imp 28057 89
imp 1634 28058
imp 28059 89
imp 28060 89
all 28061
imp 28062 89
imp 28063 89
all 28064
imp 28065 89
imp 28066 89
all 28067
imp 28068 89
imp 28069 89
all 28070
imp 28071 89
imp 1614 28072
imp 28073 89
imp 28055 28074
imp 28075 89
imp 28076 977
imp 28077 89
imp 28078 89
imp 28054 28079
imp 28080 89
imp 28081 89
all 28082
imp 28083 89
imp 28084 89
all 28085
imp 28086 89
= 127 8
imp 28088 89
imp 28087 28089
imp 28090 89
imp 28091 89
imp 28039 28092
imp 28093 89
imp 28094 89
all 28095
imp 28096 89
imp 28097 89
all 28098
= 473 12780
imp 28100 89
all 28101
imp 28102 89
+ 12785 240
= 17 28104
imp 28105 89
all 28106
imp 28107 89
imp 28108 89
imp 28103 28109
imp 28110 89
= 7 750
imp 28112 89
all 28113
imp 28114 89
imp 28115 5478
all 28116
imp 28117 89
imp 28111 28118
imp 28119 89
imp 28120 89
imp 371 28121
imp 28122 89
imp 28123 89
all 28124
imp 28125 89
imp 28126 89
all 28127
imp 28128 89
= 372 18148
imp 28130 89
all 28131
imp 28132 89
+ 18153 112
= 17 28134
imp 28135 89
all 28136
imp 28137 89
imp 28138 89
imp 28133 28139
imp 28140 89
= 7 873
imp 28142 89
all 28143
imp 28144 89
imp 28145 5858
all 28146
imp 28147 89
imp 28141 28148
imp 28149 89
imp 28150 89
imp 371 28151
imp 28152 89
imp 28153 89
all 28154
imp 28155 89
imp 28156 89
all 28157
imp 28158 89
= 239 17073
imp 28160 89
all 28161
imp 28162 89
+ 17078 127
= 17 28164
imp 28165 89
all 28166
imp 28167 89
imp 28168 89
imp 28163 28169
imp 28170 89
= 7 427
imp 28172 89
all 28173
imp 28174 89
= 4122 240
imp 28176 89
all 28177
imp 28178 89
imp 28179 191
= 880 661
imp 28181 89
all 28182
imp 28183 89
= 885 1076
imp 4165 954
imp 28186 89
imp 28187 89
imp 28185 28188
imp 28189 89
imp 28190 89
all 28191
imp 28192 89
imp 28193 89
all 28194
imp 28195 89
imp 28196 89
all 28197
imp 28198 89
imp 28199 89
all 28200
imp 28201 89
imp 28184 28202
imp 28203 89
imp 28180 28204
imp 28205 89
imp 28206 977
imp 28207 89
imp 28208 89
imp 6573 28209
imp 28210 89
imp 28211 89
all 28212
imp 28213 89
imp 28214 89
all 28215
imp 28216 89
imp 28217 824
imp 28218 89
imp 28219 89
imp 336 28220
imp 28221 89
imp 28222 89
all 28223
imp 28224 89
imp 28225 89
all 28226
imp 28227 89
imp 28175 28228
all 28229
imp 28230 89
imp 28171 28231
imp 28232 89
imp 28233 89
imp 371 28234
imp 28235 89
imp 28236 89
all 28237
imp 28238 89
imp 28239 89
all 28240
imp 28241 89
= 169 26817
imp 28243 89
all 28244
imp 28245 89
+ 26822 17
= 661 28247
imp 28248 89
all 28249
imp 28250 89
imp 28251 89
imp 28246 28252
imp 28253 89
= 2560 857
imp 28255 89
all 28256
imp 28257 89
imp 28258 191
= 1699 406
imp 28260 89
all 28261
imp 28262 89
= 1704 503
imp 1740 951
imp 28265 89
imp 28266 89
imp 2594 28267
imp 28268 89
imp 28269 89
imp 28264 28270
imp 28271 89
imp 28272 89
all 28273
imp 28274 89
imp 28275 89
all 28276
imp 28277 89
imp 28278 89
all 28279
imp 28280 89
imp 28281 89
all 28282
imp 28283 89
imp 28263 28284
imp 28285 89
imp 28259 28286
imp 28287 89
imp 28288 977
imp 28289 89
imp 28290 89
imp 28254 28291
imp 28292 89
imp 28293 89
all 28294
imp 28295 89
imp 28296 89
all 28297
imp 28298 89
imp 28299 1866
imp 28300 89
imp 28301 89
imp 28242 28302
imp 28303 89
imp 28304 89
all 28305
imp 28306 89
imp 28307 89
all 28308
imp 28309 89
imp 28159 28310
imp 1038 6239
all 28312
imp 28313 89
imp 1034 28314
imp 28315 89
imp 28316 89
imp 371 28317
imp 28318 89
imp 28319 89
all 28320
imp 28321 89
imp 28322 89
all 28323
imp 28324 89
= 2305 240
imp 28326 89
all 28327
imp 28328 89
imp 28329 191
= 880 1145
imp 28331 89
all 28332
imp 28333 89
= 885 445
imp 2347 954
imp 28336 89
imp 28337 89
imp 28335 28338
imp 28339 89
imp 28340 89
all 28341
imp 28342 89
imp 28343 89
all 28344
imp 28345 89
imp 28346 89
all 28347
imp 28348 89
imp 28349 89
all 28350
imp 28351 89
imp 28334 28352
imp 28353 89
imp 28330 28354
imp 28355 89
imp 28356 977
imp 28357 89
imp 28358 89
imp 6884 28359
imp 28360 89
imp 28361 89
all 28362
imp 28363 89
imp 28364 89
all 28365
imp 28366 89
imp 28367 824
imp 28368 89
imp 28369 89
imp 336 28370
imp 28371 89
imp 28372 89
all 28373
imp 28374 89
imp 28375 89
all 28376
imp 28377 89
imp 1331 28378
all 28379
imp 28380 89
imp 1327 28381
imp 28382 89
imp 28383 89
imp 371 28384
imp 28385 89
imp 28386 89
all 28387
imp 28388 89
imp 28389 89
all 28390
imp 28391 89
* 546 661
s 28393
= 169 28394
imp 28395 89
all 28396
imp 28397 89
* 1 28394
+ 28399 17
= 1145 28400
imp 28401 89
all 28402
imp 28403 89
imp 28404 89
imp 28398 28405
imp 28406 89
= 420 545
imp 28408 89
all 28409
imp 28410 89
imp 28411 191
= 2098 400
imp 28413 89
all 28414
imp 28415 89
= 2103 429
imp 502 2156
imp 28418 89
imp 28419 89
imp 28417 28420
imp 28421 89
imp 28422 89
all 28423
imp 28424 89
imp 28425 89
all 28426
imp 28427 89
imp 28428 89
all 28429
imp 28430 89
imp 28431 89
all 28432
imp 28433 89
imp 28416 28434
imp 28435 89
imp 28412 28436
imp 28437 89
imp 28438 977
imp 28439 89
imp 28440 89
imp 28407 28441
imp 28442 89
imp 28443 89
all 28444
imp 28445 89
imp 28446 89
all 28447
imp 28448 89
imp 28449 1866
imp 28450 89
imp 28451 89
imp 28392 28452
imp 28453 89
imp 28454 89
all 28455
imp 28456 89
imp 28457 89
all 28458
imp 28459 89
imp 28325 28460
all 28461
imp 6573 1960
imp 28463 89
imp 28464 89
all 28465
imp 28466 89
imp 28467 89
all 28468
imp 28469 89
imp 28470 824
imp 28471 89
imp 28472 89
imp 336 28473
imp 28474 89
imp 28475 89
all 28476
imp 28477 89
imp 28478 89
all 28479
imp 28480 89
imp 1038 28481
all 28482
imp 28483 89
imp 1034 28484
imp 28485 89
imp 28486 89
imp 371 28487
imp 28488 89
imp 28489 89
all 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
imp 7152 2042
imp 28496 89
imp 28497 89
all 28498
imp 28499 89
imp 28500 89
all 28501
imp 28502 89
imp 28503 824
imp 28504 89
imp 28505 89
imp 336 28506
imp 28507 89
imp 28508 89
all 28509
imp 28510 89
imp 28511 89
all 28512
imp 28513 89
imp 1331 28514
all 28515
imp 28516 89
imp 1327 28517
imp 28518 89
imp 28519 89
imp 371 28520
imp 28521 89
imp 28522 89
all 28523
imp 28524 89
imp 28525 89
all 28526
imp 28527 89
* 546 1145
s 28529
= 169 28530
imp 28531 89
all 28532
imp 28533 89
* 1 28530
+ 28535 17
= 474 28536
imp 28537 89
all 28538
imp 28539 89
imp 28540 89
imp 28534 28541
imp 28542 89
imp 28543 2180
imp 28544 89
imp 28545 89
all 28546
imp 28547 89
imp 28548 89
all 28549
imp 28550 89
imp 28551 1866
imp 28552 89
imp 28553 89
imp 28528 28554
imp 28555 89
imp 28556 89
all 28557
imp 28558 89
imp 28559 89
all 28560
imp 28561 89
imp 28495 28562
all 28563
all 28564
= 4137 1893
imp 28566 89
all 28567
imp 28568 89
imp 28569 89
imp 1891 28570
imp 28571 89
imp 28572 1960
imp 28573 89
imp 28574 89
all 28575
imp 28576 89
imp 28577 89
all 28578
imp 28579 89
imp 28580 824
imp 28581 89
imp 28582 89
imp 336 28583
imp 28584 89
imp 28585 89
all 28586
imp 28587 89
imp 28588 89
all 28589
imp 28590 89
imp 1038 28591
all 28592
imp 28593 89
imp 1034 28594
imp 28595 89
imp 28596 89
imp 371 28597
imp 28598 89
imp 28599 89
all 28600
imp 28601 89
imp 28602 89
all 28603
imp 28604 89
= 4129 2001
imp 28606 89
all 28607
imp 28608 89
imp 28609 89
imp 1999 28610
imp 28611 89
imp 28612 2042
imp 28613 89
imp 28614 89
all 28615
imp 28616 89
imp 28617 89
all 28618
imp 28619 89
imp 28620 824
imp 28621 89
imp 28622 89
imp 336 28623
imp 28624 89
imp 28625 89
all 28626
imp 28627 89
imp 28628 89
all 28629
imp 28630 89
imp 1331 28631
all 28632
imp 28633 89
imp 1327 28634
imp 28635 89
imp 28636 89
imp 371 28637
imp 28638 89
imp 28639 89
all 28640
imp 28641 89
imp 28642 89
all 28643
imp 28644 89
= 1076 2083
imp 28646 89
all 28647
imp 28648 89
imp 28649 89
imp 2081 28650
imp 28651 89
imp 28652 2180
imp 28653 89
imp 28654 89
all 28655
imp 28656 89
imp 28657 89
all 28658
imp 28659 89
imp 28660 1866
imp 28661 89
imp 28662 89
imp 28645 28663
imp 28664 89
imp 28665 89
all 28666
imp 28667 89
imp 28668 89
all 28669
imp 28670 89
imp 28605 28671
all 28672
all 28673
all 28674
spec 2204 604 7549
spec 28675 427 28676
spec 28565 389 28677
spec 28462 127 28678
spec 28311 17 28679
mp 28129 28680 7549
* 5152 112
= 127 28682
* 8133 127
= 240 28684
* 8133 5
= 112 28686
= 17 8134
* 9606 240
= 1 28689
+ 112 17
subst 16999 240 28691 7549 17060
+ 127 112
= 28693 13851
subst 17064 127 8 7549 17246
= 28693 1
* 8133 8
+ 28686 8134
* 9606 17
* 9606 5
+ 28699 28700
= 28701 1
* 1 15145
* 5 15145
+ 28703 28704
* 9606 18
= 1 28706
= 28706 1
* 15145 13
* 15264 20952
= 28710 1
* 15145 1
* 15145 5
+ 28712 28713
* 15264 5
* 15264 17
+ 28715 28716
= 28717 1
+ 28703 28713
* 5 15264
+ 28720 28716
+ 28720 1
= 28721 28722
= 28716 1
* 389 3687
* 398 15425
= 28726 1
* 3657 398
spec 15349 398 15350
* 15352 398
* 15354 393
= 28731 10013
refl 28730
law 28733
subst 28732 15352 3657 15358 28734
= 1 28731
spec 15365 398 15366
subst 28736 28730 28725 28737 28734
subst 28727 28730 28728 28735 28738
subst 28727 28728 28704 28729 28739
* 389 15431
* 398 8358
= 28742 15171
refl 28741
law 28744
subst 28743 15431 3687 15436 28745
spec 15454 5 15455
subst 28724 28741 28725 28746 28747
subst 28724 28725 28704 28740 28748
refl 28719
law 28750
subst 28723 28713 28704 28749 28751
+ 1 28716
= 28717 28753
= 28715 1
* 389 15246
* 398 9971
= 28757 1
* 12855 398
* 3687 1
* 5 15171
= 28760 28761
spec 85 389 10018
spec 28762 398 28763
* 24130 398
* 15431 393
= 28766 10013
spec 15293 1 15294
refl 28765
law 28769
subst 28767 24130 12855 28768 28770
= 1 28766
spec 15305 1 15306
spec 24143 398 28773
subst 28772 28765 28756 28774 28770
subst 28758 28765 28759 28771 28775
subst 28758 28759 28703 28764 28776
* 389 15171
* 398 9984
= 28779 15171
spec 15388 1 15389
refl 28778
law 28782
subst 28780 15171 15246 28781 28783
spec 15454 1 15455
subst 28755 28778 28756 28784 28785
subst 28755 28756 28703 28777 28786
refl 28714
law 28788
subst 28754 28712 28703 28787 28789
subst 28718 28719 28705 28752 28790
* 15264 8
+ 28715 15452
= 28792 28793
* 9948 8
* 9948 1
+ 10119 28796
= 28795 28797
all 28798
spec 74 15145 7549
spec 28799 1 28800
spec 28794 5 28801
subst 28711 28714 28705 28791 28802
* 15145 8
* 15264 18
= 28805 15452
refl 28804
law 28807
subst 28806 8 13 21210 28808
* 1 18
= 28706 28810
refl 28697
law 28812
subst 28811 8133 15145 15506 28813
subst 28708 28804 28709 28809 28814
subst 28708 28709 28705 28803 28815
subst 28707 28697 28705 28816 28813
+ 28704 28703
* 17 15264
+ 28819 1
+ 1 28819
= 28820 28821
spec 15 28704 7549
spec 28822 28703 28823
+ 28704 8134
+ 28819 28700
= 28826 28820
= 28700 1
= 28700 64
refl 8134
law 28830
subst 28829 8133 15145 15506 28831
subst 28828 28712 28703 28787 28832
refl 28825
law 28834
subst 28827 8134 28703 28833 28835
+ 1 28700
= 28701 28837
= 28699 1
= 28699 10067
refl 28686
law 28841
subst 28840 8133 15145 15506 28842
subst 28839 28713 28704 28749 28843
refl 28698
law 28845
subst 28838 28686 28704 28844 28846
subst 28702 28825 28818 28836 28847
subst 28702 28818 28705 28824 28848
subst 28702 28705 28697 28817 28849
= 19429 28701
subst 9645 112 28686 7549 9808
+ 28699 1
= 28853 28701
subst 9813 17 8134 7549 9944
subst 28854 8134 17 28855 28846
subst 28851 28686 112 28852 28856
subst 28696 28698 28697 28850 28857
refl 28691
law 28859
subst 28696 28691 28697 28858 28860
subst 28694 8 127 28695 28861
subst 28690 28691 240 28692 28862
intro 28863
+ 389 427
s 28865
+ 28866 1
= 28867 406
imp 28868 89
all 28869
imp 28870 89
= 611 661
imp 28872 89
all 28873
imp 28874 89
= 8431 429
imp 28875 28876
= 4113 604
imp 28878 89
all 28879
imp 28880 89
imp 28881 414
imp 28882 89
imp 28877 28883
imp 28884 89
= 4122 604
imp 28886 89
all 28887
imp 28888 89
imp 28889 425
= 617 1076
imp 4165 8450
imp 28892 89
imp 28893 89
imp 28891 28894
imp 28895 89
imp 28896 89
all 28897
imp 28898 89
imp 28899 89
all 28900
imp 28901 89
imp 28902 89
all 28903
imp 28904 89
imp 28905 89
all 28906
imp 28907 89
imp 28875 28908
imp 28909 89
imp 28890 28910
imp 28911 89
* 1626 1145
s 28913
= 7 28914
imp 28915 89
all 28916
imp 28917 89
* 1 28914
+ 28919 5
= 474 28920
imp 28921 89
all 28922
imp 28923 89
imp 28924 89
imp 28918 28925
imp 28926 89
imp 28927 7780
imp 28928 89
imp 28929 89
imp 4287 28930
imp 28931 89
imp 28932 89
imp 4257 28933
imp 28934 89
imp 28935 89
imp 28912 28936
imp 28937 89
imp 28938 89
imp 28885 28939
imp 28940 89
imp 28941 89
all 28942
imp 28943 89
imp 28944 89
all 28945
imp 28946 89
imp 28947 89
all 28948
imp 28949 89
imp 28950 89
all 28951
imp 28952 89
imp 28953 89
all 28954
imp 28955 89
imp 28871 28956
imp 28871 89
imp 28958 609
imp 28959 89
imp 28957 28960
imp 28961 89
= 2092 2091
imp 28963 89
all 28964
imp 28965 89
+ 398 604
s 28967
+ 28968 1
= 28969 400
imp 28970 89
all 28971
imp 28972 89
= 1131 1145
imp 28974 89
all 28975
imp 28976 89
+ 604 127
= 28978 661
imp 28977 28979
= 2296 406
imp 28981 89
all 28982
imp 28983 89
imp 28984 414
imp 28985 89
imp 28980 28986
imp 28987 89
= 2305 406
imp 28989 89
all 28990
imp 28991 89
imp 28992 425
= 1136 445
imp 2347 8387
imp 28995 89
imp 28996 89
imp 28994 28997
imp 28998 89
imp 28999 89
all 29000
imp 29001 89
imp 29002 89
all 29003
imp 29004 89
imp 29005 89
all 29006
imp 29007 89
imp 29008 89
all 29009
imp 29010 89
imp 28977 29011
imp 29012 89
imp 28993 29013
imp 29014 89
* 2112 474
s 29016
= 7 29017
imp 29018 89
all 29019
imp 29020 89
* 1 29017
+ 29022 5
= 1076 29023
imp 29024 89
all 29025
imp 29026 89
imp 29027 89
imp 29021 29028
imp 29029 89
= 398 768
imp 29031 89
imp 29030 29032
imp 29033 89
imp 29034 89
imp 2457 29035
imp 29036 89
imp 29037 89
imp 2427 29038
imp 29039 89
imp 29040 89
imp 29015 29041
imp 29042 89
imp 29043 89
imp 28988 29044
imp 29045 89
imp 29046 89
all 29047
imp 29048 89
imp 29049 89
all 29050
imp 29051 89
imp 29052 89
all 29053
imp 29054 89
imp 29055 89
all 29056
imp 29057 89
imp 29058 89
all 29059
imp 29060 89
imp 28973 29061
imp 28973 89
imp 29063 425
imp 29064 89
imp 29062 29065
imp 29066 89
= 112 13851
imp 28299 29068
imp 29067 29069
imp 18750 29070
+ 393 406
s 29072
+ 29073 1
= 29074 616
imp 29075 89
all 29076
imp 29077 89
= 409 474
imp 29079 89
all 29080
imp 29081 89
+ 406 127
= 29083 1145
imp 29082 29084
= 4451 400
imp 29086 89
all 29087
imp 29088 89
imp 29089 414
imp 29090 89
imp 29085 29091
imp 29092 89
= 4460 400
imp 29094 89
all 29095
imp 29096 89
imp 29097 425
= 4884 1068
imp 4502 8601
imp 29100 89
imp 29101 89
imp 29099 29102
imp 29103 89
imp 29104 89
all 29105
imp 29106 89
imp 29107 89
all 29108
imp 29109 89
imp 29110 89
all 29111
imp 29112 89
imp 29113 89
all 29114
imp 29115 89
imp 29082 29116
imp 29117 89
imp 29098 29118
imp 29119 89
* 419 1076
s 29121
= 7 29122
imp 29123 89
all 29124
imp 29125 89
* 1 29122
+ 29127 5
= 445 29128
imp 29129 89
all 29130
imp 29131 89
imp 29132 89
imp 29126 29133
imp 29134 89
imp 29135 2211
imp 29136 89
imp 29137 89
imp 4625 29138
imp 29139 89
imp 29140 89
imp 4582 29141
imp 29142 89
imp 29143 89
imp 29120 29144
imp 29145 89
imp 29146 89
imp 29093 29147
imp 29148 89
imp 29149 89
all 29150
imp 29151 89
imp 29152 89
all 29153
imp 29154 89
imp 29155 89
all 29156
imp 29157 89
imp 29158 89
all 29159
imp 29160 89
imp 29161 89
all 29162
imp 29163 89
imp 29078 29164
imp 29078 89
imp 29166 2242
imp 29167 89
imp 29165 29168
imp 29169 89
= 169 26959
imp 29171 89
all 29172
imp 29173 89
+ 26964 17
= 1145 29175
imp 29176 89
all 29177
imp 29178 89
imp 29179 89
imp 29174 29180
imp 29181 89
= 420 427
imp 29183 89
all 29184
imp 29185 89
imp 29186 191
= 7887 400
imp 29188 89
all 29189
imp 29190 89
= 7892 429
imp 7904 951
imp 29193 89
imp 29194 89
imp 502 29195
imp 29196 89
imp 29197 89
imp 29192 29198
imp 29199 89
imp 29200 89
all 29201
imp 29202 89
imp 29203 89
all 29204
imp 29205 89
imp 29206 89
all 29207
imp 29208 89
imp 29209 89
all 29210
imp 29211 89
imp 29191 29212
imp 29213 89
imp 29187 29214
imp 29215 89
imp 29216 977
imp 29217 89
imp 29218 89
imp 29182 29219
imp 29220 89
imp 29221 89
all 29222
imp 29223 89
imp 29224 89
all 29225
imp 29226 89
* 9609 1
= 5 29228
imp 29227 29229
imp 29170 29230
imp 18754 29231
all 29232
= 372 1901
imp 29234 89
all 29235
imp 29236 89
imp 5335 6635
imp 29238 89
imp 29239 89
imp 5305 29240
imp 29241 89
imp 29242 89
imp 5246 29243
imp 29244 89
imp 29245 89
imp 5182 29246
imp 29247 89
imp 29248 89
all 29249
imp 29250 89
imp 29251 89
all 29252
imp 29253 89
imp 29254 89
all 29255
imp 29256 89
imp 29257 89
all 29258
imp 29259 89
imp 29260 89
all 29261
imp 29262 89
imp 5167 29263
imp 5381 2242
imp 29265 89
imp 29264 29266
imp 29267 89
= 5 9627
imp 5467 29269
imp 29268 29270
imp 29237 29271
all 29272
all 29273
spec 29274 545 7549
spec 29233 17 29275
spec 29071 1 29276
spec 92 546 7549
mp 28966 29277 29278
mp 28962 29279 7549
mp 28087 29280 7549
mp 28688 28864 29281
intro 29282
= 8145 3288
imp 29284 89
all 29285
imp 29286 89
+ 3293 545
= 17 29288
imp 29289 89
all 29290
imp 29291 89
imp 29292 89
imp 29287 29293
imp 29294 89
imp 4437 6157
all 29296
imp 29297 89
imp 29295 29298
imp 29299 89
imp 29300 89
imp 371 29301
imp 29302 89
imp 29303 89
all 29304
imp 29305 89
imp 29306 89
all 29307
imp 29308 89
imp 28175 6544
all 29310
imp 29311 89
imp 17110 29312
imp 29313 89
imp 29314 89
imp 371 29315
imp 29316 89
imp 29317 89
all 29318
imp 29319 89
imp 29320 89
all 29321
imp 29322 89
imp 17086 28231
imp 29324 89
imp 29325 89
imp 371 29326
imp 29327 89
imp 29328 89
all 29329
imp 29330 89
imp 29331 89
all 29332
imp 29333 89
= 127 13851
imp 29334 29335
imp 29323 29336
= 7 604
imp 29338 89
all 29339
imp 29340 89
+ 112 661
s 29342
+ 29343 1
= 29344 474
imp 29345 89
all 29346
imp 29347 89
= 473 1068
imp 29349 89
all 29350
imp 29351 89
imp 29352 609
= 5935 240
imp 29354 89
all 29355
imp 29356 89
+ 4129 112
= 29358 398
= 239 5961
imp 29360 89
all 29361
imp 29362 89
+ 5966 127
= 17 29364
imp 29365 89
all 29366
imp 29367 89
imp 29368 89
imp 29363 29369
imp 29370 89
imp 29371 89
imp 5958 29372
imp 29373 89
imp 29374 89
imp 444 29375
imp 29376 89
imp 29377 89
all 29378
imp 29379 89
imp 29380 89
all 29381
imp 29382 89
imp 29383 695
imp 29384 89
imp 29385 89
imp 653 29386
imp 29387 89
imp 29388 89
imp 29359 29389
imp 29390 89
imp 29391 89
all 29392
imp 29393 89
imp 29394 89
all 29395
imp 29396 89
imp 29397 89
all 29398
imp 29399 89
imp 29400 89
all 29401
imp 29402 89
imp 29357 29403
imp 29404 89
imp 29353 29405
imp 29406 89
imp 2316 6780
all 29408
all 29409
imp 29410 5270
imp 29411 89
imp 29412 89
imp 444 29413
imp 29414 89
imp 29415 89
all 29416
imp 29417 89
imp 29418 89
all 29419
imp 29420 89
imp 29421 6812
imp 29422 89
imp 29423 89
imp 29407 29424
imp 29425 89
imp 29426 89
imp 6764 29427
imp 29428 89
imp 29429 89
imp 6700 29430
imp 29431 89
imp 29432 89
all 29433
imp 29434 89
imp 29435 89
all 29436
imp 29437 89
imp 29438 89
all 29439
imp 29440 89
imp 29441 89
all 29442
imp 29443 89
imp 29444 89
all 29445
imp 29446 89
imp 29348 29447
imp 29348 89
imp 29449 191
imp 29450 89
imp 29448 29451
imp 29452 89
imp 29453 824
imp 29454 89
imp 29455 89
imp 336 29456
imp 29457 89
imp 29458 89
all 29459
imp 29460 89
imp 29461 89
all 29462
imp 29463 89
imp 29341 29464
all 29465
imp 29466 89
imp 933 29467
imp 29468 89
imp 29469 89
imp 371 29470
imp 29471 89
imp 29472 89
all 29473
imp 29474 89
imp 29475 89
all 29476
imp 29477 89
imp 29341 28378
all 29479
imp 29480 89
imp 17145 29481
imp 29482 89
imp 29483 89
imp 371 29484
imp 29485 89
imp 29486 89
all 29487
imp 29488 89
imp 29489 89
all 29490
imp 29491 89
imp 29492 29229
imp 29478 29493
all 29494
= 372 857
imp 29496 89
all 29497
imp 29498 89
imp 29499 29271
all 29500
all 29501
all 29502
= 239 626
imp 29504 89
all 29505
imp 29506 89
+ 127 616
s 29508
+ 29509 1
= 29510 429
imp 29511 89
all 29512
imp 29513 89
= 1610 445
imp 29515 89
all 29516
imp 29517 89
= 1615 1076
imp 29518 29519
= 5554 393
imp 29521 89
all 29522
imp 29523 89
imp 29524 414
imp 29525 89
imp 29520 29526
imp 29527 89
= 5563 393
imp 29529 89
all 29530
imp 29531 89
imp 29532 425
= 1633 1362
imp 5605 1672
imp 29535 89
imp 29536 89
imp 29534 29537
imp 29538 89
imp 29539 89
all 29540
imp 29541 89
imp 29542 89
all 29543
imp 29544 89
imp 29545 89
all 29546
imp 29547 89
imp 29548 89
all 29549
imp 29550 89
imp 29518 29551
imp 29552 89
imp 29533 29553
imp 29554 89
* 873 1068
s 29556
= 7 29557
imp 29558 89
all 29559
imp 29560 89
* 1 29557
+ 29562 5
= 4137 29563
imp 29564 89
all 29565
imp 29566 89
imp 29567 89
imp 29561 29568
imp 29569 89
imp 29570 7780
imp 29571 89
imp 29572 89
imp 5715 29573
imp 29574 89
imp 29575 89
imp 5685 29576
imp 29577 89
imp 29578 89
imp 29555 29579
imp 29580 89
imp 29581 89
imp 29528 29582
imp 29583 89
imp 29584 89
all 29585
imp 29586 89
imp 29587 89
all 29588
imp 29589 89
imp 29590 89
all 29591
imp 29592 89
imp 29593 89
all 29594
imp 29595 89
imp 29596 89
all 29597
imp 29598 89
imp 29514 29599
imp 29514 89
imp 29601 609
imp 29602 89
imp 29600 29603
imp 29604 89
* 546 474
s 29606
= 169 29607
imp 29608 89
all 29609
imp 29610 89
* 1 29607
+ 29612 17
= 1076 29613
imp 29614 89
all 29615
imp 29616 89
imp 29617 89
imp 29611 29618
imp 29619 89
= 4823 545
imp 29621 89
all 29622
imp 29623 89
imp 29624 191
= 2098 503
imp 29626 89
all 29627
imp 29628 89
= 2103 1145
imp 4853 2156
imp 29631 89
imp 29632 89
imp 29630 29633
imp 29634 89
imp 29635 89
all 29636
imp 29637 89
imp 29638 89
all 29639
imp 29640 89
imp 29641 89
all 29642
imp 29643 89
imp 29644 89
all 29645
imp 29646 89
imp 29629 29647
imp 29648 89
imp 29625 29649
imp 29650 89
imp 29651 977
imp 29652 89
imp 29653 89
imp 29620 29654
imp 29655 89
imp 29656 89
all 29657
imp 29658 89
imp 29659 89
all 29660
imp 29661 89
* 13842 1
= 17 29663
imp 29662 29664
imp 29605 29665
imp 29507 29666
= 473 1626
imp 29668 89
all 29669
imp 29670 89
+ 240 503
s 29672
+ 29673 1
= 29674 661
imp 29675 89
all 29676
imp 29677 89
imp 6096 9100
imp 29679 89
imp 29680 89
imp 6066 29681
imp 29682 89
imp 29683 89
imp 9068 29684
imp 29685 89
imp 29686 89
imp 9041 29687
imp 29688 89
imp 29689 89
all 29690
imp 29691 89
imp 29692 89
all 29693
imp 29694 89
imp 29695 89
all 29696
imp 29697 89
imp 29698 89
all 29699
imp 29700 89
imp 29701 89
all 29702
imp 29703 89
imp 29678 29704
imp 29678 89
imp 29706 2242
imp 29707 89
imp 29705 29708
imp 29709 89
= 1355 389
imp 29711 89
all 29712
imp 29713 89
imp 29714 191
= 3402 429
imp 29716 89
all 29717
imp 29718 89
= 3407 474
imp 1397 3969
imp 29721 89
imp 29722 89
imp 29720 29723
imp 29724 89
imp 29725 89
all 29726
imp 29727 89
imp 29728 89
all 29729
imp 29730 89
imp 29731 89
all 29732
imp 29733 89
imp 29734 89
all 29735
imp 29736 89
imp 29719 29737
imp 29738 89
imp 29715 29739
imp 29740 89
imp 29741 977
imp 29742 89
imp 29743 89
imp 9147 29744
imp 29745 89
imp 29746 89
all 29747
imp 29748 89
imp 29749 89
all 29750
imp 29751 89
* 406 604
* 29753 1
= 5 29754
imp 29752 29755
imp 29710 29756
imp 29671 29757
all 29758
= 372 2112
imp 29760 89
all 29761
imp 29762 89
imp 6498 2211
imp 29764 89
imp 29765 89
imp 6483 29766
imp 29767 89
imp 29768 89
imp 6453 29769
imp 29770 89
imp 29771 89
imp 6394 29772
imp 29773 89
imp 29774 89
imp 6330 29775
imp 29776 89
imp 29777 89
all 29778
imp 29779 89
imp 29780 89
all 29781
imp 29782 89
imp 29783 89
all 29784
imp 29785 89
imp 29786 89
all 29787
imp 29788 89
imp 29789 89
all 29790
imp 29791 89
imp 6315 29792
imp 6529 2242
imp 29794 89
imp 29793 29795
imp 29796 89
* 400 406
* 29798 1
= 5 29799
imp 28217 29800
imp 29797 29801
imp 29763 29802
all 29803
all 29804
spec 29805 17 7549
spec 29759 5 29806
spec 29667 1 29807
= 1699 1901
imp 29809 89
all 29810
imp 29811 89
= 239 427
imp 29813 89
all 29814
imp 29815 89
= 7887 5
imp 29817 89
all 29818
imp 29819 89
imp 29820 13192
imp 29816 29821
= 473 17
imp 29823 89
all 29824
imp 29825 89
= 473 5
imp 29827 89
all 29828
imp 29829 89
imp 108 29830
imp 29826 29831
all 29832
spec 125 168 7549
spec 29833 393 29834
spec 29822 873 29835
mp 29499 29836 7549
spec 102 393 7549
mp 29812 29837 29838
mp 29237 29808 29839
mp 29268 29840 7549
mp 5467 29841 7549
intro 29842
intro 29843
intro 29844
gen 29845
gen 29846
gen 29847
mp 29503 7549 29848
spec 29495 112 29849
spec 29337 5 29850
mp 29309 29851 7549
mp 28039 29852 7549
mp 28687 29283 29853
intro 29854
mp 28088 7549 7549
intro 29856
intro 29857
mp 28090 7549 29858
intro 29859
dne 29860
mp 28088 29855 29861
intro 29862
mp 28087 7549 7549
intro 29864
intro 29865
mp 28090 7549 29866
intro 29867
dne 29868
mp 28087 29863 29869
intro 29870
mp 28091 7549 7549
intro 29872
intro 29873
mp 28093 7549 29874
intro 29875
dne 29876
mp 28091 29871 29877
intro 29878
mp 28039 7549 7549
intro 29880
intro 29881
mp 28093 7549 29882
intro 29883
dne 29884
mp 28039 29879 29885
intro 29886
mp 28094 29887 7549
mp 28685 7549 29888
intro 29889
gen 29890
mp 28096 7549 29891
intro 29892
dne 29893
mp 28683 7549 29894
intro 29895
gen 29896
mp 28099 28681 29897
intro 29898
dne 29899
intro 29900
mp 26866 7549 7549
intro 29902
intro 29903
mp 26868 7549 29904
intro 29905
dne 29906
mp 26866 29901 29907
intro 29908
mp 26865 7549 7549
intro 29910
intro 29911
mp 26868 7549 29912
intro 29913
dne 29914
mp 26865 29909 29915
intro 29916
mp 26869 7549 7549
intro 29918
intro 29919
mp 26871 7549 29920
intro 29921
dne 29922
mp 26869 29917 29923
intro 29924
mp 26767 7549 7549
intro 29926
intro 29927
mp 26871 7549 29928
intro 29929
dne 29930
mp 26767 29925 29931
intro 29932
mp 26872 29933 7549
mp 28025 7549 29934
intro 29935
gen 29936
mp 26874 7549 29937
intro 29938
dne 29939
mp 28023 7549 29940
intro 29941
gen 29942
mp 26877 28021 29943
intro 29944
dne 29945
intro 29946
intro 29947
gen 29948
gen 29949
intro 29950
intro 29951
gen 29952
mp 26216 26753 29953
gen 29954
gen 29955
gen 29956
gen 29957
gen 29958
gen 29959
gen 29960
gen 29961
mp 2668 26173 29962
intro 29963
imp 5015 2618
imp 29965 89
imp 29966 89
all 29967
imp 29968 89
imp 29969 89
all 29970
imp 29971 89
imp 29972 824
imp 29973 89
imp 29974 89
imp 336 29975
imp 29976 89
imp 29977 89
all 29978
imp 29979 89
imp 29980 89
all 29981
imp 29982 89
imp 4039 29983
all 29984
imp 29985 89
imp 4099 29986
imp 29987 89
imp 29988 89
imp 371 29989
imp 29990 89
imp 29991 89
all 29992
imp 29993 89
imp 29994 89
all 29995
imp 29996 89
= 169 22882
imp 29998 89
all 29999
imp 30000 89
* 1 22882
+ 30002 17
= 857 30003
imp 30004 89
all 30005
imp 30006 89
imp 30007 89
imp 30001 30008
imp 30009 89
imp 30010 3993
imp 30011 89
imp 30012 89
all 30013
imp 30014 89
imp 30015 89
all 30016
imp 30017 89
imp 30018 26867
imp 30019 89
imp 30020 89
imp 29997 30021
imp 30022 89
imp 30023 89
all 30024
imp 30025 89
imp 30026 89
all 30027
imp 30028 89
imp 5081 4761
imp 30030 89
imp 30031 89
all 30032
imp 30033 89
imp 30034 89
all 30035
imp 30036 89
imp 30037 824
imp 30038 89
imp 30039 89
imp 336 30040
imp 30041 89
imp 30042 89
all 30043
imp 30044 89
imp 30045 89
all 30046
imp 30047 89
imp 4378 30048
all 30049
imp 30050 89
imp 3335 30051
imp 30052 89
imp 30053 89
imp 371 30054
imp 30055 89
imp 30056 89
all 30057
imp 30058 89
imp 30059 89
all 30060
imp 30061 89
* 750 857
s 30063
= 169 30064
imp 30065 89
all 30066
imp 30067 89
* 1 30064
+ 30069 17
= 427 30070
imp 30071 89
all 30072
imp 30073 89
imp 30074 89
imp 30068 30075
imp 30076 89
= 874 398
imp 30078 89
all 30079
imp 30080 89
imp 30081 191
= 399 393
imp 30083 89
all 30084
imp 30085 89
= 428 604
imp 921 3588
imp 30088 89
imp 30089 89
imp 30087 30090
imp 30091 89
imp 30092 89
all 30093
imp 30094 89
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
all 30099
imp 30100 89
imp 30101 89
all 30102
imp 30103 89
imp 30086 30104
imp 30105 89
imp 30082 30106
imp 30107 89
imp 30108 977
imp 30109 89
imp 30110 89
imp 30077 30111
imp 30112 89
imp 30113 89
all 30114
imp 30115 89
imp 30116 89
all 30117
imp 30118 89
imp 30119 28089
imp 30120 89
imp 30121 89
imp 30062 30122
imp 30123 89
imp 30124 89
all 30125
imp 30126 89
imp 30127 89
all 30128
imp 30129 89
= 169 13354
imp 30131 89
all 30132
imp 30133 89
+ 13359 17
= 127 30135
imp 30136 89
all 30137
imp 30138 89
imp 30139 89
imp 30134 30140
imp 30141 89
= 807 13246
imp 30143 89
all 30144
imp 30145 89
+ 13251 18
= 127 30147
imp 30148 89
all 30149
imp 30150 89
imp 30151 89
imp 30146 30152
imp 30153 89
imp 30154 89
imp 30119 30155
imp 30156 89
imp 30157 89
imp 30142 30158
imp 30159 89
imp 30160 89
all 30161
imp 30162 89
imp 30163 89
all 30164
= 239 238
imp 30166 89
all 30167
imp 30168 89
spec 1980 112 7549
spec 92 261 7549
mp 30169 30170 30171
imp 4054 5459
imp 30173 89
imp 30174 89
all 30175
imp 30176 89
imp 30177 89
all 30178
imp 30179 89
imp 30180 824
imp 30181 89
imp 30182 89
imp 336 30183
imp 30184 89
imp 30185 89
all 30186
imp 30187 89
imp 30188 89
all 30189
imp 30190 89
imp 4437 30191
all 30192
imp 30193 89
imp 4433 30194
imp 30195 89
imp 30196 89
imp 371 30197
imp 30198 89
imp 30199 89
all 30200
imp 30201 89
imp 30202 89
all 30203
imp 30204 89
* 873 427
s 30206
= 169 30207
imp 30208 89
all 30209
imp 30210 89
* 1 30207
+ 30212 17
= 604 30213
imp 30214 89
all 30215
imp 30216 89
imp 30217 89
imp 30211 30218
imp 30219 89
= 1902 393
imp 30221 89
all 30222
imp 30223 89
imp 30224 191
= 1610 857
imp 30226 89
all 30227
imp 30228 89
= 1633 406
imp 1936 8546
imp 30231 89
imp 30232 89
imp 30230 30233
imp 30234 89
imp 30235 89
all 30236
imp 30237 89
imp 30238 89
all 30239
imp 30240 89
imp 30241 89
all 30242
imp 30243 89
imp 30244 89
all 30245
imp 30246 89
imp 30229 30247
imp 30248 89
imp 30225 30249
imp 30250 89
imp 30251 977
imp 30252 89
imp 30253 89
imp 30220 30254
imp 30255 89
imp 30256 89
all 30257
imp 30258 89
imp 30259 89
all 30260
imp 30261 89
= 240 8
imp 30263 89
imp 30262 30264
imp 30265 89
imp 30266 89
imp 30205 30267
imp 30268 89
imp 30269 89
all 30270
imp 30271 89
imp 30272 89
all 30273
imp 30274 89
imp 2559 5839
imp 30276 89
imp 30277 89
all 30278
imp 30279 89
imp 30280 89
all 30281
imp 30282 89
imp 30283 824
imp 30284 89
imp 30285 89
imp 336 30286
imp 30287 89
imp 30288 89
all 30289
imp 30290 89
imp 30291 89
all 30292
imp 30293 89
imp 28175 30294
all 30295
imp 30296 89
imp 28171 30297
imp 30298 89
imp 30299 89
imp 371 30300
imp 30301 89
imp 30302 89
all 30303
imp 30304 89
imp 30305 89
all 30306
imp 30307 89
* 1901 604
s 30309
= 169 30310
imp 30311 89
all 30312
imp 30313 89
* 1 30310
+ 30315 17
= 406 30316
imp 30317 89
all 30318
imp 30319 89
imp 30320 89
imp 30314 30321
imp 30322 89
= 5082 857
imp 30324 89
all 30325
imp 30326 89
imp 30327 191
= 1699 427
imp 30329 89
all 30330
imp 30331 89
= 1704 400
imp 5119 28267
imp 30334 89
imp 30335 89
imp 30333 30336
imp 30337 89
imp 30338 89
all 30339
imp 30340 89
imp 30341 89
all 30342
imp 30343 89
imp 30344 89
all 30345
imp 30346 89
imp 30347 89
all 30348
imp 30349 89
imp 30332 30350
imp 30351 89
imp 30328 30352
imp 30353 89
imp 30354 977
imp 30355 89
imp 30356 89
imp 30323 30357
imp 30358 89
imp 30359 89
all 30360
imp 30361 89
imp 30362 89
all 30363
imp 30364 89
= 545 8
imp 30366 89
imp 30365 30367
imp 30368 89
imp 30369 89
imp 30308 30370
imp 30371 89
imp 30372 89
all 30373
imp 30374 89
imp 30375 89
all 30376
imp 30377 89
imp 3301 30194
imp 30379 89
imp 30380 89
imp 371 30381
imp 30382 89
imp 30383 89
all 30384
imp 30385 89
imp 30386 89
all 30387
imp 30388 89
= 240 25
imp 30390 89
imp 30262 30391
imp 30392 89
imp 30393 89
imp 30389 30394
imp 30395 89
imp 30396 89
all 30397
imp 30398 89
spec 30376 5 7549
spec 30397 1 7549
= 240 364
imp 30402 89
all 30403
imp 30404 89
imp 30405 89
imp 362 30406
imp 30407 89
= 240 4028
imp 30409 89
all 30410
imp 30411 89
imp 30412 89
imp 4026 30413
imp 30414 89
= 398 816
imp 30416 89
all 30417
imp 30418 89
imp 30419 89
imp 814 30420
imp 30421 89
imp 30422 89
imp 29972 30423
imp 30424 89
imp 30425 89
imp 18714 30426
imp 30427 89
imp 30428 89
all 30429
imp 30430 89
imp 30431 89
all 30432
imp 30433 89
imp 4039 30434
all 30435
imp 30436 89
imp 30415 30437
imp 30438 89
imp 30439 89
imp 30408 30440
imp 30441 89
imp 30442 89
all 30443
imp 30444 89
spec 30060 112 7549
= 356 13481
imp 30447 89
all 30448
imp 30449 89
+ 13486 0
= 127 30451
imp 30452 89
all 30453
imp 30454 89
imp 30455 89
imp 30450 30456
imp 30457 89
= 807 18281
imp 30459 89
all 30460
imp 30461 89
+ 18286 18
= 389 30463
imp 30464 89
all 30465
imp 30466 89
imp 30467 89
imp 30462 30468
imp 30469 89
imp 30470 89
imp 2050 30471
imp 30472 89
imp 30473 89
imp 18703 30474
imp 30475 89
imp 30476 89
all 30477
imp 30478 89
imp 30479 89
all 30480
imp 30481 89
imp 1331 30482
all 30483
imp 30484 89
imp 30142 30485
imp 30486 89
imp 30487 89
imp 30458 30488
imp 30489 89
spec 30443 17 7549
mp 30458 7549 7549
mp 30142 7549 7549
* 808 389
s 30494
= 807 30495
imp 30496 89
all 30497
imp 30498 89
* 1 30495
+ 30500 18
= 398 30501
imp 30502 89
all 30503
imp 30504 89
imp 30505 89
imp 30499 30506
imp 30507 89
imp 30508 89
imp 29972 30509
imp 30510 89
imp 30511 89
imp 18936 30512
imp 30513 89
imp 30514 89
all 30515
imp 30516 89
imp 30517 89
all 30518
imp 30519 89
imp 28115 30520
spec 30521 1 7549
imp 12370 186
imp 541 30523
spec 22601 545 22602
spec 30524 546 30525
mp 1331 30526 7549
mp 13178 30527 13200
mp 26881 30522 30528
intro 30529
gen 30530
mp 30484 30493 30531
intro 30532
mp 30487 30492 30533
intro 30534
mp 30490 30491 30535
intro 30536
mp 30445 30446 30537
intro 30538
mp 30062 7549 30539
mp 30119 7549 7549
= 8145 13275
imp 30542 89
all 30543
imp 30544 89
+ 13280 545
= 240 30546
imp 30547 89
all 30548
imp 30549 89
imp 30550 89
imp 30545 30551
imp 30552 89
imp 13300 17158
imp 30553 30554
* 18146 240
s 30556
= 169 30557
imp 30558 89
all 30559
imp 30560 89
* 1 30557
+ 30562 17
= 545 30563
imp 30564 89
all 30565
imp 30566 89
imp 30567 89
imp 30561 30568
imp 30569 89
= 7 30557
imp 30571 89
all 30572
imp 30573 89
+ 30562 5
= 545 30575
imp 30576 89
all 30577
imp 30578 89
imp 30579 89
imp 30574 30580
imp 30581 89
imp 30582 104
imp 30570 30583
all 30584
spec 18707 241 18728
spec 30585 127 30586
spec 30555 8 30587
mp 13259 30588 7549
mp 30154 30589 7549
mp 28088 30541 30590
intro 30591
mp 30121 30540 30592
intro 30593
mp 30124 30401 30594
intro 30595
mp 30399 30400 30596
intro 30597
intro 30598
mp 30154 7549 7549
intro 30600
intro 30601
mp 30156 7549 30602
intro 30603
dne 30604
mp 30154 30599 30605
intro 30606
intro 30541
intro 30608
mp 30156 7549 30609
intro 30610
dne 30611
mp 30119 30607 30612
intro 30613
mp 30157 7549 7549
intro 30615
intro 30616
mp 30159 7549 30617
intro 30618
dne 30619
mp 30157 30614 30620
intro 30621
intro 30493
intro 30623
mp 30159 7549 30624
intro 30625
dne 30626
mp 30142 30622 30627
intro 30628
mp 30160 30629 7549
mp 30378 7549 30630
intro 30631
gen 30632
mp 30162 7549 30633
intro 30634
dne 30635
mp 30275 7549 30636
intro 30637
gen 30638
mp 30165 30172 30639
intro 30640
dne 30641
intro 30642
mp 1981 7549 7549
intro 30644
intro 30645
mp 1983 7549 30646
intro 30647
dne 30648
mp 1981 30643 30649
intro 30650
mp 1983 7549 13403
intro 30652
dne 30653
mp 1034 30651 30654
intro 30655
mp 1984 7549 7549
intro 30657
intro 30658
mp 1986 7549 30659
intro 30660
dne 30661
mp 1984 30656 30662
intro 30663
mp 371 7549 7549
intro 30665
intro 30666
mp 1986 7549 30667
intro 30668
dne 30669
mp 371 30664 30670
intro 30671
mp 1987 30672 7549
mp 30130 7549 30673
intro 30674
gen 30675
mp 1989 7549 30676
intro 30677
dne 30678
mp 30029 7549 30679
intro 30680
gen 30681
mp 1992 7549 30682
intro 30683
dne 30684
intro 30685
gen 30686
gen 30687
gen 30688
gen 30689
gen 30690
mp 2205 29964 30691
intro 30692
s 12347
+ 30694 1
= 30695 398
imp 30696 89
all 30697
imp 30698 89
= 3826 604
imp 28263 30700
= 1131 857
imp 30702 89
all 30703
imp 30704 89
imp 30705 414
imp 30706 89
imp 30701 30707
imp 30708 89
imp 28258 425
imp 2594 3845
imp 30711 89
imp 30712 89
imp 28264 30713
imp 30714 89
imp 30715 89
all 30716
imp 30717 89
imp 30718 89
all 30719
imp 30720 89
imp 30721 89
all 30722
imp 30723 89
imp 30724 89
all 30725
imp 30726 89
imp 28263 30727
imp 30728 89
imp 30710 30729
imp 30730 89
= 473 427
imp 30732 89
all 30733
imp 30734 89
imp 30735 609
= 7887 240
imp 30737 89
all 30738
imp 30739 89
= 7892 398
imp 7904 695
imp 30742 89
imp 30743 89
imp 653 30744
imp 30745 89
imp 30746 89
imp 30741 30747
imp 30748 89
imp 30749 89
all 30750
imp 30751 89
imp 30752 89
all 30753
imp 30754 89
imp 30755 89
all 30756
imp 30757 89
imp 30758 89
all 30759
imp 30760 89
imp 30740 30761
imp 30762 89
imp 30736 30763
imp 30764 89
imp 7953 3459
imp 30766 89
imp 30767 89
imp 444 30768
imp 30769 89
imp 30770 89
all 30771
imp 30772 89
imp 30773 89
all 30774
imp 30775 89
* 1901 400
s 30777
= 7 30778
imp 30779 89
all 30780
imp 30781 89
* 1 30778
+ 30783 5
= 616 30784
imp 30785 89
all 30786
imp 30787 89
imp 30788 89
imp 30782 30789
imp 30790 89
imp 30791 770
imp 30792 89
imp 30793 89
imp 30776 30794
imp 30795 89
imp 30796 89
imp 30765 30797
imp 30798 89
imp 30799 89
imp 30731 30800
imp 30801 89
imp 30802 89
imp 30709 30803
imp 30804 89
imp 30805 89
all 30806
imp 30807 89
imp 30808 89
all 30809
imp 30810 89
imp 30811 89
all 30812
imp 30813 89
imp 30814 89
all 30815
imp 30816 89
imp 30817 89
all 30818
imp 30819 89
imp 30699 30820
imp 30699 89
imp 30822 191
imp 30823 89
imp 30821 30824
imp 30825 89
imp 30826 26867
imp 30827 89
imp 30828 89
imp 4362 30829
imp 30830 89
imp 30831 89
all 30832
imp 30833 89
imp 30834 89
all 30835
imp 30836 89
imp 3335 4381
imp 30838 89
imp 30839 89
imp 371 30840
imp 30841 89
imp 30842 89
all 30843
imp 30844 89
imp 30845 89
all 30846
imp 30847 89
s 12348
+ 30849 1
= 30850 393
imp 30851 89
all 30852
imp 30853 89
= 8213 406
imp 29191 30855
= 409 427
imp 30857 89
all 30858
imp 30859 89
imp 30860 414
imp 30861 89
imp 30856 30862
imp 30863 89
imp 29186 425
imp 502 8232
imp 30866 89
imp 30867 89
imp 29192 30868
imp 30869 89
imp 30870 89
all 30871
imp 30872 89
imp 30873 89
all 30874
imp 30875 89
imp 30876 89
all 30877
imp 30878 89
imp 30879 89
all 30880
imp 30881 89
imp 29191 30882
imp 30883 89
imp 30865 30884
imp 30885 89
* 626 616
s 30887
= 7 30888
imp 30889 89
all 30890
imp 30891 89
* 1 30888
+ 30893 5
= 503 30894
imp 30895 89
all 30896
imp 30897 89
imp 30898 89
imp 30892 30899
imp 30900 89
imp 30901 770
imp 30902 89
imp 30903 89
imp 749 30904
imp 30905 89
imp 30906 89
imp 719 30907
imp 30908 89
imp 30909 89
imp 30886 30910
imp 30911 89
imp 30912 89
imp 30864 30913
imp 30914 89
imp 30915 89
all 30916
imp 30917 89
imp 30918 89
all 30919
imp 30920 89
imp 30921 89
all 30922
imp 30923 89
imp 30924 89
all 30925
imp 30926 89
imp 30927 89
all 30928
imp 30929 89
imp 30854 30930
imp 30854 89
imp 30932 191
imp 30933 89
imp 30931 30934
imp 30935 89
imp 30936 28089
imp 30937 89
imp 30938 89
imp 30848 30939
imp 30940 89
imp 30941 89
all 30942
imp 30943 89
imp 30944 89
all 30945
imp 30946 89
imp 30936 30155
imp 30948 89
imp 30949 89
imp 30142 30950
imp 30951 89
imp 30952 89
all 30953
imp 30954 89
imp 30955 89
all 30956
spec 1302 112 7549
mp 30169 30958 30171
+ 389 398
s 30960
+ 30961 1
= 30962 857
imp 30963 89
all 30964
imp 30965 89
= 611 616
imp 30967 89
all 30968
imp 30969 89
= 8431 400
imp 30970 30971
imp 15569 414
imp 30973 89
imp 30972 30974
imp 30975 89
= 1061 604
imp 30977 89
all 30978
imp 30979 89
imp 30980 425
= 617 661
imp 1104 8450
imp 30983 89
imp 30984 89
imp 30982 30985
imp 30986 89
imp 30987 89
all 30988
imp 30989 89
imp 30990 89
all 30991
imp 30992 89
imp 30993 89
all 30994
imp 30995 89
imp 30996 89
all 30997
imp 30998 89
imp 30970 30999
imp 31000 89
imp 30981 31001
imp 31002 89
* 1626 503
s 31004
= 7 31005
imp 31006 89
all 31007
imp 31008 89
* 1 31005
+ 31010 5
= 429 31011
imp 31012 89
all 31013
imp 31014 89
imp 31015 89
imp 31009 31016
imp 31017 89
imp 31018 770
imp 31019 89
imp 31020 89
imp 1240 31021
imp 31022 89
imp 31023 89
imp 1197 31024
imp 31025 89
imp 31026 89
imp 31003 31027
imp 31028 89
imp 31029 89
imp 30976 31030
imp 31031 89
imp 31032 89
all 31033
imp 31034 89
imp 31035 89
all 31036
imp 31037 89
imp 31038 89
all 31039
imp 31040 89
imp 31041 89
all 31042
imp 31043 89
imp 31044 89
all 31045
imp 31046 89
imp 30966 31047
imp 30966 89
imp 31049 191
imp 31050 89
imp 31048 31051
imp 31052 89
imp 31053 30264
imp 31054 89
imp 31055 89
imp 4700 31056
imp 31057 89
imp 31058 89
all 31059
imp 31060 89
imp 31061 89
all 31062
imp 31063 89
imp 28175 5396
all 31065
imp 31066 89
imp 28171 31067
imp 31068 89
imp 31069 89
imp 371 31070
imp 31071 89
imp 31072 89
all 31073
imp 31074 89
imp 31075 89
all 31076
imp 31077 89
+ 398 393
s 31079
+ 31080 1
= 31081 427
imp 31082 89
all 31083
imp 31084 89
= 1131 503
imp 31086 89
all 31087
imp 31088 89
= 28978 616
imp 31089 31090
imp 15603 414
imp 31092 89
imp 31091 31093
imp 31094 89
= 4823 406
imp 31096 89
all 31097
imp 31098 89
imp 31099 425
= 1136 1145
imp 4853 8387
imp 31102 89
imp 31103 89
imp 31101 31104
imp 31105 89
imp 31106 89
all 31107
imp 31108 89
imp 31109 89
all 31110
imp 31111 89
imp 31112 89
all 31113
imp 31114 89
imp 31115 89
all 31116
imp 31117 89
imp 31089 31118
imp 31119 89
imp 31100 31120
imp 31121 89
* 2112 429
s 31123
= 7 31124
imp 31125 89
all 31126
imp 31127 89
* 1 31124
+ 31129 5
= 661 31130
imp 31131 89
all 31132
imp 31133 89
imp 31134 89
imp 31128 31135
imp 31136 89
imp 31137 770
imp 31138 89
imp 31139 89
imp 4950 31140
imp 31141 89
imp 31142 89
imp 4920 31143
imp 31144 89
imp 31145 89
imp 31122 31146
imp 31147 89
imp 31148 89
imp 31095 31149
imp 31150 89
imp 31151 89
all 31152
imp 31153 89
imp 31154 89
all 31155
imp 31156 89
imp 31157 89
all 31158
imp 31159 89
imp 31160 89
all 31161
imp 31162 89
imp 31163 89
all 31164
imp 31165 89
imp 31085 31166
imp 31085 89
imp 31168 191
imp 31169 89
imp 31167 31170
imp 31171 89
imp 31172 30367
imp 31173 89
imp 31174 89
imp 31078 31175
imp 31176 89
imp 31177 89
all 31178
imp 31179 89
imp 31180 89
all 31181
imp 31182 89
imp 3301 4689
imp 31184 89
imp 31185 89
imp 371 31186
imp 31187 89
imp 31188 89
all 31189
imp 31190 89
imp 31191 89
all 31192
imp 31193 89
imp 31053 30391
imp 31195 89
imp 31196 89
imp 31194 31197
imp 31198 89
imp 31199 89
all 31200
imp 31201 89
spec 31181 5 7549
spec 31200 1 7549
imp 4337 30423
imp 31205 89
imp 31206 89
imp 18714 31207
imp 31208 89
imp 31209 89
all 31210
imp 31211 89
imp 31212 89
all 31213
imp 31214 89
imp 4039 31215
all 31216
imp 31217 89
imp 30415 31218
imp 31219 89
imp 31220 89
imp 30408 31221
imp 31222 89
imp 31223 89
all 31224
imp 31225 89
spec 30846 112 7549
imp 1577 30471
imp 31228 89
imp 31229 89
imp 18703 31230
imp 31231 89
imp 31232 89
all 31233
imp 31234 89
imp 31235 89
all 31236
imp 31237 89
imp 1331 31238
all 31239
imp 31240 89
imp 30142 31241
imp 31242 89
imp 31243 89
imp 30458 31244
imp 31245 89
spec 31224 17 7549
imp 4337 30509
imp 31248 89
imp 31249 89
imp 18936 31250
imp 31251 89
imp 31252 89
all 31253
imp 31254 89
imp 31255 89
all 31256
imp 31257 89
imp 28115 31258
spec 31259 1 7549
mp 26881 31260 30528
intro 31261
gen 31262
mp 31240 30493 31263
intro 31264
mp 31243 30492 31265
intro 31266
mp 31246 31247 31267
intro 31268
mp 31226 31227 31269
intro 31270
mp 30848 7549 31271
mp 30936 7549 7549
mp 28088 31273 30590
intro 31274
mp 30938 31272 31275
intro 31276
mp 30941 31204 31277
intro 31278
mp 31202 31203 31279
intro 31280
intro 31281
mp 30948 7549 30602
intro 31283
dne 31284
mp 30154 31282 31285
intro 31286
intro 31273
intro 31288
mp 30948 7549 31289
intro 31290
dne 31291
mp 30936 31287 31292
intro 31293
mp 30949 7549 7549
intro 31295
intro 31296
mp 30951 7549 31297
intro 31298
dne 31299
mp 30949 31294 31300
intro 31301
mp 30951 7549 30624
intro 31303
dne 31304
mp 30142 31302 31305
intro 31306
mp 30952 31307 7549
mp 31183 7549 31308
intro 31309
gen 31310
mp 30954 7549 31311
intro 31312
dne 31313
mp 31064 7549 31314
intro 31315
gen 31316
mp 30957 30959 31317
intro 31318
dne 31319
intro 31320
mp 1303 7549 7549
intro 31322
intro 31323
mp 1305 7549 31324
intro 31325
dne 31326
mp 1303 31321 31327
intro 31328
mp 1305 7549 13403
intro 31330
dne 31331
mp 1034 31329 31332
intro 31333
mp 1306 7549 7549
intro 31335
intro 31336
mp 1308 7549 31337
intro 31338
dne 31339
mp 1306 31334 31340
intro 31341
mp 1308 7549 30667
intro 31343
dne 31344
mp 371 31342 31345
intro 31346
mp 1309 31347 7549
mp 30947 7549 31348
intro 31349
gen 31350
mp 1311 7549 31351
intro 31352
dne 31353
mp 30837 7549 31354
intro 31355
gen 31356
mp 1314 7549 31357
intro 31358
dne 31359
intro 31360
gen 31361
gen 31362
gen 31363
gen 31364
gen 31365
gen 31366
gen 31367
mp 1885 30693 31368
intro 31369
spec 13479 0 13532
mp 384 31371 7549
mp 371 31372 7549
intro 31373
mp 1001 7549 7549
intro 31375
intro 31376
mp 1003 7549 31377
intro 31378
dne 31379
mp 1001 31374 31380
intro 31381
mp 1003 7549 13539
intro 31383
dne 31384
mp 384 31382 31385
intro 31386
mp 1004 7549 7549
intro 31388
intro 31389
mp 1006 7549 31390
intro 31391
dne 31392
mp 1004 31387 31393
intro 31394
mp 1006 7549 30667
intro 31396
dne 31397
mp 371 31395 31398
intro 31399
mp 1007 31400 7549
mp 609 7549 31401
intro 31402
gen 31403
mp 1009 7549 31404
intro 31405
dne 31406
mp 2242 7549 31407
intro 31408
gen 31409
mp 1012 7549 31410
intro 31411
dne 31412
intro 31413
gen 31414
gen 31415
gen 31416
gen 31417
mp 1018 31370 31418
intro 31419
mp 837 7549 7549
intro 31421
intro 31422
mp 839 7549 31423
intro 31424
dne 31425
mp 837 31374 31426
intro 31427
mp 839 7549 13539
intro 31429
dne 31430
mp 384 31428 31431
intro 31432
mp 840 7549 7549
intro 31434
intro 31435
mp 842 7549 31436
intro 31437
dne 31438
mp 840 31433 31439
intro 31440
mp 842 7549 30667
intro 31442
dne 31443
mp 371 31441 31444
intro 31445
mp 843 31446 7549
mp 609 7549 31447
intro 31448
gen 31449
mp 845 7549 31450
intro 31451
dne 31452
mp 2242 7549 31453
intro 31454
gen 31455
mp 848 7549 31456
intro 31457
dne 31458
intro 31459
gen 31460
gen 31461
gen 31462
gen 31463
gen 31464
gen 31465
mp 856 31420 31466
intro 31467
+ 2905 17
= 31469 240
imp 31470 89
all 31471
imp 31472 89
imp 31473 89
imp 327 31474
imp 31475 89
+ 20574 112
= 31477 545
imp 31478 89
all 31479
imp 31480 89
imp 31481 89
imp 20387 31482
imp 31483 89
= 7 19736
imp 31485 89
all 31486
imp 31487 89
+ 20574 5
= 31489 545
imp 31490 89
all 31491
imp 31492 89
imp 31493 89
imp 31488 31494
imp 31495 89
imp 31496 12544
imp 31484 31497
+ 20586 17
= 31499 389
imp 31500 89
all 31501
imp 31502 89
imp 31503 89
imp 19775 31504
imp 31505 89
= 7 19771
imp 31507 89
all 31508
imp 31509 89
+ 20586 5
= 31511 389
imp 31512 89
all 31513
imp 31514 89
imp 31515 89
imp 31510 31516
imp 31517 89
imp 31518 104
imp 31506 31519
all 31520
= 267 398
imp 31522 89
all 31523
imp 31524 89
imp 31525 89
imp 265 31526
imp 31527 89
= 279 398
imp 31529 89
all 31530
imp 31531 89
imp 31532 89
imp 278 31533
imp 31534 89
imp 31535 104
imp 31528 31536
all 31537
all 31538
spec 291 127 7549
spec 31539 293 31540
spec 31521 5 31541
spec 31498 1 31542
+ 19741 5
= 545 31544
imp 31545 89
all 31546
imp 31547 89
imp 31548 89
imp 31488 31549
imp 31550 89
imp 31551 31496
+ 20608 5
= 31553 389
imp 31554 89
all 31555
imp 31556 89
imp 31557 89
imp 2952 31558
imp 31559 89
imp 2961 31560
all 31561
= 398 300
imp 31563 89
all 31564
imp 31565 89
imp 31566 89
imp 298 31567
imp 31568 89
= 309 398
imp 31570 89
all 31571
imp 31572 89
imp 31573 89
imp 298 31574
imp 31575 89
imp 31569 31576
all 31577
all 31578
spec 320 127 7549
spec 31579 112 31580
spec 31562 17 31581
spec 31552 5 31582
mp 336 31583 7549
mp 31476 31543 31584
spec 31552 1 31582
mp 348 31586 7549
mp 25108 31585 31587
intro 31588
intro 31589
gen 31590
gen 31591
gen 31592
gen 31593
gen 31594
mp 355 31468 31595
intro 31596
mp 306 7549 25158
intro 31598
dne 31599
mp 298 7549 31600
spec 31471 1 7549
= 25170 1
subst 31603 300 127 20324 25177
mp 310 31602 31604
intro 31605
mp 31473 7549 31606
intro 31607
gen 31608
mp 303 20317 31609
intro 31610
dne 31611
mp 313 31601 31612
intro 31613
intro 31614
gen 31615
gen 31616
gen 31617
gen 31618
mp 321 31597 31619
intro 31620
imp 251 89
all 31622
= 247 25316
= 17223 19429
= 127 112
imp 31625 31626
spec 17231 17 17232
spec 31627 246 31628
+ 12994 127
= 31630 1
+ 17486 112
+ 12994 112
= 31632 31633
imp 2751 12544
imp 121 31635
spec 214 5 7549
spec 31636 1 31637
= 372 241
imp 31639 89
all 31640
imp 31641 89
= 239 546
imp 31643 89
all 31644
imp 31645 89
+ 2264 112
= 31647 545
+ 17486 127
= 31649 545
imp 31650 204
imp 31648 31651
imp 31646 31652
= 473 2091
imp 31654 89
all 31655
imp 31656 89
+ 547 127
= 31658 389
* 546 1
+ 31660 240
= 31661 389
imp 31662 204
imp 31659 31663
imp 31657 31664
all 31665
= 8145 750
imp 31667 89
all 31668
imp 31669 89
+ 4021 240
= 31671 398
* 2091 1
+ 31673 17
= 31674 398
imp 31675 204
imp 31672 31676
imp 31670 31677
all 31678
all 31679
= 239 873
imp 31681 89
all 31682
imp 31683 89
+ 3321 112
= 31685 393
* 750 1
+ 31687 17
= 31688 393
imp 31689 204
imp 31686 31690
imp 31684 31691
all 31692
all 31693
all 31694
= 247 857
= 250 857
imp 31697 204
imp 31696 31698
imp 245 31699
all 31700
all 31701
all 31702
all 31703
spec 259 240 7549
spec 31704 127 31705
spec 31695 17 31706
spec 31680 112 31707
spec 31666 1 31708
spec 31653 5 31709
mp 31642 31710 7549
mp 251 31711 7549
mp 248 31712 7549
mp 108 31638 31713
= 473 546
imp 31715 89
all 31716
imp 31717 89
= 31630 545
= 31632 545
imp 31720 2751
imp 31719 31721
imp 31718 31722
= 8145 2091
imp 31724 89
all 31725
imp 31726 89
+ 547 240
= 31728 389
+ 31660 127
= 31730 389
imp 31731 204
imp 31729 31732
imp 31727 31733
all 31734
= 2092 750
imp 31736 89
all 31737
imp 31738 89
+ 4021 545
= 31740 398
imp 31741 31676
imp 31739 31742
all 31743
all 31744
spec 31695 112 31706
spec 31745 17 31746
spec 31735 5 31747
spec 31723 1 31748
mp 245 31749 7549
mp 248 31750 7549
mp 251 31751 7549
mp 204 31714 31752
subst 17630 5 1 31753 17632
subst 12545 1 5 31754 12565
refl 25316
law 31756
subst 31634 5 1 31755 31757
= 1 31647
refl 250
law 31760
subst 31759 250 240 7549 31761
subst 17048 250 25316 31758 31762
subst 31631 240 25316 31763 7549
mp 31624 31629 31764
mp 12869 7549 31765
intro 31766
gen 31767
mp 31623 7549 31768
intro 31769
dne 31770
mp 37 7549 31771
intro 31772
gen 31773
mp 270 7549 31774
intro 31775
dne 31776
intro 31777
mp 283 7549 7549
intro 31779
intro 31780
mp 285 7549 31781
intro 31782
dne 31783
mp 283 31778 31784
intro 31785
mp 285 7549 25396
intro 31787
dne 31788
mp 278 31786 31789
intro 31790
mp 286 31791 7549
intro 31792
mp 271 7549 7549
intro 31794
intro 31795
mp 273 7549 31796
intro 31797
dne 31798
mp 271 31793 31799
intro 31800
mp 265 7549 7549
intro 31802
intro 31803
mp 273 7549 31804
intro 31805
dne 31806
mp 265 31801 31807
intro 31808
mp 274 31809 7549
intro 31810
intro 31811
gen 31812
gen 31813
gen 31814
gen 31815
mp 292 31621 31816
intro 31817
s 31630
+ 31819 1
= 31820 31630
imp 31821 89
all 31822
imp 31823 89
spec 181 247 7549
+ 31647 1
= 31826 31630
imp 31827 89
all 31828
imp 31829 89
= 31820 31647
imp 31831 89
all 31832
imp 31833 89
+ 13353 240
s 31835
+ 31836 1
* 546 17
+ 31838 127
= 31837 31839
imp 31840 89
all 31841
imp 31842 89
+ 31839 1
= 31844 5
imp 31845 89
all 31846
imp 31847 89
= 31837 5
imp 31849 89
all 31850
imp 31851 89
imp 31848 31852
imp 31843 31853
* 2091 127
+ 31855 545
s 31856
+ 31857 1
= 31858 17
imp 31859 89
all 31860
imp 31861 89
= 31858 5
imp 31863 89
all 31864
imp 31865 89
imp 108 31866
imp 31862 31867
all 31868
s 247
spec 125 31870 7549
spec 31869 250 31871
spec 31854 247 31872
+ 12994 241
+ 31874 1
= 31875 31647
imp 31876 89
all 31877
imp 31878 89
= 31820 31874
imp 31880 89
all 31881
imp 31882 89
+ 13353 546
= 31837 31884
imp 31885 89
all 31886
imp 31887 89
+ 31884 1
= 31889 5
imp 31890 89
all 31891
imp 31892 89
imp 31893 31852
imp 31888 31894
spec 31869 25352 31871
spec 31895 250 31896
+ 12994 238
+ 31898 1
= 31899 31874
imp 31900 89
all 31901
imp 31902 89
= 31820 31898
imp 31904 89
all 31905
imp 31906 89
+ 13353 241
= 31837 31908
imp 31909 89
all 31910
imp 31911 89
+ 31908 1
= 31913 5
imp 31914 89
all 31915
imp 31916 89
imp 31917 31852
imp 31912 31918
+ 246 261
spec 31869 31920 31871
spec 31919 25352 31921
= 31870 31920
= 31819 1
imp 31924 31852
spec 110 31870 7549
spec 31925 31920 31926
= 1 31898
addS 246 112
law 31929
refl 31920
law 31931
subst 31928 31920 31870 31930 31932
mp 31923 31927 31933
mp 31907 31922 31934
+ 12994 1
= 31936 12994
imp 31937 89
all 31938
imp 31939 89
+ 13353 1
= 31941 13353
imp 31942 89
all 31943
imp 31944 89
+ 13353 5
= 31913 31946
imp 31947 89
all 31948
imp 31949 89
imp 29830 31950
imp 31945 31951
+ 31855 1
= 31953 31855
imp 31954 89
all 31955
imp 31956 89
+ 31855 17
+ 31958 1
+ 31855 5
= 31959 31960
imp 31961 89
all 31962
imp 31963 89
imp 108 31964
imp 31957 31965
all 31966
+ 18732 1
= 31968 112
imp 31969 89
all 31970
imp 31971 89
+ 18732 17
+ 31973 1
= 31974 135
imp 31975 89
all 31976
imp 31977 89
imp 108 31978
imp 31972 31979
all 31980
all 31981
spec 144 246 7549
spec 31982 246 31983
spec 31967 261 31984
spec 31952 238 31985
spec 92 246 7549
mp 31940 31986 31987
mp 245 31988 7549
mp 31903 31935 31989
mp 31883 31897 31990
+ 2264 1
= 31992 31647
imp 31993 89
all 31994
imp 31995 89
= 31875 2264
imp 31997 89
all 31998
imp 31999 89
= 31889 31838
imp 32001 89
all 32002
imp 32003 89
+ 31838 1
= 32005 5
imp 32006 89
all 32007
imp 32008 89
imp 32009 31893
imp 32004 32010
+ 31855 2091
+ 32012 1
= 32013 17
imp 32014 89
all 32015
imp 32016 89
= 32013 5
imp 32018 89
all 32019
imp 32020 89
imp 108 32021
imp 32017 32022
all 32023
spec 125 25352 7549
spec 32024 249 32025
spec 32011 250 32026
* 241 168
+ 32028 1
= 32029 2264
imp 32030 89
all 32031
imp 32032 89
= 31875 32028
imp 32034 89
all 32035
imp 32036 89
* 546 261
= 31889 32038
imp 32039 89
all 32040
imp 32041 89
+ 32038 1
= 32043 5
imp 32044 89
all 32045
imp 32046 89
imp 32047 31893
imp 32042 32048
spec 32024 25348 32025
spec 32049 249 32050
= 25352 25348
= 31874 1
imp 32053 31893
spec 110 25352 7549
spec 32054 25348 32055
= 1 32028
mulS 238 5
law 32058
refl 25348
law 32060
subst 32057 25348 25352 32059 32061
mp 32052 32056 32062
mp 32037 32051 32063
= 32043 547
imp 32065 89
all 32066
imp 32067 89
imp 13182 32068
imp 13352 32069
* 2091 17
+ 32071 1
= 32072 4021
imp 32073 89
all 32074
imp 32075 89
imp 108 32076
imp 28966 32077
all 32078
* 750 17
+ 32080 1
= 32081 148
imp 32082 89
all 32083
imp 32084 89
imp 108 32085
imp 12396 32086
all 32087
all 32088
spec 157 238 7549
spec 32089 238 32090
spec 32079 6 32091
spec 32070 1 32092
mp 13348 32093 13386
mp 186 32094 7549
mp 32033 32064 32095
mp 32000 32027 32096
= 250 250
spec 31994 17 7549
mp 32098 32099 31761
intro 32100
mp 31996 32097 32101
mp 31879 31991 32102
mp 31834 31873 32103
= 250 247
= 31647 1
imp 32106 31848
spec 110 250 7549
spec 32107 247 32108
= 1 31630
refl 247
law 32111
subst 32110 247 240 7549 32112
subst 32106 240 247 32113 7549
mp 32105 32109 32114
mp 31830 32104 32115
mp 31824 31825 32116
intro 32117
imp 204 89
spec 236 1 7549
spec 235 5 32120
mp 32119 32121 7549
mp 186 32118 32122
intro 32123
dne 32124
intro 32125
intro 32126
intro 32127
gen 32128
gen 32129
gen 32130
gen 32131
gen 32132
gen 32133
mp 260 31818 32134
intro 32135
imp 12545 89
spec 209 5 22832
imp 2759 2751
spec 206 5 7549
spec 32139 1 32140
mp 200 32141 7549
mp 204 32138 32142
spec 25665 1 25666
subst 12545 1 5 7549 12565
mp 104 32144 32145
mp 108 7549 32146
intro 32147
mp 32137 32143 32148
intro 32149
gen 32150
gen 32151
mp 237 32136 32152
intro 32153
imp 117 89
= 221 220
* 112 193
= 220 32157
= 17 112
imp 32158 32159
imp 23512 32160
= 32157 221
= 112 5
imp 32162 32163
imp 20469 32164
all 32165
spec 226 5 7549
spec 32166 17 32167
spec 32161 1 32168
imp 25493 2818
spec 206 17 7549
spec 32170 5 32171
mp 32155 32172 7549
mp 2829 32169 32173
* 112 6
= 1 32175
refl 220
law 32177
subst 32176 220 221 7549 32178
mp 32156 32174 32179
subst 17630 5 17 32180 17632
mp 37 7549 32181
intro 32182
= 32157 220
imp 32184 12869
imp 132 32185
* 127 193
= 32187 221
= 127 5
imp 32188 32189
imp 19419 32190
all 32191
spec 226 17 7549
spec 32192 5 32193
spec 32186 1 32194
mp 117 32195 7549
mp 222 32196 7549
mp 37 7549 32197
intro 32198
mp 32155 32183 32199
intro 32200
dne 32201
intro 32202
gen 32203
gen 32204
gen 32205
mp 230 32154 32206
intro 32207
= 24756 0
= 127 128
= 1 21180
refl 21989
law 32212
subst 32211 21989 112 21993 32213
subst 32210 0 1 25074 32214
subst 9742 113 17 7549 32215
intro 32216
= 25354 0
= 21664 0
imp 32219 191
spec 218 64 7549
spec 32220 1 32221
+ 9955 5
= 32223 1
= 1 25502
mulS 1 5
law 32226
refl 24756
law 32228
subst 32225 24756 25354 32227 32229
subst 32224 24756 0 7549 32230
mp 32218 32222 32231
mp 191 32217 32232
intro 32233
+ 32175 24756
+ 32175 0
= 32235 32236
+ 1 25502
= 32238 23579
= 25502 0
imp 32239 32240
+ 1 25507
= 32242 13
= 25507 5
imp 32243 32244
all 32245
spec 46 24756 7549
spec 32246 0 32247
spec 32241 32175 32248
* 127 168
+ 32250 25502
= 32251 1
* 113 6
* 19234 168
= 32254 1
* 17 6
* 112 168
= 32257 1
+ 32250 0
= 1 32259
add0 32175
law 32261
refl 32236
law 32263
subst 32260 32236 32175 32262 32264
= 1 32250
refl 32175
law 32267
subst 32266 32175 32256 7549 32268
subst 32258 32175 32236 32265 32269
* 1 168
= 32254 32271
refl 32253
law 32273
subst 32272 113 17 7549 32274
subst 32255 32256 32236 32270 32275
+ 15239 112
+ 64 32277
+ 1 32278
= 1 32254
* 19429 21162
+ 5 127
* 32282 23526
= 32283 1
+ 1 64
+ 32285 32277
+ 23806 1
+ 5 21664
= 32287 32288
spec 22 64 20943
spec 32289 32277 32290
* 1 21162
* 112 21162
+ 32292 32293
* 5 23526
* 127 23526
+ 32295 32296
= 32297 1
+ 32285 32293
+ 23806 32296
= 32300 32287
= 32296 1
+ 112 15239
spec 21398 15239 21399
+ 21834 148
* 127 51
+ 32306 146
= 32307 1
+ 112 148
+ 127 146
= 32310 128
refl 32309
law 32312
subst 32311 148 15239 15250 32313
= 32307 24094
spec 53 112 7549
refl 32305
law 32317
subst 32315 21834 112 32316 32318
subst 32308 32309 32303 32314 32319
* 127 356
+ 32306 14664
= 32321 32322
spec 23876 51 23877
spec 32323 5 32324
subst 32302 32305 32303 32320 32325
subst 32302 32303 32277 32304 32326
refl 32299
law 32328
subst 32301 32293 32277 32327 32329
+ 1 32296
= 32297 32331
= 32295 1
+ 52 64
+ 20994 9955
+ 1 9955
= 32335 32336
refl 32334
law 32338
subst 32337 52 1 21056 32339
spec 21063 5 21064
subst 32333 32334 32285 32340 32341
refl 32294
law 32343
subst 32332 32292 32285 32342 32344
subst 32298 32299 32286 32330 32345
* 32282 1
+ 59 14664
= 32347 32348
spec 79 112 21074
spec 32349 21162 32350
subst 32284 32294 32286 32346 32351
subst 32284 32286 32279 32291 32352
* 19429 6
* 32282 168
= 32355 32347
refl 32354
law 32357
subst 32356 6 21162 23563 32358
spec 21398 1 21399
subst 32272 113 19429 32360 32274
subst 32255 32354 32281 32359 32361
subst 32255 32281 32279 32353 32362
subst 32280 32253 32279 32363 32274
+ 32277 32285
+ 13867 127
+ 32366 23806
= 32367 1
+ 64 112
+ 1 32369
+ 15239 32370
+ 9955 127
+ 5 32372
+ 13867 32373
= 32374 1
+ 15239 32369
+ 1 32376
+ 13867 32372
+ 5 32378
= 32379 8
+ 13867 21664
+ 9955 22984
= 32381 32382
spec 24000 64 24001
spec 32383 112 32384
refl 32377
law 32386
subst 32380 32376 32278 32385 32387
spec 24000 1 24001
spec 22986 32369 32389
subst 32375 32377 32279 32388 32390
+ 112 32285
+ 15239 32392
+ 127 23806
+ 13867 32394
= 32395 22984
= 32394 1
+ 112 64
+ 1 32398
+ 127 9955
+ 5 32400
= 32401 8
spec 21398 64 21399
refl 32399
law 32404
subst 32402 32398 32369 32403 32405
spec 21420 64 21421
subst 32397 32399 32370 32406 32407
refl 32393
law 32409
subst 32396 32392 32370 32408 32410
+ 32366 1
+ 13867 128
= 32412 32413
+ 14466 5
+ 32415 1
= 32416 23996
all 32417
spec 23 15239 7549
spec 32418 112 32419
spec 32414 32285 32420
subst 32368 32393 32371 32411 32421
subst 32368 32371 32279 32391 32422
+ 32277 24756
+ 32366 25502
= 32425 32412
= 25502 1
= 25502 59
subst 32428 6 21162 23563 32229
subst 32427 32292 32285 32342 32429
refl 32424
law 32431
subst 32426 24756 32285 32430 32432
= 32251 32238
= 32250 1
= 32250 14664
subst 32436 6 21162 23563 32268
subst 32435 32293 32277 32327 32437
refl 32235
law 32439
subst 32434 32175 32277 32438 32440
subst 32252 32424 32365 32433 32441
subst 32252 32365 32279 32423 32442
subst 32252 32279 32253 32364 32443
subst 32252 32253 32236 32276 32444
mp 32237 32249 32445
mp 32209 32234 32446
mp 12869 7549 32447
intro 32448
gen 32449
mp 116 7549 32450
intro 32451
dne 32452
intro 32453
intro 32454
gen 32455
gen 32456
gen 32457
mp 227 32208 32458
intro 32459
+ 5 193
= 32461 0
= 193 0
imp 32462 32463
imp 217 32464
all 32465
= 23579 0
= 0 0
imp 32467 32468
ind 217
refl 0
law 32471
intro 32472
mp 32469 32470 32473
= 9 0
nz 8
law 32476
= 806 1
+ 17 6
= 1 32479
addS 5 1
law 32481
refl 32461
law 32483
subst 32480 32461 9 32482 32484
subst 32478 32461 0 7549 32485
mp 32475 32477 32486
intro 32487
dne 32488
intro 32489
intro 32490
gen 32491
mp 32466 32474 32492
gen 32493
mp 219 32460 32494
intro 32495
spec 13195 1 13196
spec 22600 5 32497
spec 18553 1 18554
mp 108 32499 7549
mp 187 32500 7549
mp 186 32498 32501
mp 204 32502 7549
mp 19673 19674 32503
intro 32504
dne 32505
intro 32506
intro 32507
gen 32508
gen 32509
mp 215 32496 32510
intro 32511
mp 192 25071 7549
spec 2670 1 7549
+ 238 5
= 32515 1
= 1 133
refl 135
law 32518
subst 32517 135 17 7549 32519
subst 9813 17 135 32520 9944
= 32515 128
+ 51 19429
+ 112 193
+ 127 6
= 1 32525
= 32525 1
+ 112 356
+ 127 21162
= 32529 1
+ 51 113
+ 51 19234
= 32532 356
refl 32531
law 32534
subst 32533 113 19429 32360 32535
+ 127 356
+ 51 128
= 32537 32538
spec 21410 51 21411
spec 32539 1 32540
subst 32530 32531 32523 32536 32541
= 32525 128
refl 32524
law 32544
subst 32543 193 356 23593 32545
subst 32527 32528 32523 32542 32546
subst 32526 32524 32523 32547 32545
+ 21789 1
+ 21143 5
= 32550 1
+ 21143 1
= 32552 32538
spec 22999 112 23000
spec 32553 1 32554
subst 32551 32531 32523 32536 32555
= 32515 13
refl 372
law 32558
subst 32557 261 21789 22003 32559
subst 32516 32549 32523 32556 32560
subst 32516 32523 32524 32548 32561
subst 32522 193 5 24310 32562
subst 32516 135 17 32521 32563
mp 22595 32514 32564
intro 32565
mp 2672 7549 32566
intro 32567
gen 32568
mp 196 32513 32569
intro 32570
dne 32571
mp 22598 7549 32572
intro 32573
= 112 113
= 1 21989
refl 23549
law 32577
subst 32576 23549 17 23946 32578
subst 32575 0 1 25074 32579
subst 9853 25 5 7549 32580
mp 37 7549 32581
intro 32582
dne 32583
mp 22598 7549 32584
intro 32585
mp 192 32574 32586
intro 32587
dne 32588
mp 22598 7549 32589
intro 32590
gen 32591
mp 107 7549 32592
intro 32593
dne 32594
intro 32595
intro 32596
gen 32597
gen 32598
mp 211 32512 32599
intro 32600
imp 186 89
= 8 168
imp 32603 89
all 32604
imp 32605 89
imp 32602 32606
all 32607
imp 206 32608
all 32609
imp 97 89
imp 32611 25432
all 32612
ind 206
mp 97 7549 22606
intro 32615
dne 32616
intro 32617
gen 32618
mp 32613 32614 32619
= 25 261
imp 32621 89
all 32622
imp 32623 89
spec 175 1 7549
spec 174 17 32625
spec 32170 1 7549
= 239 6
imp 32628 89
all 32629
imp 32630 89
imp 2994 32631
spec 175 17 7549
spec 32632 1 32633
mp 121 32634 7549
subst 13192 193 5 24310 32635
mp 22598 7549 32636
intro 32637
mp 2759 32627 32638
mp 2751 32626 32639
subst 25489 193 5 24310 32640
mp 32624 7549 32641
intro 32642
gen 32643
mp 196 32513 32644
intro 32645
dne 32646
mp 32606 7549 32647
intro 32648
spec 97 6 7549
subst 25416 0 1 25074 32650
mp 32606 7549 32651
intro 32652
mp 192 32649 32653
intro 32654
dne 32655
intro 32656
gen 32657
intro 32658
gen 32659
mp 32610 32620 32660
mp 207 32601 32661
intro 32662
imp 32463 89
= 6 193
imp 32665 89
all 32666
imp 32667 89
imp 32664 32668
imp 198 32669
all 32670
imp 32468 89
= 0 193
imp 32673 89
all 32674
imp 32675 89
imp 32672 32676
ind 198
mp 32468 7549 32472
intro 32679
dne 32680
intro 32681
mp 32677 32678 32682
= 193 193
spec 32666 1 7549
refl 193
law 32686
mp 32684 32685 32687
intro 32688
intro 32689
intro 32690
gen 32691
mp 32671 32683 32692
mp 199 32663 32693
intro 32694
mp 186 32498 7549
spec 110 1 7549
spec 109 5 32697
subst 17630 5 1 7549 17632
mp 12545 32698 32699
mp 204 32696 32700
mp 19673 19674 32701
intro 32702
intro 32703
gen 32704
gen 32705
mp 190 32695 32706
intro 32707
nz 1
law 32709
= 32461 23547
+ 1 6
= 32712 23579
= 6 0
imp 32713 32714
+ 1 168
= 32716 13
= 168 5
imp 32717 32718
all 32719
spec 46 193 7549
spec 32720 0 32721
spec 32715 5 32722
= 32479 1
= 1 23549
refl 23547
law 32726
subst 32725 23547 5 23553 32727
subst 23525 5 23547 32728 7549
+ 17 21162
= 32730 1
+ 17 356
= 32732 23535
spec 21252 51 21253
spec 32733 1 32734
subst 32731 22458 23522 23533 32735
= 32479 25
subst 32737 193 356 23593 32484
subst 32724 22457 23522 32736 32738
subst 32724 23522 7 23568 32739
subst 32724 7 23547 32729 32740
mp 32711 32723 32741
mp 32463 32710 32742
mp 89 7549 32743
intro 32744
gen 32745
mp 179 7549 32746
intro 32747
dne 32748
intro 32749
gen 32750
mp 182 32708 32751
intro 32752
spec 25774 1 7549
= 26102 193
= 1 135
refl 25
law 32757
subst 32756 25 5 7549 32758
subst 17630 5 25 32759 17632
= 26102 1
+ 51 42
s 25
= 1 26103
= 26103 1
+ 42 51
+ 5 112
+ 32767 51
= 32768 1
+ 1 23526
spec 22459 17 22461
+ 1 23544
+ 5 21985
= 32773 8
refl 32772
law 32775
subst 32774 23544 23526 23941 32776
+ 32767 1
= 32778 21250
spec 22 17 20943
spec 32779 51 32780
subst 32769 32772 32770 32777 32781
subst 32769 32770 32762 32771 32782
s 42
= 1 32768
+ 42 0
s 32786
+ 32767 0
s 32788
= 32789 193
add0 42
law 32791
refl 32787
law 32793
subst 32790 32786 42 32792 32794
addS 42 0
law 32796
subst 32769 32787 32784 32795 32797
refl 32766
law 32799
subst 32785 32766 32784 32798 32800
= 26103 193
spec 19430 1 19431
refl 32763
law 32804
subst 32802 25 42 32803 32805
subst 32765 32784 32766 32801 32806
subst 32765 32766 32762 32783 32807
subst 32764 32763 32762 32808 32805
+ 21789 5
= 32810 1
+ 51 135
= 32812 356
refl 23535
law 32814
subst 32813 25 42 32803 32815
= 32549 32531
spec 22999 17 23000
spec 32817 1 32818
subst 32811 23535 32762 32816 32819
= 26102 13
refl 169
law 32822
subst 32821 168 23526 23956 32823
subst 32761 23534 32762 32820 32824
subst 32761 32762 32763 32809 32825
subst 32755 25 5 32760 32826
mp 170 32754 32827
intro 32828
mp 25776 7549 32829
intro 32830
gen 32831
mp 107 7549 32832
intro 32833
dne 32834
intro 32835
gen 32836
gen 32837
mp 176 32753 32838
intro 32839
spec 130 1 7549
+ 113 5
= 32842 18
= 21713 113
= 19234 112
imp 32844 32845
= 19103 8
= 19102 5
imp 32847 32848
all 32849
spec 40 113 7549
spec 32850 17 32851
spec 32846 5 32852
+ 19234 17
= 32854 1
+ 1 32767
+ 133 5
= 1 32857
= 32857 1
+ 17 127
+ 32860 5
= 32861 1
+ 5 19429
spec 32 112 21268
+ 17 19234
= 32865 25
refl 21250
law 32867
subst 32866 113 19429 32360 32868
+ 32860 1
+ 17 128
= 32870 32871
spec 20901 112 20902
spec 32872 1 32873
subst 32862 21250 32863 32869 32874
subst 32862 32863 32856 32864 32875
= 32857 13
spec 21398 5 21399
refl 159
law 32879
subst 32877 135 32767 32878 32880
subst 32859 32778 32856 32876 32881
subst 32858 159 32856 32882 32880
+ 19429 5
+ 32282 17
= 32885 1
+ 1 135
+ 5 133
= 32888 8
refl 32887
law 32890
subst 32889 135 32767 32878 32891
+ 32282 1
= 32893 21419
spec 22 112 20943
spec 32894 5 32895
subst 32886 32887 32856 32892 32896
= 32854 42
refl 32842
law 32899
subst 32898 113 19429 32360 32900
subst 32855 32884 32856 32897 32901
subst 32855 32856 159 32883 32902
subst 32855 159 18 7549 32903
mp 32843 32853 32904
mp 114 32841 32905
intro 32906
mp 132 7549 32907
intro 32908
gen 32909
mp 162 7549 32910
intro 32911
dne 32912
intro 32913
gen 32914
gen 32915
gen 32916
mp 167 32840 32917
intro 32918
* 240 112
+ 32920 1
= 32921 146
imp 32922 89
all 32923
imp 32924 89
* 545 127
+ 32926 1
= 32927 32920
imp 32928 89
all 32929
imp 32930 89
+ 15239 14664
+ 32920 32932
= 32933 146
spec 32929 32932 7549
+ 13867 64
+ 32926 32936
= 32937 3717
= 1 20791
refl 2910
law 32940
subst 32939 2910 127 7549 32941
subst 17064 127 2910 32942 17246
* 20791 5
+ 13867 32944
+ 32926 32945
* 20791 1
= 32946 32947
= 1 19234
refl 113
law 32950
subst 32949 113 17 7549 32951
subst 9813 17 113 32952 9944
= 32946 1
+ 15239 14466
+ 12675 32955
+ 64 32956
* 2910 113
* 20791 19234
= 1 32959
= 32959 1
+ 5 240
* 32962 19429
+ 17 545
* 32964 32282
= 32965 1
+ 64 15239
+ 12675 14466
+ 32967 32968
+ 9955 13867
+ 3624 15937
+ 32970 32971
= 32972 1
+ 15239 32968
+ 64 32974
+ 13867 32971
+ 9955 32976
= 32977 21664
+ 13867 20871
+ 3624 22984
= 32979 32980
spec 24000 12675 24001
spec 32981 14466 32982
refl 32975
law 32984
subst 32978 32974 32956 32983 32985
+ 32970 1
= 32987 32382
spec 21780 15239 21781
spec 32988 32968 32989
subst 32973 32975 32957 32986 32990
* 5 19429
* 240 19429
+ 32992 32993
* 17 32282
* 545 32282
+ 32995 32996
= 32997 1
+ 32967 32993
+ 32970 32996
= 33000 32987
= 32996 1
+ 21159 32920
+ 21478 32926
= 33004 1
+ 12675 32920
+ 3624 32926
= 33007 20871
spec 21485 112 21486
refl 33006
law 33010
subst 33008 32920 14466 33009 33011
+ 1 32926
= 33004 33013
refl 33003
law 33015
subst 33014 21159 12675 21487 33016
subst 33005 33006 32968 33012 33017
* 545 8
+ 21478 21484
= 33019 33020
* 389 8
+ 15352 24130
= 33022 33023
all 33024
spec 74 240 7549
spec 33025 1 33026
spec 33021 112 33027
subst 33002 33003 32968 33018 33028
refl 32999
law 33030
subst 33001 32993 32968 33029 33031
+ 1 32996
= 32997 33033
= 32995 1
+ 59 15239
+ 69 13867
= 33037 23828
refl 33036
law 33039
subst 33038 59 64 10101 33040
spec 21011 1 21012
spec 72 112 33042
subst 33035 33036 32967 33041 33043
refl 32994
law 33045
subst 33034 32992 32967 33044 33046
subst 32998 32999 32969 33032 33047
* 32964 1
+ 70 21484
= 33049 33050
* 135 1
+ 2725 59
= 33052 33053
all 33054
spec 80 5 7549
spec 33055 240 33056
spec 33051 19429 33057
subst 32966 32994 32969 33048 33058
subst 32966 32969 32957 32991 33059
* 32962 113
* 32964 19234
= 33062 33049
refl 33061
law 33064
subst 33063 113 19429 32360 33065
* 1 19234
= 32959 33067
spec 21105 5 21106
refl 32958
law 33070
subst 33068 2910 32962 33069 33071
subst 32961 33061 32963 33066 33072
subst 32961 32963 32957 33060 33073
subst 32960 32958 32957 33074 33071
+ 12675 15239
+ 64 33076
+ 14466 33077
+ 3624 13867
+ 9955 33079
+ 15937 33080
= 33081 1
+ 14466 33076
+ 64 33083
+ 15937 33079
+ 9955 33085
= 33086 21664
= 33085 1
+ 14466 15239
+ 12675 33089
+ 15937 13867
+ 3624 33091
= 33092 20871
+ 15937 1
+ 1 15937
= 33094 33095
spec 15 14466 7549
spec 33096 15239 33097
refl 33090
law 33099
subst 33093 33089 32955 33098 33100
+ 15937 20871
+ 3624 33094
= 33102 33103
* 240 389
+ 33105 8
+ 33105 1
+ 5 33107
= 33106 33108
all 33109
spec 34 14466 7549
spec 33110 12675 33111
spec 33104 15239 33112
subst 33088 33090 32956 33101 33113
refl 33084
law 33115
subst 33087 33083 32956 33114 33116
+ 15937 21664
+ 9955 33094
= 33118 33119
spec 33110 64 33111
spec 33120 33076 33121
subst 33082 33084 32957 33117 33122
* 2910 1
+ 15239 33124
+ 14466 33125
+ 15937 32945
= 33127 33094
= 32945 1
+ 64 12675
+ 15239 33130
+ 9955 3624
+ 13867 33132
= 33133 1
+ 15239 12675
+ 64 33135
+ 13867 3624
+ 9955 33137
= 33138 21664
spec 23829 12675 23830
refl 33136
law 33141
subst 33139 33135 33076 33140 33142
spec 32383 12675 32384
subst 33134 33136 33077 33143 33144
= 32945 22984
= 32944 1
* 32962 1
* 32964 5
= 33149 1
+ 59 21159
+ 69 21478
= 33152 1
+ 64 21159
+ 9955 21478
= 33155 21664
refl 33154
law 33157
subst 33156 21159 12675 21487 33158
= 33152 21491
refl 33151
law 33161
subst 33160 59 64 10101 33162
subst 33153 33154 33130 33159 33163
spec 33051 1 33057
subst 33150 33151 33130 33164 33165
= 32944 64
refl 33124
law 33168
subst 33167 2910 32962 33069 33169
subst 33147 33148 33130 33166 33170
refl 33125
law 33172
subst 33146 33124 33130 33171 33173
subst 33129 33131 33077 33145 33174
refl 33126
law 33176
subst 33128 33125 33077 33175 33177
+ 1 32945
= 32946 33179
+ 32920 33125
refl 33181
law 33182
subst 33180 32920 14466 33009 33183
subst 32954 33126 33078 33178 33184
subst 32954 33078 32957 33123 33185
subst 32954 32957 32958 33075 33186
subst 32948 113 17 32953 33187
subst 32938 2910 127 32943 33188
mp 32934 32935 33189
intro 33190
mp 32931 7549 33191
intro 33192
gen 33193
mp 116 7549 33194
intro 33195
dne 33196
mp 32925 7549 33197
intro 33198
gen 33199
mp 131 7549 33200
intro 33201
dne 33202
intro 33203
intro 33204
gen 33205
gen 33206
gen 33207
gen 33208
mp 158 32919 33209
intro 33210
+ 3278 1
= 33212 133
imp 33213 89
all 33214
imp 33215 89
+ 26088 1
= 33217 3278
imp 33218 89
all 33219
imp 33220 89
+ 3278 8
= 33222 133
spec 33219 8 7549
+ 26088 18
= 33225 19429
+ 20791 1
= 33225 33227
= 33225 1
+ 112 240
+ 5 33230
+ 1 33231
+ 2910 113
+ 20791 19234
= 1 33234
= 33234 1
+ 32962 19429
+ 32964 32282
= 33238 1
+ 1 33230
+ 5 33240
spec 32 33230 21268
+ 240 19429
+ 5 33243
+ 545 32282
+ 17 33245
= 33246 25
= 33245 1
+ 1 3278
+ 5 26088
= 33250 8
spec 21105 112 21106
refl 33249
law 33253
subst 33251 3278 33230 33252 33254
+ 545 8
+ 5 2098
= 33256 33257
+ 389 8
+ 5 3402
= 33259 33260
all 33261
spec 34 240 7549
spec 33262 1 33263
spec 33258 112 33264
subst 33248 33249 33240 33255 33265
refl 33244
law 33267
subst 33247 33243 33240 33266 33268
+ 32964 1
+ 17 2098
= 33270 33271
spec 20901 240 20902
spec 33272 19429 33273
subst 33239 33244 33241 33269 33274
subst 33239 33241 33232 33242 33275
+ 32962 113
+ 32964 19234
= 33278 33270
refl 33277
law 33280
subst 33279 113 19429 32360 33281
+ 1 19234
= 33234 33283
refl 33233
law 33285
subst 33284 2910 32962 33069 33286
subst 33236 33277 33237 33282 33287
subst 33236 33237 33232 33276 33288
subst 33235 33233 33232 33289 33286
+ 33230 13
+ 127 545
+ 33292 20952
= 33293 1
+ 1 32962
+ 112 33295
+ 5 32964
+ 127 33297
= 33298 1
+ 112 32962
+ 1 33300
+ 127 32964
+ 5 33302
= 33303 8
+ 127 25
= 33305 32871
spec 21410 5 21411
spec 33306 240 33307
refl 33301
law 33309
subst 33304 33300 33231 33308 33310
spec 21420 32962 21421
subst 33299 33301 33232 33311 33312
+ 240 13
+ 112 33314
+ 545 20952
+ 127 33316
= 33317 128
= 33316 1
+ 1 2910
+ 5 20791
= 33321 8
refl 33320
law 33323
subst 33322 2910 32962 33069 33324
spec 33258 5 33264
subst 33319 33320 33295 33325 33326
refl 33315
law 33328
subst 33318 33314 33295 33327 33329
+ 33292 1
+ 127 2098
= 33331 33332
+ 2910 1
= 33334 21407
all 33335
spec 23 112 7549
spec 33336 240 33337
spec 33333 13 33338
subst 33294 33315 33296 33330 33339
subst 33294 33296 33232 33313 33340
+ 33230 8
+ 33292 18
= 33343 33331
refl 33342
law 33345
subst 33344 8 13 21210 33346
+ 1 18
= 33225 33348
refl 33222
law 33350
subst 33349 3278 33230 33252 33351
subst 33229 33342 33291 33347 33352
subst 33229 33291 33232 33341 33353
subst 33229 33232 33233 33290 33354
subst 33228 113 17 32953 33355
subst 33226 2910 127 32943 33356
mp 33223 33224 33357
intro 33358
mp 33221 7549 33359
intro 33360
gen 33361
mp 116 7549 33362
intro 33363
dne 33364
mp 33216 7549 33365
intro 33366
gen 33367
mp 131 7549 33368
intro 33369
dne 33370
intro 33371
intro 33372
gen 33373
gen 33374
gen 33375
gen 33376
mp 145 33211 33377
intro 33378
= 21418 17
spec 25688 8 7549
+ 240 18
= 33382 1
= 33382 13
= 1 19102
subst 33385 19234 112 7549 19241
subst 9645 112 19234 33386 9808
+ 1 32282
+ 19102 5
= 1 33389
= 33389 1
+ 19426 5
= 33392 1
+ 5 17223
spec 32 127 21268
+ 17 2910
= 33396 25
spec 21175 1 21176
refl 21419
law 33399
subst 33397 128 17223 33398 33400
+ 19426 1
+ 17 880
= 33402 33403
spec 20901 127 20902
spec 33404 1 33405
subst 33393 21419 33394 33401 33406
subst 33393 33394 33388 33395 33407
= 33389 13
spec 21175 5 21176
refl 21713
law 33411
subst 33409 19234 32282 33410 33412
subst 33391 32893 33388 33408 33413
subst 33390 21713 33388 33414 33412
+ 127 13
+ 240 20952
= 33417 1
+ 5 19102
= 33419 8
refl 33283
law 33421
subst 33420 19234 32282 33410 33422
all 33258
spec 34 127 7549
spec 33424 1 33425
spec 21409 5 33426
subst 33418 33283 33388 33423 33427
= 33382 880
refl 21418
law 33430
subst 33429 8 13 21210 33431
subst 33383 33416 33388 33428 33432
subst 33383 33388 21713 33415 33433
subst 33384 19234 112 33387 33434
subst 33383 113 17 32953 33435
mp 33380 33381 33436
intro 33437
mp 25690 7549 33438
intro 33439
gen 33440
mp 116 7549 33441
intro 33442
dne 33443
mp 20469 7549 33444
intro 33445
gen 33446
mp 116 7549 33447
intro 33448
dne 33449
intro 33450
intro 33451
gen 33452
gen 33453
gen 33454
mp 126 33379 33455
intro 33456
= 23547 1
spec 106 0 7549
= 23549 1
subst 33460 5 1 7549 23553
mp 33458 33459 33461
intro 33462
intro 33463
gen 33464
gen 33465
mp 111 33457 33466
intro 33467
= 23574 193
spec 100 51 7549
= 1 6
subst 33471 193 356 23593 32687
subst 23578 356 193 33472 23576
mp 33469 33470 33473
intro 33474
gen 33475
mp 103 33468 33476
intro 33477
spec 95 1 7549
spec 3 1 7549
mp 3 33479 33480
intro 33481
gen 33482
mp 98 33478 33483
intro 33484
= 23579 1
spec 90 0 7549
mp 33486 33487 23583
intro 33488
gen 33489
mp 93 33485 33490
intro 33491
* 69 193
* 17 221
= 33493 33494
imp 84 33495
all 33496
* 59 0
* 5 26739
= 33498 33499
ind 84
* 69 0
= 33502 1
* 5 0
* 17 0
= 33505 70
= 1 33504
mul0 1
law 33508
refl 26739
law 33510
subst 33507 26739 0 33509 33511
refl 33504
law 33513
subst 33506 0 26739 33512 33514
= 1 33505
mul0 5
law 33517
subst 33516 33504 0 33518 33514
subst 13720 33504 33499 33515 33519
mul0 59
law 33521
subst 33503 0 33499 33520 33522
mp 33500 33501 33523
* 766 6
= 33525 1
+ 82 69
+ 767 766
= 33528 1
+ 83 69
+ 24235 766
= 33531 1
+ 59 5
* 17 33533
+ 69 17
* 112 33535
= 33536 2725
= 1 32256
mulS 5 1
law 33539
refl 221
law 33541
subst 33538 221 33533 33540 33542
refl 33534
law 33544
subst 33537 33533 221 33543 33545
= 1 33536
+ 69 1
* 112 33548
+ 24235 2725
= 33549 33550
spec 21847 59 21848
spec 33551 5 33552
subst 33547 33534 33530 33553 33545
subst 33532 33534 33494 33546 33554
= 33528 23334
refl 33527
law 33557
subst 33556 82 83 7549 33558
subst 33529 33530 33494 33555 33559
mulS 69 1
law 33561
subst 33526 33527 33494 33560 33562
intro 33563
gen 33564
mp 33497 33524 33565
gen 33566
gen 33567
mp 87 33492 33568
intro 33569
* 28691 5
= 33571 1
* 5 28691
= 33573 1
+ 10067 64
+ 15239 9955
= 33576 1
+ 70 64
+ 148 9955
+ 148 1
= 33579 33580
spec 66 1 7549
spec 65 5 33582
refl 33578
law 33584
subst 33581 64 59 33583 33585
= 33576 32336
spec 65 17 33582
refl 33575
law 33589
subst 33587 10067 70 33588 33590
subst 33577 33578 77 33586 33591
* 5 113
+ 15239 59
= 33593 33594
spec 73 17 21048
spec 33595 5 33596
subst 33574 33575 77 33592 33597
* 28691 1
* 1 28691
= 33599 33600
spec 66 18 7549
spec 33601 1 33602
subst 33572 28810 77 33598 33603
gen 33604
gen 33605
gen 33606
mp 81 33570 33607
intro 33608
* 17 32461
+ 69 220
= 33610 33611
imp 72 33612
all 33613
* 5 23579
+ 59 33504
= 33615 33616
ind 72
* 17 23547
= 33619 1
= 69 1
+ 59 0
+ 69 0
= 33623 33548
refl 33622
law 33625
subst 33624 0 33504 33519 33626
= 1 33623
add0 59
law 33629
subst 33628 33622 59 33630 33626
subst 33621 33622 33616 33627 33631
= 33619 70
refl 33615
law 33634
subst 33633 23579 1 23583 33635
subst 33620 59 33616 33632 33636
mp 33617 33618 33637
* 112 32479
= 33639 1
* 17 9
* 112 806
= 33642 1
+ 68 17
* 112 18
+ 33645 112
= 33646 1
+ 71 17
+ 766 148
+ 33649 112
= 33650 1
+ 70 17
+ 69 33652
+ 148 112
+ 766 33654
+ 766 1
= 33655 33656
mulS 17 1
law 33658
subst 32176 220 33652 33659 32178
refl 33653
law 33661
subst 33657 33652 220 33660 33662
+ 33649 1
+ 766 33580
= 33664 33665
+ 2652 5
+ 33667 1
+ 2652 8
= 33668 33669
all 33670
spec 23 69 7549
spec 33671 70 33672
spec 33666 17 33673
subst 33651 33653 33611 33663 33674
= 33646 19429
refl 33644
law 33677
subst 33676 68 71 7549 33678
subst 33647 33648 33611 33675 33679
mulS 17 8
law 33681
subst 33643 33644 33611 33680 33682
= 33639 2725
refl 33610
law 33685
subst 33684 32461 9 32482 33686
subst 33640 33641 33611 33683 33687
intro 33688
gen 33689
mp 33614 33638 33690
gen 33691
gen 33692
mp 75 33609 33693
intro 33694
= 221 25095
imp 65 33696
all 33697
= 26739 48
ind 65
= 33504 1
* 0 5
= 1 33702
spec 49 1 7549
refl 48
law 33705
subst 33703 48 0 33704 33706
subst 33701 0 48 33707 33509
mp 33699 33700 33708
= 32256 1
= 33535 1
+ 64 5
= 1 18569
spec 62 1 7549
spec 61 5 33714
refl 25095
law 33716
subst 33713 25095 33712 33715 33717
= 33535 42
refl 33533
law 33720
subst 33719 59 64 7549 33721
subst 33711 33712 25095 33718 33722
subst 33710 33533 25095 33723 33540
intro 33724
gen 33725
mp 33698 33709 33726
gen 33727
mp 67 33695 33728
intro 33729
* 6 193
+ 221 193
= 33731 33732
imp 61 33733
all 33734
+ 26739 0
= 25236 33736
ind 61
= 25240 1
+ 33504 0
= 1 33740
add0 26739
law 33742
refl 33736
law 33744
subst 33741 33736 26739 33743 33745
subst 13720 26739 33736 33746 33512
subst 33739 0 33736 33747 25244
mp 33737 33738 33748
* 168 6
= 33750 1
+ 450 168
= 33752 1
+ 60 6
+ 69 5
+ 33755 168
= 33756 1
+ 60 5
s 33758
+ 33755 17
s 33760
= 33761 1
+ 33533 1
s 33763
+ 33535 5
s 33765
= 33766 1
+ 33533 193
+ 33535 6
= 33769 32712
refl 33768
law 33771
subst 33770 33533 221 33543 33772
= 1 33769
addS 33533 1
law 33775
subst 33774 33768 33764 33776 33772
subst 33767 33768 33732 33773 33777
= 33761 193
+ 33755 1
+ 33548 5
= 33780 33781
+ 2893 1
+ 33656 5
= 33783 33784
all 33785
spec 29 59 7549
spec 33786 1 33787
spec 33782 5 33788
refl 33759
law 33790
subst 33779 33758 33763 33789 33791
subst 33762 33764 33732 33778 33792
addS 60 5
law 33794
subst 33757 33759 33732 33793 33795
= 33752 32716
subst 33797 58 60 7549 25367
subst 33753 33754 33732 33796 33798
mulS 6 1
law 33800
subst 33751 25365 33732 33799 33801
intro 33802
gen 33803
mp 33735 33749 33804
gen 33805
mp 63 33730 33806
intro 33807
* 51 193
= 33809 193
imp 56 33810
all 33811
* 51 0
= 33813 0
ind 56
mul0 51
law 33816
mp 33814 33815 33817
* 51 6
= 33819 1
+ 55 51
+ 357 51
= 33822 1
+ 55 0
s 33824
+ 357 0
s 33826
= 33827 1
s 55
= 358 193
refl 33829
law 33831
subst 33830 55 1 7549 33832
= 33827 193
add0 55
law 33835
refl 33825
law 33837
subst 33834 33824 55 33836 33838
subst 33828 33829 193 33833 33839
addS 55 0
law 33841
subst 33823 33825 193 33840 33842
mulS 51 1
law 33844
subst 33820 33821 193 33843 33845
intro 33846
gen 33847
mp 33812 33818 33848
mp 57 33808 33849
intro 33850
= 20994 1
+ 26739 1
+ 33504 5
= 33854 1
= 33854 13
refl 33853
law 33857
subst 33856 26739 0 33509 33858
subst 33855 2 1 33480 33859
mulS 1 0
law 33861
subst 33852 33853 1 33860 33862
gen 33863
mp 54 33851 33864
intro 33865
* 0 193
= 33867 0
imp 49 33868
all 33869
* 0 0
= 33871 0
ind 49
mul0 0
law 33874
mp 33872 33873 33875
* 0 6
= 33877 1
+ 48 0
+ 33702 0
= 33880 1
add0 48
law 33882
subst 33881 48 0 7549 33883
mulS 0 1
law 33885
subst 33878 33879 0 33884 33886
intro 33887
gen 33888
mp 33870 33876 33889
mp 50 33866 33890
intro 33891
= 113 25
imp 33893 12869
= 128 8
imp 33895 32189
all 33896
spec 40 17 7549
spec 33897 5 33898
spec 33894 1 33899
= 135 1
= 32767 1
spec 14 5 23575
subst 33902 13 8 33903 7549
subst 33901 42 8 33904 32803
mp 36 33900 33905
intro 33906
gen 33907
gen 33908
gen 33909
mp 47 33892 33910
intro 33911
+ 17 193
= 33913 32461
imp 33914 37
imp 38 33915
all 33916
= 23547 23579
imp 33918 104
ind 38
subst 33460 23579 1 23583 7549
subst 12544 23547 1 33921 32728
intro 33922
mp 33919 33920 33923
= 32763 9
inj 25 8
law 33926
+ 112 6
= 33928 1
subst 33929 32461 9 32482 7549
= 1 33928
addS 17 1
law 33932
refl 33913
law 33934
subst 33931 33913 32763 33933 33935
subst 32765 33913 9 33930 33936
mp 33925 33927 33937
mp 36 7549 33938
intro 33939
intro 33940
gen 33941
mp 33917 33924 33942
gen 33943
gen 33944
mp 41 33912 33945
intro 33946
+ 112 18
= 33948 1
+ 28691 5
= 33950 1
+ 20952 1
+ 17 112
+ 33953 1
= 33954 21691
spec 20901 17 20902
spec 33955 1 33956
= 33950 13
spec 19430 5 19431
refl 19
law 33960
subst 33958 18 20952 33959 33961
subst 33951 33952 31 33957 33962
= 1 33950
+ 28691 1
= 33965 21690
spec 21715 5 21716
spec 33966 1 33967
subst 33964 19 20 33968 33961
subst 33949 19 31 33963 33969
gen 33970
gen 33971
gen 33972
mp 35 33947 33973
intro 33974
+ 17 13
+ 135 17
= 1 33977
spec 21715 1 21716
spec 20900 5 33979
refl 26
law 33981
subst 33978 26 33976 33980 33982
= 33948 113
refl 20
law 33985
subst 33984 8 13 21210 33986
subst 33949 33976 26 33983 33987
subst 33951 20 26 33988 33968
gen 33989
gen 33990
gen 33991
mp 30 33975 33992
intro 33993
+ 18 193
+ 17 32461
= 33995 33996
imp 21 33997
all 33998
+ 8 0
+ 5 23579
= 34000 34001
ind 21
+ 18 0
= 34004 1
= 18 25
= 1 23547
refl 23579
law 34008
subst 34007 23579 1 23583 34009
refl 8
law 34011
subst 34006 1 23579 34010 34012
add0 8
law 34014
subst 34005 8 34001 34013 34015
mp 34002 34003 34016
+ 28691 6
= 34018 1
s 19
s 33950
= 34021 1
s 20
s 33948
= 34024 1
+ 17 9
+ 112 806
= 34027 113
refl 34026
law 34029
subst 34028 9 32461 32485 34030
= 1 34027
addS 17 8
law 34033
subst 34032 34026 34023 34034 34030
subst 34025 34026 33996 34031 34035
= 34021 193
refl 34020
law 34038
subst 34037 19 20 7549 34039
subst 34022 34023 33996 34036 34040
addS 18 1
law 34042
subst 34019 34020 33996 34041 34043
intro 34044
gen 34045
mp 33999 34017 34046
gen 34047
gen 34048
mp 24 33994 34049
intro 34050
= 32461 23517
imp 14 34052
all 34053
= 23579 2
ind 14
+ 0 5
= 1 34057
refl 2
law 34059
subst 34058 2 1 33480 34060
subst 33458 1 2 34061 23583
mp 34055 34056 34062
s 13
= 1 23520
spec 11 1 7549
spec 10 5 34066
subst 34065 23517 34064 34067 23595
= 806 193
refl 9
law 34070
subst 34069 8 13 7549 34071
subst 32478 34064 23517 34068 34072
subst 32724 9 23517 34073 32482
intro 34074
gen 34075
mp 34054 34063 34076
gen 34077
mp 16 34051 34078
intro 34079
+ 6 193
s 32461
= 34081 34082
imp 10 34083
all 34084
+ 193 0
= 34086 23580
ind 10
+ 6 0
= 34089 1
subst 32665 1 23579 34010 32687
add0 193
law 34092
subst 34090 193 23580 34091 34093
mp 34087 34088 34094
+ 168 6
= 34096 1
s 7
s 23523
= 34099 1
s 9
s 806
= 34102 193
refl 34101
law 34104
subst 34103 9 32461 32485 34105
= 34099 193
refl 34098
law 34108
subst 34107 7 9 7549 34109
subst 34100 34101 34082 34106 34110
addS 6 1
law 34112
subst 34097 34098 34082 34111 34113
intro 34114
gen 34115
mp 34085 34095 34116
gen 34117
mp 12 34080 34118
intro 34119
+ 0 193
= 34121 193
imp 3 34122
all 34123
+ 0 0
= 34125 0
ind 3
add0 0
law 34128
mp 34126 34127 34129
+ 0 6
= 34131 1
s 2
s 34057
= 34134 193
refl 34133
law 34136
subst 34135 2 1 7549 34137
addS 0 1
law 34139
subst 34132 34133 193 34138 34140
intro 34141
gen 34142
mp 34124 34130 34143
mp 4 34120 34144"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n4 + n5) = n2) → ((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = n4) → False)) → False) → (n6 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n2) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n6) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ (n12 + n4)) + n15) = n2) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((((((∀ n20 : Nat, (((n12 + n20) = n2) → False)) → False) → ((n12 + n15) = n2)) → ((((∀ n20 : Nat, (((n2 + n20) = n12) → False)) → False) → (n15 = 0)) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n2) + n20) = n12) → False)) → False) → (n16 = 0)) → ((((∀ n20 : Nat, (((n12 + n20) = n2) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n12 + n20) = n2) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n2) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n2) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n2) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n12) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n12) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n12) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n16) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = n4) → False)) → False) → (n17 = 0)) → ((((∀ n20 : Nat, (((n4 + n20) = n15) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n4 + n20) = n15) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n15) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n4) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n4) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n4) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n17) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n4) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n4) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n12) * n1))) + n19)) → False)) → False) → False)) → False) → ((n14 = (((n16 * n17) * n18) * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n15 : Nat, ((((Nat.succ (n12 + n4)) + n15) = n2) → False)) → False) → False) → (n14 = 0)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = n12) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n12 + n17) = n5) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n12 + n17) = n5) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n5) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n5) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n12) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n12) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n12) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n14 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n8 = ((n6 * n7) * n9))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n4 + n5) = n2) → ((((∃ n10 : Nat, (((Nat.succ n2) + n10) = n4)) → (n6 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n2)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n2) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n6) = n11))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n7)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((((∃ n15 : Nat, (((Nat.succ (n12 + n4)) + n15) = n2)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((((∃ n20 : Nat, ((n12 + n20) = n2)) → ((n12 + n15) = n2)) ∧ ((∃ n20 : Nat, ((n2 + n20) = n12)) → (n15 = 0))) ∧ ((((∃ n20 : Nat, (((Nat.succ n2) + n20) = n12)) → (n16 = 0)) ∧ ((∃ n20 : Nat, ((n12 + n20) = n2)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n12 + n20) = n2) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n2)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n2) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n2) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n12)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n12) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n12) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n16) = n21))))))))))) ∧ ((((∃ n20 : Nat, (((Nat.succ n15) + n20) = n4)) → (n17 = 0)) ∧ ((∃ n20 : Nat, ((n4 + n20) = n15)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n4 + n20) = n15) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n15)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n4)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n4) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n4) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n17) = n21))))))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n4)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n4) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n4) * n21))) + n18)))))))) ∧ (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n12) * n1))) + n19)))) ∧ (n14 = (((n16 * n17) * n18) * n19))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ (n12 + n4)) + n15) = n2)) → False) → (n14 = 0))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)))) ∧ ((((∃ n17 : Nat, (((Nat.succ n5) + n17) = n12)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n12 + n17) = n5)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n12 + n17) = n5) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n5)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n5) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n12)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n12) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n12) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n14 = (n15 * n16)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) → (n8 = ((n6 * n7) * n9))))))))))))))))) :=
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
