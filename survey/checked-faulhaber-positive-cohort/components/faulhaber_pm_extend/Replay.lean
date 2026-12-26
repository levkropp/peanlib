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
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n5
s 22
+ 23 2
v n6
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n7
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n3
s 51
v n4
* 52 53
s 54
= 50 55
imp 56 8
all 57
imp 58 8
* 2 55
+ 60 12
= 22 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 59 66
imp 67 8
+ 52 2
v n12
s 70
s 71
* 72 4
s 73
= 69 74
imp 75 8
all 76
imp 77 8
* 2 74
+ 79 51
= 12 80
imp 81 8
all 82
imp 83 8
imp 84 8
imp 78 85
imp 86 8
v n13
s 88
= 43 89
imp 90 8
all 91
imp 92 8
v n8
+ 51 94
s 95
+ 96 2
v n17
= 97 98
imp 99 8
all 100
imp 101 8
+ 94 2
v n22
= 103 104
imp 105 8
all 106
imp 107 8
+ 44 53
v n21
= 109 110
imp 108 111
+ 104 2
= 113 94
imp 114 8
all 115
imp 116 8
= 53 0
imp 117 118
imp 119 8
imp 112 120
imp 121 8
s 104
+ 123 2
= 124 94
imp 125 8
all 126
imp 127 8
= 51 0
imp 128 129
v n11
+ 131 51
v n25
= 132 133
s 1
+ 135 2
= 136 6
imp 137 8
all 138
imp 139 8
+ 13 1
= 12 141
imp 142 8
all 143
imp 144 8
imp 145 8
imp 140 146
imp 147 8
v n30
= 50 149
imp 150 8
all 151
imp 152 8
* 49 51
s 154
= 43 155
imp 156 8
all 157
imp 158 8
* 2 155
+ 160 4
= 53 161
imp 162 8
all 163
imp 164 8
imp 165 8
imp 159 166
imp 167 8
* 49 4
s 169
+ 170 2
s 49
* 172 51
s 173
= 171 174
imp 175 8
all 176
imp 177 8
* 2 174
+ 179 169
= 53 180
imp 181 8
all 182
imp 183 8
imp 184 8
imp 178 185
imp 186 8
imp 168 187
imp 153 188
all 189
all 190
v n28
s 192
* 193 4
s 194
= 24 195
imp 196 8
all 197
imp 198 8
* 2 195
+ 200 22
= 12 201
imp 202 8
all 203
imp 204 8
imp 205 8
imp 199 206
imp 207 8
imp 208 8
imp 191 209
imp 210 8
imp 211 8
imp 148 212
imp 213 8
imp 214 8
all 215
imp 216 8
imp 217 8
all 218
imp 219 8
v n16
= 50 221
imp 222 8
all 223
imp 224 8
imp 225 188
all 226
all 227
s 53
+ 229 2
v n14
s 231
* 232 4
s 233
= 230 234
imp 235 8
all 236
imp 237 8
* 2 234
+ 239 53
= 12 240
imp 241 8
all 242
imp 243 8
imp 244 8
imp 238 245
imp 246 8
imp 247 8
imp 228 248
imp 249 8
imp 250 8
imp 148 251
imp 252 8
imp 253 8
all 254
imp 255 8
imp 256 8
all 257
imp 258 8
= 50 94
imp 260 8
all 261
imp 262 8
imp 263 188
all 264
all 265
= 69 28
imp 267 8
all 268
imp 269 8
+ 33 51
= 12 271
imp 272 8
all 273
imp 274 8
imp 275 8
imp 270 276
imp 277 8
imp 278 8
imp 266 279
imp 280 8
imp 281 8
imp 148 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 287 8
all 288
imp 289 8
* 4 2
* 291 44
= 292 12
imp 293 8
imp 290 294
imp 295 8
imp 296 8
imp 259 297
imp 298 8
imp 299 8
imp 220 300
imp 301 8
imp 302 8
imp 134 303
imp 304 8
imp 305 8
all 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
all 312
imp 313 8
imp 314 8
all 315
imp 316 8
imp 108 317
imp 318 8
imp 130 319
imp 320 8
= 24 88
imp 322 8
all 323
imp 324 8
= 12 0
imp 325 326
+ 88 2
= 328 22
imp 329 8
all 330
imp 331 8
+ 221 51
= 333 94
= 50 88
imp 335 8
all 336
imp 337 8
imp 338 188
all 339
all 340
s 131
* 342 4
s 343
= 24 344
imp 345 8
all 346
imp 347 8
* 2 344
+ 349 22
= 12 350
imp 351 8
all 352
imp 353 8
imp 354 8
imp 348 355
imp 356 8
imp 357 8
imp 341 358
imp 359 8
imp 360 8
imp 148 361
imp 362 8
imp 363 8
all 364
imp 365 8
imp 366 8
all 367
imp 368 8
= 50 110
imp 370 8
all 371
imp 372 8
imp 373 188
all 374
all 375
v n19
s 377
* 378 4
s 379
= 230 380
imp 381 8
all 382
imp 383 8
* 2 380
+ 385 53
= 12 386
imp 387 8
all 388
imp 389 8
imp 390 8
imp 384 391
imp 392 8
imp 393 8
imp 376 394
imp 395 8
imp 396 8
imp 148 397
imp 398 8
imp 399 8
all 400
imp 401 8
imp 402 8
all 403
imp 404 8
* 291 25
= 406 12
imp 407 8
imp 290 408
imp 409 8
imp 410 8
imp 405 411
imp 412 8
imp 413 8
imp 369 414
imp 415 8
imp 416 8
imp 334 417
imp 418 8
imp 419 8
all 420
imp 421 8
imp 422 8
all 423
imp 424 8
imp 425 8
all 426
imp 427 8
imp 428 8
all 429
imp 430 8
imp 332 431
imp 432 8
imp 327 433
imp 434 8
= 50 98
imp 436 8
all 437
imp 438 8
* 4 133
s 440
+ 441 2
= 442 174
imp 443 8
all 444
imp 445 8
+ 179 440
= 53 447
imp 448 8
all 449
imp 450 8
imp 451 8
imp 446 452
imp 453 8
imp 168 454
imp 439 455
all 456
all 457
v n15
s 459
* 460 4
s 461
= 230 462
imp 463 8
all 464
imp 465 8
* 2 462
+ 467 53
= 12 468
imp 469 8
all 470
imp 471 8
imp 472 8
imp 466 473
imp 474 8
imp 475 8
imp 458 476
imp 477 8
imp 478 8
imp 148 479
imp 480 8
imp 481 8
all 482
imp 483 8
imp 484 8
all 485
imp 486 8
s 94
v n23
* 488 489
s 490
= 43 491
imp 492 8
all 493
imp 494 8
v n24
* 2 491
+ 497 4
= 496 498
imp 499 8
all 500
imp 501 8
imp 502 8
imp 495 503
imp 504 8
* 51 12
* 506 4
* 507 2
= 22 508
imp 509 8
imp 505 510
imp 511 8
imp 512 8
imp 487 513
imp 514 8
imp 515 8
imp 435 516
imp 517 8
imp 518 8
imp 321 519
imp 520 8
imp 521 8
imp 122 522
imp 523 8
imp 524 8
all 525
imp 526 8
imp 527 8
all 528
imp 529 8
imp 530 8
all 531
imp 532 8
imp 533 8
all 534
imp 535 8
imp 536 8
all 537
imp 538 8
imp 102 539
imp 102 8
= 2 0
imp 541 542
imp 543 8
imp 540 544
imp 545 8
+ 12 4
s 547
+ 548 2
s 52
* 550 53
s 551
= 549 552
imp 553 8
all 554
imp 555 8
* 2 552
+ 557 547
= 22 558
imp 559 8
all 560
imp 561 8
imp 562 8
imp 556 563
imp 564 8
imp 565 8
imp 546 566
imp 567 8
imp 568 8
imp 68 569
imp 570 8
imp 571 8
all 572
imp 573 8
imp 574 8
all 575
imp 576 8
imp 93 577
all 578
imp 579 8
imp 87 580
imp 581 8
imp 582 8
imp 21 583
imp 584 8
imp 585 8
all 586
imp 587 8
imp 588 8
all 589
imp 590 8
imp 591 566
imp 592 8
imp 593 8
imp 68 594
imp 595 8
imp 596 8
all 597
imp 598 8
imp 599 8
all 600
imp 601 8
imp 48 602
all 603
imp 604 8
imp 41 605
imp 606 8
imp 607 8
imp 21 608
imp 609 8
imp 610 8
all 611
imp 612 8
imp 613 8
all 614
imp 615 8
= 230 28
imp 617 8
all 618
imp 619 8
+ 33 53
= 12 621
imp 622 8
all 623
imp 624 8
imp 625 8
imp 620 626
imp 627 8
* 71 4
s 629
= 69 630
imp 631 8
all 632
imp 633 8
* 2 630
+ 635 51
= 12 636
imp 637 8
all 638
imp 639 8
imp 640 8
imp 634 641
imp 642 8
= 43 88
imp 644 8
all 645
imp 646 8
imp 647 577
all 648
imp 649 8
imp 643 650
imp 651 8
imp 652 8
imp 21 653
imp 654 8
imp 655 8
all 656
imp 657 8
imp 658 8
all 659
imp 660 8
imp 661 566
imp 662 8
imp 663 8
imp 68 664
imp 665 8
imp 666 8
all 667
imp 668 8
imp 669 8
all 670
imp 671 8
imp 48 672
all 673
imp 674 8
imp 628 675
imp 676 8
imp 677 8
imp 21 678
imp 679 8
imp 680 8
all 681
imp 682 8
imp 683 8
all 684
imp 685 8
v n10
+ 687 51
s 688
+ 689 2
= 690 70
imp 691 8
all 692
imp 693 8
+ 459 2
= 695 98
imp 696 8
all 697
imp 698 8
+ 231 53
= 700 221
imp 699 701
+ 98 2
= 703 459
imp 704 8
all 705
imp 706 8
imp 707 118
imp 708 8
imp 702 709
imp 710 8
s 98
+ 712 2
= 713 459
imp 714 8
all 715
imp 716 8
imp 717 129
v n18
+ 719 51
v n20
= 720 721
= 50 133
imp 723 8
all 724
imp 725 8
imp 726 188
all 727
all 728
s 489
* 730 4
s 731
= 24 732
imp 733 8
all 734
imp 735 8
* 2 732
+ 737 22
= 12 738
imp 739 8
all 740
imp 741 8
imp 742 8
imp 736 743
imp 744 8
imp 745 8
imp 729 746
imp 747 8
imp 748 8
imp 148 749
imp 750 8
imp 751 8
all 752
imp 753 8
imp 754 8
all 755
imp 756 8
= 50 489
imp 758 8
all 759
imp 760 8
imp 761 188
all 762
all 763
s 110
* 765 4
s 766
= 230 767
imp 768 8
all 769
imp 770 8
* 2 767
+ 772 53
= 12 773
imp 774 8
all 775
imp 776 8
imp 777 8
imp 771 778
imp 779 8
imp 780 8
imp 764 781
imp 782 8
imp 783 8
imp 148 784
imp 785 8
imp 786 8
all 787
imp 788 8
imp 789 8
all 790
imp 791 8
imp 792 297
imp 793 8
imp 794 8
imp 757 795
imp 796 8
imp 797 8
imp 722 798
imp 799 8
imp 800 8
all 801
imp 802 8
imp 803 8
all 804
imp 805 8
imp 806 8
all 807
imp 808 8
imp 809 8
all 810
imp 811 8
imp 699 812
imp 813 8
imp 718 814
imp 815 8
= 24 94
imp 817 8
all 818
imp 819 8
imp 820 326
= 103 22
imp 822 8
all 823
imp 824 8
= 132 94
imp 259 411
imp 827 8
imp 828 8
imp 369 829
imp 830 8
imp 831 8
imp 826 832
imp 833 8
imp 834 8
all 835
imp 836 8
imp 837 8
all 838
imp 839 8
imp 840 8
all 841
imp 842 8
imp 843 8
all 844
imp 845 8
imp 825 846
imp 847 8
imp 821 848
imp 849 8
= 50 70
imp 851 8
all 852
imp 853 8
* 4 721
s 855
+ 856 2
= 857 174
imp 858 8
all 859
imp 860 8
+ 179 855
= 53 862
imp 863 8
all 864
imp 865 8
imp 866 8
imp 861 867
imp 868 8
imp 168 869
imp 854 870
all 871
all 872
s 687
* 874 4
s 875
= 230 876
imp 877 8
all 878
imp 879 8
* 2 876
+ 881 53
= 12 882
imp 883 8
all 884
imp 885 8
imp 886 8
imp 880 887
imp 888 8
imp 889 8
imp 873 890
imp 891 8
imp 892 8
imp 148 893
imp 894 8
imp 895 8
all 896
imp 897 8
imp 898 8
all 899
imp 900 8
* 460 719
s 902
= 43 903
imp 904 8
all 905
imp 906 8
* 2 903
+ 908 4
= 377 909
imp 910 8
all 911
imp 912 8
imp 913 8
imp 907 914
imp 915 8
imp 916 510
imp 917 8
imp 918 8
imp 901 919
imp 920 8
imp 921 8
imp 850 922
imp 923 8
imp 924 8
imp 816 925
imp 926 8
imp 927 8
imp 711 928
imp 929 8
imp 930 8
all 931
imp 932 8
imp 933 8
all 934
imp 935 8
imp 936 8
all 937
imp 938 8
imp 939 8
all 940
imp 941 8
imp 942 8
all 943
imp 944 8
imp 694 945
imp 694 8
imp 947 542
imp 948 8
imp 946 949
imp 950 8
imp 951 566
imp 952 8
imp 953 8
imp 68 954
imp 955 8
imp 956 8
all 957
imp 958 8
imp 959 8
all 960
imp 961 8
imp 48 962
all 963
imp 964 8
imp 278 965
imp 966 8
imp 967 8
imp 21 968
imp 969 8
imp 970 8
all 971
imp 972 8
imp 973 8
all 974
imp 975 8
+ 4 2
= 12 977
imp 976 978
imp 686 979
imp 616 980
all 981
all 982
all 983
all 984
all 985
all 986
all 987
all 988
all 989"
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
v n9
s 389
* 390 5
s 391
= 372 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 112
= 17 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
v n10
= 7 406
imp 407 89
all 408
imp 409 89
v n8
+ 112 411
s 412
+ 413 1
v n14
= 414 415
imp 416 89
all 417
imp 418 89
+ 411 1
v n19
= 420 421
imp 422 89
all 423
imp 424 89
v n7
+ 426 127
v n18
= 427 428
imp 425 429
+ 421 1
= 431 411
imp 432 89
all 433
imp 434 89
= 127 0
imp 435 436
imp 437 89
imp 430 438
imp 439 89
s 421
+ 441 1
= 442 411
imp 443 89
all 444
imp 445 89
= 112 0
imp 446 447
v n11
+ 449 112
v n22
= 450 451
s 51
+ 453 1
= 454 358
imp 455 89
all 456
imp 457 89
+ 363 51
= 17 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 458 464
imp 465 89
v n27
= 169 467
imp 468 89
all 469
imp 470 89
* 168 5
s 472
+ 473 1
s 168
* 475 112
s 476
= 474 477
imp 478 89
all 479
imp 480 89
* 1 477
+ 482 472
= 127 483
imp 484 89
all 485
imp 486 89
imp 487 89
imp 481 488
imp 489 89
imp 307 490
imp 471 491
all 492
all 493
+ 241 1
v n25
s 496
* 497 5
s 498
= 495 499
imp 500 89
all 501
imp 502 89
* 1 499
+ 504 240
= 17 505
imp 506 89
all 507
imp 508 89
imp 509 89
imp 503 510
imp 511 89
imp 512 89
imp 494 513
imp 514 89
imp 515 89
imp 466 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 521 89
all 522
imp 523 89
v n16
= 169 525
imp 526 89
all 527
imp 528 89
imp 529 491
all 530
all 531
s 415
* 533 5
s 534
= 239 535
imp 536 89
all 537
imp 538 89
* 1 535
+ 540 127
= 17 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
imp 548 89
imp 532 549
imp 550 89
imp 551 89
imp 466 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 557 89
all 558
imp 559 89
= 169 411
imp 561 89
all 562
imp 563 89
imp 564 491
all 565
all 566
v n6
s 568
* 569 5
s 570
= 372 571
imp 572 89
all 573
imp 574 89
* 1 571
+ 576 112
= 17 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 575 582
imp 583 89
imp 584 89
imp 567 585
imp 586 89
imp 587 89
imp 466 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
* 59 426
= 597 17
imp 598 89
imp 596 599
imp 600 89
imp 601 89
imp 560 602
imp 603 89
imp 604 89
imp 524 605
imp 606 89
imp 607 89
imp 452 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 425 622
imp 623 89
imp 448 624
imp 625 89
v n13
= 495 627
imp 628 89
all 629
imp 630 89
= 17 0
imp 631 632
+ 627 1
= 634 240
imp 635 89
all 636
imp 637 89
+ 525 112
= 639 411
= 169 627
imp 641 89
all 642
imp 643 89
imp 644 491
all 645
all 646
s 449
* 648 5
s 649
= 495 650
imp 651 89
all 652
imp 653 89
* 1 650
+ 655 240
= 17 656
imp 657 89
all 658
imp 659 89
imp 660 89
imp 654 661
imp 662 89
imp 663 89
imp 647 664
imp 665 89
imp 666 89
imp 466 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 672 89
all 673
imp 674 89
v n21
= 169 676
imp 677 89
all 678
imp 679 89
imp 680 491
all 681
all 682
* 441 5
s 684
= 239 685
imp 686 89
all 687
imp 688 89
* 1 685
+ 690 127
= 17 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 689 696
imp 697 89
imp 698 89
imp 683 699
imp 700 89
imp 701 89
imp 466 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 707 89
all 708
imp 709 89
* 59 568
= 711 17
imp 712 89
imp 596 713
imp 714 89
imp 715 89
imp 710 716
imp 717 89
imp 718 89
imp 675 719
imp 720 89
imp 721 89
imp 640 722
imp 723 89
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 730 89
all 731
imp 732 89
imp 733 89
all 734
imp 735 89
imp 638 736
imp 737 89
imp 633 738
imp 739 89
v n17
= 169 741
imp 742 89
all 743
imp 744 89
* 5 451
s 746
+ 747 1
= 748 477
imp 749 89
all 750
imp 751 89
+ 482 746
= 127 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 752 758
imp 759 89
imp 307 760
imp 745 761
all 762
all 763
v n15
s 765
* 766 5
s 767
= 239 768
imp 769 89
all 770
imp 771 89
* 1 768
+ 773 127
= 17 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
imp 781 89
imp 764 782
imp 783 89
imp 784 89
imp 466 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
s 411
v n20
* 794 795
s 796
= 7 797
imp 798 89
all 799
imp 800 89
* 1 797
+ 802 5
= 676 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 801 808
imp 809 89
* 112 17
* 811 5
* 812 1
= 240 813
imp 814 89
imp 810 815
imp 816 89
imp 817 89
imp 793 818
imp 819 89
imp 820 89
imp 740 821
imp 822 89
imp 823 89
imp 626 824
imp 825 89
imp 826 89
imp 440 827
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
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 419 844
imp 419 89
imp 846 191
imp 847 89
imp 845 848
imp 849 89
s 18
+ 851 1
s 261
* 853 127
s 854
= 852 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 18
= 240 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 868 89
imp 850 869
imp 870 89
imp 871 89
imp 336 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 410 880
all 881
imp 882 89
imp 405 883
imp 884 89
imp 885 89
imp 371 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 869
imp 895 89
imp 896 89
imp 336 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 388 905
all 906
imp 907 89
imp 384 908
imp 909 89
imp 910 89
imp 371 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 191
all 920
all 921
all 922
all 923
all 924
all 925
+ 426 112
s 927
+ 928 1
= 929 389
imp 930 89
all 931
imp 932 89
v n12
+ 934 1
= 935 415
imp 936 89
all 937
imp 938 89
+ 449 127
= 940 627
imp 939 941
+ 415 1
= 943 934
imp 944 89
all 945
imp 946 89
imp 947 436
imp 948 89
imp 942 949
imp 950 89
+ 533 1
= 952 934
imp 953 89
all 954
imp 955 89
imp 956 447
+ 765 112
= 958 741
= 169 451
imp 960 89
all 961
imp 962 89
imp 963 491
all 964
all 965
s 795
* 967 5
s 968
= 495 969
imp 970 89
all 971
imp 972 89
* 1 969
+ 974 240
= 17 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 973 980
imp 981 89
imp 982 89
imp 966 983
imp 984 89
imp 985 89
imp 466 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
= 169 795
imp 995 89
all 996
imp 997 89
imp 998 491
all 999
all 1000
s 428
* 1002 5
s 1003
= 239 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 127
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1001 1018
imp 1019 89
imp 1020 89
imp 466 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 602
imp 1030 89
imp 1031 89
imp 994 1032
imp 1033 89
imp 1034 89
imp 959 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 939 1049
imp 1050 89
imp 957 1051
imp 1052 89
= 495 411
imp 1054 89
all 1055
imp 1056 89
imp 1057 632
= 420 240
imp 1059 89
all 1060
imp 1061 89
= 450 411
imp 560 716
imp 1064 89
imp 1065 89
imp 675 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1062 1083
imp 1084 89
imp 1058 1085
imp 1086 89
= 169 934
imp 1088 89
all 1089
imp 1090 89
* 5 741
s 1092
+ 1093 1
= 1094 477
imp 1095 89
all 1096
imp 1097 89
+ 482 1092
= 127 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1098 1104
imp 1105 89
imp 307 1106
imp 1091 1107
all 1108
all 1109
s 406
* 1111 5
s 1112
= 239 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 127
= 17 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 89
imp 1110 1127
imp 1128 89
imp 1129 89
imp 466 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
s 934
* 1139 765
s 1140
= 7 1141
imp 1142 89
all 1143
imp 1144 89
* 1 1141
+ 1146 5
= 525 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 1145 1152
imp 1153 89
imp 1154 815
imp 1155 89
imp 1156 89
imp 1138 1157
imp 1158 89
imp 1159 89
imp 1087 1160
imp 1161 89
imp 1162 89
imp 1053 1163
imp 1164 89
imp 1165 89
imp 951 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 933 1183
imp 933 89
imp 1185 191
imp 1186 89
imp 1184 1187
imp 1188 89
imp 1189 869
imp 1190 89
imp 1191 89
imp 336 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 388 1200
all 1201
imp 1202 89
imp 384 1203
imp 1204 89
imp 1205 89
imp 371 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 191
all 1215
all 1216
all 1217
all 1218
all 1219
all 1220
s 238
* 1222 5
s 1223
= 372 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 112
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
= 7 241
imp 1238 89
all 1239
imp 1240 89
= 372 1113
imp 1242 89
all 1243
imp 1244 89
+ 1118 112
= 17 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1245 1251
imp 1252 89
= 7 449
imp 1254 89
all 1255
imp 1256 89
= 414 765
imp 1258 89
all 1259
imp 1260 89
= 420 795
imp 1262 89
all 1263
imp 1264 89
= 427 421
imp 1265 1266
+ 795 1
= 1268 411
imp 1269 89
all 1270
imp 1271 89
imp 1272 436
imp 1273 89
imp 1267 1274
imp 1275 89
+ 967 1
= 1277 411
imp 1278 89
all 1279
imp 1280 89
imp 1281 447
v n23
= 450 1283
v n28
= 169 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 491
all 1290
all 1291
v n26
s 1293
* 1294 5
s 1295
= 495 1296
imp 1297 89
all 1298
imp 1299 89
* 1 1296
+ 1301 240
= 17 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1300 1307
imp 1308 89
imp 1309 89
imp 1292 1310
imp 1311 89
imp 1312 89
imp 466 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 605
imp 1322 89
imp 1323 89
imp 1284 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1265 1338
imp 1339 89
imp 1282 1340
imp 1341 89
* 5 1283
s 1343
+ 1344 1
= 1345 477
imp 1346 89
all 1347
imp 1348 89
+ 482 1343
= 127 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1349 1355
imp 1356 89
imp 307 1357
imp 745 1358
all 1359
all 1360
imp 1361 782
imp 1362 89
imp 1363 89
imp 466 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 794 676
s 1373
= 7 1374
imp 1375 89
all 1376
imp 1377 89
* 1 1374
+ 1379 5
= 451 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
imp 1387 815
imp 1388 89
imp 1389 89
imp 1372 1390
imp 1391 89
imp 1392 89
imp 740 1393
imp 1394 89
imp 1395 89
imp 1342 1396
imp 1397 89
imp 1398 89
imp 1276 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1261 1416
imp 1261 89
imp 1418 191
imp 1419 89
imp 1417 1420
imp 1421 89
imp 1422 869
imp 1423 89
imp 1424 89
imp 336 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1257 1433
all 1434
imp 1435 89
imp 1253 1436
imp 1437 89
imp 1438 89
imp 371 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 869
imp 1448 89
imp 1449 89
imp 336 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1241 1458
all 1459
imp 1460 89
imp 1237 1461
imp 1462 89
imp 1463 89
imp 371 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
= 239 571
imp 1473 89
all 1474
imp 1475 89
+ 576 127
= 17 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1476 1482
imp 1483 89
= 7 426
imp 1485 89
all 1486
imp 1487 89
* 1139 5
s 1489
= 372 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 112
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
= 7 627
imp 1504 89
all 1505
imp 1506 89
= 414 741
imp 1508 89
all 1509
imp 1510 89
= 420 451
imp 1512 89
all 1513
imp 1514 89
= 427 676
imp 1515 1516
+ 451 1
= 1518 411
imp 1519 89
all 1520
imp 1521 89
imp 1522 436
imp 1523 89
imp 1517 1524
imp 1525 89
s 451
+ 1527 1
= 1528 411
imp 1529 89
all 1530
imp 1531 89
imp 1532 447
= 450 496
v n30
= 169 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 491
all 1540
all 1541
s 1285
* 1543 5
s 1544
= 495 1545
imp 1546 89
all 1547
imp 1548 89
* 1 1545
+ 1550 240
= 17 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1549 1556
imp 1557 89
imp 1558 89
imp 1542 1559
imp 1560 89
imp 1561 89
imp 466 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 605
imp 1571 89
imp 1572 89
imp 1534 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1515 1587
imp 1588 89
imp 1533 1589
imp 1590 89
* 5 496
s 1592
+ 1593 1
= 1594 477
imp 1595 89
all 1596
imp 1597 89
+ 482 1592
= 127 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1598 1604
imp 1605 89
imp 307 1606
imp 745 1607
all 1608
all 1609
imp 1610 782
imp 1611 89
imp 1612 89
imp 466 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
* 794 1283
s 1622
= 7 1623
imp 1624 89
all 1625
imp 1626 89
v n24
* 1 1623
+ 1629 5
= 1628 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1627 1635
imp 1636 89
imp 1637 815
imp 1638 89
imp 1639 89
imp 1621 1640
imp 1641 89
imp 1642 89
imp 740 1643
imp 1644 89
imp 1645 89
imp 1591 1646
imp 1647 89
imp 1648 89
imp 1526 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1511 1666
imp 1511 89
imp 1668 191
imp 1669 89
imp 1667 1670
imp 1671 89
imp 1672 869
imp 1673 89
imp 1674 89
imp 336 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1507 1683
all 1684
imp 1685 89
imp 1503 1686
imp 1687 89
imp 1688 89
imp 371 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 869
imp 1698 89
imp 1699 89
imp 336 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1488 1708
all 1709
imp 1710 89
imp 1484 1711
imp 1712 89
imp 1713 89
imp 371 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
s 426
* 1723 5
s 1724
= 372 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 112
= 17 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
= 7 411
imp 1739 89
all 1740
imp 1741 89
+ 112 389
s 1743
+ 1744 1
= 1745 934
imp 1746 89
all 1747
imp 1748 89
= 420 741
imp 1750 89
all 1751
imp 1752 89
= 427 525
imp 1753 1754
+ 741 1
= 1756 411
imp 1757 89
all 1758
imp 1759 89
imp 1760 436
imp 1761 89
imp 1755 1762
imp 1763 89
s 741
+ 1765 1
= 1766 411
imp 1767 89
all 1768
imp 1769 89
imp 1770 447
= 450 795
= 169 496
imp 1773 89
all 1774
imp 1775 89
imp 1776 491
all 1777
all 1778
s 1283
* 1780 5
s 1781
= 495 1782
imp 1783 89
all 1784
imp 1785 89
* 1 1782
+ 1787 240
= 17 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1786 1793
imp 1794 89
imp 1795 89
imp 1779 1796
imp 1797 89
imp 1798 89
imp 466 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 605
imp 1808 89
imp 1809 89
imp 1772 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1753 1824
imp 1825 89
imp 1771 1826
imp 1827 89
= 495 415
imp 1829 89
all 1830
imp 1831 89
imp 1832 632
= 943 240
imp 1834 89
all 1835
imp 1836 89
+ 741 112
= 1838 411
= 239 969
imp 1840 89
all 1841
imp 1842 89
+ 974 127
= 17 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1843 1849
imp 1850 89
imp 1851 89
imp 966 1852
imp 1853 89
imp 1854 89
imp 466 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 716
imp 1864 89
imp 1865 89
imp 675 1866
imp 1867 89
imp 1868 89
imp 1839 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1837 1883
imp 1884 89
imp 1833 1885
imp 1886 89
= 169 428
imp 1888 89
all 1889
imp 1890 89
* 5 795
s 1892
+ 1893 1
= 1894 477
imp 1895 89
all 1896
imp 1897 89
+ 482 1892
= 127 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
imp 307 1906
imp 1891 1907
all 1908
all 1909
s 525
* 1911 5
s 1912
= 239 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 127
= 17 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 1910 1927
imp 1928 89
imp 1929 89
imp 466 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
* 794 428
s 1939
= 7 1940
imp 1941 89
all 1942
imp 1943 89
* 1 1940
+ 1945 5
= 421 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
imp 1953 815
imp 1954 89
imp 1955 89
imp 1938 1956
imp 1957 89
imp 1958 89
imp 1887 1959
imp 1960 89
imp 1961 89
imp 1828 1962
imp 1963 89
imp 1964 89
imp 1764 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1749 1982
imp 1749 89
imp 1984 191
imp 1985 89
imp 1983 1986
imp 1987 89
imp 1988 869
imp 1989 89
imp 1990 89
imp 336 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1742 1999
all 2000
imp 2001 89
imp 1738 2002
imp 2003 89
imp 2004 89
imp 371 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
= 17 8
imp 2014 89
imp 2013 2015
imp 2016 89
imp 2017 89
imp 1722 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 1472 2026
all 2027
all 2028
all 2029
all 2030
all 2031
all 2032
all 2033
+ 411 112
s 2035
+ 2036 1
= 2037 406
imp 2038 89
all 2039
imp 2040 89
= 634 765
imp 2042 89
all 2043
imp 2044 89
+ 934 127
= 2046 415
imp 2045 2047
+ 765 1
= 2049 627
imp 2050 89
all 2051
imp 2052 89
imp 2053 436
imp 2054 89
imp 2048 2055
imp 2056 89
+ 766 1
= 2058 627
imp 2059 89
all 2060
imp 2061 89
imp 2062 447
= 639 428
= 169 1283
imp 2065 89
all 2066
imp 2067 89
imp 2068 491
all 2069
all 2070
s 676
* 2072 5
s 2073
= 495 2074
imp 2075 89
all 2076
imp 2077 89
* 1 2074
+ 2079 240
= 17 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2078 2085
imp 2086 89
imp 2087 89
imp 2071 2088
imp 2089 89
imp 2090 89
imp 466 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 710 602
imp 2100 89
imp 2101 89
imp 2099 2102
imp 2103 89
imp 2104 89
imp 2064 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2045 2119
imp 2120 89
imp 2063 2121
imp 2122 89
* 5 428
s 2124
+ 2125 1
= 2126 477
imp 2127 89
all 2128
imp 2129 89
+ 482 2124
= 127 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2130 2136
imp 2137 89
imp 307 2138
imp 1091 2139
all 2140
all 2141
imp 2142 1127
imp 2143 89
imp 2144 89
imp 466 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
s 627
* 2154 525
s 2155
= 7 2156
imp 2157 89
all 2158
imp 2159 89
* 1 2156
+ 2161 5
= 741 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2160 2167
imp 2168 89
imp 2169 815
imp 2170 89
imp 2171 89
imp 2153 2172
imp 2173 89
imp 2174 89
imp 1087 2175
imp 2176 89
imp 2177 89
imp 2123 2178
imp 2179 89
imp 2180 89
imp 2057 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2041 2198
imp 2041 89
imp 2200 191
imp 2201 89
imp 2199 2202
imp 2203 89
imp 2204 869
imp 2205 89
imp 2206 89
imp 336 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 1241 2215
all 2216
imp 2217 89
imp 1237 2218
imp 2219 89
imp 2220 89
imp 371 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
+ 406 112
s 2230
+ 2231 1
= 2232 934
imp 2233 89
all 2234
imp 2235 89
= 2049 741
imp 2237 89
all 2238
imp 2239 89
+ 415 127
= 2241 525
imp 2240 2242
= 1756 765
imp 2244 89
all 2245
imp 2246 89
imp 2247 436
imp 2248 89
imp 2243 2249
imp 2250 89
= 1766 765
imp 2252 89
all 2253
imp 2254 89
imp 2255 447
+ 428 112
= 2257 795
= 239 2074
imp 2259 89
all 2260
imp 2261 89
+ 2079 127
= 17 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 2270 89
imp 2071 2271
imp 2272 89
imp 2273 89
imp 466 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 602
imp 2283 89
imp 2284 89
imp 1807 2285
imp 2286 89
imp 2287 89
imp 2258 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2240 2302
imp 2303 89
imp 2256 2304
imp 2305 89
imp 1091 1907
all 2307
all 2308
imp 2309 1127
imp 2310 89
imp 2311 89
imp 466 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
* 766 428
s 2321
= 7 2322
imp 2323 89
all 2324
imp 2325 89
* 1 2322
+ 2327 5
= 421 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2326 2333
imp 2334 89
imp 2335 815
imp 2336 89
imp 2337 89
imp 2320 2338
imp 2339 89
imp 2340 89
imp 1087 2341
imp 2342 89
imp 2343 89
imp 2306 2344
imp 2345 89
imp 2346 89
imp 2251 2347
imp 2348 89
imp 2349 89
all 2350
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
imp 2236 2364
imp 2236 89
imp 2366 191
imp 2367 89
imp 2365 2368
imp 2369 89
imp 2370 869
imp 2371 89
imp 2372 89
imp 336 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 1488 2381
all 2382
imp 2383 89
imp 1484 2384
imp 2385 89
imp 2386 89
imp 371 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
+ 240 127
s 2396
+ 2397 1
= 2398 426
imp 2399 89
all 2400
imp 2401 89
+ 406 1
= 2403 934
imp 2404 89
all 2405
imp 2406 89
+ 389 127
= 2408 449
imp 2407 2409
= 935 406
imp 2411 89
all 2412
imp 2413 89
imp 2414 436
imp 2415 89
imp 2410 2416
imp 2417 89
+ 1139 1
= 2419 406
imp 2420 89
all 2421
imp 2422 89
imp 2423 447
+ 627 112
= 2425 765
= 495 1004
imp 2427 89
all 2428
imp 2429 89
+ 1009 240
= 17 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 2438 89
imp 1001 2439
imp 2440 89
imp 2441 89
imp 466 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 1891 491
all 2451
all 2452
imp 2453 1927
imp 2454 89
imp 2455 89
imp 466 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 602
imp 2465 89
imp 2466 89
imp 2450 2467
imp 2468 89
imp 2469 89
imp 2426 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2407 2484
imp 2485 89
imp 2424 2486
imp 2487 89
= 495 389
imp 2489 89
all 2490
imp 2491 89
imp 2492 632
+ 389 1
= 2494 240
imp 2495 89
all 2496
imp 2497 89
+ 934 112
= 2499 411
imp 745 491
all 2501
all 2502
imp 2503 782
imp 2504 89
imp 2505 89
imp 466 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 716
imp 2515 89
imp 2516 89
imp 675 2517
imp 2518 89
imp 2519 89
imp 2500 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2498 2534
imp 2535 89
imp 2493 2536
imp 2537 89
* 5 765
s 2539
+ 2540 1
= 2541 477
imp 2542 89
all 2543
imp 2544 89
+ 482 2539
= 127 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 307 2553
imp 644 2554
all 2555
all 2556
= 239 650
imp 2558 89
all 2559
imp 2560 89
+ 655 127
= 17 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
imp 2569 89
imp 2557 2570
imp 2571 89
imp 2572 89
imp 466 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
* 1111 627
s 2582
= 7 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 5
= 415 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2596 815
imp 2597 89
imp 2598 89
imp 2581 2599
imp 2600 89
imp 2601 89
imp 2538 2602
imp 2603 89
imp 2604 89
imp 2488 2605
imp 2606 89
imp 2607 89
imp 2418 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2402 2625
imp 2402 89
imp 2627 191
imp 2628 89
imp 2626 2629
imp 2630 89
imp 2631 2015
imp 2632 89
imp 2633 89
imp 2395 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2229 2642
all 2643
all 2644
all 2645
all 2646
all 2647
all 2648
all 2649
= 414 406
imp 2651 89
all 2652
imp 2653 89
= 420 765
imp 2655 89
all 2656
imp 2657 89
= 427 415
imp 2658 2659
= 2049 411
imp 2661 89
all 2662
imp 2663 89
imp 2664 436
imp 2665 89
imp 2660 2666
imp 2667 89
= 2058 411
imp 2669 89
all 2670
imp 2671 89
imp 2672 447
= 450 428
imp 2099 605
imp 2675 89
imp 2676 89
imp 2674 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2658 2691
imp 2692 89
imp 2673 2693
imp 2694 89
imp 745 2139
all 2696
all 2697
imp 2698 782
imp 2699 89
imp 2700 89
imp 466 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
* 794 525
s 2710
= 7 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 5
= 741 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
imp 2724 815
imp 2725 89
imp 2726 89
imp 2709 2727
imp 2728 89
imp 2729 89
imp 740 2730
imp 2731 89
imp 2732 89
imp 2695 2733
imp 2734 89
imp 2735 89
imp 2668 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2654 2753
imp 2654 89
imp 2755 191
imp 2756 89
imp 2754 2757
imp 2758 89
imp 2759 869
imp 2760 89
imp 2761 89
imp 336 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 1241 2770
all 2771
imp 2772 89
imp 1237 2773
imp 2774 89
imp 2775 89
imp 371 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
+ 112 406
s 2785
+ 2786 1
= 2787 934
imp 2788 89
all 2789
imp 2790 89
= 495 765
imp 2792 89
all 2793
imp 2794 89
imp 2795 632
= 2049 240
imp 2797 89
all 2798
imp 2799 89
= 2257 411
imp 2282 716
imp 2802 89
imp 2803 89
imp 675 2804
imp 2805 89
imp 2806 89
imp 2801 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2800 2821
imp 2822 89
imp 2796 2823
imp 2824 89
= 169 421
imp 2826 89
all 2827
imp 2828 89
imp 2829 1907
all 2830
all 2831
* 1765 5
s 2833
= 239 2834
imp 2835 89
all 2836
imp 2837 89
* 1 2834
+ 2839 127
= 17 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2838 2845
imp 2846 89
imp 2847 89
imp 2832 2848
imp 2849 89
imp 2850 89
imp 466 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 1956
imp 2860 89
imp 2861 89
imp 2825 2862
imp 2863 89
imp 2864 89
imp 1828 2865
imp 2866 89
imp 2867 89
imp 1764 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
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
imp 2791 2885
imp 2791 89
imp 2887 191
imp 2888 89
imp 2886 2889
imp 2890 89
imp 2891 869
imp 2892 89
imp 2893 89
imp 336 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 1488 2902
all 2903
imp 2904 89
imp 1484 2905
imp 2906 89
imp 2907 89
imp 371 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
+ 127 240
s 2917
+ 2918 1
= 2919 426
imp 2920 89
all 2921
imp 2922 89
= 2494 934
imp 2924 89
all 2925
imp 2926 89
+ 411 127
= 2928 449
imp 2927 2929
= 935 389
imp 2931 89
all 2932
imp 2933 89
imp 2934 436
imp 2935 89
imp 2930 2936
imp 2937 89
= 2419 389
imp 2939 89
all 2940
imp 2941 89
imp 2942 447
= 2499 765
imp 2514 602
imp 2945 89
imp 2946 89
imp 2450 2947
imp 2948 89
imp 2949 89
imp 2944 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2927 2964
imp 2965 89
imp 2943 2966
imp 2967 89
= 495 406
imp 2969 89
all 2970
imp 2971 89
imp 2972 632
= 2403 240
imp 2974 89
all 2975
imp 2976 89
= 2425 411
imp 2464 716
imp 2979 89
imp 2980 89
imp 675 2981
imp 2982 89
imp 2983 89
imp 2978 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2977 2998
imp 2999 89
imp 2973 3000
imp 3001 89
= 169 415
imp 3003 89
all 3004
imp 3005 89
imp 3006 2554
all 3007
all 3008
= 239 1490
imp 3010 89
all 3011
imp 3012 89
+ 1495 127
= 17 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3013 3019
imp 3020 89
imp 3021 89
imp 3009 3022
imp 3023 89
imp 3024 89
imp 466 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
* 390 627
s 3034
= 7 3035
imp 3036 89
all 3037
imp 3038 89
* 1 3035
+ 3040 5
= 415 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3039 3046
imp 3047 89
imp 3048 815
imp 3049 89
imp 3050 89
imp 3033 3051
imp 3052 89
imp 3053 89
imp 3002 3054
imp 3055 89
imp 3056 89
imp 2968 3057
imp 3058 89
imp 3059 89
imp 2938 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 2923 3077
imp 2923 89
imp 3079 191
imp 3080 89
imp 3078 3081
imp 3082 89
imp 3083 2015
imp 3084 89
imp 3085 89
imp 2916 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 2784 3094
all 3095
all 3096
all 3097
all 3098
all 3099
all 3100
all 3101
+ 112 426
s 3103
+ 3104 1
= 3105 389
imp 3106 89
all 3107
imp 3108 89
= 420 415
imp 3110 89
all 3111
imp 3112 89
= 427 627
imp 3113 3114
= 943 411
imp 3116 89
all 3117
imp 3118 89
imp 3119 436
imp 3120 89
imp 3115 3121
imp 3122 89
= 952 411
imp 3124 89
all 3125
imp 3126 89
imp 3127 447
= 450 741
imp 994 605
imp 3130 89
imp 3131 89
imp 3129 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3113 3146
imp 3147 89
imp 3128 3148
imp 3149 89
= 495 934
imp 3151 89
all 3152
imp 3153 89
imp 3154 632
= 935 240
imp 3156 89
all 3157
imp 3158 89
= 958 411
imp 1029 716
imp 3161 89
imp 3162 89
imp 675 3163
imp 3164 89
imp 3165 89
imp 3160 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3159 3180
imp 3181 89
imp 3155 3182
imp 3183 89
imp 529 1107
all 3185
all 3186
imp 3187 549
imp 3188 89
imp 3189 89
imp 466 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
* 794 765
s 3199
= 7 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 5
= 525 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
imp 3213 815
imp 3214 89
imp 3215 89
imp 3198 3216
imp 3217 89
imp 3218 89
imp 3184 3219
imp 3220 89
imp 3221 89
imp 3150 3222
imp 3223 89
imp 3224 89
imp 3123 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3109 3242
imp 3109 89
imp 3244 191
imp 3245 89
imp 3243 3246
imp 3247 89
imp 3248 869
imp 3249 89
imp 3250 89
imp 336 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 388 3259
all 3260
imp 3261 89
imp 384 3262
imp 3263 89
imp 3264 89
imp 371 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 191
all 3274
all 3275
all 3276
all 3277
all 3278
all 3279
imp 186 89
imp 3281 204
all 3282
all 3283
= 169 0
imp 3285 89
all 3286
imp 3287 89
imp 3288 491
all 3289
all 3290
imp 466 89
imp 3291 3292
imp 3293 89
imp 3294 89
imp 466 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
= 356 6
imp 3304 89
all 3305
imp 3306 89
all 3307
= 356 17
imp 3309 89
all 3310
imp 3311 89
= 356 5
imp 3313 89
all 3314
imp 3315 89
= 356 69
imp 3317 89
all 3318
imp 3319 89
imp 3316 3320
imp 3312 3321
all 3322
all 3323
* 112 1
= 3325 17
imp 3326 89
all 3327
imp 3328 89
= 3325 69
imp 3330 89
all 3331
imp 3332 89
imp 3329 3333
all 3334
all 3335
all 3336
imp 173 108
all 3338
all 3339
= 25 69
imp 3341 89
all 3342
imp 3343 89
imp 3316 3344
all 3345
all 3346
= 8 112
imp 3348 89
all 3349
imp 3350 89
= 59 17
imp 3352 89
all 3353
imp 3354 89
imp 3351 3355
imp 3316 3356
all 3357
imp 121 89
imp 3358 3359
imp 3360 89
imp 3361 89
imp 3316 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
all 3367
all 3368
= 279 17
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 278 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
all 3379
all 3380
imp 316 307
all 3382
all 3383
all 3384
all 3385
imp 307 89
all 3387
imp 3388 89
all 3389
all 3390
all 3391
imp 3316 197
all 3393
* 5 5
* 5 3395
s 3396
= 58 3397
imp 3398 89
all 3399
imp 3400 89
imp 3316 3401
all 3402
* 811 59
* 148 70
= 3404 3405
all 3406
all 3407
all 3408
all 3409
= 356 127
imp 3411 89
all 3412
imp 3413 89
= 8 127
imp 3415 89
all 3416
imp 3417 89
= 59 240
imp 3419 89
all 3420
imp 3421 89
imp 3418 3422
imp 3316 3423
all 3424
= 25 112
imp 3426 89
all 3427
imp 3428 89
* 168 240
s 3430
* 3431 5
* 261 240
s 3433
* 3434 1
s 3435
= 3432 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 234 3443
imp 3429 3444
imp 3425 3445
imp 3414 3446
all 3447
all 3448
all 3449
all 3450
s 70
* 5 3452
+ 3453 1
* 17 3454
s 3455
s 69
* 3457 3452
= 3456 3458
all 3459
all 3460
all 3461
= 59 112
imp 3463 89
all 3464
imp 3465 89
imp 204 3466
imp 3316 3467
all 3468
= 7 112
imp 3470 89
all 3471
imp 3472 89
* 6 127
s 3474
* 3475 1
* 323 17
s 3477
= 3476 3478
imp 3479 89
all 3480
imp 3481 89
imp 3473 3482
all 3483
imp 3484 89
all 3485
imp 3486 89
imp 3469 3487
imp 3312 3488
all 3489
all 3490
s 266
+ 811 5
* 3492 3493
+ 17 3494
* 1 3493
+ 3496 17
* 3497 261
+ 3498 5
= 3495 3499
all 3500
all 3501
all 3502
all 3503
* 323 1
= 3505 5
imp 3506 89
all 3507
imp 3508 89
+ 240 5
= 3510 329
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 327 3515
imp 3516 89
imp 3509 3517
imp 336 3518
all 3519
all 3520
all 3521
all 3522
all 3523
= 356 112
imp 3525 89
all 3526
imp 3527 89
= 59 127
imp 3529 89
all 3530
imp 3531 89
imp 3351 3532
imp 3316 3533
all 3534
= 5 329
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 327 3540
imp 3541 89
= 169 240
imp 3543 89
all 3544
imp 3545 89
* 168 568
s 3547
= 7 3548
imp 3549 89
all 3550
imp 3551 89
* 1 3548
+ 3553 5
= 426 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3552 3559
imp 3560 89
= 112 3554
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3552 3566
imp 3567 89
imp 3561 3568
imp 3546 3569
all 3570
all 3571
imp 3572 89
imp 3542 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3351 3578
imp 3535 3579
imp 3528 3580
all 3581
all 3582
all 3583
all 3584
imp 307 3418
all 3586
all 3587
all 3588
all 3589
= 128 5
imp 3591 89
all 3592
imp 3593 89
* 168 127
s 3595
= 7 3596
imp 3597 89
all 3598
imp 3599 89
* 1 3596
+ 3601 5
= 112 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3600 3607
imp 3608 89
imp 3561 3609
imp 3546 3610
all 3611
all 3612
imp 3613 89
all 3614
imp 3615 89
imp 3594 3616
imp 3358 3617
imp 3316 3618
all 3619
all 3620
all 3621
all 3622
s 246
= 372 3624
imp 3625 89
all 3626
imp 3627 89
* 1 3624
+ 3629 112
= 17 3630
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3628 3635
imp 3636 89
= 169 568
imp 3638 89
all 3639
imp 3640 89
* 168 426
s 3642
= 7 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 5
= 411 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
imp 3656 307
imp 3641 3657
all 3658
all 3659
imp 3660 89
imp 3637 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
all 3669
all 3670
all 3671
all 3672
* 168 411
s 3674
= 7 3675
imp 3676 89
all 3677
imp 3678 89
* 1 3675
+ 3680 5
= 389 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
imp 3688 3561
imp 3546 3689
all 3690
all 3691
= 169 112
imp 3693 89
all 3694
imp 3695 89
= 240 3602
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3600 3701
imp 3702 89
imp 3703 3561
imp 3696 3704
imp 3692 3705
all 3706
all 3707
all 3708
all 3709
all 3710
all 3711
all 3712
imp 3641 491
all 3714
all 3715
imp 3637 89
imp 3716 3717
imp 3718 89
imp 3719 89
imp 466 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
= 169 569
imp 3729 89
all 3730
imp 3731 89
imp 3732 491
all 3733
all 3734
* 238 112
s 3736
+ 3737 1
= 3738 1224
imp 3739 89
all 3740
imp 3741 89
+ 1229 3736
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3742 3748
imp 3749 89
imp 3750 89
imp 3735 3751
imp 3752 89
imp 3753 89
imp 466 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3728 3762
all 3763
all 3764
imp 3728 89
all 3766
imp 3767 89
all 3768
imp 384 89
imp 3291 3770
imp 3771 89
imp 3772 89
imp 466 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
= 1 51
imp 3781 3782
all 3783
imp 1237 89
imp 3735 3785
imp 3786 89
imp 3787 89
imp 466 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
= 169 426
imp 3797 89
all 3798
imp 3799 89
imp 3800 491
all 3801
all 3802
* 241 5
s 3804
= 372 3805
imp 3806 89
all 3807
imp 3808 89
* 1 3805
+ 3810 112
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3809 3816
imp 3817 89
imp 3818 89
imp 3803 3819
imp 3820 89
imp 3821 89
imp 466 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
* 168 1
= 5 3831
imp 3832 89
imp 3830 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3796 3838
all 3839
all 3840
imp 3728 3316
all 3842
all 3843
= 239 3805
imp 3845 89
all 3846
imp 3847 89
+ 3810 127
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3848 3854
imp 3855 89
imp 3856 89
imp 3803 3857
imp 3858 89
imp 3859 89
imp 466 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3830 104
imp 3868 3869
all 3870
all 3871
all 3872
+ 1723 1
= 3874 568
imp 3875 89
all 3876
imp 3877 89
imp 3878 436
+ 568 1
= 3880 426
imp 3881 89
all 3882
imp 3883 89
+ 389 112
= 3885 406
= 169 765
imp 3887 89
all 3888
imp 3889 89
imp 3890 491
all 3891
all 3892
* 2154 5
s 3894
= 495 3895
imp 3896 89
all 3897
imp 3898 89
* 1 3895
+ 3900 240
= 17 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3899 3906
imp 3907 89
imp 3908 89
imp 3893 3909
imp 3910 89
imp 3911 89
imp 466 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3006 491
all 3921
all 3922
imp 3923 3022
imp 3924 89
imp 3925 89
imp 466 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
* 59 411
= 3935 17
imp 3936 89
imp 596 3937
imp 3938 89
imp 3939 89
imp 3934 3940
imp 3941 89
imp 3942 89
imp 3920 3943
imp 3944 89
imp 3945 89
imp 3886 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3884 3960
imp 3961 89
imp 3879 3962
imp 3963 89
+ 240 112
= 3965 568
= 169 449
imp 3967 89
all 3968
imp 3969 89
imp 3970 491
all 3971
all 3972
= 495 392
imp 3974 89
all 3975
imp 3976 89
+ 397 240
= 17 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3977 3983
imp 3984 89
imp 3985 89
imp 3973 3986
imp 3987 89
imp 3988 89
imp 466 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
= 169 406
imp 3998 89
all 3999
imp 4000 89
imp 4001 491
all 4002
all 4003
* 794 5
s 4005
= 239 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 127
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
imp 4019 89
imp 4004 4020
imp 4021 89
imp 4022 89
imp 466 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
* 59 127
= 4032 17
imp 596 4033
imp 4031 4034
imp 3997 4035
imp 3966 4036
imp 3964 4037
all 4038
all 4039
all 4040
all 4041
all 4042
all 4043
all 4044
= 372 17
imp 4046 89
all 4047
imp 4048 89
imp 4049 191
imp 4033 89
imp 596 4051
imp 4052 89
imp 4053 89
imp 4031 4054
imp 4055 89
imp 4056 89
imp 3997 4057
imp 4058 89
imp 4059 89
imp 3966 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 3429 4074
imp 4075 89
imp 4050 4076
imp 4077 89
imp 4078 191
imp 4049 4079
all 4080
all 4081
all 4082
= 239 112
imp 4084 89
all 4085
imp 4086 89
= 5 0
imp 4087 4088
= 113 127
imp 4090 89
all 4091
imp 4092 89
+ 568 112
= 4094 426
imp 1091 491
all 4096
all 4097
= 495 1113
imp 4099 89
all 4100
imp 4101 89
+ 1118 240
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4102 4108
imp 4109 89
imp 4110 89
imp 4098 4111
imp 4112 89
imp 4113 89
imp 466 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
= 239 392
imp 4123 89
all 4124
imp 4125 89
+ 397 127
= 17 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4126 4132
imp 4133 89
imp 4134 89
imp 3973 4135
imp 4136 89
imp 4137 89
imp 466 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
* 59 240
= 4147 17
imp 4148 89
imp 596 4149
imp 4150 89
imp 4151 89
imp 4146 4152
imp 4153 89
imp 4154 89
imp 4122 4155
imp 4156 89
imp 4157 89
imp 4095 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4093 4172
imp 4173 89
imp 4089 4174
imp 4175 89
imp 4087 191
imp 4146 4054
imp 4178 89
imp 4179 89
imp 4122 4180
imp 4181 89
imp 4182 89
imp 4095 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4093 4197
imp 4198 89
imp 4177 4199
imp 4200 89
imp 4201 104
imp 4176 4202
all 4203
all 4204
all 4205
all 4206
= 18 112
imp 4093 4208
imp 132 4088
imp 4210 89
imp 4209 4211
imp 4212 89
imp 4093 3426
imp 132 191
imp 4215 89
imp 4214 4216
imp 4217 89
imp 4218 104
imp 4213 4219
all 4220
all 4221
all 4222
all 4223
* 5 568
s 4225
+ 4226 1
= 4227 477
imp 4228 89
all 4229
imp 4230 89
+ 482 4225
= 127 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4231 4237
imp 4238 89
imp 307 4239
imp 3288 4240
all 4241
all 4242
imp 4243 3770
imp 4244 89
imp 4245 89
imp 466 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 3782
all 4255
all 4256
* 5 426
s 4258
+ 4259 1
= 4260 477
imp 4261 89
all 4262
imp 4263 89
+ 482 4258
= 127 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
imp 307 4272
imp 3732 4273
all 4274
all 4275
imp 4276 3785
imp 4277 89
imp 4278 89
imp 466 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
* 5 411
s 4288
+ 4289 1
= 4290 477
imp 4291 89
all 4292
imp 4293 89
+ 482 4288
= 127 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4294 4300
imp 4301 89
imp 307 4302
imp 3800 4303
all 4304
all 4305
imp 4306 3819
imp 4307 89
imp 4308 89
imp 466 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
* 1 112
= 5 4318
imp 4319 89
imp 4317 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4287 4325
all 4326
all 4327
all 4328
imp 4306 3857
imp 4330 89
imp 4331 89
imp 466 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4317 104
imp 4340 4341
all 4342
all 4343
all 4344
all 4345
+ 127 112
s 4347
+ 4348 1
= 4349 568
imp 4350 89
all 4351
imp 4352 89
= 2494 449
imp 4354 89
all 4355
imp 4356 89
= 2928 406
imp 4357 4358
+ 449 1
= 4360 389
imp 4361 89
all 4362
imp 4363 89
imp 4364 436
imp 4365 89
imp 4359 4366
imp 4367 89
+ 648 1
= 4369 389
imp 4370 89
all 4371
imp 4372 89
imp 4373 447
= 2499 415
imp 2829 491
all 4376
all 4377
= 495 2834
imp 4379 89
all 4380
imp 4381 89
+ 2839 240
= 17 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 4382 4388
imp 4389 89
imp 4390 89
imp 4378 4391
imp 4392 89
imp 4393 89
imp 466 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 2947
imp 4403 89
imp 4404 89
imp 4375 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4357 4419
imp 4420 89
imp 4374 4421
imp 4422 89
* 5 415
s 4424
+ 4425 1
= 4426 477
imp 4427 89
all 4428
imp 4429 89
+ 482 4424
= 127 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4430 4436
imp 4437 89
imp 307 4438
imp 1091 4439
all 4440
all 4441
imp 4442 1127
imp 4443 89
imp 4444 89
imp 466 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
* 390 934
s 4454
= 7 4455
imp 4456 89
all 4457
imp 4458 89
* 1 4455
+ 4460 5
= 627 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
= 568 813
imp 4469 89
imp 4468 4470
imp 4471 89
imp 4472 89
imp 4453 4473
imp 4474 89
imp 4475 89
imp 1087 4476
imp 4477 89
imp 4478 89
imp 4423 4479
imp 4480 89
imp 4481 89
imp 4368 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4353 4499
imp 4353 89
imp 4501 4088
imp 4502 89
imp 4500 4503
imp 4504 89
imp 4468 815
imp 4506 89
imp 4507 89
imp 4453 4508
imp 4509 89
imp 4510 89
imp 1087 4511
imp 4512 89
imp 4513 89
imp 4423 4514
imp 4515 89
imp 4516 89
imp 4368 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4353 4534
imp 4501 191
imp 4536 89
imp 4535 4537
imp 4538 89
imp 4539 104
imp 4505 4540
all 4541
all 4542
all 4543
all 4544
all 4545
all 4546
all 4547
all 4548
= 7 568
imp 4550 89
all 4551
imp 4552 89
= 1745 449
imp 4554 89
all 4555
imp 4556 89
= 420 525
imp 4558 89
all 4559
imp 4560 89
= 427 765
imp 4561 4562
+ 525 1
= 4564 411
imp 4565 89
all 4566
imp 4567 89
imp 4568 436
imp 4569 89
imp 4563 4570
imp 4571 89
+ 1911 1
= 4573 411
imp 4574 89
all 4575
imp 4576 89
imp 4577 447
= 450 421
= 169 1628
imp 4580 89
all 4581
imp 4582 89
imp 4583 491
all 4584
all 4585
* 1527 5
s 4587
= 495 4588
imp 4589 89
all 4590
imp 4591 89
* 1 4588
+ 4593 240
= 17 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4592 4599
imp 4600 89
imp 4601 89
imp 4586 4602
imp 4603 89
imp 4604 89
imp 466 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 605
imp 4614 89
imp 4615 89
imp 4579 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4561 4630
imp 4631 89
imp 4578 4632
imp 4633 89
* 5 421
s 4635
+ 4636 1
= 4637 477
imp 4638 89
all 4639
imp 4640 89
+ 482 4635
= 127 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4641 4647
imp 4648 89
imp 307 4649
imp 1891 4650
all 4651
all 4652
imp 4653 1927
imp 4654 89
imp 4655 89
imp 466 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
* 794 741
s 4665
= 7 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 5
= 428 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
imp 4679 815
imp 4680 89
imp 4681 89
imp 4664 4682
imp 4683 89
imp 4684 89
imp 1887 4685
imp 4686 89
imp 4687 89
imp 4634 4688
imp 4689 89
imp 4690 89
imp 4572 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4557 4708
imp 4557 89
imp 4710 191
imp 4711 89
imp 4709 4712
imp 4713 89
imp 4714 869
imp 4715 89
imp 4716 89
imp 336 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4553 4725
all 4726
imp 4727 89
imp 3856 4728
imp 4729 89
imp 4730 89
imp 371 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 3818 4728
imp 4740 89
imp 4741 89
imp 371 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 104
imp 4739 4751
all 4752
all 4753
all 4754
all 4755
all 4756
all 4757
all 4758
all 4759
s 1723
* 4761 5
s 4762
= 495 4763
imp 4764 89
all 4765
imp 4766 89
* 1 4763
+ 4768 240
= 17 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4767 4774
imp 4775 89
= 7 794
imp 4777 89
all 4778
imp 4779 89
imp 4780 1999
all 4781
imp 4782 89
imp 4776 4783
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
= 239 1725
imp 4795 89
all 4796
imp 4797 89
+ 1730 127
= 17 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4798 4804
imp 4805 89
imp 4806 2002
imp 4807 89
imp 4808 89
imp 371 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 2631 2014
imp 4817 4818
imp 4794 4819
all 4820
all 4821
all 4822
all 4823
all 4824
all 4825
all 4826
all 4827
all 4828
= 495 571
imp 4830 89
all 4831
imp 4832 89
+ 576 240
= 17 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
s 1139
* 4842 5
s 4843
= 372 4844
imp 4845 89
all 4846
imp 4847 89
* 1 4844
+ 4849 112
= 17 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4848 4855
imp 4856 89
= 7 2154
imp 4858 89
all 4859
imp 4860 89
imp 4861 1683
all 4862
imp 4863 89
imp 4857 4864
imp 4865 89
imp 4866 89
imp 371 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 869
imp 4876 89
imp 4877 89
imp 336 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 1488 4886
all 4887
imp 4888 89
imp 4841 4889
imp 4890 89
imp 4891 89
imp 371 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 584 2384
imp 4901 89
imp 4902 89
imp 371 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 2014
imp 1722 4912
imp 4900 4913
all 4914
all 4915
all 4916
s 569
* 4918 5
s 4919
= 495 4920
imp 4921 89
all 4922
imp 4923 89
* 1 4920
+ 4925 240
= 17 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
= 7 1723
imp 4934 89
all 4935
imp 4936 89
imp 4937 4886
all 4938
imp 4939 89
imp 4933 4940
imp 4941 89
imp 4942 89
imp 371 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
= 239 4920
imp 4952 89
all 4953
imp 4954 89
+ 4925 127
= 17 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4955 4961
imp 4962 89
imp 4937 1708
all 4964
imp 4965 89
imp 4963 4966
imp 4967 89
imp 4968 89
imp 371 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
= 372 4920
imp 4978 89
all 4979
imp 4980 89
+ 4925 112
= 17 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 4981 4987
imp 4988 89
imp 4937 2381
all 4990
imp 4991 89
imp 4989 4992
imp 4993 89
imp 4994 89
imp 371 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 2014
imp 4977 5004
imp 4951 5005
all 5006
all 5007
all 5008
imp 4917 5009
all 5010
= 495 358
imp 5012 89
all 5013
imp 5014 89
+ 363 240
= 17 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5015 5021
imp 5022 89
s 648
* 5024 5
s 5025
= 372 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 112
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
= 7 1139
imp 5040 89
all 5041
imp 5042 89
= 414 525
imp 5044 89
all 5045
imp 5046 89
= 420 676
imp 5048 89
all 5049
imp 5050 89
= 427 795
imp 5051 5052
+ 676 1
= 5054 411
imp 5055 89
all 5056
imp 5057 89
imp 5058 436
imp 5059 89
imp 5053 5060
imp 5061 89
+ 2072 1
= 5063 411
imp 5064 89
all 5065
imp 5066 89
imp 5067 447
= 450 1628
v n29
= 169 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 491
all 5075
all 5076
s 467
* 5078 5
s 5079
= 495 5080
imp 5081 89
all 5082
imp 5083 89
* 1 5080
+ 5085 240
= 17 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5084 5091
imp 5092 89
imp 5093 89
imp 5077 5094
imp 5095 89
imp 5096 89
imp 466 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 605
imp 5106 89
imp 5107 89
imp 5069 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5051 5122
imp 5123 89
imp 5068 5124
imp 5125 89
* 5 1628
s 5127
+ 5128 1
= 5129 477
imp 5130 89
all 5131
imp 5132 89
+ 482 5127
= 127 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 307 5141
imp 745 5142
all 5143
all 5144
imp 5145 782
imp 5146 89
imp 5147 89
imp 466 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
* 794 451
s 5157
= 7 5158
imp 5159 89
all 5160
imp 5161 89
* 1 5158
+ 5163 5
= 1283 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5162 5169
imp 5170 89
imp 5171 815
imp 5172 89
imp 5173 89
imp 5156 5174
imp 5175 89
imp 5176 89
imp 740 5177
imp 5178 89
imp 5179 89
imp 5126 5180
imp 5181 89
imp 5182 89
imp 5062 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5047 5200
imp 5047 89
imp 5202 191
imp 5203 89
imp 5201 5204
imp 5205 89
imp 5206 869
imp 5207 89
imp 5208 89
imp 336 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5043 5217
all 5218
imp 5219 89
imp 5039 5220
imp 5221 89
imp 5222 89
imp 371 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 869
imp 5232 89
imp 5233 89
imp 336 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 388 5242
all 5243
imp 5244 89
imp 5023 5245
imp 5246 89
imp 5247 89
imp 371 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
= 239 358
imp 5257 89
all 5258
imp 5259 89
+ 363 127
= 17 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5260 5266
imp 5267 89
= 372 650
imp 5269 89
all 5270
imp 5271 89
+ 655 112
= 17 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5272 5278
imp 5279 89
= 7 934
imp 5281 89
all 5282
imp 5283 89
imp 5284 5217
all 5285
imp 5286 89
imp 5280 5287
imp 5288 89
imp 5289 89
imp 371 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 869
imp 5299 89
imp 5300 89
imp 336 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 388 5309
all 5310
imp 5311 89
imp 5268 5312
imp 5313 89
imp 5314 89
imp 371 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
s 3885
+ 5324 1
= 5325 449
imp 5326 89
all 5327
imp 5328 89
= 943 525
imp 5330 89
all 5331
imp 5332 89
+ 627 127
= 5334 765
imp 5333 5335
= 4564 415
imp 5337 89
all 5338
imp 5339 89
imp 5340 436
imp 5341 89
imp 5336 5342
imp 5343 89
= 4573 415
imp 5345 89
all 5346
imp 5347 89
imp 5348 447
= 1838 421
imp 1863 602
imp 5351 89
imp 5352 89
imp 4613 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5333 5370
imp 5371 89
imp 5349 5372
imp 5373 89
imp 1091 4650
all 5375
all 5376
imp 5377 1127
imp 5378 89
imp 5379 89
imp 466 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
* 533 741
s 5389
= 7 5390
imp 5391 89
all 5392
imp 5393 89
* 1 5390
+ 5395 5
= 428 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
imp 5403 815
imp 5404 89
imp 5405 89
imp 5388 5406
imp 5407 89
imp 5408 89
imp 1087 5409
imp 5410 89
imp 5411 89
imp 5374 5412
imp 5413 89
imp 5414 89
imp 5344 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5329 5432
imp 5329 89
imp 5434 191
imp 5435 89
imp 5433 5436
imp 5437 89
imp 5438 869
imp 5439 89
imp 5440 89
imp 336 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 388 5449
all 5450
imp 5451 89
imp 384 5452
imp 5453 89
imp 5454 89
imp 371 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 2014
imp 5323 5464
imp 5256 5465
all 5466
all 5467
all 5468
ind 4917
= 112 1
= 0 13
= 1 17
imp 388 1708
all 5474
imp 5475 89
imp 384 5476
imp 5477 89
imp 5478 89
imp 371 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 191
= 414 428
imp 5489 89
all 5490
imp 5491 89
= 420 1283
imp 5493 89
all 5494
imp 5495 89
= 427 451
imp 5496 5497
+ 1283 1
= 5499 411
imp 5500 89
all 5501
imp 5502 89
imp 5503 436
imp 5504 89
imp 5498 5505
imp 5506 89
+ 1780 1
= 5508 411
imp 5509 89
all 5510
imp 5511 89
imp 5512 447
= 450 1293
v n31
= 169 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 491
all 5520
all 5521
s 5070
* 5523 5
s 5524
= 495 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 240
= 17 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
imp 5538 89
imp 5522 5539
imp 5540 89
imp 5541 89
imp 466 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 605
imp 5551 89
imp 5552 89
imp 5514 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5496 5567
imp 5568 89
imp 5513 5569
imp 5570 89
* 5 1293
s 5572
+ 5573 1
= 5574 477
imp 5575 89
all 5576
imp 5577 89
+ 482 5572
= 127 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5578 5584
imp 5585 89
imp 307 5586
imp 745 5587
all 5588
all 5589
imp 5590 782
imp 5591 89
imp 5592 89
imp 466 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
* 794 1628
s 5602
= 7 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 5
= 496 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
imp 5616 815
imp 5617 89
imp 5618 89
imp 5601 5619
imp 5620 89
imp 5621 89
imp 740 5622
imp 5623 89
imp 5624 89
imp 5571 5625
imp 5626 89
imp 5627 89
imp 5507 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5492 5645
imp 5492 89
imp 5647 191
imp 5648 89
imp 5646 5649
imp 5650 89
imp 5651 869
imp 5652 89
imp 5653 89
imp 336 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 410 5662
all 5663
imp 5664 89
imp 405 5665
imp 5666 89
imp 5667 89
imp 371 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 869
imp 5677 89
imp 5678 89
imp 336 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 388 5687
all 5688
imp 5689 89
imp 384 5690
imp 5691 89
imp 5692 89
imp 371 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 191
all 5702
= 414 421
imp 5704 89
all 5705
imp 5706 89
= 420 1628
imp 5708 89
all 5709
imp 5710 89
= 427 1283
imp 5711 5712
+ 1628 1
= 5714 411
imp 5715 89
all 5716
imp 5717 89
imp 5718 436
imp 5719 89
imp 5713 5720
imp 5721 89
s 1628
+ 5723 1
= 5724 411
imp 5725 89
all 5726
imp 5727 89
imp 5728 447
= 450 467
v n32
= 169 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 491
all 5736
all 5737
s 1535
* 5739 5
s 5740
= 495 5741
imp 5742 89
all 5743
imp 5744 89
* 1 5741
+ 5746 240
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
imp 5754 89
imp 5738 5755
imp 5756 89
imp 5757 89
imp 466 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 605
imp 5767 89
imp 5768 89
imp 5730 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5711 5783
imp 5784 89
imp 5729 5785
imp 5786 89
* 794 496
s 5788
= 7 5789
imp 5790 89
all 5791
imp 5792 89
* 1 5789
+ 5794 5
= 1293 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5793 5800
imp 5801 89
imp 5802 815
imp 5803 89
imp 5804 89
imp 793 5805
imp 5806 89
imp 5807 89
imp 740 5808
imp 5809 89
imp 5810 89
imp 5787 5811
imp 5812 89
imp 5813 89
imp 5722 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5707 5831
imp 5707 89
imp 5833 191
imp 5834 89
imp 5832 5835
imp 5836 89
imp 5837 869
imp 5838 89
imp 5839 89
imp 336 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 410 5848
all 5849
imp 5850 89
imp 405 5851
imp 5852 89
imp 5853 89
imp 371 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 869
imp 5863 89
imp 5864 89
imp 336 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 388 5873
all 5874
imp 5875 89
imp 384 5876
imp 5877 89
imp 5878 89
imp 371 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 191
all 5888
all 5889
* 794 1293
s 5891
= 7 5892
imp 5893 89
all 5894
imp 5895 89
* 1 5892
+ 5897 5
= 467 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5896 5903
imp 5904 89
imp 5905 815
imp 5906 89
imp 5907 89
imp 793 5908
imp 5909 89
imp 5910 89
imp 740 5911
imp 5912 89
imp 5913 89
imp 626 5914
imp 5915 89
imp 5916 89
imp 440 5917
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
imp 5931 89
all 5932
imp 5933 89
imp 419 5934
imp 5935 848
imp 5936 89
imp 5937 869
imp 5938 89
imp 5939 89
imp 336 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 410 5948
all 5949
imp 5950 89
imp 405 5951
imp 5952 89
imp 5953 89
imp 371 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 869
imp 5963 89
imp 5964 89
imp 336 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 388 5973
all 5974
imp 5975 89
imp 384 5976
imp 5977 89
imp 5978 89
imp 371 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 191
all 5988
all 5989
all 5990
= 1285 803
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 801 5996
imp 5997 89
imp 5998 815
imp 5999 89
imp 6000 89
imp 793 6001
imp 6002 89
imp 6003 89
imp 740 6004
imp 6005 89
imp 6006 89
imp 626 6007
imp 6008 89
imp 6009 89
imp 440 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 419 6027
imp 6028 848
imp 6029 89
imp 6030 869
imp 6031 89
imp 6032 89
imp 336 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 410 6041
all 6042
imp 6043 89
imp 405 6044
imp 6045 89
imp 6046 89
imp 371 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 869
imp 6056 89
imp 6057 89
imp 336 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 388 6066
all 6067
imp 6068 89
imp 384 6069
imp 6070 89
imp 6071 89
imp 371 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 191
all 6081
all 6082
all 6083
all 6084
hyp
spec 925 426 6086
spec 6085 568 6087
spec 5991 240 6088
spec 5890 127 6089
spec 5703 112 6090
spec 5488 5 6091
mp 5323 6092 6086
refl 5
law 6094
subst 5473 5 0 6093 6095
= 0 2
= 1 5
imp 388 2381
all 6099
imp 6100 89
imp 384 6101
imp 6102 89
imp 6103 89
imp 371 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 191
= 929 627
imp 6114 89
all 6115
imp 6116 89
= 935 428
imp 6118 89
all 6119
imp 6120 89
= 940 741
imp 6121 6122
+ 428 1
= 6124 934
imp 6125 89
all 6126
imp 6127 89
imp 6128 436
imp 6129 89
imp 6123 6130
imp 6131 89
+ 1002 1
= 6133 934
imp 6134 89
all 6135
imp 6136 89
imp 6137 447
= 958 676
= 169 1293
imp 6140 89
all 6141
imp 6142 89
imp 6143 491
all 6144
all 6145
* 5723 5
s 6147
= 495 6148
imp 6149 89
all 6150
imp 6151 89
* 1 6148
+ 6153 240
= 17 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6152 6159
imp 6160 89
imp 6161 89
imp 6146 6162
imp 6163 89
imp 6164 89
imp 466 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 1032
imp 6174 89
imp 6175 89
imp 6139 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6121 6190
imp 6191 89
imp 6138 6192
imp 6193 89
* 5 676
s 6195
+ 6196 1
= 6197 477
imp 6198 89
all 6199
imp 6200 89
+ 482 6195
= 127 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6201 6207
imp 6208 89
imp 307 6209
imp 1091 6210
all 6211
all 6212
imp 6213 1127
imp 6214 89
imp 6215 89
imp 466 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
* 1139 421
s 6225
= 7 6226
imp 6227 89
all 6228
imp 6229 89
* 1 6226
+ 6231 5
= 795 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6230 6237
imp 6238 89
imp 6239 815
imp 6240 89
imp 6241 89
imp 6224 6242
imp 6243 89
imp 6244 89
imp 1087 6245
imp 6246 89
imp 6247 89
imp 6194 6248
imp 6249 89
imp 6250 89
imp 6132 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6117 6268
imp 6117 89
imp 6270 191
imp 6271 89
imp 6269 6272
imp 6273 89
imp 6274 869
imp 6275 89
imp 6276 89
imp 336 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 388 6285
all 6286
imp 6287 89
imp 384 6288
imp 6289 89
imp 6290 89
imp 371 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 191
all 6300
= 929 415
imp 6302 89
all 6303
imp 6304 89
= 935 421
imp 6306 89
all 6307
imp 6308 89
= 940 428
imp 6309 6310
= 431 934
imp 6312 89
all 6313
imp 6314 89
imp 6315 436
imp 6316 89
imp 6311 6317
imp 6318 89
= 442 934
imp 6320 89
all 6321
imp 6322 89
imp 6323 447
= 958 451
imp 524 1032
imp 6326 89
imp 6327 89
imp 6325 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6309 6342
imp 6343 89
imp 6324 6344
imp 6345 89
* 1139 795
s 6347
= 7 6348
imp 6349 89
all 6350
imp 6351 89
* 1 6348
+ 6353 5
= 676 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6352 6359
imp 6360 89
imp 6361 815
imp 6362 89
imp 6363 89
imp 1138 6364
imp 6365 89
imp 6366 89
imp 1087 6367
imp 6368 89
imp 6369 89
imp 6346 6370
imp 6371 89
imp 6372 89
imp 6319 6373
imp 6374 89
imp 6375 89
all 6376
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
imp 6305 6390
imp 6305 89
imp 6392 191
imp 6393 89
imp 6391 6394
imp 6395 89
imp 6396 869
imp 6397 89
imp 6398 89
imp 336 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 388 6407
all 6408
imp 6409 89
imp 384 6410
imp 6411 89
imp 6412 89
imp 371 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 191
all 6422
all 6423
* 1139 676
s 6425
= 7 6426
imp 6427 89
all 6428
imp 6429 89
* 1 6426
+ 6431 5
= 451 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 6430 6437
imp 6438 89
imp 6439 815
imp 6440 89
imp 6441 89
imp 1138 6442
imp 6443 89
imp 6444 89
imp 1087 6445
imp 6446 89
imp 6447 89
imp 1053 6448
imp 6449 89
imp 6450 89
imp 951 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 933 6468
imp 6469 1187
imp 6470 89
imp 6471 869
imp 6472 89
imp 6473 89
imp 336 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 388 6482
all 6483
imp 6484 89
imp 384 6485
imp 6486 89
imp 6487 89
imp 371 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 191
all 6497
all 6498
all 6499
= 1283 1147
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 1145 6505
imp 6506 89
imp 6507 815
imp 6508 89
imp 6509 89
imp 1138 6510
imp 6511 89
imp 6512 89
imp 1087 6513
imp 6514 89
imp 6515 89
imp 1053 6516
imp 6517 89
imp 6518 89
imp 951 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 933 6536
imp 6537 1187
imp 6538 89
imp 6539 869
imp 6540 89
imp 6541 89
imp 336 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 388 6550
all 6551
imp 6552 89
imp 384 6553
imp 6554 89
imp 6555 89
imp 371 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 191
all 6565
all 6566
all 6567
all 6568
spec 1220 426 6086
spec 6569 568 6570
spec 6500 240 6571
spec 6424 127 6572
spec 6301 112 6573
spec 6113 1 6574
mp 5463 6575 6086
refl 1
law 6577
subst 6098 1 0 6576 6578
+ 0 0
= 1 6580
add0 0
law 6582
refl 6580
law 6584
subst 6581 6580 0 6583 6585
subst 6097 0 1 6579 6586
subst 5472 0 5 6096 6587
imp 388 4886
all 6589
imp 6590 89
imp 384 6591
imp 6592 89
imp 6593 89
imp 371 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 191
spec 5703 261 6090
spec 6603 17 6604
mp 5256 6605 6086
subst 5471 0 8 6588 6606
intro 6607
intro 6608
intro 6609
gen 6610
gen 6611
gen 6612
mp 5469 5470 6613
= 7 389
imp 6615 89
all 6616
imp 6617 89
s 533
* 6619 5
s 6620
= 372 6621
imp 6622 89
all 6623
imp 6624 89
* 1 6621
+ 6626 112
= 17 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6625 6632
imp 6633 89
= 7 766
imp 6635 89
all 6636
imp 6637 89
* 5 467
s 6639
+ 6640 1
= 6641 477
imp 6642 89
all 6643
imp 6644 89
+ 482 6639
= 127 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6645 6651
imp 6652 89
imp 307 6653
imp 745 6654
all 6655
all 6656
imp 6657 782
imp 6658 89
imp 6659 89
imp 466 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 5805
imp 6669 89
imp 6670 89
imp 740 6671
imp 6672 89
imp 6673 89
imp 5787 6674
imp 6675 89
imp 6676 89
imp 5722 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 5707 6694
imp 6695 5835
imp 6696 89
imp 6697 869
imp 6698 89
imp 6699 89
imp 336 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6638 6708
all 6709
imp 6710 89
imp 6634 6711
imp 6712 89
imp 6713 89
imp 371 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 869
imp 6723 89
imp 6724 89
imp 336 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6618 6733
all 6734
imp 6735 89
imp 4019 6736
imp 6737 89
imp 6738 89
imp 371 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
s 390
* 6748 5
s 6749
= 372 6750
imp 6751 89
all 6752
imp 6753 89
* 1 6750
+ 6755 112
= 17 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6754 6761
imp 6762 89
= 7 1111
imp 6764 89
all 6765
imp 6766 89
+ 112 449
s 6768
+ 6769 1
= 6770 415
imp 6771 89
all 6772
imp 6773 89
= 495 525
imp 6775 89
all 6776
imp 6777 89
imp 6778 632
= 4564 240
imp 6780 89
all 6781
imp 6782 89
+ 421 112
= 6784 411
= 239 4588
imp 6786 89
all 6787
imp 6788 89
+ 4593 127
= 17 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6789 6795
imp 6796 89
imp 6797 89
imp 4586 6798
imp 6799 89
imp 6800 89
imp 466 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 716
imp 6810 89
imp 6811 89
imp 675 6812
imp 6813 89
imp 6814 89
imp 6785 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6783 6829
imp 6830 89
imp 6779 6831
imp 6832 89
imp 998 761
all 6834
all 6835
imp 6836 1018
imp 6837 89
imp 6838 89
imp 466 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 818
imp 6848 89
imp 6849 89
imp 6833 6850
imp 6851 89
imp 6852 89
imp 626 6853
imp 6854 89
imp 6855 89
imp 440 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6774 6873
imp 6774 89
imp 6875 191
imp 6876 89
imp 6874 6877
imp 6878 89
imp 6879 869
imp 6880 89
imp 6881 89
imp 336 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6767 6890
all 6891
imp 6892 89
imp 6763 6893
imp 6894 89
imp 6895 89
imp 371 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
= 127 8
imp 6905 89
imp 6904 6906
imp 6907 89
imp 6908 89
imp 6747 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
= 372 4763
imp 6917 89
all 6918
imp 6919 89
+ 4768 112
= 17 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6920 6926
imp 6927 89
s 2154
* 6929 5
s 6930
= 372 6931
imp 6932 89
all 6933
imp 6934 89
* 1 6931
+ 6936 112
= 17 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6935 6942
imp 6943 89
= 7 533
imp 6945 89
all 6946
imp 6947 89
imp 6948 5662
all 6949
imp 6950 89
imp 6944 6951
imp 6952 89
imp 6953 89
imp 371 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 869
imp 6963 89
imp 6964 89
imp 336 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 4780 6973
all 6974
imp 6975 89
imp 6928 6976
imp 6977 89
imp 6978 89
imp 371 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
s 766
* 6988 5
s 6989
= 372 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 112
= 17 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
= 7 1911
imp 7004 89
all 7005
imp 7006 89
= 414 795
imp 7008 89
all 7009
imp 7010 89
= 420 496
imp 7012 89
all 7013
imp 7014 89
= 427 1628
imp 7015 7016
+ 496 1
= 7018 411
imp 7019 89
all 7020
imp 7021 89
imp 7022 436
imp 7023 89
imp 7017 7024
imp 7025 89
+ 497 1
= 7027 411
imp 7028 89
all 7029
imp 7030 89
imp 7031 447
= 450 1285
v n33
= 169 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 491
all 7039
all 7040
s 5515
* 7042 5
s 7043
= 495 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 240
= 17 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
imp 7057 89
imp 7041 7058
imp 7059 89
imp 7060 89
imp 466 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 605
imp 7070 89
imp 7071 89
imp 7033 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7015 7086
imp 7087 89
imp 7032 7088
imp 7089 89
* 5 1285
s 7091
+ 7092 1
= 7093 477
imp 7094 89
all 7095
imp 7096 89
+ 482 7091
= 127 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7097 7103
imp 7104 89
imp 307 7105
imp 745 7106
all 7107
all 7108
imp 7109 782
imp 7110 89
imp 7111 89
imp 466 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 5908
imp 7121 89
imp 7122 89
imp 740 7123
imp 7124 89
imp 7125 89
imp 7090 7126
imp 7127 89
imp 7128 89
imp 7026 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7011 7146
imp 7011 89
imp 7148 191
imp 7149 89
imp 7147 7150
imp 7151 89
imp 7152 869
imp 7153 89
imp 7154 89
imp 336 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7007 7163
all 7164
imp 7165 89
imp 7003 7166
imp 7167 89
imp 7168 89
imp 371 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 869
imp 7178 89
imp 7179 89
imp 336 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 410 7188
all 7189
imp 7190 89
imp 4134 7191
imp 7192 89
imp 7193 89
imp 371 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
s 1111
* 7203 5
s 7204
= 372 7205
imp 7206 89
all 7207
imp 7208 89
* 1 7205
+ 7210 112
= 17 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7209 7216
imp 7217 89
= 7 648
imp 7219 89
all 7220
imp 7221 89
+ 112 934
s 7223
+ 7224 1
= 7225 765
imp 7226 89
all 7227
imp 7228 89
= 495 741
imp 7230 89
all 7231
imp 7232 89
imp 7233 632
= 1756 240
imp 7235 89
all 7236
imp 7237 89
+ 795 112
= 7239 411
= 239 1782
imp 7241 89
all 7242
imp 7243 89
+ 1787 127
= 17 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7244 7250
imp 7251 89
imp 7252 89
imp 1779 7253
imp 7254 89
imp 7255 89
imp 466 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 716
imp 7265 89
imp 7266 89
imp 675 7267
imp 7268 89
imp 7269 89
imp 7240 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7238 7284
imp 7285 89
imp 7234 7286
imp 7287 89
imp 680 1358
all 7289
all 7290
imp 7291 699
imp 7292 89
imp 7293 89
imp 466 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 1390
imp 7303 89
imp 7304 89
imp 7288 7305
imp 7306 89
imp 7307 89
imp 1342 7308
imp 7309 89
imp 7310 89
imp 1276 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7229 7328
imp 7229 89
imp 7330 191
imp 7331 89
imp 7329 7332
imp 7333 89
imp 7334 869
imp 7335 89
imp 7336 89
imp 336 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7222 7345
all 7346
imp 7347 89
imp 7218 7348
imp 7349 89
imp 7350 89
imp 371 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7359 2015
imp 7360 89
imp 7361 89
imp 7202 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 6987 7370
imp 1241 6733
all 7372
imp 7373 89
imp 1237 7374
imp 7375 89
imp 7376 89
imp 371 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
s 1911
* 7386 5
s 7387
= 372 7388
imp 7389 89
all 7390
imp 7391 89
* 1 7388
+ 7393 112
= 17 7394
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 7392 7399
imp 7400 89
= 7 1765
imp 7402 89
all 7403
imp 7404 89
= 414 676
imp 7406 89
all 7407
imp 7408 89
= 420 1293
imp 7410 89
all 7411
imp 7412 89
= 427 496
imp 7413 7414
+ 1293 1
= 7416 411
imp 7417 89
all 7418
imp 7419 89
imp 7420 436
imp 7421 89
imp 7415 7422
imp 7423 89
+ 1294 1
= 7425 411
imp 7426 89
all 7427
imp 7428 89
imp 7429 447
= 450 5070
v n34
= 169 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 491
all 7437
all 7438
s 5731
* 7440 5
s 7441
= 495 7442
imp 7443 89
all 7444
imp 7445 89
* 1 7442
+ 7447 240
= 17 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7446 7453
imp 7454 89
imp 7455 89
imp 7439 7456
imp 7457 89
imp 7458 89
imp 466 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 605
imp 7468 89
imp 7469 89
imp 7431 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7413 7484
imp 7485 89
imp 7430 7486
imp 7487 89
* 5 5070
s 7489
+ 7490 1
= 7491 477
imp 7492 89
all 7493
imp 7494 89
+ 482 7489
= 127 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7495 7501
imp 7502 89
imp 307 7503
imp 745 7504
all 7505
all 7506
imp 7507 782
imp 7508 89
imp 7509 89
imp 466 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
* 794 467
s 7519
= 7 7520
imp 7521 89
all 7522
imp 7523 89
* 1 7520
+ 7525 5
= 1285 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 7524 7531
imp 7532 89
imp 7533 815
imp 7534 89
imp 7535 89
imp 7518 7536
imp 7537 89
imp 7538 89
imp 740 7539
imp 7540 89
imp 7541 89
imp 7488 7542
imp 7543 89
imp 7544 89
imp 7424 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7409 7562
imp 7409 89
imp 7564 191
imp 7565 89
imp 7563 7566
imp 7567 89
imp 7568 869
imp 7569 89
imp 7570 89
imp 336 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7405 7579
all 7580
imp 7581 89
imp 7401 7582
imp 7583 89
imp 7584 89
imp 371 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 869
imp 7594 89
imp 7595 89
imp 336 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 1488 7604
all 7605
imp 7606 89
imp 1484 7607
imp 7608 89
imp 7609 89
imp 371 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
= 1745 525
imp 7619 89
all 7620
imp 7621 89
imp 1891 5142
all 7623
all 7624
imp 7625 1927
imp 7626 89
imp 7627 89
imp 466 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 5174
imp 7637 89
imp 7638 89
imp 1887 7639
imp 7640 89
imp 7641 89
imp 5126 7642
imp 7643 89
imp 7644 89
imp 5062 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7622 7662
imp 7622 89
imp 7664 191
imp 7665 89
imp 7663 7666
imp 7667 89
imp 7668 869
imp 7669 89
imp 7670 89
imp 336 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 5043 7679
all 7680
imp 7681 89
imp 5039 7682
imp 7683 89
imp 7684 89
imp 371 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 2015
imp 7694 89
imp 7695 89
imp 7618 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7385 7704
all 7705
imp 1257 7163
all 7707
imp 7708 89
imp 1253 7709
imp 7710 89
imp 7711 89
imp 371 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 869
imp 7721 89
imp 7722 89
imp 336 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 1241 7731
all 7732
imp 7733 89
imp 1237 7734
imp 7735 89
imp 7736 89
imp 371 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
= 414 451
imp 7746 89
all 7747
imp 7748 89
= 420 467
imp 7750 89
all 7751
imp 7752 89
= 427 1293
imp 7753 7754
+ 467 1
= 7756 411
imp 7757 89
all 7758
imp 7759 89
imp 7760 436
imp 7761 89
imp 7755 7762
imp 7763 89
+ 5078 1
= 7765 411
imp 7766 89
all 7767
imp 7768 89
imp 7769 447
= 450 1535
v n35
= 169 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 491
all 7777
all 7778
s 7034
* 7780 5
s 7781
= 495 7782
imp 7783 89
all 7784
imp 7785 89
* 1 7782
+ 7787 240
= 17 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7786 7793
imp 7794 89
imp 7795 89
imp 7779 7796
imp 7797 89
imp 7798 89
imp 466 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 605
imp 7808 89
imp 7809 89
imp 7771 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 7753 7824
imp 7825 89
imp 7770 7826
imp 7827 89
* 5 1535
s 7829
+ 7830 1
= 7831 477
imp 7832 89
all 7833
imp 7834 89
+ 482 7829
= 127 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7835 7841
imp 7842 89
imp 307 7843
imp 745 7844
all 7845
all 7846
imp 7847 782
imp 7848 89
imp 7849 89
imp 466 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
* 794 1285
s 7859
= 7 7860
imp 7861 89
all 7862
imp 7863 89
* 1 7860
+ 7865 5
= 5070 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7864 7871
imp 7872 89
imp 7873 815
imp 7874 89
imp 7875 89
imp 7858 7876
imp 7877 89
imp 7878 89
imp 740 7879
imp 7880 89
imp 7881 89
imp 7828 7882
imp 7883 89
imp 7884 89
imp 7764 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7749 7902
imp 7749 89
imp 7904 191
imp 7905 89
imp 7903 7906
imp 7907 89
imp 7908 869
imp 7909 89
imp 7910 89
imp 336 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 1507 7919
all 7920
imp 7921 89
imp 1503 7922
imp 7923 89
imp 7924 89
imp 371 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 869
imp 7934 89
imp 7935 89
imp 336 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 1488 7944
all 7945
imp 7946 89
imp 1484 7947
imp 7948 89
imp 7949 89
imp 371 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
= 1745 741
imp 7959 89
all 7960
imp 7961 89
imp 1891 1607
all 7963
all 7964
imp 7965 1927
imp 7966 89
imp 7967 89
imp 466 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 1640
imp 7977 89
imp 7978 89
imp 1887 7979
imp 7980 89
imp 7981 89
imp 1591 7982
imp 7983 89
imp 7984 89
imp 1526 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 7962 8002
imp 7962 89
imp 8004 191
imp 8005 89
imp 8003 8006
imp 8007 89
imp 8008 869
imp 8009 89
imp 8010 89
imp 336 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 1742 8019
all 8020
imp 8021 89
imp 1738 8022
imp 8023 89
imp 8024 89
imp 371 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 8033 2015
imp 8034 89
imp 8035 89
imp 7958 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 7745 8044
all 8045
all 8046
imp 1372 7536
imp 8048 89
imp 8049 89
imp 740 8050
imp 8051 89
imp 8052 89
imp 7488 8053
imp 8054 89
imp 8055 89
imp 7424 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 7409 8073
imp 8074 7566
imp 8075 89
imp 8076 869
imp 8077 89
imp 8078 89
imp 336 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 1257 8087
all 8088
imp 8089 89
imp 1253 8090
imp 8091 89
imp 8092 89
imp 371 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8101 869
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
imp 1241 8112
all 8113
imp 8114 89
imp 1237 8115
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
= 414 1283
imp 8127 89
all 8128
imp 8129 89
= 420 1285
imp 8131 89
all 8132
imp 8133 89
= 427 467
imp 8134 8135
+ 1285 1
= 8137 411
imp 8138 89
all 8139
imp 8140 89
imp 8141 436
imp 8142 89
imp 8136 8143
imp 8144 89
+ 1543 1
= 8146 411
imp 8147 89
all 8148
imp 8149 89
imp 8150 447
= 450 5515
v n36
= 169 8153
imp 8154 89
all 8155
imp 8156 89
imp 8157 491
all 8158
all 8159
s 7432
* 8161 5
s 8162
= 495 8163
imp 8164 89
all 8165
imp 8166 89
* 1 8163
+ 8168 240
= 17 8169
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 8167 8174
imp 8175 89
imp 8176 89
imp 8160 8177
imp 8178 89
imp 8179 89
imp 466 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 605
imp 8189 89
imp 8190 89
imp 8152 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8134 8205
imp 8206 89
imp 8151 8207
imp 8208 89
* 794 5070
s 8210
= 7 8211
imp 8212 89
all 8213
imp 8214 89
* 1 8211
+ 8216 5
= 1535 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8215 8222
imp 8223 89
imp 8224 815
imp 8225 89
imp 8226 89
imp 1621 8227
imp 8228 89
imp 8229 89
imp 740 8230
imp 8231 89
imp 8232 89
imp 8209 8233
imp 8234 89
imp 8235 89
imp 8145 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8130 8253
imp 8130 89
imp 8255 191
imp 8256 89
imp 8254 8257
imp 8258 89
imp 8259 869
imp 8260 89
imp 8261 89
imp 336 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 1507 8270
all 8271
imp 8272 89
imp 1503 8273
imp 8274 89
imp 8275 89
imp 371 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 869
imp 8285 89
imp 8286 89
imp 336 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 1488 8295
all 8296
imp 8297 89
imp 1484 8298
imp 8299 89
imp 8300 89
imp 371 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
= 1745 428
imp 8310 89
all 8311
imp 8312 89
imp 1938 5619
imp 8314 89
imp 8315 89
imp 1887 8316
imp 8317 89
imp 8318 89
imp 5571 8319
imp 8320 89
imp 8321 89
imp 5507 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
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
imp 8313 8339
imp 8313 89
imp 8341 191
imp 8342 89
imp 8340 8343
imp 8344 89
imp 8345 869
imp 8346 89
imp 8347 89
imp 336 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 1742 8356
all 8357
imp 8358 89
imp 1738 8359
imp 8360 89
imp 8361 89
imp 371 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 2015
imp 8371 89
imp 8372 89
imp 8309 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8126 8381
all 8382
all 8383
all 8384
imp 1372 7876
imp 8386 89
imp 8387 89
imp 740 8388
imp 8389 89
imp 8390 89
imp 1342 8391
imp 8392 89
imp 8393 89
imp 1276 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 1261 8411
imp 8412 1420
imp 8413 89
imp 8414 869
imp 8415 89
imp 8416 89
imp 336 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 1257 8425
all 8426
imp 8427 89
imp 1253 8428
imp 8429 89
imp 8430 89
imp 371 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 869
imp 8440 89
imp 8441 89
imp 336 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 1241 8450
all 8451
imp 8452 89
imp 1237 8453
imp 8454 89
imp 8455 89
imp 371 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
* 794 1535
s 8465
= 7 8466
imp 8467 89
all 8468
imp 8469 89
* 1 8466
+ 8471 5
= 5515 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8470 8477
imp 8478 89
imp 8479 815
imp 8480 89
imp 8481 89
imp 1621 8482
imp 8483 89
imp 8484 89
imp 740 8485
imp 8486 89
imp 8487 89
imp 1591 8488
imp 8489 89
imp 8490 89
imp 1526 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 1511 8508
imp 8509 1670
imp 8510 89
imp 8511 869
imp 8512 89
imp 8513 89
imp 336 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 1507 8522
all 8523
imp 8524 89
imp 1503 8525
imp 8526 89
imp 8527 89
imp 371 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 869
imp 8537 89
imp 8538 89
imp 336 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 1488 8547
all 8548
imp 8549 89
imp 1484 8550
imp 8551 89
imp 8552 89
imp 371 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 1938 5805
imp 8562 89
imp 8563 89
imp 1887 8564
imp 8565 89
imp 8566 89
imp 1828 8567
imp 8568 89
imp 8569 89
imp 1764 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 1749 8587
imp 8588 1986
imp 8589 89
imp 8590 869
imp 8591 89
imp 8592 89
imp 336 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 1742 8601
all 8602
imp 8603 89
imp 1738 8604
imp 8605 89
imp 8606 89
imp 371 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8615 2015
imp 8616 89
imp 8617 89
imp 8561 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8464 8626
all 8627
all 8628
all 8629
all 8630
= 1535 1380
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 1378 8636
imp 8637 89
imp 8638 815
imp 8639 89
imp 8640 89
imp 1372 8641
imp 8642 89
imp 8643 89
imp 740 8644
imp 8645 89
imp 8646 89
imp 1342 8647
imp 8648 89
imp 8649 89
imp 1276 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 1261 8667
imp 8668 1420
imp 8669 89
imp 8670 869
imp 8671 89
imp 8672 89
imp 336 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 1257 8681
all 8682
imp 8683 89
imp 1253 8684
imp 8685 89
imp 8686 89
imp 371 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 869
imp 8696 89
imp 8697 89
imp 336 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 1241 8706
all 8707
imp 8708 89
imp 1237 8709
imp 8710 89
imp 8711 89
imp 371 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
= 5731 1630
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 1627 8725
imp 8726 89
imp 8727 815
imp 8728 89
imp 8729 89
imp 1621 8730
imp 8731 89
imp 8732 89
imp 740 8733
imp 8734 89
imp 8735 89
imp 1591 8736
imp 8737 89
imp 8738 89
imp 1526 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 1511 8756
imp 8757 1670
imp 8758 89
imp 8759 869
imp 8760 89
imp 8761 89
imp 336 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 1507 8770
all 8771
imp 8772 89
imp 1503 8773
imp 8774 89
imp 8775 89
imp 371 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 869
imp 8785 89
imp 8786 89
imp 336 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 1488 8795
all 8796
imp 8797 89
imp 1484 8798
imp 8799 89
imp 8800 89
imp 371 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
= 467 1946
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 1944 8814
imp 8815 89
imp 8816 815
imp 8817 89
imp 8818 89
imp 1938 8819
imp 8820 89
imp 8821 89
imp 1887 8822
imp 8823 89
imp 8824 89
imp 1828 8825
imp 8826 89
imp 8827 89
imp 1764 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 1749 8845
imp 8846 1986
imp 8847 89
imp 8848 869
imp 8849 89
imp 8850 89
imp 336 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 1742 8859
all 8860
imp 8861 89
imp 1738 8862
imp 8863 89
imp 8864 89
imp 371 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 2015
imp 8874 89
imp 8875 89
imp 8809 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8720 8884
all 8885
all 8886
all 8887
all 8888
all 8889
spec 2033 411 6086
spec 8890 426 8891
spec 8631 568 8892
spec 8385 240 8893
spec 8047 238 8894
spec 7706 112 8895
spec 7371 17 8896
mp 4951 8897 6086
= 112 18
+ 112 17
= 127 8900
= 372 1913
imp 8902 89
all 8903
imp 8904 89
+ 1918 112
= 17 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 8905 8911
imp 8912 89
= 7 741
imp 8914 89
all 8915
imp 8916 89
imp 8917 7579
all 8918
imp 8919 89
imp 8913 8920
imp 8921 89
imp 8922 89
imp 371 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 869
imp 8932 89
imp 8933 89
imp 336 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 1257 8942
all 8943
imp 8944 89
imp 1126 8945
imp 8946 89
imp 8947 89
imp 371 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
+ 112 627
s 8957
+ 8958 1
= 8959 525
imp 8960 89
all 8961
imp 8962 89
= 495 428
imp 8964 89
all 8965
imp 8966 89
imp 8967 632
= 6124 240
imp 8969 89
all 8970
imp 8971 89
+ 676 112
= 8973 411
= 239 6148
imp 8975 89
all 8976
imp 8977 89
+ 6153 127
= 17 8979
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8978 8984
imp 8985 89
imp 8986 89
imp 6146 8987
imp 8988 89
imp 8989 89
imp 466 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 716
imp 8999 89
imp 9000 89
imp 675 9001
imp 9002 89
imp 9003 89
imp 8974 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 8972 9018
imp 9019 89
imp 8968 9020
imp 9021 89
imp 963 5142
all 9023
all 9024
imp 9025 1852
imp 9026 89
imp 9027 89
imp 466 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 5174
imp 9037 89
imp 9038 89
imp 9022 9039
imp 9040 89
imp 9041 89
imp 5126 9042
imp 9043 89
imp 9044 89
imp 5062 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 8963 9062
imp 8963 89
imp 9064 191
imp 9065 89
imp 9063 9066
imp 9067 89
imp 9068 869
imp 9069 89
imp 9070 89
imp 336 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 5284 9079
all 9080
imp 9081 89
imp 5280 9082
imp 9083 89
imp 9084 89
imp 371 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
= 240 8
imp 9094 89
imp 9093 9095
imp 9096 89
imp 9097 89
imp 8956 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
+ 569 1
s 794
* 9107 5
s 9108
= 9106 9109
imp 9110 89
all 9111
imp 9112 89
* 1 9109
+ 9114 568
= 17 9115
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 9113 9120
imp 9121 89
= 7 390
imp 9123 89
all 9124
imp 9125 89
= 372 535
imp 9127 89
all 9128
imp 9129 89
+ 540 112
= 17 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9130 9136
imp 9137 89
= 7 765
imp 9139 89
all 9140
imp 9141 89
imp 9142 6708
all 9143
imp 9144 89
imp 9138 9145
imp 9146 89
imp 9147 89
imp 371 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 869
imp 9157 89
imp 9158 89
imp 336 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9126 9167
all 9168
imp 9169 89
imp 9122 9170
imp 9171 89
imp 9172 89
imp 371 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
= 372 768
imp 9182 89
all 9183
imp 9184 89
+ 773 112
= 17 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9185 9191
imp 9192 89
= 7 525
imp 9194 89
all 9195
imp 9196 89
imp 9197 7163
all 9198
imp 9199 89
imp 9193 9200
imp 9201 89
imp 9202 89
imp 371 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9211 869
imp 9212 89
imp 9213 89
imp 336 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 6767 9222
all 9223
imp 9224 89
imp 6763 9225
imp 9226 89
imp 9227 89
imp 371 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
= 372 2834
imp 9237 89
all 9238
imp 9239 89
+ 2839 112
= 17 9241
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 9240 9246
imp 9247 89
= 7 428
imp 9249 89
all 9250
imp 9251 89
imp 9252 7919
all 9253
imp 9254 89
imp 9248 9255
imp 9256 89
imp 9257 89
imp 371 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 869
imp 9267 89
imp 9268 89
imp 336 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 5284 9277
all 9278
imp 9279 89
imp 2569 9280
imp 9281 89
imp 9282 89
imp 371 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
+ 112 415
s 9292
+ 9293 1
= 9294 741
imp 9295 89
all 9296
imp 9297 89
= 495 421
imp 9299 89
all 9300
imp 9301 89
imp 9302 632
= 431 240
imp 9304 89
all 9305
imp 9306 89
+ 451 112
= 9308 411
= 239 499
imp 9310 89
all 9311
imp 9312 89
+ 504 127
= 17 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 9313 9319
imp 9320 89
imp 9321 89
imp 494 9322
imp 9323 89
imp 9324 89
imp 466 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 716
imp 9334 89
imp 9335 89
imp 675 9336
imp 9337 89
imp 9338 89
imp 9309 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9307 9353
imp 9354 89
imp 9303 9355
imp 9356 89
imp 2068 1607
all 9358
all 9359
imp 9360 2271
imp 9361 89
imp 9362 89
imp 466 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 1640
imp 9372 89
imp 9373 89
imp 9357 9374
imp 9375 89
imp 9376 89
imp 1591 9377
imp 9378 89
imp 9379 89
imp 1526 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9298 9397
imp 9298 89
imp 9399 191
imp 9400 89
imp 9398 9401
imp 9402 89
imp 9403 869
imp 9404 89
imp 9405 89
imp 336 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 1507 9414
all 9415
imp 9416 89
imp 1503 9417
imp 9418 89
imp 9419 89
imp 371 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 2015
imp 9429 89
imp 9430 89
imp 9291 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9236 9439
imp 1241 8942
all 9441
imp 9442 89
imp 1237 9443
imp 9444 89
imp 9445 89
imp 371 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
= 372 1004
imp 9455 89
all 9456
imp 9457 89
+ 1009 112
= 17 9459
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
imp 9458 9464
imp 9465 89
= 7 421
imp 9467 89
all 9468
imp 9469 89
* 5 5515
s 9471
+ 9472 1
= 9473 477
imp 9474 89
all 9475
imp 9476 89
+ 482 9471
= 127 9478
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 9477 9483
imp 9484 89
imp 307 9485
imp 745 9486
all 9487
all 9488
imp 9489 782
imp 9490 89
imp 9491 89
imp 466 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 8227
imp 9501 89
imp 9502 89
imp 740 9503
imp 9504 89
imp 9505 89
imp 8209 9506
imp 9507 89
imp 9508 89
imp 8145 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 8130 9526
imp 9527 8257
imp 9528 89
imp 9529 869
imp 9530 89
imp 9531 89
imp 336 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9470 9540
all 9541
imp 9542 89
imp 9466 9543
imp 9544 89
imp 9545 89
imp 371 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 869
imp 9555 89
imp 9556 89
imp 336 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 1488 9565
all 9566
imp 9567 89
imp 1484 9568
imp 9569 89
imp 9570 89
imp 371 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
= 372 3895
imp 9580 89
all 9581
imp 9582 89
+ 3900 112
= 17 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9583 9589
imp 9590 89
= 7 415
imp 9592 89
all 9593
imp 9594 89
imp 1891 5587
all 9596
all 9597
imp 9598 1927
imp 9599 89
imp 9600 89
imp 466 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 5619
imp 9610 89
imp 9611 89
imp 1887 9612
imp 9613 89
imp 9614 89
imp 5571 9615
imp 9616 89
imp 9617 89
imp 5507 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 8313 9635
imp 9636 8343
imp 9637 89
imp 9638 869
imp 9639 89
imp 9640 89
imp 336 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9595 9649
all 9650
imp 9651 89
imp 9591 9652
imp 9653 89
imp 9654 89
imp 371 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 2015
imp 9664 89
imp 9665 89
imp 9579 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9454 9674
all 9675
imp 1257 7919
all 9677
imp 9678 89
imp 1253 9679
imp 9680 89
imp 9681 89
imp 371 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 869
imp 9691 89
imp 9692 89
imp 336 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 1241 9701
all 9702
imp 9703 89
imp 1237 9704
imp 9705 89
imp 9706 89
imp 371 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
= 414 1628
imp 9716 89
all 9717
imp 9718 89
= 420 5070
imp 9720 89
all 9721
imp 9722 89
= 427 1285
imp 9723 9724
+ 5070 1
= 9726 411
imp 9727 89
all 9728
imp 9729 89
imp 9730 436
imp 9731 89
imp 9725 9732
imp 9733 89
+ 5523 1
= 9735 411
imp 9736 89
all 9737
imp 9738 89
imp 9739 447
= 450 5731
v n37
= 169 9742
imp 9743 89
all 9744
imp 9745 89
imp 9746 491
all 9747
all 9748
s 7772
* 9750 5
s 9751
= 495 9752
imp 9753 89
all 9754
imp 9755 89
* 1 9752
+ 9757 240
= 17 9758
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9756 9763
imp 9764 89
imp 9765 89
imp 9749 9766
imp 9767 89
imp 9768 89
imp 466 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9777 605
imp 9778 89
imp 9779 89
imp 9741 9780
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
imp 9723 9794
imp 9795 89
imp 9740 9796
imp 9797 89
* 5 5731
s 9799
+ 9800 1
= 9801 477
imp 9802 89
all 9803
imp 9804 89
+ 482 9799
= 127 9806
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 9805 9811
imp 9812 89
imp 307 9813
imp 745 9814
all 9815
all 9816
imp 9817 782
imp 9818 89
imp 9819 89
imp 466 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 8482
imp 9829 89
imp 9830 89
imp 740 9831
imp 9832 89
imp 9833 89
imp 9798 9834
imp 9835 89
imp 9836 89
imp 9734 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9719 9854
imp 9719 89
imp 9856 191
imp 9857 89
imp 9855 9858
imp 9859 89
imp 9860 869
imp 9861 89
imp 9862 89
imp 336 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 1507 9871
all 9872
imp 9873 89
imp 1503 9874
imp 9875 89
imp 9876 89
imp 371 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 869
imp 9886 89
imp 9887 89
imp 336 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 1488 9896
all 9897
imp 9898 89
imp 1484 9899
imp 9900 89
imp 9901 89
imp 371 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
= 1745 421
imp 9911 89
all 9912
imp 9913 89
imp 1891 6654
all 9915
all 9916
imp 9917 1927
imp 9918 89
imp 9919 89
imp 466 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 5805
imp 9929 89
imp 9930 89
imp 1887 9931
imp 9932 89
imp 9933 89
imp 5787 9934
imp 9935 89
imp 9936 89
imp 5722 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9914 9954
imp 9914 89
imp 9956 191
imp 9957 89
imp 9955 9958
imp 9959 89
imp 9960 869
imp 9961 89
imp 9962 89
imp 336 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 1742 9971
all 9972
imp 9973 89
imp 1738 9974
imp 9975 89
imp 9976 89
imp 371 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9985 2015
imp 9986 89
imp 9987 89
imp 9910 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9715 9996
all 9997
all 9998
imp 1372 8227
imp 10000 89
imp 10001 89
imp 740 10002
imp 10003 89
imp 10004 89
imp 8209 10005
imp 10006 89
imp 10007 89
imp 8145 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 8130 10025
imp 10026 8257
imp 10027 89
imp 10028 869
imp 10029 89
imp 10030 89
imp 336 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 1257 10039
all 10040
imp 10041 89
imp 1253 10042
imp 10043 89
imp 10044 89
imp 371 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 869
imp 10054 89
imp 10055 89
imp 336 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 1241 10064
all 10065
imp 10066 89
imp 1237 10067
imp 10068 89
imp 10069 89
imp 371 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
= 414 496
imp 10079 89
all 10080
imp 10081 89
= 420 1535
imp 10083 89
all 10084
imp 10085 89
= 427 5070
imp 10086 10087
+ 1535 1
= 10089 411
imp 10090 89
all 10091
imp 10092 89
imp 10093 436
imp 10094 89
imp 10088 10095
imp 10096 89
+ 5739 1
= 10098 411
imp 10099 89
all 10100
imp 10101 89
imp 10102 447
= 450 7034
v n38
= 169 10105
imp 10106 89
all 10107
imp 10108 89
imp 10109 491
all 10110
all 10111
s 8153
* 10113 5
s 10114
= 495 10115
imp 10116 89
all 10117
imp 10118 89
* 1 10115
+ 10120 240
= 17 10121
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 10119 10126
imp 10127 89
imp 10128 89
imp 10112 10129
imp 10130 89
imp 10131 89
imp 466 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 605
imp 10141 89
imp 10142 89
imp 10104 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 10086 10157
imp 10158 89
imp 10103 10159
imp 10160 89
* 794 5515
s 10162
= 7 10163
imp 10164 89
all 10165
imp 10166 89
* 1 10163
+ 10168 5
= 5731 10169
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
imp 10167 10174
imp 10175 89
imp 10176 815
imp 10177 89
imp 10178 89
imp 1621 10179
imp 10180 89
imp 10181 89
imp 740 10182
imp 10183 89
imp 10184 89
imp 10161 10185
imp 10186 89
imp 10187 89
imp 10097 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10082 10205
imp 10082 89
imp 10207 191
imp 10208 89
imp 10206 10209
imp 10210 89
imp 10211 869
imp 10212 89
imp 10213 89
imp 336 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 1507 10222
all 10223
imp 10224 89
imp 1503 10225
imp 10226 89
imp 10227 89
imp 371 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 869
imp 10237 89
imp 10238 89
imp 336 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 1488 10247
all 10248
imp 10249 89
imp 1484 10250
imp 10251 89
imp 10252 89
imp 371 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
= 1745 795
imp 10262 89
all 10263
imp 10264 89
imp 1938 5908
imp 10266 89
imp 10267 89
imp 1887 10268
imp 10269 89
imp 10270 89
imp 7090 10271
imp 10272 89
imp 10273 89
imp 7026 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10265 10291
imp 10265 89
imp 10293 191
imp 10294 89
imp 10292 10295
imp 10296 89
imp 10297 869
imp 10298 89
imp 10299 89
imp 336 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 1742 10308
all 10309
imp 10310 89
imp 1738 10311
imp 10312 89
imp 10313 89
imp 371 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 10322 2015
imp 10323 89
imp 10324 89
imp 10261 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10078 10333
all 10334
all 10335
all 10336
imp 1372 8482
imp 10338 89
imp 10339 89
imp 740 10340
imp 10341 89
imp 10342 89
imp 1342 10343
imp 10344 89
imp 10345 89
imp 1276 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 1261 10363
imp 10364 1420
imp 10365 89
imp 10366 869
imp 10367 89
imp 10368 89
imp 336 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 1257 10377
all 10378
imp 10379 89
imp 1253 10380
imp 10381 89
imp 10382 89
imp 371 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 869
imp 10392 89
imp 10393 89
imp 336 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 1241 10402
all 10403
imp 10404 89
imp 1237 10405
imp 10406 89
imp 10407 89
imp 371 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
* 794 5731
s 10417
= 7 10418
imp 10419 89
all 10420
imp 10421 89
* 1 10418
+ 10423 5
= 7034 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 10422 10429
imp 10430 89
imp 10431 815
imp 10432 89
imp 10433 89
imp 1621 10434
imp 10435 89
imp 10436 89
imp 740 10437
imp 10438 89
imp 10439 89
imp 1591 10440
imp 10441 89
imp 10442 89
imp 1526 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 1511 10460
imp 10461 1670
imp 10462 89
imp 10463 869
imp 10464 89
imp 10465 89
imp 336 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 1507 10474
all 10475
imp 10476 89
imp 1503 10477
imp 10478 89
imp 10479 89
imp 371 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 869
imp 10489 89
imp 10490 89
imp 336 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 1488 10499
all 10500
imp 10501 89
imp 1484 10502
imp 10503 89
imp 10504 89
imp 371 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 1938 7536
imp 10514 89
imp 10515 89
imp 1887 10516
imp 10517 89
imp 10518 89
imp 1828 10519
imp 10520 89
imp 10521 89
imp 1764 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 1749 10539
imp 10540 1986
imp 10541 89
imp 10542 869
imp 10543 89
imp 10544 89
imp 336 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 1742 10553
all 10554
imp 10555 89
imp 1738 10556
imp 10557 89
imp 10558 89
imp 371 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 2015
imp 10568 89
imp 10569 89
imp 10513 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10416 10578
all 10579
all 10580
all 10581
all 10582
= 5731 1380
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 1378 10588
imp 10589 89
imp 10590 815
imp 10591 89
imp 10592 89
imp 1372 10593
imp 10594 89
imp 10595 89
imp 740 10596
imp 10597 89
imp 10598 89
imp 1342 10599
imp 10600 89
imp 10601 89
imp 1276 10602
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
imp 10616 89
all 10617
imp 10618 89
imp 1261 10619
imp 10620 1420
imp 10621 89
imp 10622 869
imp 10623 89
imp 10624 89
imp 336 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 1257 10633
all 10634
imp 10635 89
imp 1253 10636
imp 10637 89
imp 10638 89
imp 371 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 869
imp 10648 89
imp 10649 89
imp 336 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 1241 10658
all 10659
imp 10660 89
imp 1237 10661
imp 10662 89
imp 10663 89
imp 371 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
= 7432 1630
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
imp 1627 10677
imp 10678 89
imp 10679 815
imp 10680 89
imp 10681 89
imp 1621 10682
imp 10683 89
imp 10684 89
imp 740 10685
imp 10686 89
imp 10687 89
imp 1591 10688
imp 10689 89
imp 10690 89
imp 1526 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 1511 10708
imp 10709 1670
imp 10710 89
imp 10711 869
imp 10712 89
imp 10713 89
imp 336 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 1507 10722
all 10723
imp 10724 89
imp 1503 10725
imp 10726 89
imp 10727 89
imp 371 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 869
imp 10737 89
imp 10738 89
imp 336 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 1488 10747
all 10748
imp 10749 89
imp 1484 10750
imp 10751 89
imp 10752 89
imp 371 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
= 5070 1946
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 1944 10766
imp 10767 89
imp 10768 815
imp 10769 89
imp 10770 89
imp 1938 10771
imp 10772 89
imp 10773 89
imp 1887 10774
imp 10775 89
imp 10776 89
imp 1828 10777
imp 10778 89
imp 10779 89
imp 1764 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 1749 10797
imp 10798 1986
imp 10799 89
imp 10800 869
imp 10801 89
imp 10802 89
imp 336 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 1742 10811
all 10812
imp 10813 89
imp 1738 10814
imp 10815 89
imp 10816 89
imp 371 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 2015
imp 10826 89
imp 10827 89
imp 10761 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10672 10836
all 10837
all 10838
all 10839
all 10840
all 10841
spec 2033 406 6086
spec 10842 389 10843
spec 10583 411 10844
spec 10337 426 10845
spec 9999 568 10846
spec 9676 240 10847
spec 9440 112 10848
mp 9181 10849 6086
= 240 4347
= 568 2396
s 639
+ 10853 1
= 10854 428
imp 10855 89
all 10856
imp 10857 89
= 5054 1283
imp 10859 89
all 10860
imp 10861 89
+ 795 127
= 10863 451
imp 10862 10864
= 5499 676
imp 10866 89
all 10867
imp 10868 89
imp 10869 436
imp 10870 89
imp 10865 10871
imp 10872 89
= 5508 676
imp 10874 89
all 10875
imp 10876 89
imp 10877 447
+ 1628 112
= 10879 1293
= 239 5080
imp 10881 89
all 10882
imp 10883 89
+ 5085 127
= 17 10885
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
imp 10884 10890
imp 10891 89
imp 10892 89
imp 5077 10893
imp 10894 89
imp 10895 89
imp 466 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
imp 10904 602
imp 10905 89
imp 10906 89
imp 5550 10907
imp 10908 89
imp 10909 89
imp 10880 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10862 10924
imp 10925 89
imp 10878 10926
imp 10927 89
imp 1091 5587
all 10929
all 10930
imp 10931 1127
imp 10932 89
imp 10933 89
imp 466 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
* 2072 1628
s 10943
= 7 10944
imp 10945 89
all 10946
imp 10947 89
* 1 10944
+ 10949 5
= 496 10950
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
imp 10948 10955
imp 10956 89
imp 10957 815
imp 10958 89
imp 10959 89
imp 10942 10960
imp 10961 89
imp 10962 89
imp 1087 10963
imp 10964 89
imp 10965 89
imp 10928 10966
imp 10967 89
imp 10968 89
imp 10873 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10858 10986
imp 10858 89
imp 10988 191
imp 10989 89
imp 10987 10990
imp 10991 89
imp 10992 869
imp 10993 89
imp 10994 89
imp 336 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 1507 11003
all 11004
imp 11005 89
imp 3021 11006
imp 11007 89
imp 11008 89
imp 371 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
+ 449 406
s 11018
+ 11019 1
= 11020 627
imp 11021 89
all 11022
imp 11023 89
= 4564 428
imp 11025 89
all 11026
imp 11027 89
+ 765 127
= 11029 741
imp 11028 11030
= 6124 525
imp 11032 89
all 11033
imp 11034 89
imp 11035 436
imp 11036 89
imp 11031 11037
imp 11038 89
= 6133 525
imp 11040 89
all 11041
imp 11042 89
imp 11043 447
= 6784 676
imp 6809 602
imp 11046 89
imp 11047 89
imp 6173 11048
imp 11049 89
imp 11050 89
imp 11045 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 11028 11065
imp 11066 89
imp 11044 11067
imp 11068 89
imp 2829 6210
all 11070
all 11071
imp 11072 2848
imp 11073 89
imp 11074 89
imp 466 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
* 1911 421
s 11084
= 7 11085
imp 11086 89
all 11087
imp 11088 89
* 1 11085
+ 11090 5
= 795 11091
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
imp 11089 11096
imp 11097 89
imp 11098 815
imp 11099 89
imp 11100 89
imp 11083 11101
imp 11102 89
imp 11103 89
imp 2825 11104
imp 11105 89
imp 11106 89
imp 11069 11107
imp 11108 89
imp 11109 89
imp 11039 11110
imp 11111 89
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
imp 11124 89
all 11125
imp 11126 89
imp 11024 11127
imp 11024 89
imp 11129 191
imp 11130 89
imp 11128 11131
imp 11132 89
= 568 8
imp 11134 89
imp 11133 11135
imp 11136 89
imp 11137 89
imp 11017 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
= 3874 7205
imp 11146 89
all 11147
imp 11148 89
+ 7210 426
= 17 11150
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
imp 11149 11155
imp 11156 89
+ 415 112
s 11158
+ 11159 1
= 11160 525
imp 11161 89
all 11162
imp 11163 89
= 431 676
imp 11165 89
all 11166
imp 11167 89
+ 428 127
= 11169 795
imp 11168 11170
= 5054 421
imp 11172 89
all 11173
imp 11174 89
imp 11175 436
imp 11176 89
imp 11171 11177
imp 11178 89
= 5063 421
imp 11180 89
all 11181
imp 11182 89
imp 11183 447
= 9308 1628
imp 9333 602
imp 11186 89
imp 11187 89
imp 5105 11188
imp 11189 89
imp 11190 89
imp 11185 11191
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
imp 11168 11205
imp 11206 89
imp 11184 11207
imp 11208 89
imp 1091 5142
all 11210
all 11211
imp 11212 1127
imp 11213 89
imp 11214 89
imp 466 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
* 441 451
s 11224
= 7 11225
imp 11226 89
all 11227
imp 11228 89
* 1 11225
+ 11230 5
= 1283 11231
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 11229 11236
imp 11237 89
imp 11238 815
imp 11239 89
imp 11240 89
imp 11223 11241
imp 11242 89
imp 11243 89
imp 1087 11244
imp 11245 89
imp 11246 89
imp 11209 11247
imp 11248 89
imp 11249 89
imp 11179 11250
imp 11251 89
imp 11252 89
all 11253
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
imp 11164 11267
imp 11164 89
imp 11269 191
imp 11270 89
imp 11268 11271
imp 11272 89
imp 11273 869
imp 11274 89
imp 11275 89
imp 336 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 7222 11284
all 11285
imp 11286 89
imp 11157 11287
imp 11288 89
imp 11289 89
imp 371 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
s 958
+ 11299 1
= 11300 741
imp 11301 89
all 11302
imp 11303 89
= 1268 451
imp 11305 89
all 11306
imp 11307 89
+ 421 127
= 11309 676
imp 11308 11310
= 1518 795
imp 11312 89
all 11313
imp 11314 89
imp 11315 436
imp 11316 89
imp 11311 11317
imp 11318 89
= 1528 795
imp 11320 89
all 11321
imp 11322 89
imp 11323 447
+ 1283 112
= 11325 496
= 239 1296
imp 11327 89
all 11328
imp 11329 89
+ 1301 127
= 17 11331
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
imp 11330 11336
imp 11337 89
imp 11338 89
imp 1292 11339
imp 11340 89
imp 11341 89
imp 466 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 602
imp 11351 89
imp 11352 89
imp 1570 11353
imp 11354 89
imp 11355 89
imp 11326 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11308 11370
imp 11371 89
imp 11324 11372
imp 11373 89
imp 1091 1607
all 11375
all 11376
imp 11377 1127
imp 11378 89
imp 11379 89
imp 466 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
* 967 1283
s 11389
= 7 11390
imp 11391 89
all 11392
imp 11393 89
* 1 11390
+ 11395 5
= 1628 11396
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 11394 11401
imp 11402 89
imp 11403 815
imp 11404 89
imp 11405 89
imp 11388 11406
imp 11407 89
imp 11408 89
imp 1087 11409
imp 11410 89
imp 11411 89
imp 11374 11412
imp 11413 89
imp 11414 89
imp 11319 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11304 11432
imp 11304 89
imp 11434 191
imp 11435 89
imp 11433 11436
imp 11437 89
imp 11438 869
imp 11439 89
imp 11440 89
imp 336 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 5043 11449
all 11450
imp 11451 89
imp 5039 11452
imp 11453 89
imp 11454 89
imp 371 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
= 239 3895
imp 11464 89
all 11465
imp 11466 89
+ 3900 127
= 17 11468
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 11467 11473
imp 11474 89
s 1838
+ 11476 1
= 11477 421
imp 11478 89
all 11479
imp 11480 89
= 1518 1628
imp 11482 89
all 11483
imp 11484 89
+ 676 127
= 11486 1283
imp 11485 11487
= 5714 451
imp 11489 89
all 11490
imp 11491 89
imp 11492 436
imp 11493 89
imp 11488 11494
imp 11495 89
= 5724 451
imp 11497 89
all 11498
imp 11499 89
imp 11500 447
+ 496 112
= 11502 467
= 239 1545
imp 11504 89
all 11505
imp 11506 89
+ 1550 127
= 17 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
imp 11507 11513
imp 11514 89
imp 11515 89
imp 1542 11516
imp 11517 89
imp 11518 89
imp 466 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 602
imp 11528 89
imp 11529 89
imp 5766 11530
imp 11531 89
imp 11532 89
imp 11503 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11485 11547
imp 11548 89
imp 11501 11549
imp 11550 89
imp 1091 6654
all 11552
all 11553
imp 11554 1127
imp 11555 89
imp 11556 89
imp 466 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
* 1527 496
s 11566
= 7 11567
imp 11568 89
all 11569
imp 11570 89
* 1 11567
+ 11572 5
= 1293 11573
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 11571 11578
imp 11579 89
imp 11580 815
imp 11581 89
imp 11582 89
imp 11565 11583
imp 11584 89
imp 11585 89
imp 1087 11586
imp 11587 89
imp 11588 89
imp 11551 11589
imp 11590 89
imp 11591 89
imp 11496 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11481 11609
imp 11481 89
imp 11611 191
imp 11612 89
imp 11610 11613
imp 11614 89
imp 11615 869
imp 11616 89
imp 11617 89
imp 336 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 9595 11626
all 11627
imp 11628 89
imp 11475 11629
imp 11630 89
imp 11631 89
imp 371 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
+ 934 449
s 11641
+ 11642 1
= 11643 415
imp 11644 89
all 11645
imp 11646 89
= 1756 421
imp 11648 89
all 11649
imp 11650 89
+ 525 127
= 11652 428
imp 11651 11653
= 431 741
imp 11655 89
all 11656
imp 11657 89
imp 11658 436
imp 11659 89
imp 11654 11660
imp 11661 89
= 442 741
imp 11663 89
all 11664
imp 11665 89
imp 11666 447
= 7239 451
imp 7264 602
imp 11669 89
imp 11670 89
imp 524 11671
imp 11672 89
imp 11673 89
imp 11668 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 11651 11688
imp 11689 89
imp 11667 11690
imp 11691 89
* 1765 795
s 11693
= 7 11694
imp 11695 89
all 11696
imp 11697 89
* 1 11694
+ 11699 5
= 676 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11698 11705
imp 11706 89
imp 11707 815
imp 11708 89
imp 11709 89
imp 6847 11710
imp 11711 89
imp 11712 89
imp 6833 11713
imp 11714 89
imp 11715 89
imp 11692 11716
imp 11717 89
imp 11718 89
imp 11662 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11647 11736
imp 11647 89
imp 11738 191
imp 11739 89
imp 11737 11740
imp 11741 89
imp 11742 2015
imp 11743 89
imp 11744 89
imp 11640 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 11463 11753
imp 1241 11003
all 11755
imp 11756 89
imp 1237 11757
imp 11758 89
imp 11759 89
imp 371 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
s 2257
+ 11769 1
= 11770 795
imp 11771 89
all 11772
imp 11773 89
= 5499 496
imp 11775 89
all 11776
imp 11777 89
+ 451 127
= 11779 1628
imp 11778 11780
= 7018 1283
imp 11782 89
all 11783
imp 11784 89
imp 11785 436
imp 11786 89
imp 11781 11787
imp 11788 89
= 7027 1283
imp 11790 89
all 11791
imp 11792 89
imp 11793 447
+ 1293 112
= 11795 1285
= 239 5525
imp 11797 89
all 11798
imp 11799 89
+ 5530 127
= 17 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
imp 11800 11806
imp 11807 89
imp 11808 89
imp 5522 11809
imp 11810 89
imp 11811 89
imp 466 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 602
imp 11821 89
imp 11822 89
imp 7069 11823
imp 11824 89
imp 11825 89
imp 11796 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11778 11840
imp 11841 89
imp 11794 11842
imp 11843 89
imp 1091 7106
all 11845
all 11846
imp 11847 1127
imp 11848 89
imp 11849 89
imp 466 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
all 11856
imp 11857 89
* 1780 1293
s 11859
= 7 11860
imp 11861 89
all 11862
imp 11863 89
* 1 11860
+ 11865 5
= 467 11866
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 11864 11871
imp 11872 89
imp 11873 815
imp 11874 89
imp 11875 89
imp 11858 11876
imp 11877 89
imp 11878 89
imp 1087 11879
imp 11880 89
imp 11881 89
imp 11844 11882
imp 11883 89
imp 11884 89
imp 11789 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11774 11902
imp 11774 89
imp 11904 191
imp 11905 89
imp 11903 11906
imp 11907 89
imp 11908 869
imp 11909 89
imp 11910 89
imp 336 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 1488 11919
all 11920
imp 11921 89
imp 1484 11922
imp 11923 89
imp 11924 89
imp 371 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
s 5334
+ 11934 1
= 11935 765
imp 11936 89
all 11937
imp 11938 89
= 6124 795
imp 11940 89
all 11941
imp 11942 89
+ 741 127
= 11944 421
imp 11943 11945
= 1268 428
imp 11947 89
all 11948
imp 11949 89
imp 11950 436
imp 11951 89
imp 11946 11952
imp 11953 89
= 1277 428
imp 11955 89
all 11956
imp 11957 89
imp 11958 447
= 8973 1283
imp 8998 602
imp 11961 89
imp 11962 89
imp 1321 11963
imp 11964 89
imp 11965 89
imp 11960 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11943 11980
imp 11981 89
imp 11959 11982
imp 11983 89
imp 644 1358
all 11985
all 11986
imp 11987 2570
imp 11988 89
imp 11989 89
imp 466 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
* 1002 676
s 11999
= 7 12000
imp 12001 89
all 12002
imp 12003 89
* 1 12000
+ 12005 5
= 451 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12004 12011
imp 12012 89
imp 12013 815
imp 12014 89
imp 12015 89
imp 11998 12016
imp 12017 89
imp 12018 89
imp 2538 12019
imp 12020 89
imp 12021 89
imp 11984 12022
imp 12023 89
imp 12024 89
imp 11954 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 11939 12042
imp 11939 89
imp 12044 191
imp 12045 89
imp 12043 12046
imp 12047 89
imp 12048 2015
imp 12049 89
imp 12050 89
imp 11933 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 11768 12059
all 12060
= 2037 421
imp 12062 89
all 12063
imp 12064 89
= 634 1628
imp 12066 89
all 12067
imp 12068 89
= 2046 1283
imp 12069 12070
= 5714 627
imp 12072 89
all 12073
imp 12074 89
imp 12075 436
imp 12076 89
imp 12071 12077
imp 12078 89
= 5724 627
imp 12080 89
all 12081
imp 12082 89
imp 12083 447
= 639 467
imp 5766 2102
imp 12086 89
imp 12087 89
imp 12085 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12069 12102
imp 12103 89
imp 12084 12104
imp 12105 89
* 2154 496
s 12107
= 7 12108
imp 12109 89
all 12110
imp 12111 89
* 1 12108
+ 12113 5
= 1293 12114
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
imp 12112 12119
imp 12120 89
imp 12121 815
imp 12122 89
imp 12123 89
imp 11565 12124
imp 12125 89
imp 12126 89
imp 1087 12127
imp 12128 89
imp 12129 89
imp 12106 12130
imp 12131 89
imp 12132 89
imp 12079 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12065 12150
imp 12065 89
imp 12152 191
imp 12153 89
imp 12151 12154
imp 12155 89
imp 12156 869
imp 12157 89
imp 12158 89
imp 336 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 1241 12167
all 12168
imp 12169 89
imp 1237 12170
imp 12171 89
imp 12172 89
imp 371 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
= 2232 676
imp 12182 89
all 12183
imp 12184 89
= 2049 1293
imp 12186 89
all 12187
imp 12188 89
= 2241 496
imp 12189 12190
= 7416 765
imp 12192 89
all 12193
imp 12194 89
imp 12195 436
imp 12196 89
imp 12191 12197
imp 12198 89
= 7425 765
imp 12200 89
all 12201
imp 12202 89
imp 12203 447
= 2257 5070
imp 7467 2285
imp 12206 89
imp 12207 89
imp 12205 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12189 12222
imp 12223 89
imp 12204 12224
imp 12225 89
imp 1091 7504
all 12227
all 12228
imp 12229 1127
imp 12230 89
imp 12231 89
imp 466 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
* 766 467
s 12241
= 7 12242
imp 12243 89
all 12244
imp 12245 89
* 1 12242
+ 12247 5
= 1285 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12246 12253
imp 12254 89
imp 12255 815
imp 12256 89
imp 12257 89
imp 12240 12258
imp 12259 89
imp 12260 89
imp 1087 12261
imp 12262 89
imp 12263 89
imp 12226 12264
imp 12265 89
imp 12266 89
imp 12199 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12185 12284
imp 12185 89
imp 12286 191
imp 12287 89
imp 12285 12288
imp 12289 89
imp 12290 869
imp 12291 89
imp 12292 89
imp 336 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 1488 12301
all 12302
imp 12303 89
imp 1484 12304
imp 12305 89
imp 12306 89
imp 371 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
= 2398 525
imp 12316 89
all 12317
imp 12318 89
= 2403 676
imp 12320 89
all 12321
imp 12322 89
= 2408 795
imp 12323 12324
= 5054 406
imp 12326 89
all 12327
imp 12328 89
imp 12329 436
imp 12330 89
imp 12325 12331
imp 12332 89
= 5063 406
imp 12334 89
all 12335
imp 12336 89
imp 12337 447
= 2425 1628
imp 5105 2467
imp 12340 89
imp 12341 89
imp 12339 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12323 12356
imp 12357 89
imp 12338 12358
imp 12359 89
imp 644 5142
all 12361
all 12362
imp 12363 2570
imp 12364 89
imp 12365 89
imp 466 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
* 1111 451
s 12375
= 7 12376
imp 12377 89
all 12378
imp 12379 89
* 1 12376
+ 12381 5
= 1283 12382
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
imp 12380 12387
imp 12388 89
imp 12389 815
imp 12390 89
imp 12391 89
imp 12374 12392
imp 12393 89
imp 12394 89
imp 2538 12395
imp 12396 89
imp 12397 89
imp 12360 12398
imp 12399 89
imp 12400 89
imp 12333 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12319 12418
imp 12319 89
imp 12420 191
imp 12421 89
imp 12419 12422
imp 12423 89
imp 12424 2015
imp 12425 89
imp 12426 89
imp 12315 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
imp 12181 12435
all 12436
all 12437
= 2037 795
imp 12439 89
all 12440
imp 12441 89
= 634 496
imp 12443 89
all 12444
imp 12445 89
= 2046 1628
imp 12446 12447
= 7018 627
imp 12449 89
all 12450
imp 12451 89
imp 12452 436
imp 12453 89
imp 12448 12454
imp 12455 89
= 7027 627
imp 12457 89
all 12458
imp 12459 89
imp 12460 447
= 639 1285
imp 7069 2102
imp 12463 89
imp 12464 89
imp 12462 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12446 12479
imp 12480 89
imp 12461 12481
imp 12482 89
* 2154 1293
s 12484
= 7 12485
imp 12486 89
all 12487
imp 12488 89
* 1 12485
+ 12490 5
= 467 12491
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 12489 12496
imp 12497 89
imp 12498 815
imp 12499 89
imp 12500 89
imp 2153 12501
imp 12502 89
imp 12503 89
imp 1087 12504
imp 12505 89
imp 12506 89
imp 12483 12507
imp 12508 89
imp 12509 89
imp 12456 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12442 12527
imp 12442 89
imp 12529 191
imp 12530 89
imp 12528 12531
imp 12532 89
imp 12533 869
imp 12534 89
imp 12535 89
imp 336 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
all 12542
imp 12543 89
imp 1241 12544
all 12545
imp 12546 89
imp 1237 12547
imp 12548 89
imp 12549 89
imp 371 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
= 2232 451
imp 12559 89
all 12560
imp 12561 89
= 2049 467
imp 12563 89
all 12564
imp 12565 89
= 2241 1293
imp 12566 12567
= 7756 765
imp 12569 89
all 12570
imp 12571 89
imp 12572 436
imp 12573 89
imp 12568 12574
imp 12575 89
= 7765 765
imp 12577 89
all 12578
imp 12579 89
imp 12580 447
= 2257 1535
imp 7807 2285
imp 12583 89
imp 12584 89
imp 12582 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12566 12599
imp 12600 89
imp 12581 12601
imp 12602 89
* 766 1285
s 12604
= 7 12605
imp 12606 89
all 12607
imp 12608 89
* 1 12605
+ 12610 5
= 5070 12611
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
imp 12609 12616
imp 12617 89
imp 12618 815
imp 12619 89
imp 12620 89
imp 2320 12621
imp 12622 89
imp 12623 89
imp 1087 12624
imp 12625 89
imp 12626 89
imp 12603 12627
imp 12628 89
imp 12629 89
imp 12576 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 12562 12647
imp 12562 89
imp 12649 191
imp 12650 89
imp 12648 12651
imp 12652 89
imp 12653 869
imp 12654 89
imp 12655 89
imp 336 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 1488 12664
all 12665
imp 12666 89
imp 1484 12667
imp 12668 89
imp 12669 89
imp 371 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
= 2398 741
imp 12679 89
all 12680
imp 12681 89
= 2403 451
imp 12683 89
all 12684
imp 12685 89
= 2408 676
imp 12686 12687
= 1518 406
imp 12689 89
all 12690
imp 12691 89
imp 12692 436
imp 12693 89
imp 12688 12694
imp 12695 89
= 1528 406
imp 12697 89
all 12698
imp 12699 89
imp 12700 447
= 2425 496
imp 1570 2467
imp 12703 89
imp 12704 89
imp 12702 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12686 12719
imp 12720 89
imp 12701 12721
imp 12722 89
* 1111 1283
s 12724
= 7 12725
imp 12726 89
all 12727
imp 12728 89
* 1 12725
+ 12730 5
= 1628 12731
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
imp 12729 12736
imp 12737 89
imp 12738 815
imp 12739 89
imp 12740 89
imp 2581 12741
imp 12742 89
imp 12743 89
imp 2538 12744
imp 12745 89
imp 12746 89
imp 12723 12747
imp 12748 89
imp 12749 89
imp 12696 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12682 12767
imp 12682 89
imp 12769 191
imp 12770 89
imp 12768 12771
imp 12772 89
imp 12773 2015
imp 12774 89
imp 12775 89
imp 12678 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12558 12784
all 12785
all 12786
all 12787
* 2154 467
s 12789
= 7 12790
imp 12791 89
all 12792
imp 12793 89
* 1 12790
+ 12795 5
= 1285 12796
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 12794 12801
imp 12802 89
imp 12803 815
imp 12804 89
imp 12805 89
imp 2153 12806
imp 12807 89
imp 12808 89
imp 1087 12809
imp 12810 89
imp 12811 89
imp 2123 12812
imp 12813 89
imp 12814 89
imp 2057 12815
imp 12816 89
imp 12817 89
all 12818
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
imp 2041 12832
imp 12833 2202
imp 12834 89
imp 12835 869
imp 12836 89
imp 12837 89
imp 336 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 1241 12846
all 12847
imp 12848 89
imp 1237 12849
imp 12850 89
imp 12851 89
imp 371 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
* 766 5070
s 12861
= 7 12862
imp 12863 89
all 12864
imp 12865 89
* 1 12862
+ 12867 5
= 1535 12868
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 12866 12873
imp 12874 89
imp 12875 815
imp 12876 89
imp 12877 89
imp 2320 12878
imp 12879 89
imp 12880 89
imp 1087 12881
imp 12882 89
imp 12883 89
imp 2306 12884
imp 12885 89
imp 12886 89
imp 2251 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 2236 12904
imp 12905 2368
imp 12906 89
imp 12907 869
imp 12908 89
imp 12909 89
imp 336 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 1488 12918
all 12919
imp 12920 89
imp 1484 12921
imp 12922 89
imp 12923 89
imp 371 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
* 1111 1628
s 12933
= 7 12934
imp 12935 89
all 12936
imp 12937 89
* 1 12934
+ 12939 5
= 496 12940
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 12938 12945
imp 12946 89
imp 12947 815
imp 12948 89
imp 12949 89
imp 2581 12950
imp 12951 89
imp 12952 89
imp 2538 12953
imp 12954 89
imp 12955 89
imp 2488 12956
imp 12957 89
imp 12958 89
imp 2418 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 2402 12976
imp 12977 2629
imp 12978 89
imp 12979 2015
imp 12980 89
imp 12981 89
imp 12932 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12860 12990
all 12991
all 12992
all 12993
all 12994
= 5070 2162
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 2160 13000
imp 13001 89
imp 13002 815
imp 13003 89
imp 13004 89
imp 2153 13005
imp 13006 89
imp 13007 89
imp 1087 13008
imp 13009 89
imp 13010 89
imp 2123 13011
imp 13012 89
imp 13013 89
imp 2057 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 2041 13031
imp 13032 2202
imp 13033 89
imp 13034 869
imp 13035 89
imp 13036 89
imp 336 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 1241 13045
all 13046
imp 13047 89
imp 1237 13048
imp 13049 89
imp 13050 89
imp 371 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
= 5515 2328
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
imp 2326 13064
imp 13065 89
imp 13066 815
imp 13067 89
imp 13068 89
imp 2320 13069
imp 13070 89
imp 13071 89
imp 1087 13072
imp 13073 89
imp 13074 89
imp 2306 13075
imp 13076 89
imp 13077 89
imp 2251 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 2236 13095
imp 13096 2368
imp 13097 89
imp 13098 869
imp 13099 89
imp 13100 89
imp 336 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 1488 13109
all 13110
imp 13111 89
imp 1484 13112
imp 13113 89
imp 13114 89
imp 371 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
= 1293 2589
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 2587 13128
imp 13129 89
imp 13130 815
imp 13131 89
imp 13132 89
imp 2581 13133
imp 13134 89
imp 13135 89
imp 2538 13136
imp 13137 89
imp 13138 89
imp 2488 13139
imp 13140 89
imp 13141 89
imp 2418 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 2402 13159
imp 13160 2629
imp 13161 89
imp 13162 2015
imp 13163 89
imp 13164 89
imp 13123 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 13059 13173
all 13174
all 13175
all 13176
all 13177
all 13178
spec 2649 934 6086
spec 13179 449 13180
spec 12995 406 13181
spec 12788 389 13182
spec 12438 411 13183
spec 12061 426 13184
spec 11754 127 13185
mp 11298 13186 6086
+ 568 240
= 426 13188
+ 426 568
= 411 13190
= 389 1
= 13188 1
+ 135 25
+ 133 135
= 13195 1
+ 8900 8
+ 1 18
+ 411 426
= 13198 13199
= 1 4347
= 1 411
refl 426
law 13203
subst 13202 426 8900 6086 13204
refl 8900
law 13206
subst 13201 8900 426 13205 13207
= 420 13199
= 1 18
= 1 426
refl 568
law 13212
subst 13211 568 8 6086 13213
refl 8
law 13215
subst 13210 8 568 13214 13216
refl 13190
law 13218
subst 13209 568 8 13217 13219
subst 13200 426 8900 13208 13220
+ 17 112
+ 5 13222
+ 1 13223
+ 4347 18
= 1 13225
= 13225 1
+ 13222 13
+ 112 127
+ 5 17
+ 13229 13230
= 13231 1
+ 5 112
+ 1 13233
+ 17 13234
+ 17 127
+ 5 13236
+ 112 13237
= 13238 1
+ 17 13233
+ 1 13240
+ 112 13236
+ 5 13242
= 13243 8
+ 112 25
+ 17 113
= 13245 13246
+ 127 8
+ 5 128
= 13248 13249
all 13250
spec 34 17 6086
spec 13251 5 13252
spec 13247 112 13253
refl 13241
law 13255
subst 13244 13240 13223 13254 13256
+ 112 8
+ 5 113
= 13258 13259
spec 13251 1 13252
spec 13260 13233 13261
subst 13239 13241 13224 13257 13262
+ 112 13
+ 17 13264
+ 127 13230
+ 112 13266
= 13267 113
= 13266 1
+ 1 135
+ 5 133
= 13271 8
+ 1 127
= 128 13273
spec 15 112 6086
spec 13274 5 13275
refl 13270
law 13277
subst 13272 135 13233 13276 13278
+ 240 8
+ 240 1
+ 5 13281
= 13280 13282
all 13283
spec 34 112 6086
spec 13284 1 13285
spec 13250 5 13286
subst 13269 13270 13234 13279 13287
refl 13265
law 13289
subst 13268 13264 13234 13288 13290
+ 13229 1
+ 112 128
= 13292 13293
+ 127 5
+ 13295 1
= 13296 13248
all 13297
spec 23 17 6086
spec 13298 112 13299
spec 13294 13 13300
subst 13232 13265 13235 13291 13301
subst 13232 13235 13224 13263 13302
+ 13222 8
+ 13229 18
= 13305 13292
= 25 42
spec 15 5 6086
spec 13307 1 13308
refl 13304
law 13310
subst 13306 8 13 13309 13311
= 13225 13198
spec 13274 17 13275
refl 13197
law 13315
subst 13313 8900 13222 13314 13316
subst 13227 13304 13228 13312 13317
subst 13227 13228 13224 13303 13318
subst 13226 13197 13224 13319 13316
+ 13233 42
+ 13236 13233
= 13322 1
+ 1 13222
+ 5 13324
all 13260
spec 34 5 6086
spec 13326 1 13327
spec 32 13222 13328
+ 112 42
+ 5 13330
+ 127 13233
+ 17 13332
= 13333 25
= 13332 1
+ 1 8900
+ 5 4347
= 13337 8
refl 13336
law 13339
subst 13338 8900 13222 13314 13340
spec 13250 17 13286
subst 13335 13336 13324 13341 13342
refl 13331
law 13344
subst 13334 13330 13324 13343 13345
+ 13236 1
+ 17 128
= 13347 13348
= 159 13258
all 13350
spec 23 5 6086
spec 13351 112 13352
spec 13349 42 13353
subst 13323 13331 13325 13346 13354
subst 13323 13325 13224 13329 13355
+ 13233 25
+ 13236 135
= 13358 13347
+ 1 112
= 113 13360
spec 15 17 6086
spec 13361 1 13362
refl 13357
law 13364
subst 13359 25 42 13363 13365
= 13195 13270
refl 13194
law 13368
subst 13367 135 13233 13276 13369
subst 13196 13357 13321 13366 13370
subst 13196 13321 13224 13356 13371
subst 13196 13224 13197 13320 13372
subst 13196 13197 13190 13221 13373
+ 1 240
= 13375 13195
= 1 568
= 9106 1490
imp 13378 89
all 13379
imp 13380 89
+ 1495 568
= 17 13382
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
imp 13381 13387
imp 13388 89
imp 1507 9565
all 13390
imp 13391 89
imp 13389 13392
imp 13393 89
imp 13394 89
imp 371 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
+ 794 1
= 13404 1490
imp 13405 89
all 13406
imp 13407 89
+ 1495 411
= 17 13409
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
imp 13408 13414
imp 13415 89
s 1002
* 13417 5
s 13418
= 372 13419
imp 13420 89
all 13421
imp 13422 89
* 1 13419
+ 13424 112
= 17 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 13423 13430
imp 13431 89
= 7 441
imp 13433 89
all 13434
imp 13435 89
imp 13436 9540
all 13437
imp 13438 89
imp 13432 13439
imp 13440 89
imp 13441 89
imp 371 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 869
imp 13451 89
imp 13452 89
imp 336 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
imp 1507 13461
all 13462
imp 13463 89
imp 13416 13464
imp 13465 89
imp 13466 89
imp 371 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
+ 390 1
= 13476 3895
imp 13477 89
all 13478
imp 13479 89
+ 3900 389
= 17 13481
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 13480 13486
imp 13487 89
s 441
* 13489 5
s 13490
= 372 13491
imp 13492 89
all 13493
imp 13494 89
* 1 13491
+ 13496 112
= 17 13497
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
imp 13495 13502
imp 13503 89
= 7 967
imp 13505 89
all 13506
imp 13507 89
imp 13508 9871
all 13509
imp 13510 89
imp 13504 13511
imp 13512 89
imp 13513 89
imp 371 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
imp 13522 869
imp 13523 89
imp 13524 89
imp 336 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 9595 13533
all 13534
imp 13535 89
imp 13488 13536
imp 13537 89
imp 13538 89
imp 371 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
= 3874 3895
imp 13548 89
all 13549
imp 13550 89
+ 3900 426
= 17 13552
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 13551 13557
imp 13558 89
= 372 685
imp 13560 89
all 13561
imp 13562 89
+ 690 112
= 17 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13563 13569
imp 13570 89
= 7 795
imp 13572 89
all 13573
imp 13574 89
imp 13575 9871
all 13576
imp 13577 89
imp 13571 13578
imp 13579 89
imp 13580 89
imp 371 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 13589 869
imp 13590 89
imp 13591 89
imp 336 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 9595 13600
all 13601
imp 13602 89
imp 13559 13603
imp 13604 89
imp 13605 89
imp 371 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 9591 11629
imp 13615 89
imp 13616 89
imp 371 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
= 568 128
imp 13625 13626
imp 13614 13627
imp 13547 13628
+ 1111 1
= 13630 535
imp 13631 89
all 13632
imp 13633 89
+ 540 406
= 17 13635
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
imp 13634 13640
imp 13641 89
s 967
* 13643 5
s 13644
= 372 13645
imp 13646 89
all 13647
imp 13648 89
* 1 13645
+ 13650 112
= 17 13651
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 13649 13656
imp 13657 89
= 7 2072
imp 13659 89
all 13660
imp 13661 89
* 5 7034
s 13663
+ 13664 1
= 13665 477
imp 13666 89
all 13667
imp 13668 89
+ 482 13663
= 127 13670
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
imp 13669 13675
imp 13676 89
imp 307 13677
imp 745 13678
all 13679
all 13680
imp 13681 782
imp 13682 89
imp 13683 89
imp 466 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 10179
imp 13693 89
imp 13694 89
imp 740 13695
imp 13696 89
imp 13697 89
imp 10161 13698
imp 13699 89
imp 13700 89
imp 10097 13701
imp 13702 89
imp 13703 89
all 13704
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
imp 10082 13718
imp 13719 10209
imp 13720 89
imp 13721 869
imp 13722 89
imp 13723 89
imp 336 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13662 13732
all 13733
imp 13734 89
imp 13658 13735
imp 13736 89
imp 13737 89
imp 371 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 13746 869
imp 13747 89
imp 13748 89
imp 336 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 9142 13757
all 13758
imp 13759 89
imp 13642 13760
imp 13761 89
imp 13762 89
imp 371 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
= 372 969
imp 13772 89
all 13773
imp 13774 89
+ 974 112
= 17 13776
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 13775 13781
imp 13782 89
= 7 676
imp 13784 89
all 13785
imp 13786 89
imp 13787 13732
all 13788
imp 13789 89
imp 13783 13790
imp 13791 89
imp 13792 89
imp 371 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 13801 869
imp 13802 89
imp 13803 89
imp 336 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 9142 13812
all 13813
imp 13814 89
imp 548 13815
imp 13816 89
imp 13817 89
imp 371 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
imp 9142 11919
all 13827
imp 13828 89
imp 9138 13829
imp 13830 89
imp 13831 89
imp 371 13832
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
= 426 8
imp 13840 13841
imp 13826 13842
imp 13771 13843
all 13844
= 495 768
imp 13846 89
all 13847
imp 13848 89
+ 773 240
= 17 13850
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 13849 13855
imp 13856 89
s 2072
* 13858 5
s 13859
= 372 13860
imp 13861 89
all 13862
imp 13863 89
* 1 13860
+ 13865 112
= 17 13866
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 13864 13871
imp 13872 89
= 7 1527
imp 13874 89
all 13875
imp 13876 89
= 414 1293
imp 13878 89
all 13879
imp 13880 89
= 420 5515
imp 13882 89
all 13883
imp 13884 89
= 427 1535
imp 13885 13886
+ 5515 1
= 13888 411
imp 13889 89
all 13890
imp 13891 89
imp 13892 436
imp 13893 89
imp 13887 13894
imp 13895 89
+ 7042 1
= 13897 411
imp 13898 89
all 13899
imp 13900 89
imp 13901 447
= 450 7432
v n39
= 169 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 491
all 13909
all 13910
s 9742
* 13912 5
s 13913
= 495 13914
imp 13915 89
all 13916
imp 13917 89
* 1 13914
+ 13919 240
= 17 13920
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
imp 13918 13925
imp 13926 89
imp 13927 89
imp 13911 13928
imp 13929 89
imp 13930 89
imp 466 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 605
imp 13940 89
imp 13941 89
imp 13903 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
imp 13885 13956
imp 13957 89
imp 13902 13958
imp 13959 89
* 5 7432
s 13961
+ 13962 1
= 13963 477
imp 13964 89
all 13965
imp 13966 89
+ 482 13961
= 127 13968
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
imp 13967 13973
imp 13974 89
imp 307 13975
imp 745 13976
all 13977
all 13978
imp 13979 782
imp 13980 89
imp 13981 89
imp 466 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 13990 10434
imp 13991 89
imp 13992 89
imp 740 13993
imp 13994 89
imp 13995 89
imp 13960 13996
imp 13997 89
imp 13998 89
imp 13896 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 13881 14016
imp 13881 89
imp 14018 191
imp 14019 89
imp 14017 14020
imp 14021 89
imp 14022 869
imp 14023 89
imp 14024 89
imp 336 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
imp 13877 14033
all 14034
imp 14035 89
imp 13873 14036
imp 14037 89
imp 14038 89
imp 371 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 14047 869
imp 14048 89
imp 14049 89
imp 336 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
imp 9197 14058
all 14059
imp 14060 89
imp 13857 14061
imp 14062 89
imp 14063 89
imp 371 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
= 372 2074
imp 14073 89
all 14074
imp 14075 89
+ 2079 112
= 17 14077
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 14076 14082
imp 14083 89
= 7 451
imp 14085 89
all 14086
imp 14087 89
imp 14088 14033
all 14089
imp 14090 89
imp 14084 14091
imp 14092 89
imp 14093 89
imp 371 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 14102 869
imp 14103 89
imp 14104 89
imp 336 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 9197 14113
all 14114
imp 14115 89
imp 781 14116
imp 14117 89
imp 14118 89
imp 371 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
s 6784
+ 14128 1
= 14129 676
imp 14130 89
all 14131
imp 14132 89
= 5714 1293
imp 14134 89
all 14135
imp 14136 89
+ 1283 127
= 14138 496
imp 14137 14139
= 7416 1628
imp 14141 89
all 14142
imp 14143 89
imp 14144 436
imp 14145 89
imp 14140 14146
imp 14147 89
= 7425 1628
imp 14149 89
all 14150
imp 14151 89
imp 14152 447
+ 467 112
= 14154 5070
= 239 5741
imp 14156 89
all 14157
imp 14158 89
+ 5746 127
= 17 14160
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
imp 14159 14165
imp 14166 89
imp 14167 89
imp 5738 14168
imp 14169 89
imp 14170 89
imp 466 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
imp 14179 602
imp 14180 89
imp 14181 89
imp 7467 14182
imp 14183 89
imp 14184 89
imp 14155 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14137 14199
imp 14200 89
imp 14153 14201
imp 14202 89
* 5723 467
s 14204
= 7 14205
imp 14206 89
all 14207
imp 14208 89
* 1 14205
+ 14210 5
= 1285 14211
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
imp 14209 14216
imp 14217 89
imp 14218 815
imp 14219 89
imp 14220 89
imp 12240 14221
imp 14222 89
imp 14223 89
imp 1087 14224
imp 14225 89
imp 14226 89
imp 14203 14227
imp 14228 89
imp 14229 89
imp 14148 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
imp 14133 14247
imp 14133 89
imp 14249 191
imp 14250 89
imp 14248 14251
imp 14252 89
imp 14253 869
imp 14254 89
imp 14255 89
imp 336 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 9197 14264
all 14265
imp 14266 89
imp 9193 14267
imp 14268 89
imp 14269 89
imp 371 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 14278 2014
imp 14127 14279
imp 14072 14280
all 14281
all 14282
spec 14283 240 6086
spec 13845 112 14284
spec 13629 5 14285
mp 13475 14286 6086
mp 13403 14287 6086
mp 11017 14288 6086
refl 240
law 14290
subst 13377 240 135 14289 14291
= 134 13195
= 1 240
+ 112 765
s 14295
+ 14296 1
= 14297 428
imp 14298 89
all 14299
imp 14300 89
= 495 795
imp 14302 89
all 14303
imp 14304 89
imp 14305 632
= 1268 240
imp 14307 89
all 14308
imp 14309 89
= 11325 411
imp 11350 716
imp 14312 89
imp 14313 89
imp 675 14314
imp 14315 89
imp 14316 89
imp 14311 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14310 14331
imp 14332 89
imp 14306 14333
imp 14334 89
imp 4583 5587
all 14336
all 14337
imp 14338 6798
imp 14339 89
imp 14340 89
imp 466 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
imp 14349 5619
imp 14350 89
imp 14351 89
imp 14335 14352
imp 14353 89
imp 14354 89
imp 5571 14355
imp 14356 89
imp 14357 89
imp 5507 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
all 14373
imp 14374 89
imp 14301 14375
imp 14301 89
imp 14377 191
imp 14378 89
imp 14376 14379
imp 14380 89
imp 14381 869
imp 14382 89
imp 14383 89
imp 336 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 9595 14392
all 14393
imp 14394 89
imp 3908 14395
imp 14396 89
imp 14397 89
imp 371 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
= 3874 6931
imp 14407 89
all 14408
imp 14409 89
+ 6936 426
= 17 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 14410 14416
imp 14417 89
imp 6948 14392
all 14419
imp 14420 89
imp 14418 14421
imp 14422 89
imp 14423 89
imp 371 14424
imp 14425 89
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
= 13404 6621
imp 14433 89
all 14434
imp 14435 89
+ 6626 411
= 17 14437
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 14436 14442
imp 14443 89
+ 112 525
s 14445
+ 14446 1
= 14447 421
imp 14448 89
all 14449
imp 14450 89
= 495 676
imp 14452 89
all 14453
imp 14454 89
imp 14455 632
= 5054 240
imp 14457 89
all 14458
imp 14459 89
= 10879 411
imp 10904 716
imp 14462 89
imp 14463 89
imp 675 14464
imp 14465 89
imp 14466 89
imp 14461 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
all 14479
imp 14480 89
imp 14460 14481
imp 14482 89
imp 14456 14483
imp 14484 89
imp 1776 6654
all 14486
all 14487
imp 14488 7253
imp 14489 89
imp 14490 89
imp 466 14491
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
imp 14499 5805
imp 14500 89
imp 14501 89
imp 14485 14502
imp 14503 89
imp 14504 89
imp 5787 14505
imp 14506 89
imp 14507 89
imp 5722 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 14451 14525
imp 14451 89
imp 14527 191
imp 14528 89
imp 14526 14529
imp 14530 89
imp 14531 869
imp 14532 89
imp 14533 89
imp 336 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 6638 14542
all 14543
imp 14544 89
imp 14444 14545
imp 14546 89
imp 14547 89
imp 371 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
all 14554
imp 14555 89
= 9106 535
imp 14557 89
all 14558
imp 14559 89
+ 540 568
= 17 14561
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
imp 14560 14566
imp 14567 89
imp 9142 14542
all 14569
imp 14570 89
imp 14568 14571
imp 14572 89
imp 14573 89
imp 371 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
= 240 113
imp 11742 14583
imp 14582 14584
imp 14556 14585
= 13476 6990
imp 14587 89
all 14588
imp 14589 89
+ 6995 389
= 17 14591
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
imp 14590 14596
imp 14597 89
+ 112 741
s 14599
+ 14600 1
= 14601 795
imp 14602 89
all 14603
imp 14604 89
= 495 451
imp 14606 89
all 14607
imp 14608 89
imp 14609 632
= 1518 240
imp 14611 89
all 14612
imp 14613 89
= 11502 411
imp 11527 716
imp 14616 89
imp 14617 89
imp 675 14618
imp 14619 89
imp 14620 89
imp 14615 14621
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14614 14635
imp 14636 89
imp 14610 14637
imp 14638 89
imp 6143 7106
all 14640
all 14641
imp 14642 8987
imp 14643 89
imp 14644 89
imp 466 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 14653 5908
imp 14654 89
imp 14655 89
imp 14639 14656
imp 14657 89
imp 14658 89
imp 7090 14659
imp 14660 89
imp 14661 89
imp 7026 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 14605 14679
imp 14605 89
imp 14681 191
imp 14682 89
imp 14680 14683
imp 14684 89
imp 14685 869
imp 14686 89
imp 14687 89
imp 336 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 7007 14696
all 14697
imp 14698 89
imp 14598 14699
imp 14700 89
imp 14701 89
imp 371 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 9197 14696
all 14711
imp 14712 89
imp 781 14713
imp 14714 89
imp 14715 89
imp 371 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
+ 627 934
s 14725
+ 14726 1
= 14727 765
imp 14728 89
all 14729
imp 14730 89
imp 7302 12016
imp 14732 89
imp 14733 89
imp 7288 14734
imp 14735 89
imp 14736 89
imp 11984 14737
imp 14738 89
imp 14739 89
imp 11954 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14731 14757
imp 14731 89
imp 14759 191
imp 14760 89
imp 14758 14761
imp 14762 89
imp 14763 11134
imp 14724 14764
imp 14710 14765
all 14766
= 495 7388
imp 14768 89
all 14769
imp 14770 89
+ 7393 240
= 17 14772
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 14771 14777
imp 14778 89
+ 112 428
s 14780
+ 14781 1
= 14782 676
imp 14783 89
all 14784
imp 14785 89
= 495 1283
imp 14787 89
all 14788
imp 14789 89
imp 14790 632
= 5499 240
imp 14792 89
all 14793
imp 14794 89
= 11795 411
imp 11820 716
imp 14797 89
imp 14798 89
imp 675 14799
imp 14800 89
imp 14801 89
imp 14796 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14795 14816
imp 14817 89
imp 14791 14818
imp 14819 89
imp 471 7504
all 14821
all 14822
imp 14823 9322
imp 14824 89
imp 14825 89
imp 466 14826
imp 14827 89
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 14834 7536
imp 14835 89
imp 14836 89
imp 14820 14837
imp 14838 89
imp 14839 89
imp 7488 14840
imp 14841 89
imp 14842 89
imp 7424 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 14786 14860
imp 14786 89
imp 14862 191
imp 14863 89
imp 14861 14864
imp 14865 89
imp 14866 869
imp 14867 89
imp 14868 89
imp 336 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 7405 14877
all 14878
imp 14879 89
imp 14779 14880
imp 14881 89
imp 14882 89
imp 371 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
imp 8917 14877
all 14892
imp 14893 89
imp 1926 14894
imp 14895 89
imp 14896 89
imp 371 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
+ 415 627
s 14906
+ 14907 1
= 14908 525
imp 14909 89
all 14910
imp 14911 89
imp 9036 11241
imp 14913 89
imp 14914 89
imp 9022 14915
imp 14916 89
imp 14917 89
imp 11209 14918
imp 14919 89
imp 14920 89
imp 11179 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 14912 14938
imp 14912 89
imp 14940 191
imp 14941 89
imp 14939 14942
imp 14943 89
imp 14944 2014
imp 14905 14945
imp 14891 14946
all 14947
all 14948
s 1765
* 14950 5
s 14951
= 495 14952
imp 14953 89
all 14954
imp 14955 89
* 1 14952
+ 14957 240
= 17 14958
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 14956 14963
imp 14964 89
= 7 1002
imp 14966 89
all 14967
imp 14968 89
= 1745 451
imp 14970 89
all 14971
imp 14972 89
imp 1891 7844
all 14974
all 14975
imp 14976 1927
imp 14977 89
imp 14978 89
imp 466 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 14987 7876
imp 14988 89
imp 14989 89
imp 1887 14990
imp 14991 89
imp 14992 89
imp 7828 14993
imp 14994 89
imp 14995 89
imp 7764 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 14973 15013
imp 14973 89
imp 15015 191
imp 15016 89
imp 15014 15017
imp 15018 89
imp 15019 869
imp 15020 89
imp 15021 89
imp 336 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 14969 15030
all 15031
imp 15032 89
imp 14965 15033
imp 15034 89
imp 15035 89
imp 371 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
all 15042
imp 15043 89
imp 9252 15030
all 15045
imp 15046 89
imp 2847 15047
imp 15048 89
imp 15049 89
imp 371 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
s 11029
+ 15059 1
= 15060 741
imp 15061 89
all 15062
imp 15063 89
imp 644 1607
all 15065
all 15066
imp 15067 2570
imp 15068 89
imp 15069 89
imp 466 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 15078 11406
imp 15079 89
imp 15080 89
imp 2538 15081
imp 15082 89
imp 15083 89
imp 11374 15084
imp 15085 89
imp 15086 89
imp 11319 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15064 15104
imp 15064 89
imp 15106 191
imp 15107 89
imp 15105 15108
imp 15109 89
imp 15110 2014
imp 15058 15111
imp 15044 15112
all 15113
all 15114
all 15115
= 1745 1283
imp 15117 89
all 15118
imp 15119 89
imp 1891 9486
all 15121
all 15122
imp 15123 1927
imp 15124 89
imp 15125 89
imp 466 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
imp 15134 8227
imp 15135 89
imp 15136 89
imp 1887 15137
imp 15138 89
imp 15139 89
imp 8209 15140
imp 15141 89
imp 15142 89
imp 8145 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 15120 15160
imp 15120 89
imp 15162 191
imp 15163 89
imp 15161 15164
imp 15165 89
imp 15166 869
imp 15167 89
imp 15168 89
imp 336 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 4780 15177
all 15178
imp 15179 89
imp 4776 15180
imp 15181 89
imp 15182 89
imp 371 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 1742 15177
all 15192
imp 15193 89
imp 4806 15194
imp 15195 89
imp 15196 89
imp 371 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
= 2398 428
imp 15206 89
all 15207
imp 15208 89
= 2403 1283
imp 15210 89
all 15211
imp 15212 89
= 2408 451
imp 15213 15214
= 5499 406
imp 15216 89
all 15217
imp 15218 89
imp 15219 436
imp 15220 89
imp 15215 15221
imp 15222 89
= 5508 406
imp 15224 89
all 15225
imp 15226 89
imp 15227 447
= 2425 1293
imp 5550 2467
imp 15230 89
imp 15231 89
imp 15229 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
imp 15213 15246
imp 15247 89
imp 15228 15248
imp 15249 89
imp 644 5587
all 15251
all 15252
imp 15253 2570
imp 15254 89
imp 15255 89
imp 466 15256
imp 15257 89
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 15264 12950
imp 15265 89
imp 15266 89
imp 2538 15267
imp 15268 89
imp 15269 89
imp 15250 15270
imp 15271 89
imp 15272 89
imp 15223 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
all 15288
imp 15289 89
imp 15209 15290
imp 15209 89
imp 15292 191
imp 15293 89
imp 15291 15294
imp 15295 89
imp 15296 2014
imp 15205 15297
imp 15191 15298
all 15299
all 15300
all 15301
all 15302
= 1745 1628
imp 15304 89
all 15305
imp 15306 89
imp 1938 8482
imp 15308 89
imp 15309 89
imp 1887 15310
imp 15311 89
imp 15312 89
imp 9798 15313
imp 15314 89
imp 15315 89
imp 9734 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
all 15331
imp 15332 89
imp 15307 15333
imp 15307 89
imp 15335 191
imp 15336 89
imp 15334 15337
imp 15338 89
imp 15339 869
imp 15340 89
imp 15341 89
imp 336 15342
imp 15343 89
imp 15344 89
all 15345
imp 15346 89
imp 15347 89
all 15348
imp 15349 89
imp 4780 15350
all 15351
imp 15352 89
imp 4776 15353
imp 15354 89
imp 15355 89
imp 371 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 1742 15350
all 15365
imp 15366 89
imp 4806 15367
imp 15368 89
imp 15369 89
imp 371 15370
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
= 2398 421
imp 15379 89
all 15380
imp 15381 89
= 2403 1628
imp 15383 89
all 15384
imp 15385 89
= 2408 1283
imp 15386 15387
= 5714 406
imp 15389 89
all 15390
imp 15391 89
imp 15392 436
imp 15393 89
imp 15388 15394
imp 15395 89
= 5724 406
imp 15397 89
all 15398
imp 15399 89
imp 15400 447
= 2425 467
imp 5766 2467
imp 15403 89
imp 15404 89
imp 15402 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
all 15417
imp 15418 89
imp 15386 15419
imp 15420 89
imp 15401 15421
imp 15422 89
* 1111 496
s 15424
= 7 15425
imp 15426 89
all 15427
imp 15428 89
* 1 15425
+ 15430 5
= 1293 15431
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
imp 15429 15436
imp 15437 89
imp 15438 815
imp 15439 89
imp 15440 89
imp 2581 15441
imp 15442 89
imp 15443 89
imp 2538 15444
imp 15445 89
imp 15446 89
imp 15423 15447
imp 15448 89
imp 15449 89
imp 15396 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
imp 15382 15467
imp 15382 89
imp 15469 191
imp 15470 89
imp 15468 15471
imp 15472 89
imp 15473 2014
imp 15378 15474
imp 15364 15475
all 15476
all 15477
all 15478
all 15479
all 15480
imp 1938 10179
imp 15482 89
imp 15483 89
imp 1887 15484
imp 15485 89
imp 15486 89
imp 1828 15487
imp 15488 89
imp 15489 89
imp 1764 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 1749 15507
imp 15508 1986
imp 15509 89
imp 15510 869
imp 15511 89
imp 15512 89
imp 336 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 4780 15521
all 15522
imp 15523 89
imp 4776 15524
imp 15525 89
imp 15526 89
imp 371 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 1742 15521
all 15536
imp 15537 89
imp 4806 15538
imp 15539 89
imp 15540 89
imp 371 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
* 1111 1293
s 15550
= 7 15551
imp 15552 89
all 15553
imp 15554 89
* 1 15551
+ 15556 5
= 467 15557
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 15555 15562
imp 15563 89
imp 15564 815
imp 15565 89
imp 15566 89
imp 2581 15567
imp 15568 89
imp 15569 89
imp 2538 15570
imp 15571 89
imp 15572 89
imp 2488 15573
imp 15574 89
imp 15575 89
imp 2418 15576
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
imp 15590 89
all 15591
imp 15592 89
imp 2402 15593
imp 15594 2629
imp 15595 89
imp 15596 2014
imp 15549 15597
imp 15535 15598
all 15599
all 15600
all 15601
all 15602
all 15603
all 15604
= 7034 1946
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 1944 15610
imp 15611 89
imp 15612 815
imp 15613 89
imp 15614 89
imp 1938 15615
imp 15616 89
imp 15617 89
imp 1887 15618
imp 15619 89
imp 15620 89
imp 1828 15621
imp 15622 89
imp 15623 89
imp 1764 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 1749 15641
imp 15642 1986
imp 15643 89
imp 15644 869
imp 15645 89
imp 15646 89
imp 336 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 4780 15655
all 15656
imp 15657 89
imp 4776 15658
imp 15659 89
imp 15660 89
imp 371 15661
imp 15662 89
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
imp 1742 15655
all 15670
imp 15671 89
imp 4806 15672
imp 15673 89
imp 15674 89
imp 371 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
= 1285 2589
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
imp 2587 15688
imp 15689 89
imp 15690 815
imp 15691 89
imp 15692 89
imp 2581 15693
imp 15694 89
imp 15695 89
imp 2538 15696
imp 15697 89
imp 15698 89
imp 2488 15699
imp 15700 89
imp 15701 89
imp 2418 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 2402 15719
imp 15720 2629
imp 15721 89
imp 15722 2014
imp 15683 15723
imp 15669 15724
all 15725
all 15726
all 15727
all 15728
all 15729
all 15730
all 15731
spec 4828 415 6086
spec 15732 627 15733
spec 15605 934 15734
spec 15481 449 15735
spec 15303 406 15736
spec 15116 389 15737
spec 14949 127 15738
spec 14767 17 15739
spec 14586 1 15740
mp 14432 15741 6086
mp 14406 15742 6086
mp 11133 15743 6086
refl 127
law 15745
subst 14294 127 25 15744 15746
subst 14293 25 127 15747 13369
subst 13376 135 240 14292 15748
subst 13193 13194 13190 13374 15749
subst 13192 2396 13190 15750 6086
intro 15751
mp 11134 6086 6086
intro 15753
intro 15754
mp 11136 6086 15755
intro 15756
dne 15757
mp 11134 15752 15758
intro 15759
mp 11133 6086 6086
intro 15761
intro 15762
mp 11136 6086 15763
intro 15764
dne 15765
mp 11133 15760 15766
intro 15767
mp 11137 6086 6086
intro 15769
intro 15770
mp 11139 6086 15771
intro 15772
dne 15773
mp 11137 15768 15774
intro 15775
mp 11017 6086 6086
intro 15777
intro 15778
mp 11139 6086 15779
intro 15780
dne 15781
mp 11017 15776 15782
intro 15783
mp 11140 15784 6086
mp 13191 6086 15785
intro 15786
gen 15787
mp 11142 6086 15788
intro 15789
dne 15790
mp 13189 6086 15791
intro 15792
gen 15793
mp 11145 13187 15794
intro 15795
dne 15796
intro 15797
mp 9094 6086 6086
intro 15799
intro 15800
mp 9096 6086 15801
intro 15802
dne 15803
mp 9094 15798 15804
intro 15805
mp 9093 6086 6086
intro 15807
intro 15808
mp 9096 6086 15809
intro 15810
dne 15811
mp 9093 15806 15812
intro 15813
mp 9097 6086 6086
intro 15815
intro 15816
mp 9099 6086 15817
intro 15818
dne 15819
mp 9097 15814 15820
intro 15821
mp 8956 6086 6086
intro 15823
intro 15824
mp 9099 6086 15825
intro 15826
dne 15827
mp 8956 15822 15828
intro 15829
mp 9100 15830 6086
mp 10852 6086 15831
intro 15832
gen 15833
mp 9102 6086 15834
intro 15835
dne 15836
mp 10851 6086 15837
intro 15838
gen 15839
mp 9105 10850 15840
intro 15841
dne 15842
intro 15843
mp 6905 6086 6086
intro 15845
intro 15846
mp 6907 6086 15847
intro 15848
dne 15849
mp 6905 15844 15850
intro 15851
mp 6904 6086 6086
intro 15853
intro 15854
mp 6907 6086 15855
intro 15856
dne 15857
mp 6904 15852 15858
intro 15859
mp 6908 6086 6086
intro 15861
intro 15862
mp 6910 6086 15863
intro 15864
dne 15865
mp 6908 15860 15866
intro 15867
mp 6747 6086 6086
intro 15869
intro 15870
mp 6910 6086 15871
intro 15872
dne 15873
mp 6747 15868 15874
intro 15875
mp 6911 15876 6086
mp 8901 6086 15877
intro 15878
gen 15879
mp 6913 6086 15880
intro 15881
dne 15882
mp 8899 6086 15883
intro 15884
gen 15885
mp 6916 8898 15886
intro 15887
dne 15888
intro 15889
intro 15890
intro 15891
gen 15892
gen 15893
gen 15894
intro 15895
gen 15896
mp 5011 6614 15897
gen 15898
gen 15899
gen 15900
gen 15901
gen 15902
intro 15903
imp 410 6890
all 15905
imp 15906 89
imp 4134 15907
imp 15908 89
imp 15909 89
imp 371 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
s 13190
+ 15919 1
= 15920 389
imp 15921 89
all 15922
imp 15923 89
= 495 449
imp 15925 89
all 15926
imp 15927 89
imp 15928 632
= 4360 240
imp 15930 89
all 15931
imp 15932 89
= 11158 411
imp 4378 2848
imp 15935 89
imp 15936 89
imp 466 15937
imp 15938 89
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 15945 716
imp 15946 89
imp 15947 89
imp 675 15948
imp 15949 89
imp 15950 89
imp 15934 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 15933 15965
imp 15966 89
imp 15929 15967
imp 15968 89
imp 3890 1107
all 15970
all 15971
imp 11475 89
imp 15972 15973
imp 15974 89
imp 15975 89
imp 466 15976
imp 15977 89
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
imp 15984 1157
imp 15985 89
imp 15986 89
imp 15969 15987
imp 15988 89
imp 15989 89
imp 1053 15990
imp 15991 89
imp 15992 89
imp 951 15993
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
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
imp 15924 16010
imp 15924 89
imp 16012 191
imp 16013 89
imp 16011 16014
imp 16015 89
imp 16016 6906
imp 16017 89
imp 16018 89
imp 15918 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
all 16025
= 372 9109
imp 16027 89
all 16028
imp 16029 89
+ 9114 112
= 17 16031
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
imp 16030 16036
imp 16037 89
= 2787 627
imp 16039 89
all 16040
imp 16041 89
= 420 428
imp 16043 89
all 16044
imp 16045 89
= 427 741
imp 16046 16047
= 6124 411
imp 16049 89
all 16050
imp 16051 89
imp 16052 436
imp 16053 89
imp 16048 16054
imp 16055 89
= 6133 411
imp 16057 89
all 16058
imp 16059 89
imp 16060 447
= 450 676
imp 6173 605
imp 16063 89
imp 16064 89
imp 16062 16065
imp 16066 89
imp 16067 89
all 16068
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
imp 16046 16079
imp 16080 89
imp 16061 16081
imp 16082 89
* 794 421
s 16084
= 7 16085
imp 16086 89
all 16087
imp 16088 89
* 1 16085
+ 16090 5
= 795 16091
imp 16092 89
all 16093
imp 16094 89
imp 16095 89
imp 16089 16096
imp 16097 89
imp 16098 815
imp 16099 89
imp 16100 89
imp 11083 16101
imp 16102 89
imp 16103 89
imp 2825 16104
imp 16105 89
imp 16106 89
imp 16083 16107
imp 16108 89
imp 16109 89
imp 16056 16110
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
imp 16124 89
all 16125
imp 16126 89
imp 16042 16127
imp 16042 89
imp 16129 191
imp 16130 89
imp 16128 16131
imp 16132 89
imp 16133 869
imp 16134 89
imp 16135 89
imp 336 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 9126 16144
all 16145
imp 16146 89
imp 16038 16147
imp 16148 89
imp 16149 89
imp 371 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 16155 89
all 16156
imp 16157 89
imp 1257 7345
all 16159
imp 16160 89
imp 1126 16161
imp 16162 89
imp 16163 89
imp 371 16164
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
s 13199
+ 16173 1
= 16174 406
imp 16175 89
all 16176
imp 16177 89
imp 529 2139
all 16179
all 16180
imp 16181 549
imp 16182 89
imp 16183 89
imp 466 16184
imp 16185 89
imp 16186 89
all 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
imp 16192 2172
imp 16193 89
imp 16194 89
imp 3184 16195
imp 16196 89
imp 16197 89
imp 2123 16198
imp 16199 89
imp 16200 89
imp 2057 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 16178 16218
imp 16178 89
imp 16220 191
imp 16221 89
imp 16219 16222
imp 16223 89
imp 16224 2015
imp 16225 89
imp 16226 89
imp 16172 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16158 16235
imp 1241 6890
all 16237
imp 16238 89
imp 1237 16239
imp 16240 89
imp 16241 89
imp 371 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 1488 9079
all 16251
imp 16252 89
imp 1484 16253
imp 16254 89
imp 16255 89
imp 371 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
+ 127 411
s 16265
+ 16266 1
= 16267 449
imp 16268 89
all 16269
imp 16270 89
= 2494 525
imp 16272 89
all 16273
imp 16274 89
= 2928 765
imp 16275 16276
= 4564 389
imp 16278 89
all 16279
imp 16280 89
imp 16281 436
imp 16282 89
imp 16277 16283
imp 16284 89
= 4573 389
imp 16286 89
all 16287
imp 16288 89
imp 16289 447
= 2499 421
imp 4613 2947
imp 16292 89
imp 16293 89
imp 16291 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16275 16308
imp 16309 89
imp 16290 16310
imp 16311 89
imp 745 4650
all 16313
all 16314
imp 16315 782
imp 16316 89
imp 16317 89
imp 466 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
* 390 741
s 16327
= 7 16328
imp 16329 89
all 16330
imp 16331 89
* 1 16328
+ 16333 5
= 428 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16332 16339
imp 16340 89
imp 16341 815
imp 16342 89
imp 16343 89
imp 16326 16344
imp 16345 89
imp 16346 89
imp 740 16347
imp 16348 89
imp 16349 89
imp 16312 16350
imp 16351 89
imp 16352 89
imp 16285 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
all 16368
imp 16369 89
imp 16271 16370
imp 16271 89
imp 16372 191
imp 16373 89
imp 16371 16374
imp 16375 89
imp 16376 2015
imp 16377 89
imp 16378 89
imp 16264 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16250 16387
all 16388
imp 1241 1433
all 16390
imp 16391 89
imp 1237 16392
imp 16393 89
imp 16394 89
imp 371 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
= 2787 741
imp 16404 89
all 16405
imp 16406 89
imp 2829 1607
all 16408
all 16409
imp 16410 2848
imp 16411 89
imp 16412 89
imp 466 16413
imp 16414 89
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
all 16419
imp 16420 89
imp 16421 1640
imp 16422 89
imp 16423 89
imp 2825 16424
imp 16425 89
imp 16426 89
imp 1591 16427
imp 16428 89
imp 16429 89
imp 1526 16430
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
imp 16407 16447
imp 16407 89
imp 16449 191
imp 16450 89
imp 16448 16451
imp 16452 89
imp 16453 869
imp 16454 89
imp 16455 89
imp 336 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 1488 16464
all 16465
imp 16466 89
imp 1484 16467
imp 16468 89
imp 16469 89
imp 371 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
= 2919 934
imp 16479 89
all 16480
imp 16481 89
= 2494 741
imp 16483 89
all 16484
imp 16485 89
= 2928 525
imp 16486 16487
= 1756 389
imp 16489 89
all 16490
imp 16491 89
imp 16492 436
imp 16493 89
imp 16488 16494
imp 16495 89
= 1766 389
imp 16497 89
all 16498
imp 16499 89
imp 16500 447
= 2499 795
imp 1807 2947
imp 16503 89
imp 16504 89
imp 16502 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 16486 16519
imp 16520 89
imp 16501 16521
imp 16522 89
imp 3006 1907
all 16524
all 16525
imp 16526 3022
imp 16527 89
imp 16528 89
imp 466 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
* 390 428
s 16538
= 7 16539
imp 16540 89
all 16541
imp 16542 89
* 1 16539
+ 16544 5
= 421 16545
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 16543 16550
imp 16551 89
imp 16552 815
imp 16553 89
imp 16554 89
imp 16537 16555
imp 16556 89
imp 16557 89
imp 3002 16558
imp 16559 89
imp 16560 89
imp 16523 16561
imp 16562 89
imp 16563 89
imp 16496 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16482 16581
imp 16482 89
imp 16583 191
imp 16584 89
imp 16582 16585
imp 16586 89
imp 16587 2015
imp 16588 89
imp 16589 89
imp 16478 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
imp 16403 16598
all 16599
all 16600
imp 2709 5174
imp 16602 89
imp 16603 89
imp 740 16604
imp 16605 89
imp 16606 89
imp 5126 16607
imp 16608 89
imp 16609 89
imp 5062 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 5047 16627
imp 16628 5204
imp 16629 89
imp 16630 869
imp 16631 89
imp 16632 89
imp 336 16633
imp 16634 89
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
all 16639
imp 16640 89
imp 1241 16641
all 16642
imp 16643 89
imp 1237 16644
imp 16645 89
imp 16646 89
imp 371 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
= 2787 428
imp 16656 89
all 16657
imp 16658 89
imp 2859 5619
imp 16660 89
imp 16661 89
imp 2825 16662
imp 16663 89
imp 16664 89
imp 5571 16665
imp 16666 89
imp 16667 89
imp 5507 16668
imp 16669 89
imp 16670 89
all 16671
imp 16672 89
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
imp 16659 16685
imp 16659 89
imp 16687 191
imp 16688 89
imp 16686 16689
imp 16690 89
imp 16691 869
imp 16692 89
imp 16693 89
imp 336 16694
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 1488 16702
all 16703
imp 16704 89
imp 1484 16705
imp 16706 89
imp 16707 89
imp 371 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
all 16714
imp 16715 89
= 2919 627
imp 16717 89
all 16718
imp 16719 89
= 2494 428
imp 16721 89
all 16722
imp 16723 89
= 2928 741
imp 16724 16725
= 6124 389
imp 16727 89
all 16728
imp 16729 89
imp 16730 436
imp 16731 89
imp 16726 16732
imp 16733 89
= 6133 389
imp 16735 89
all 16736
imp 16737 89
imp 16738 447
= 2499 676
imp 6173 2947
imp 16741 89
imp 16742 89
imp 16740 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
all 16755
imp 16756 89
imp 16724 16757
imp 16758 89
imp 16739 16759
imp 16760 89
* 390 421
s 16762
= 7 16763
imp 16764 89
all 16765
imp 16766 89
* 1 16763
+ 16768 5
= 795 16769
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
imp 16767 16774
imp 16775 89
imp 16776 815
imp 16777 89
imp 16778 89
imp 3033 16779
imp 16780 89
imp 16781 89
imp 3002 16782
imp 16783 89
imp 16784 89
imp 16761 16785
imp 16786 89
imp 16787 89
imp 16734 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16720 16805
imp 16720 89
imp 16807 191
imp 16808 89
imp 16806 16809
imp 16810 89
imp 16811 2015
imp 16812 89
imp 16813 89
imp 16716 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
imp 16655 16822
all 16823
all 16824
all 16825
imp 2709 1640
imp 16827 89
imp 16828 89
imp 740 16829
imp 16830 89
imp 16831 89
imp 2695 16832
imp 16833 89
imp 16834 89
imp 2668 16835
imp 16836 89
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
imp 2654 16852
imp 16853 2757
imp 16854 89
imp 16855 869
imp 16856 89
imp 16857 89
imp 336 16858
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
imp 1241 16866
all 16867
imp 16868 89
imp 1237 16869
imp 16870 89
imp 16871 89
imp 371 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 2859 5805
imp 16881 89
imp 16882 89
imp 2825 16883
imp 16884 89
imp 16885 89
imp 1828 16886
imp 16887 89
imp 16888 89
imp 1764 16889
imp 16890 89
imp 16891 89
all 16892
imp 16893 89
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
imp 2791 16906
imp 16907 2889
imp 16908 89
imp 16909 869
imp 16910 89
imp 16911 89
imp 336 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 1488 16920
all 16921
imp 16922 89
imp 1484 16923
imp 16924 89
imp 16925 89
imp 371 16926
imp 16927 89
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
all 16932
imp 16933 89
* 390 795
s 16935
= 7 16936
imp 16937 89
all 16938
imp 16939 89
* 1 16936
+ 16941 5
= 676 16942
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
imp 16940 16947
imp 16948 89
imp 16949 815
imp 16950 89
imp 16951 89
imp 3033 16952
imp 16953 89
imp 16954 89
imp 3002 16955
imp 16956 89
imp 16957 89
imp 2968 16958
imp 16959 89
imp 16960 89
imp 2938 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 2923 16978
imp 16979 3081
imp 16980 89
imp 16981 2015
imp 16982 89
imp 16983 89
imp 16934 16984
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
imp 16880 16992
all 16993
all 16994
all 16995
all 16996
= 496 2717
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
imp 2715 17002
imp 17003 89
imp 17004 815
imp 17005 89
imp 17006 89
imp 2709 17007
imp 17008 89
imp 17009 89
imp 740 17010
imp 17011 89
imp 17012 89
imp 2695 17013
imp 17014 89
imp 17015 89
imp 2668 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 2654 17033
imp 17034 2757
imp 17035 89
imp 17036 869
imp 17037 89
imp 17038 89
imp 336 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 1241 17047
all 17048
imp 17049 89
imp 1237 17050
imp 17051 89
imp 17052 89
imp 371 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 2859 8819
imp 17062 89
imp 17063 89
imp 2825 17064
imp 17065 89
imp 17066 89
imp 1828 17067
imp 17068 89
imp 17069 89
imp 1764 17070
imp 17071 89
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
imp 2791 17087
imp 17088 2889
imp 17089 89
imp 17090 869
imp 17091 89
imp 17092 89
imp 336 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
imp 1488 17101
all 17102
imp 17103 89
imp 1484 17104
imp 17105 89
imp 17106 89
imp 371 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
= 451 3041
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
imp 3039 17120
imp 17121 89
imp 17122 815
imp 17123 89
imp 17124 89
imp 3033 17125
imp 17126 89
imp 17127 89
imp 3002 17128
imp 17129 89
imp 17130 89
imp 2968 17131
imp 17132 89
imp 17133 89
imp 2938 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 2923 17151
imp 17152 3081
imp 17153 89
imp 17154 2015
imp 17155 89
imp 17156 89
imp 17115 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
imp 17061 17165
all 17166
all 17167
all 17168
all 17169
all 17170
spec 3101 411 6086
spec 17171 426 17172
spec 16997 568 17173
spec 16826 240 17174
spec 16601 112 17175
spec 16389 127 17176
spec 16236 17 17177
mp 4794 17178 6086
= 240 1
= 13 4347
= 9106 392
imp 17182 89
all 17183
imp 17184 89
+ 397 568
= 17 17186
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
imp 17185 17191
imp 17192 89
imp 17193 15907
imp 17194 89
imp 17195 89
imp 371 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
imp 4110 16161
imp 17205 89
imp 17206 89
imp 371 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
imp 1253 16161
imp 17216 89
imp 17217 89
imp 371 17218
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
= 17 1
imp 17226 17227
imp 17215 17228
imp 2569 9082
imp 17230 89
imp 17231 89
imp 371 17232
imp 17233 89
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
all 17238
imp 17239 89
imp 9093 104
imp 17240 17241
all 17242
imp 4553 9414
all 17244
imp 17245 89
imp 3856 17246
imp 17247 89
imp 17248 89
imp 371 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 3818 17246
imp 17258 89
imp 17259 89
imp 371 17260
imp 17261 89
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
imp 17268 104
imp 17257 17269
all 17270
all 17271
imp 4553 9649
all 17273
imp 17274 89
imp 3856 17275
imp 17276 89
imp 17277 89
imp 371 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
all 17284
imp 17285 89
imp 3818 17275
imp 17287 89
imp 17288 89
imp 371 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 17297 104
imp 17286 17298
all 17299
all 17300
all 17301
imp 4664 5805
imp 17303 89
imp 17304 89
imp 1887 17305
imp 17306 89
imp 17307 89
imp 5787 17308
imp 17309 89
imp 17310 89
imp 5722 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
imp 9914 17328
imp 17329 9958
imp 17330 89
imp 17331 869
imp 17332 89
imp 17333 89
imp 336 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
imp 4553 17342
all 17343
imp 17344 89
imp 3856 17345
imp 17346 89
imp 17347 89
imp 371 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 3818 17345
imp 17357 89
imp 17358 89
imp 371 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 17364 89
all 17365
imp 17366 89
imp 17367 104
imp 17356 17368
all 17369
all 17370
all 17371
all 17372
imp 4664 5908
imp 17374 89
imp 17375 89
imp 1887 17376
imp 17377 89
imp 17378 89
imp 4634 17379
imp 17380 89
imp 17381 89
imp 4572 17382
imp 17383 89
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
imp 4557 17399
imp 17400 4712
imp 17401 89
imp 17402 869
imp 17403 89
imp 17404 89
imp 336 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
imp 4553 17413
all 17414
imp 17415 89
imp 3856 17416
imp 17417 89
imp 17418 89
imp 371 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
imp 3818 17416
imp 17428 89
imp 17429 89
imp 371 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
imp 17435 89
all 17436
imp 17437 89
imp 17438 104
imp 17427 17439
all 17440
all 17441
all 17442
all 17443
all 17444
= 1285 4672
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
imp 4670 17450
imp 17451 89
imp 17452 815
imp 17453 89
imp 17454 89
imp 4664 17455
imp 17456 89
imp 17457 89
imp 1887 17458
imp 17459 89
imp 17460 89
imp 4634 17461
imp 17462 89
imp 17463 89
imp 4572 17464
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
all 17473
imp 17474 89
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
all 17479
imp 17480 89
imp 4557 17481
imp 17482 4712
imp 17483 89
imp 17484 869
imp 17485 89
imp 17486 89
imp 336 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 4553 17495
all 17496
imp 17497 89
imp 3856 17498
imp 17499 89
imp 17500 89
imp 371 17501
imp 17502 89
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 3818 17498
imp 17510 89
imp 17511 89
imp 371 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
imp 17520 104
imp 17509 17521
all 17522
all 17523
all 17524
all 17525
all 17526
all 17527
spec 4759 406 6086
spec 17528 389 17529
spec 17445 411 17530
spec 17373 426 17531
spec 17302 240 17532
spec 17272 568 17533
spec 17243 5 17534
spec 17229 112 17535
mp 15918 17536 6086
mp 17204 17537 6086
subst 5473 5 112 17538 6095
= 128 4347
= 426 813
imp 17541 89
imp 1154 17542
imp 17543 89
imp 17544 89
imp 15984 17545
imp 17546 89
imp 17547 89
imp 15969 17548
imp 17549 89
imp 17550 89
imp 1053 17551
imp 17552 89
imp 17553 89
imp 951 17554
imp 17555 89
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
all 17569
imp 17570 89
imp 15924 17571
imp 16012 632
imp 17573 89
imp 17572 17574
imp 17575 89
imp 2169 4470
imp 17577 89
imp 17578 89
imp 16192 17579
imp 17580 89
imp 17581 89
imp 3184 17582
imp 17583 89
imp 17584 89
imp 2123 17585
imp 17586 89
imp 17587 89
imp 2057 17588
imp 17589 89
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
imp 16178 17605
imp 16220 4088
imp 17607 89
imp 17606 17608
imp 17609 89
imp 16224 104
imp 17610 17611
+ 389 411
s 17613
+ 17614 1
= 17615 449
imp 17616 89
all 17617
imp 17618 89
imp 5403 4470
imp 17620 89
imp 17621 89
imp 16326 17622
imp 17623 89
imp 17624 89
imp 740 17625
imp 17626 89
imp 17627 89
imp 5374 17628
imp 17629 89
imp 17630 89
imp 5344 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
all 17646
imp 17647 89
imp 17619 17648
imp 17619 89
imp 17650 4088
imp 17651 89
imp 17649 17652
imp 17653 89
imp 16326 5406
imp 17655 89
imp 17656 89
imp 740 17657
imp 17658 89
imp 17659 89
imp 5374 17660
imp 17661 89
imp 17662 89
imp 5344 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
all 17669
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17619 17680
imp 17650 191
imp 17682 89
imp 17681 17683
imp 17684 89
imp 17685 104
imp 17654 17686
all 17687
imp 2335 4470
imp 17689 89
imp 17690 89
imp 2320 17691
imp 17692 89
imp 17693 89
imp 1087 17694
imp 17695 89
imp 17696 89
imp 2306 17697
imp 17698 89
imp 17699 89
imp 2251 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
imp 2236 17717
imp 2366 4088
imp 17719 89
imp 17718 17720
imp 17721 89
imp 2370 104
imp 17722 17723
all 17724
all 17725
= 4349 627
imp 17727 89
all 17728
imp 17729 89
imp 16776 4470
imp 17731 89
imp 17732 89
imp 6224 17733
imp 17734 89
imp 17735 89
imp 1087 17736
imp 17737 89
imp 17738 89
imp 16761 17739
imp 17740 89
imp 17741 89
imp 16734 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 17730 17759
imp 17730 89
imp 17761 4088
imp 17762 89
imp 17760 17763
imp 17764 89
imp 6224 16779
imp 17766 89
imp 17767 89
imp 1087 17768
imp 17769 89
imp 17770 89
imp 16761 17771
imp 17772 89
imp 17773 89
imp 16734 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
imp 17730 17791
imp 17761 191
imp 17793 89
imp 17792 17794
imp 17795 89
imp 17796 104
imp 17765 17797
all 17798
all 17799
all 17800
= 4349 415
imp 17802 89
all 17803
imp 17804 89
= 2494 421
imp 17806 89
all 17807
imp 17808 89
= 2928 428
imp 17809 17810
= 431 389
imp 17812 89
all 17813
imp 17814 89
imp 17815 436
imp 17816 89
imp 17811 17817
imp 17818 89
= 442 389
imp 17820 89
all 17821
imp 17822 89
imp 17823 447
= 2499 451
imp 524 2947
imp 17826 89
imp 17827 89
imp 17825 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
all 17840
imp 17841 89
imp 17809 17842
imp 17843 89
imp 17824 17844
imp 17845 89
imp 16949 4470
imp 17847 89
imp 17848 89
imp 4453 17849
imp 17850 89
imp 17851 89
imp 1087 17852
imp 17853 89
imp 17854 89
imp 17846 17855
imp 17856 89
imp 17857 89
imp 17819 17858
imp 17859 89
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
all 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17805 17875
imp 17805 89
imp 17877 4088
imp 17878 89
imp 17876 17879
imp 17880 89
imp 4453 16952
imp 17882 89
imp 17883 89
imp 1087 17884
imp 17885 89
imp 17886 89
imp 17846 17887
imp 17888 89
imp 17889 89
imp 17819 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 17805 17907
imp 17877 191
imp 17909 89
imp 17908 17910
imp 17911 89
imp 17912 104
imp 17881 17913
all 17914
all 17915
all 17916
all 17917
* 390 676
s 17919
= 7 17920
imp 17921 89
all 17922
imp 17923 89
* 1 17920
+ 17925 5
= 451 17926
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
imp 17924 17931
imp 17932 89
imp 17933 4470
imp 17934 89
imp 17935 89
imp 4453 17936
imp 17937 89
imp 17938 89
imp 1087 17939
imp 17940 89
imp 17941 89
imp 4423 17942
imp 17943 89
imp 17944 89
imp 4368 17945
imp 17946 89
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
all 17951
imp 17952 89
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 4353 17962
imp 17963 4503
imp 17964 89
imp 17933 815
imp 17966 89
imp 17967 89
imp 4453 17968
imp 17969 89
imp 17970 89
imp 1087 17971
imp 17972 89
imp 17973 89
imp 4423 17974
imp 17975 89
imp 17976 89
imp 4368 17977
imp 17978 89
imp 17979 89
all 17980
imp 17981 89
imp 17982 89
all 17983
imp 17984 89
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
imp 4353 17994
imp 17995 4537
imp 17996 89
imp 17997 104
imp 17965 17998
all 17999
all 18000
all 18001
all 18002
all 18003
= 1283 4461
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
imp 4459 18009
imp 18010 89
imp 18011 4470
imp 18012 89
imp 18013 89
imp 4453 18014
imp 18015 89
imp 18016 89
imp 1087 18017
imp 18018 89
imp 18019 89
imp 4423 18020
imp 18021 89
imp 18022 89
imp 4368 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
imp 4353 18040
imp 18041 4503
imp 18042 89
imp 18011 815
imp 18044 89
imp 18045 89
imp 4453 18046
imp 18047 89
imp 18048 89
imp 1087 18049
imp 18050 89
imp 18051 89
imp 4423 18052
imp 18053 89
imp 18054 89
imp 4368 18055
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 4353 18072
imp 18073 4537
imp 18074 89
imp 18075 104
imp 18043 18076
all 18077
all 18078
all 18079
all 18080
all 18081
all 18082
spec 4548 406 6086
spec 18083 389 18084
spec 18004 411 18085
spec 17918 426 18086
spec 17801 568 18087
spec 17726 240 18088
spec 17688 1 18089
spec 17612 17 18090
mp 16016 18091 6086
mp 17576 18092 6086
subst 6098 1 17 18093 6578
subst 17540 17 1 18094 13207
subst 17181 112 5 17539 18095
subst 17180 8 8900 18096 6086
intro 18097
mp 16017 6086 15847
intro 18099
dne 18100
mp 6905 18098 18101
intro 18102
mp 16016 6086 6086
intro 18104
intro 18105
mp 16017 6086 18106
intro 18107
dne 18108
mp 16016 18103 18109
intro 18110
mp 16018 6086 6086
intro 18112
intro 18113
mp 16020 6086 18114
intro 18115
dne 18116
mp 16018 18111 18117
intro 18118
mp 15918 6086 6086
intro 18120
intro 18121
mp 16020 6086 18122
intro 18123
dne 18124
mp 15918 18119 18125
intro 18126
mp 16021 18127 6086
mp 8901 6086 18128
intro 18129
gen 18130
mp 16023 6086 18131
intro 18132
dne 18133
mp 8899 6086 18134
intro 18135
gen 18136
mp 16026 17179 18137
intro 18138
dne 18139
intro 18140
intro 18141
intro 18142
gen 18143
gen 18144
gen 18145
gen 18146
gen 18147
gen 18148
gen 18149
gen 18150
gen 18151
mp 4829 15904 18152
intro 18153
s 241
* 18155 5
s 18156
= 239 18157
imp 18158 89
all 18159
imp 18160 89
* 1 18157
+ 18162 127
= 17 18163
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
imp 18161 18168
imp 18169 89
= 7 569
imp 18171 89
all 18172
imp 18173 89
imp 18174 4725
all 18175
imp 18176 89
imp 18170 18177
imp 18178 89
imp 18179 89
imp 371 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
= 372 18157
imp 18189 89
all 18190
imp 18191 89
+ 18162 112
= 17 18193
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
imp 18192 18198
imp 18199 89
imp 18200 18177
imp 18201 89
imp 18202 89
imp 371 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
all 18209
imp 18210 89
imp 18211 104
imp 18188 18212
all 18213
all 18214
imp 4754 18215
all 18216
imp 388 2770
all 18218
imp 18219 89
imp 5268 18220
imp 18221 89
imp 18222 89
imp 371 18223
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
all 18229
imp 18230 89
imp 384 18220
imp 18232 89
imp 18233 89
imp 371 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 104
imp 18231 18243
all 18244
all 18245
ind 4754
imp 388 4725
all 18248
imp 18249 89
imp 384 18250
imp 18251 89
imp 18252 89
imp 371 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 191
= 3105 934
imp 18263 89
all 18264
imp 18265 89
imp 529 1907
all 18267
all 18268
imp 18269 549
imp 18270 89
imp 18271 89
imp 466 18272
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 18280 1956
imp 18281 89
imp 18282 89
imp 3184 18283
imp 18284 89
imp 18285 89
imp 1828 18286
imp 18287 89
imp 18288 89
imp 1764 18289
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
imp 18266 18306
imp 18266 89
imp 18308 191
imp 18309 89
imp 18307 18310
imp 18311 89
imp 18312 869
imp 18313 89
imp 18314 89
imp 336 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
imp 388 18323
all 18324
imp 18325 89
imp 384 18326
imp 18327 89
imp 18328 89
imp 371 18329
imp 18330 89
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
all 18335
imp 18336 89
imp 18337 191
all 18338
= 3105 627
imp 18340 89
all 18341
imp 18342 89
imp 3198 16101
imp 18344 89
imp 18345 89
imp 3184 18346
imp 18347 89
imp 18348 89
imp 16083 18349
imp 18350 89
imp 18351 89
imp 16056 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 18343 18369
imp 18343 89
imp 18371 191
imp 18372 89
imp 18370 18373
imp 18374 89
imp 18375 869
imp 18376 89
imp 18377 89
imp 336 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 388 18386
all 18387
imp 18388 89
imp 384 18389
imp 18390 89
imp 18391 89
imp 371 18392
imp 18393 89
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
all 18398
imp 18399 89
imp 18400 191
all 18401
all 18402
imp 3198 818
imp 18404 89
imp 18405 89
imp 3184 18406
imp 18407 89
imp 18408 89
imp 3150 18409
imp 18410 89
imp 18411 89
imp 3123 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
all 18427
imp 18428 89
imp 3109 18429
imp 18430 3246
imp 18431 89
imp 18432 869
imp 18433 89
imp 18434 89
imp 336 18435
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
imp 388 18443
all 18444
imp 18445 89
imp 384 18446
imp 18447 89
imp 18448 89
imp 371 18449
imp 18450 89
imp 18451 89
all 18452
imp 18453 89
imp 18454 89
all 18455
imp 18456 89
imp 18457 191
all 18458
all 18459
all 18460
= 451 3206
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
imp 3204 18466
imp 18467 89
imp 18468 815
imp 18469 89
imp 18470 89
imp 3198 18471
imp 18472 89
imp 18473 89
imp 3184 18474
imp 18475 89
imp 18476 89
imp 3150 18477
imp 18478 89
imp 18479 89
imp 3123 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 3109 18497
imp 18498 3246
imp 18499 89
imp 18500 869
imp 18501 89
imp 18502 89
imp 336 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 388 18511
all 18512
imp 18513 89
imp 384 18514
imp 18515 89
imp 18516 89
imp 371 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 18525 191
all 18526
all 18527
all 18528
all 18529
spec 3279 568 6086
spec 18530 240 18531
spec 18461 127 18532
spec 18403 112 18533
spec 18339 17 18534
spec 18262 1 18535
mp 18242 18536 6086
subst 6098 1 0 18537 6578
spec 18262 5 18535
mp 18231 18539 6086
subst 17227 0 1 18538 18540
intro 18541
intro 18542
gen 18543
gen 18544
mp 18246 18247 18545
= 6770 627
imp 18547 89
all 18548
imp 18549 89
imp 998 6210
all 18551
all 18552
imp 18553 1018
imp 18554 89
imp 18555 89
imp 466 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 18564 16101
imp 18565 89
imp 18566 89
imp 6833 18567
imp 18568 89
imp 18569 89
imp 16083 18570
imp 18571 89
imp 18572 89
imp 16056 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
imp 18550 18590
imp 18550 89
imp 18592 191
imp 18593 89
imp 18591 18594
imp 18595 89
imp 18596 869
imp 18597 89
imp 18598 89
imp 336 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 1742 18607
all 18608
imp 18609 89
imp 4806 18610
imp 18611 89
imp 18612 89
imp 371 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
+ 240 568
s 18622
+ 18623 1
= 18624 411
imp 18625 89
all 18626
imp 18627 89
= 2403 627
imp 18629 89
all 18630
imp 18631 89
= 2408 934
imp 18632 18633
= 634 406
imp 18635 89
all 18636
imp 18637 89
imp 18638 436
imp 18639 89
imp 18634 18640
imp 18641 89
+ 2154 1
= 18643 406
imp 18644 89
all 18645
imp 18646 89
imp 18647 447
= 2425 525
= 495 685
imp 18650 89
all 18651
imp 18652 89
+ 690 240
= 17 18654
imp 18655 89
all 18656
imp 18657 89
imp 18658 89
imp 18653 18659
imp 18660 89
imp 18661 89
imp 683 18662
imp 18663 89
imp 18664 89
imp 466 18665
imp 18666 89
imp 18667 89
all 18668
imp 18669 89
imp 18670 89
all 18671
imp 18672 89
imp 18673 2467
imp 18674 89
imp 18675 89
imp 18649 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 18632 18690
imp 18691 89
imp 18648 18692
imp 18693 89
* 5 525
s 18695
+ 18696 1
= 18697 477
imp 18698 89
all 18699
imp 18700 89
+ 482 18695
= 127 18702
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
imp 18701 18707
imp 18708 89
imp 307 18709
imp 3890 18710
all 18711
all 18712
imp 18713 15973
imp 18714 89
imp 18715 89
imp 466 18716
imp 18717 89
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
all 18722
imp 18723 89
* 1111 415
s 18725
= 7 18726
imp 18727 89
all 18728
imp 18729 89
* 1 18726
+ 18731 5
= 765 18732
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
imp 18730 18737
imp 18738 89
imp 18739 815
imp 18740 89
imp 18741 89
imp 18724 18742
imp 18743 89
imp 18744 89
imp 15969 18745
imp 18746 89
imp 18747 89
imp 18694 18748
imp 18749 89
imp 18750 89
imp 18642 18751
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
all 18757
imp 18758 89
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
imp 18628 18768
imp 18628 89
imp 18770 191
imp 18771 89
imp 18769 18772
imp 18773 89
= 112 8
imp 18775 89
imp 18774 18776
imp 18777 89
imp 18778 89
imp 18621 18779
imp 18780 89
imp 18781 89
all 18782
imp 18783 89
imp 18784 89
all 18785
imp 4937 2902
all 18787
imp 18788 89
imp 4989 18789
imp 18790 89
imp 18791 89
imp 371 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
= 7225 415
imp 18801 89
all 18802
imp 18803 89
imp 680 761
all 18805
all 18806
imp 18807 699
imp 18808 89
imp 18809 89
imp 466 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
imp 18818 818
imp 18819 89
imp 18820 89
imp 7288 18821
imp 18822 89
imp 18823 89
imp 626 18824
imp 18825 89
imp 18826 89
imp 440 18827
imp 18828 89
imp 18829 89
all 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 18804 18844
imp 18804 89
imp 18846 191
imp 18847 89
imp 18845 18848
imp 18849 89
imp 18850 869
imp 18851 89
imp 18852 89
imp 336 18853
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 6618 18861
all 18862
imp 18863 89
imp 4019 18864
imp 18865 89
imp 18866 89
imp 371 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
+ 568 426
s 18876
+ 18877 1
= 18878 389
imp 18879 89
all 18880
imp 18881 89
= 4360 415
imp 18883 89
all 18884
imp 18885 89
+ 406 127
= 18887 627
imp 18886 18888
= 943 449
imp 18890 89
all 18891
imp 18892 89
imp 18893 436
imp 18894 89
imp 18889 18895
imp 18896 89
= 952 449
imp 18898 89
all 18899
imp 18900 89
imp 18901 447
= 11158 741
imp 15945 602
imp 18904 89
imp 18905 89
imp 994 18906
imp 18907 89
imp 18908 89
imp 18903 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
all 18915
imp 18916 89
imp 18917 89
all 18918
imp 18919 89
imp 18920 89
all 18921
imp 18922 89
imp 18886 18923
imp 18924 89
imp 18902 18925
imp 18926 89
* 648 765
s 18928
= 7 18929
imp 18930 89
all 18931
imp 18932 89
* 1 18929
+ 18934 5
= 525 18935
imp 18936 89
all 18937
imp 18938 89
imp 18939 89
imp 18933 18940
imp 18941 89
imp 18942 815
imp 18943 89
imp 18944 89
imp 3198 18945
imp 18946 89
imp 18947 89
imp 3184 18948
imp 18949 89
imp 18950 89
imp 18927 18951
imp 18952 89
imp 18953 89
imp 18897 18954
imp 18955 89
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
imp 18882 18971
imp 18882 89
imp 18973 191
imp 18974 89
imp 18972 18975
imp 18976 89
imp 18977 2015
imp 18978 89
imp 18979 89
imp 18875 18980
imp 18981 89
imp 18982 89
all 18983
imp 18984 89
imp 18985 89
all 18986
imp 18987 89
imp 18800 18988
imp 1241 18607
all 18990
imp 18991 89
imp 1237 18992
imp 18993 89
imp 18994 89
imp 371 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
= 8959 765
imp 19004 89
all 19005
imp 19006 89
imp 963 1358
all 19008
all 19009
imp 19010 1852
imp 19011 89
imp 19012 89
imp 466 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
imp 19021 1390
imp 19022 89
imp 19023 89
imp 9022 19024
imp 19025 89
imp 19026 89
imp 1342 19027
imp 19028 89
imp 19029 89
imp 1276 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
all 19045
imp 19046 89
imp 19007 19047
imp 19007 89
imp 19049 191
imp 19050 89
imp 19048 19051
imp 19052 89
imp 19053 869
imp 19054 89
imp 19055 89
imp 336 19056
imp 19057 89
imp 19058 89
all 19059
imp 19060 89
imp 19061 89
all 19062
imp 19063 89
imp 1488 19064
all 19065
imp 19066 89
imp 1484 19067
imp 19068 89
imp 19069 89
imp 371 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
= 16267 406
imp 19079 89
all 19080
imp 19081 89
= 2494 765
imp 19083 89
all 19084
imp 19085 89
= 2928 415
imp 19086 19087
= 2049 389
imp 19089 89
all 19090
imp 19091 89
imp 19092 436
imp 19093 89
imp 19088 19094
imp 19095 89
= 2058 389
imp 19097 89
all 19098
imp 19099 89
imp 19100 447
= 2499 428
imp 2099 2947
imp 19103 89
imp 19104 89
imp 19102 19105
imp 19106 89
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
imp 19086 19119
imp 19120 89
imp 19101 19121
imp 19122 89
* 390 525
s 19124
= 7 19125
imp 19126 89
all 19127
imp 19128 89
* 1 19125
+ 19130 5
= 741 19131
imp 19132 89
all 19133
imp 19134 89
imp 19135 89
imp 19129 19136
imp 19137 89
imp 19138 815
imp 19139 89
imp 19140 89
imp 2709 19141
imp 19142 89
imp 19143 89
imp 740 19144
imp 19145 89
imp 19146 89
imp 19123 19147
imp 19148 89
imp 19149 89
imp 19096 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
all 19156
imp 19157 89
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
all 19162
imp 19163 89
imp 19164 89
all 19165
imp 19166 89
imp 19082 19167
imp 19082 89
imp 19169 191
imp 19170 89
imp 19168 19171
imp 19172 89
imp 19173 2015
imp 19174 89
imp 19175 89
imp 19078 19176
imp 19177 89
imp 19178 89
all 19179
imp 19180 89
imp 19181 89
all 19182
imp 19183 89
imp 19003 19184
all 19185
imp 1241 880
all 19187
imp 19188 89
imp 1237 19189
imp 19190 89
imp 19191 89
imp 371 19192
imp 19193 89
imp 19194 89
all 19195
imp 19196 89
imp 19197 89
all 19198
imp 19199 89
= 2787 525
imp 19201 89
all 19202
imp 19203 89
imp 2829 5142
all 19205
all 19206
imp 19207 2848
imp 19208 89
imp 19209 89
imp 466 19210
imp 19211 89
imp 19212 89
all 19213
imp 19214 89
imp 19215 89
all 19216
imp 19217 89
imp 19218 5174
imp 19219 89
imp 19220 89
imp 2825 19221
imp 19222 89
imp 19223 89
imp 5126 19224
imp 19225 89
imp 19226 89
imp 5062 19227
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
all 19233
imp 19234 89
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
all 19239
imp 19240 89
imp 19241 89
all 19242
imp 19243 89
imp 19204 19244
imp 19204 89
imp 19246 191
imp 19247 89
imp 19245 19248
imp 19249 89
imp 19250 869
imp 19251 89
imp 19252 89
imp 336 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
all 19259
imp 19260 89
imp 1488 19261
all 19262
imp 19263 89
imp 1484 19264
imp 19265 89
imp 19266 89
imp 371 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
= 2919 449
imp 19276 89
all 19277
imp 19278 89
imp 3006 4650
all 19280
all 19281
imp 19282 3022
imp 19283 89
imp 19284 89
imp 466 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 19293 16344
imp 19294 89
imp 19295 89
imp 3002 19296
imp 19297 89
imp 19298 89
imp 16312 19299
imp 19300 89
imp 19301 89
imp 16285 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
imp 19279 19319
imp 19279 89
imp 19321 191
imp 19322 89
imp 19320 19323
imp 19324 89
imp 19325 2015
imp 19326 89
imp 19327 89
imp 19275 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 19200 19336
all 19337
all 19338
imp 2709 1390
imp 19340 89
imp 19341 89
imp 740 19342
imp 19343 89
imp 19344 89
imp 1342 19345
imp 19346 89
imp 19347 89
imp 1276 19348
imp 19349 89
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 1261 19365
imp 19366 1420
imp 19367 89
imp 19368 869
imp 19369 89
imp 19370 89
imp 336 19371
imp 19372 89
imp 19373 89
all 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
imp 1241 19379
all 19380
imp 19381 89
imp 1237 19382
imp 19383 89
imp 19384 89
imp 371 19385
imp 19386 89
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
all 19391
imp 19392 89
imp 2859 1640
imp 19394 89
imp 19395 89
imp 2825 19396
imp 19397 89
imp 19398 89
imp 1591 19399
imp 19400 89
imp 19401 89
imp 1526 19402
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
all 19411
imp 19412 89
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
all 19417
imp 19418 89
imp 16407 19419
imp 19420 16451
imp 19421 89
imp 19422 869
imp 19423 89
imp 19424 89
imp 336 19425
imp 19426 89
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 1488 19433
all 19434
imp 19435 89
imp 1484 19436
imp 19437 89
imp 19438 89
imp 371 19439
imp 19440 89
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
all 19445
imp 19446 89
imp 3033 16555
imp 19448 89
imp 19449 89
imp 3002 19450
imp 19451 89
imp 19452 89
imp 16523 19453
imp 19454 89
imp 19455 89
imp 16496 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 16482 19473
imp 19474 16585
imp 19475 89
imp 19476 2015
imp 19477 89
imp 19478 89
imp 19447 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 19393 19487
all 19488
all 19489
all 19490
imp 2695 16607
imp 19492 89
imp 19493 89
imp 2668 19494
imp 19495 89
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
all 19500
imp 19501 89
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
all 19506
imp 19507 89
imp 19508 89
all 19509
imp 19510 89
imp 2654 19511
imp 19512 2757
imp 19513 89
imp 19514 869
imp 19515 89
imp 19516 89
imp 336 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
all 19523
imp 19524 89
imp 1241 19525
all 19526
imp 19527 89
imp 1237 19528
imp 19529 89
imp 19530 89
imp 371 19531
imp 19532 89
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
all 19537
imp 19538 89
imp 1828 16665
imp 19540 89
imp 19541 89
imp 1764 19542
imp 19543 89
imp 19544 89
all 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
imp 19556 89
all 19557
imp 19558 89
imp 2791 19559
imp 19560 2889
imp 19561 89
imp 19562 869
imp 19563 89
imp 19564 89
imp 336 19565
imp 19566 89
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
all 19571
imp 19572 89
imp 1488 19573
all 19574
imp 19575 89
imp 1484 19576
imp 19577 89
imp 19578 89
imp 371 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
imp 2968 16785
imp 19588 89
imp 19589 89
imp 2938 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 2923 19607
imp 19608 3081
imp 19609 89
imp 19610 2015
imp 19611 89
imp 19612 89
imp 19587 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 19539 19621
all 19622
all 19623
all 19624
all 19625
= 1628 2717
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
imp 2715 19631
imp 19632 89
imp 19633 815
imp 19634 89
imp 19635 89
imp 2709 19636
imp 19637 89
imp 19638 89
imp 740 19639
imp 19640 89
imp 19641 89
imp 2695 19642
imp 19643 89
imp 19644 89
imp 2668 19645
imp 19646 89
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 2654 19662
imp 19663 2757
imp 19664 89
imp 19665 869
imp 19666 89
imp 19667 89
imp 336 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 1241 19676
all 19677
imp 19678 89
imp 1237 19679
imp 19680 89
imp 19681 89
imp 371 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
= 1293 1946
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
imp 1944 19695
imp 19696 89
imp 19697 815
imp 19698 89
imp 19699 89
imp 2859 19700
imp 19701 89
imp 19702 89
imp 2825 19703
imp 19704 89
imp 19705 89
imp 1828 19706
imp 19707 89
imp 19708 89
imp 1764 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 2791 19726
imp 19727 2889
imp 19728 89
imp 19729 869
imp 19730 89
imp 19731 89
imp 336 19732
imp 19733 89
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
all 19738
imp 19739 89
imp 1488 19740
all 19741
imp 19742 89
imp 1484 19743
imp 19744 89
imp 19745 89
imp 371 19746
imp 19747 89
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
all 19752
imp 19753 89
= 676 3041
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
imp 3039 19759
imp 19760 89
imp 19761 815
imp 19762 89
imp 19763 89
imp 3033 19764
imp 19765 89
imp 19766 89
imp 3002 19767
imp 19768 89
imp 19769 89
imp 2968 19770
imp 19771 89
imp 19772 89
imp 2938 19773
imp 19774 89
imp 19775 89
all 19776
imp 19777 89
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
all 19782
imp 19783 89
imp 19784 89
all 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
imp 2923 19790
imp 19791 3081
imp 19792 89
imp 19793 2015
imp 19794 89
imp 19795 89
imp 19754 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
imp 19690 19804
all 19805
all 19806
all 19807
all 19808
all 19809
spec 3101 426 6086
spec 19810 568 19811
spec 19626 240 19812
spec 19491 127 19813
spec 19339 112 19814
spec 19186 17 19815
spec 18989 5 19816
mp 18188 19817 6086
= 112 17
imp 410 19064
all 19820
imp 19821 89
imp 4134 19822
imp 19823 89
imp 19824 89
imp 371 19825
imp 19826 89
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
+ 426 411
s 19834
+ 19835 1
= 19836 406
imp 19837 89
all 19838
imp 19839 89
= 935 765
imp 19841 89
all 19842
imp 19843 89
= 940 415
imp 19844 19845
= 2049 934
imp 19847 89
all 19848
imp 19849 89
imp 19850 436
imp 19851 89
imp 19846 19852
imp 19853 89
= 2058 934
imp 19855 89
all 19856
imp 19857 89
imp 19858 447
= 958 428
imp 2099 1032
imp 19861 89
imp 19862 89
imp 19860 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
imp 19868 89
all 19869
imp 19870 89
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
all 19875
imp 19876 89
imp 19844 19877
imp 19878 89
imp 19859 19879
imp 19880 89
* 1139 525
s 19882
= 7 19883
imp 19884 89
all 19885
imp 19886 89
* 1 19883
+ 19888 5
= 741 19889
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
imp 19887 19894
imp 19895 89
imp 19896 815
imp 19897 89
imp 19898 89
imp 2709 19899
imp 19900 89
imp 19901 89
imp 740 19902
imp 19903 89
imp 19904 89
imp 19881 19905
imp 19906 89
imp 19907 89
imp 19854 19908
imp 19909 89
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
all 19914
imp 19915 89
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
imp 19922 89
all 19923
imp 19924 89
imp 19840 19925
imp 19840 89
imp 19927 191
imp 19928 89
imp 19926 19929
imp 19930 89
imp 19931 6906
imp 19932 89
imp 19933 89
imp 19833 19934
imp 19935 89
imp 19936 89
all 19937
imp 19938 89
imp 19939 89
all 19940
imp 4780 18607
all 19942
imp 19943 89
imp 4776 19944
imp 19945 89
imp 19946 89
imp 371 19947
imp 19948 89
imp 19949 89
all 19950
imp 19951 89
imp 19952 89
all 19953
imp 19954 89
imp 9126 18861
all 19956
imp 19957 89
imp 16038 19958
imp 19959 89
imp 19960 89
imp 371 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
all 19967
imp 19968 89
= 9294 525
imp 19970 89
all 19971
imp 19972 89
imp 2068 5142
all 19974
all 19975
imp 19976 2271
imp 19977 89
imp 19978 89
imp 466 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 19987 5174
imp 19988 89
imp 19989 89
imp 9357 19990
imp 19991 89
imp 19992 89
imp 5126 19993
imp 19994 89
imp 19995 89
imp 5062 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
all 20011
imp 20012 89
imp 19973 20013
imp 19973 89
imp 20015 191
imp 20016 89
imp 20014 20017
imp 20018 89
imp 20019 869
imp 20020 89
imp 20021 89
imp 336 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 1257 20030
all 20031
imp 20032 89
imp 1126 20033
imp 20034 89
imp 20035 89
imp 371 20036
imp 20037 89
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
all 20042
imp 20043 89
+ 411 389
s 20045
+ 20046 1
= 20047 449
imp 20048 89
all 20049
imp 20050 89
= 634 525
imp 20052 89
all 20053
imp 20054 89
= 2046 765
imp 20055 20056
= 4564 627
imp 20058 89
all 20059
imp 20060 89
imp 20061 436
imp 20062 89
imp 20057 20063
imp 20064 89
= 4573 627
imp 20066 89
all 20067
imp 20068 89
imp 20069 447
= 639 421
imp 4613 2102
imp 20072 89
imp 20073 89
imp 20071 20074
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
imp 20079 89
all 20080
imp 20081 89
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
all 20086
imp 20087 89
imp 20055 20088
imp 20089 89
imp 20070 20090
imp 20091 89
* 2154 741
s 20093
= 7 20094
imp 20095 89
all 20096
imp 20097 89
* 1 20094
+ 20099 5
= 428 20100
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
imp 20098 20105
imp 20106 89
imp 20107 815
imp 20108 89
imp 20109 89
imp 4664 20110
imp 20111 89
imp 20112 89
imp 1887 20113
imp 20114 89
imp 20115 89
imp 20092 20116
imp 20117 89
imp 20118 89
imp 20065 20119
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
all 20125
imp 20126 89
imp 20127 89
all 20128
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 20051 20136
imp 20051 89
imp 20138 191
imp 20139 89
imp 20137 20140
imp 20141 89
imp 20142 2015
imp 20143 89
imp 20144 89
imp 20044 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 19969 20153
imp 1241 19064
all 20155
imp 20156 89
imp 1237 20157
imp 20158 89
imp 20159 89
imp 371 20160
imp 20161 89
imp 20162 89
all 20163
imp 20164 89
imp 20165 89
all 20166
imp 20167 89
= 14297 741
imp 20169 89
all 20170
imp 20171 89
imp 4583 1607
all 20173
all 20174
imp 20175 6798
imp 20176 89
imp 20177 89
imp 466 20178
imp 20179 89
imp 20180 89
all 20181
imp 20182 89
imp 20183 89
all 20184
imp 20185 89
imp 20186 1640
imp 20187 89
imp 20188 89
imp 14335 20189
imp 20190 89
imp 20191 89
imp 1591 20192
imp 20193 89
imp 20194 89
imp 1526 20195
imp 20196 89
imp 20197 89
all 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
all 20210
imp 20211 89
imp 20172 20212
imp 20172 89
imp 20214 191
imp 20215 89
imp 20213 20216
imp 20217 89
imp 20218 869
imp 20219 89
imp 20220 89
imp 336 20221
imp 20222 89
imp 20223 89
all 20224
imp 20225 89
imp 20226 89
all 20227
imp 20228 89
imp 1488 20229
all 20230
imp 20231 89
imp 1484 20232
imp 20233 89
imp 20234 89
imp 371 20235
imp 20236 89
imp 20237 89
all 20238
imp 20239 89
imp 20240 89
all 20241
imp 20242 89
+ 127 406
s 20244
+ 20245 1
= 20246 934
imp 20247 89
all 20248
imp 20249 89
imp 2859 16555
imp 20251 89
imp 20252 89
imp 2825 20253
imp 20254 89
imp 20255 89
imp 16523 20256
imp 20257 89
imp 20258 89
imp 16496 20259
imp 20260 89
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
all 20265
imp 20266 89
imp 20267 89
all 20268
imp 20269 89
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
all 20274
imp 20275 89
imp 20250 20276
imp 20250 89
imp 20278 191
imp 20279 89
imp 20277 20280
imp 20281 89
imp 20282 2015
imp 20283 89
imp 20284 89
imp 20243 20285
imp 20286 89
imp 20287 89
all 20288
imp 20289 89
imp 20290 89
all 20291
imp 20292 89
imp 20168 20293
all 20294
imp 1241 5217
all 20296
imp 20297 89
imp 1237 20298
imp 20299 89
imp 20300 89
imp 371 20301
imp 20302 89
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
all 20307
imp 20308 89
imp 2829 5587
all 20310
all 20311
imp 20312 2848
imp 20313 89
imp 20314 89
imp 466 20315
imp 20316 89
imp 20317 89
all 20318
imp 20319 89
imp 20320 89
all 20321
imp 20322 89
imp 20323 5619
imp 20324 89
imp 20325 89
imp 2825 20326
imp 20327 89
imp 20328 89
imp 5571 20329
imp 20330 89
imp 20331 89
imp 5507 20332
imp 20333 89
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
imp 16659 20349
imp 20350 16689
imp 20351 89
imp 20352 869
imp 20353 89
imp 20354 89
imp 336 20355
imp 20356 89
imp 20357 89
all 20358
imp 20359 89
imp 20360 89
all 20361
imp 20362 89
imp 1488 20363
all 20364
imp 20365 89
imp 1484 20366
imp 20367 89
imp 20368 89
imp 371 20369
imp 20370 89
imp 20371 89
all 20372
imp 20373 89
imp 20374 89
all 20375
imp 20376 89
imp 3006 6210
all 20378
all 20379
imp 20380 3022
imp 20381 89
imp 20382 89
imp 466 20383
imp 20384 89
imp 20385 89
all 20386
imp 20387 89
imp 20388 89
all 20389
imp 20390 89
imp 20391 16779
imp 20392 89
imp 20393 89
imp 3002 20394
imp 20395 89
imp 20396 89
imp 16761 20397
imp 20398 89
imp 20399 89
imp 16734 20400
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 16720 20417
imp 20418 16809
imp 20419 89
imp 20420 2015
imp 20421 89
imp 20422 89
imp 20377 20423
imp 20424 89
imp 20425 89
all 20426
imp 20427 89
imp 20428 89
all 20429
imp 20430 89
imp 20309 20431
all 20432
all 20433
imp 1591 16832
imp 20435 89
imp 20436 89
imp 1526 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 20445 89
all 20446
imp 20447 89
imp 20448 89
all 20449
imp 20450 89
imp 20451 89
all 20452
imp 20453 89
imp 1511 20454
imp 20455 1670
imp 20456 89
imp 20457 869
imp 20458 89
imp 20459 89
imp 336 20460
imp 20461 89
imp 20462 89
all 20463
imp 20464 89
imp 20465 89
all 20466
imp 20467 89
imp 1241 20468
all 20469
imp 20470 89
imp 1237 20471
imp 20472 89
imp 20473 89
imp 371 20474
imp 20475 89
imp 20476 89
all 20477
imp 20478 89
imp 20479 89
all 20480
imp 20481 89
= 2787 421
imp 20483 89
all 20484
imp 20485 89
imp 5787 16886
imp 20487 89
imp 20488 89
imp 5722 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
all 20495
imp 20496 89
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
all 20501
imp 20502 89
imp 20503 89
all 20504
imp 20505 89
imp 20486 20506
imp 20486 89
imp 20508 191
imp 20509 89
imp 20507 20510
imp 20511 89
imp 20512 869
imp 20513 89
imp 20514 89
imp 336 20515
imp 20516 89
imp 20517 89
all 20518
imp 20519 89
imp 20520 89
all 20521
imp 20522 89
imp 1488 20523
all 20524
imp 20525 89
imp 1484 20526
imp 20527 89
imp 20528 89
imp 371 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
all 20535
imp 20536 89
= 2919 415
imp 20538 89
all 20539
imp 20540 89
imp 17846 16958
imp 20542 89
imp 20543 89
imp 17819 20544
imp 20545 89
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
all 20550
imp 20551 89
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
all 20556
imp 20557 89
imp 20558 89
all 20559
imp 20560 89
imp 20541 20561
imp 20541 89
imp 20563 191
imp 20564 89
imp 20562 20565
imp 20566 89
imp 20567 2015
imp 20568 89
imp 20569 89
imp 20537 20570
imp 20571 89
imp 20572 89
all 20573
imp 20574 89
imp 20575 89
all 20576
imp 20577 89
imp 20482 20578
all 20579
all 20580
all 20581
imp 2709 5619
imp 20583 89
imp 20584 89
imp 740 20585
imp 20586 89
imp 20587 89
imp 2695 20588
imp 20589 89
imp 20590 89
imp 2668 20591
imp 20592 89
imp 20593 89
all 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
all 20600
imp 20601 89
imp 20602 89
all 20603
imp 20604 89
imp 20605 89
all 20606
imp 20607 89
imp 2654 20608
imp 20609 2757
imp 20610 89
imp 20611 869
imp 20612 89
imp 20613 89
imp 336 20614
imp 20615 89
imp 20616 89
all 20617
imp 20618 89
imp 20619 89
all 20620
imp 20621 89
imp 1241 20622
all 20623
imp 20624 89
imp 1237 20625
imp 20626 89
imp 20627 89
imp 371 20628
imp 20629 89
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
all 20634
imp 20635 89
imp 2859 5908
imp 20637 89
imp 20638 89
imp 2825 20639
imp 20640 89
imp 20641 89
imp 1828 20642
imp 20643 89
imp 20644 89
imp 1764 20645
imp 20646 89
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
all 20651
imp 20652 89
imp 20653 89
all 20654
imp 20655 89
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
imp 2791 20662
imp 20663 2889
imp 20664 89
imp 20665 869
imp 20666 89
imp 20667 89
imp 336 20668
imp 20669 89
imp 20670 89
all 20671
imp 20672 89
imp 20673 89
all 20674
imp 20675 89
imp 1488 20676
all 20677
imp 20678 89
imp 1484 20679
imp 20680 89
imp 20681 89
imp 371 20682
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
all 20688
imp 20689 89
imp 3033 17968
imp 20691 89
imp 20692 89
imp 3002 20693
imp 20694 89
imp 20695 89
imp 2968 20696
imp 20697 89
imp 20698 89
imp 2938 20699
imp 20700 89
imp 20701 89
all 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
all 20708
imp 20709 89
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
imp 2923 20716
imp 20717 3081
imp 20718 89
imp 20719 2015
imp 20720 89
imp 20721 89
imp 20690 20722
imp 20723 89
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
all 20728
imp 20729 89
imp 20636 20730
all 20731
all 20732
all 20733
all 20734
= 1293 2717
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
imp 2715 20740
imp 20741 89
imp 20742 815
imp 20743 89
imp 20744 89
imp 2709 20745
imp 20746 89
imp 20747 89
imp 740 20748
imp 20749 89
imp 20750 89
imp 2695 20751
imp 20752 89
imp 20753 89
imp 2668 20754
imp 20755 89
imp 20756 89
all 20757
imp 20758 89
imp 20759 89
all 20760
imp 20761 89
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
imp 2654 20771
imp 20772 2757
imp 20773 89
imp 20774 869
imp 20775 89
imp 20776 89
imp 336 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 1241 20785
all 20786
imp 20787 89
imp 1237 20788
imp 20789 89
imp 20790 89
imp 371 20791
imp 20792 89
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
= 1285 1946
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
imp 1944 20804
imp 20805 89
imp 20806 815
imp 20807 89
imp 20808 89
imp 2859 20809
imp 20810 89
imp 20811 89
imp 2825 20812
imp 20813 89
imp 20814 89
imp 1828 20815
imp 20816 89
imp 20817 89
imp 1764 20818
imp 20819 89
imp 20820 89
all 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
all 20827
imp 20828 89
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
imp 2791 20835
imp 20836 2889
imp 20837 89
imp 20838 869
imp 20839 89
imp 20840 89
imp 336 20841
imp 20842 89
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
all 20847
imp 20848 89
imp 1488 20849
all 20850
imp 20851 89
imp 1484 20852
imp 20853 89
imp 20854 89
imp 371 20855
imp 20856 89
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
all 20861
imp 20862 89
= 1283 3041
imp 20864 89
all 20865
imp 20866 89
imp 20867 89
imp 3039 20868
imp 20869 89
imp 20870 815
imp 20871 89
imp 20872 89
imp 3033 20873
imp 20874 89
imp 20875 89
imp 3002 20876
imp 20877 89
imp 20878 89
imp 2968 20879
imp 20880 89
imp 20881 89
imp 2938 20882
imp 20883 89
imp 20884 89
all 20885
imp 20886 89
imp 20887 89
all 20888
imp 20889 89
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 2923 20899
imp 20900 3081
imp 20901 89
imp 20902 2015
imp 20903 89
imp 20904 89
imp 20863 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
imp 20799 20913
all 20914
all 20915
all 20916
all 20917
all 20918
spec 3101 389 6086
spec 20919 411 20920
spec 20735 426 20921
spec 20582 568 20922
spec 20434 240 20923
spec 20295 127 20924
spec 20154 17 20925
mp 19955 20926 6086
= 127 112
= 240 127
= 568 1
= 4347 1
subst 14294 127 8 6086 15746
= 13360 18
= 1 127
imp 17193 19822
imp 20935 89
imp 20936 89
imp 371 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
= 3874 1113
imp 20946 89
all 20947
imp 20948 89
+ 1118 426
= 17 20950
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
imp 20949 20955
imp 20956 89
imp 20957 20033
imp 20958 89
imp 20959 89
imp 371 20960
imp 20961 89
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
all 20966
imp 20967 89
imp 1253 20033
imp 20969 89
imp 20970 89
imp 371 20971
imp 20972 89
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
all 20977
imp 20978 89
= 127 1
imp 20979 20980
imp 20968 20981
imp 5284 20229
all 20983
imp 20984 89
imp 2569 20985
imp 20986 89
imp 20987 89
imp 371 20988
imp 20989 89
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
all 20994
imp 20995 89
imp 5280 20985
imp 20997 89
imp 20998 89
imp 371 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
imp 21007 104
imp 20996 21008
all 21009
spec 21010 112 6086
spec 20982 5 21011
mp 20945 21012 6086
mp 19833 21013 6086
refl 112
law 21015
subst 20934 112 5 21014 21016
= 25 18
= 1 112
imp 19896 17542
imp 21020 89
imp 21021 89
imp 2709 21022
imp 21023 89
imp 21024 89
imp 740 21025
imp 21026 89
imp 21027 89
imp 19881 21028
imp 21029 89
imp 21030 89
imp 19854 21031
imp 21032 89
imp 21033 89
all 21034
imp 21035 89
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
all 21040
imp 21041 89
imp 21042 89
all 21043
imp 21044 89
imp 21045 89
all 21046
imp 21047 89
imp 19840 21048
imp 19927 632
imp 21050 89
imp 21049 21051
imp 21052 89
= 411 813
imp 21054 89
imp 20107 21055
imp 21056 89
imp 21057 89
imp 4664 21058
imp 21059 89
imp 21060 89
imp 1887 21061
imp 21062 89
imp 21063 89
imp 20092 21064
imp 21065 89
imp 21066 89
imp 20065 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 20051 21084
imp 20138 447
imp 21086 89
imp 21085 21087
imp 21088 89
imp 20142 5471
imp 21089 21090
+ 389 406
s 21092
+ 21093 1
= 21094 934
imp 21095 89
all 21096
imp 21097 89
= 943 741
imp 21099 89
all 21100
imp 21101 89
= 5334 525
imp 21102 21103
= 1756 415
imp 21105 89
all 21106
imp 21107 89
imp 21108 436
imp 21109 89
imp 21104 21110
imp 21111 89
= 1766 415
imp 21113 89
all 21114
imp 21115 89
imp 21116 447
= 1838 795
imp 1807 5353
imp 21119 89
imp 21120 89
imp 21118 21121
imp 21122 89
imp 21123 89
all 21124
imp 21125 89
imp 21126 89
all 21127
imp 21128 89
imp 21129 89
all 21130
imp 21131 89
imp 21132 89
all 21133
imp 21134 89
imp 21102 21135
imp 21136 89
imp 21117 21137
imp 21138 89
* 533 428
s 21140
= 7 21141
imp 21142 89
all 21143
imp 21144 89
* 1 21141
+ 21146 5
= 421 21147
imp 21148 89
all 21149
imp 21150 89
imp 21151 89
imp 21145 21152
imp 21153 89
imp 21154 4470
imp 21155 89
imp 21156 89
imp 2859 21157
imp 21158 89
imp 21159 89
imp 2825 21160
imp 21161 89
imp 21162 89
imp 21139 21163
imp 21164 89
imp 21165 89
imp 21112 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
all 21172
imp 21173 89
imp 21174 89
all 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
all 21181
imp 21182 89
imp 21098 21183
imp 21098 89
imp 21185 4088
imp 21186 89
imp 21184 21187
imp 21188 89
imp 21154 815
imp 21190 89
imp 21191 89
imp 2859 21192
imp 21193 89
imp 21194 89
imp 2825 21195
imp 21196 89
imp 21197 89
imp 21139 21198
imp 21199 89
imp 21200 89
imp 21112 21201
imp 21202 89
imp 21203 89
all 21204
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
all 21210
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
imp 21098 21218
imp 21185 191
imp 21220 89
imp 21219 21221
imp 21222 89
imp 21223 104
imp 21189 21224
all 21225
= 2232 627
imp 21227 89
all 21228
imp 21229 89
= 2049 428
imp 21231 89
all 21232
imp 21233 89
= 2241 741
imp 21234 21235
= 6124 765
imp 21237 89
all 21238
imp 21239 89
imp 21240 436
imp 21241 89
imp 21236 21242
imp 21243 89
= 6133 765
imp 21245 89
all 21246
imp 21247 89
imp 21248 447
= 2257 676
imp 6173 2285
imp 21251 89
imp 21252 89
imp 21250 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
all 21259
imp 21260 89
imp 21261 89
all 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
imp 21234 21267
imp 21268 89
imp 21249 21269
imp 21270 89
* 766 421
s 21272
= 7 21273
imp 21274 89
all 21275
imp 21276 89
* 1 21273
+ 21278 5
= 795 21279
imp 21280 89
all 21281
imp 21282 89
imp 21283 89
imp 21277 21284
imp 21285 89
imp 21286 4470
imp 21287 89
imp 21288 89
imp 6224 21289
imp 21290 89
imp 21291 89
imp 1087 21292
imp 21293 89
imp 21294 89
imp 21271 21295
imp 21296 89
imp 21297 89
imp 21244 21298
imp 21299 89
imp 21300 89
all 21301
imp 21302 89
imp 21303 89
all 21304
imp 21305 89
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
imp 21230 21315
imp 21230 89
imp 21317 4088
imp 21318 89
imp 21316 21319
imp 21320 89
imp 21286 815
imp 21322 89
imp 21323 89
imp 6224 21324
imp 21325 89
imp 21326 89
imp 1087 21327
imp 21328 89
imp 21329 89
imp 21271 21330
imp 21331 89
imp 21332 89
imp 21244 21333
imp 21334 89
imp 21335 89
all 21336
imp 21337 89
imp 21338 89
all 21339
imp 21340 89
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
imp 21230 21350
imp 21317 191
imp 21352 89
imp 21351 21353
imp 21354 89
imp 21355 104
imp 21321 21356
all 21357
all 21358
imp 1091 761
all 21360
all 21361
imp 21362 1127
imp 21363 89
imp 21364 89
imp 466 21365
imp 21366 89
imp 21367 89
all 21368
imp 21369 89
imp 21370 89
all 21371
imp 21372 89
imp 21373 17849
imp 21374 89
imp 21375 89
imp 1087 21376
imp 21377 89
imp 21378 89
imp 17846 21379
imp 21380 89
imp 21381 89
imp 17819 21382
imp 21383 89
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
imp 17805 21399
imp 21400 17879
imp 21401 89
imp 21373 16952
imp 21403 89
imp 21404 89
imp 1087 21405
imp 21406 89
imp 21407 89
imp 17846 21408
imp 21409 89
imp 21410 89
imp 17819 21411
imp 21412 89
imp 21413 89
all 21414
imp 21415 89
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
all 21420
imp 21421 89
imp 21422 89
all 21423
imp 21424 89
imp 21425 89
all 21426
imp 21427 89
imp 17805 21428
imp 21429 17910
imp 21430 89
imp 21431 104
imp 21402 21432
all 21433
all 21434
all 21435
= 4349 765
imp 21437 89
all 21438
imp 21439 89
= 2494 795
imp 21441 89
all 21442
imp 21443 89
= 2928 421
imp 21444 21445
= 1268 389
imp 21447 89
all 21448
imp 21449 89
imp 21450 436
imp 21451 89
imp 21446 21452
imp 21453 89
= 1277 389
imp 21455 89
all 21456
imp 21457 89
imp 21458 447
= 2499 1283
imp 1321 2947
imp 21461 89
imp 21462 89
imp 21460 21463
imp 21464 89
imp 21465 89
all 21466
imp 21467 89
imp 21468 89
all 21469
imp 21470 89
imp 21471 89
all 21472
imp 21473 89
imp 21474 89
all 21475
imp 21476 89
imp 21444 21477
imp 21478 89
imp 21459 21479
imp 21480 89
imp 21481 17942
imp 21482 89
imp 21483 89
imp 21454 21484
imp 21485 89
imp 21486 89
all 21487
imp 21488 89
imp 21489 89
all 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
imp 21498 89
all 21499
imp 21500 89
imp 21440 21501
imp 21440 89
imp 21503 4088
imp 21504 89
imp 21502 21505
imp 21506 89
imp 21481 17974
imp 21508 89
imp 21509 89
imp 21454 21510
imp 21511 89
imp 21512 89
all 21513
imp 21514 89
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
all 21519
imp 21520 89
imp 21521 89
all 21522
imp 21523 89
imp 21524 89
all 21525
imp 21526 89
imp 21440 21527
imp 21503 191
imp 21529 89
imp 21528 21530
imp 21531 89
imp 21532 104
imp 21507 21533
all 21534
all 21535
all 21536
all 21537
* 390 451
s 21539
= 7 21540
imp 21541 89
all 21542
imp 21543 89
* 1 21540
+ 21545 5
= 1283 21546
imp 21547 89
all 21548
imp 21549 89
imp 21550 89
imp 21544 21551
imp 21552 89
imp 21553 4470
imp 21554 89
imp 21555 89
imp 4453 21556
imp 21557 89
imp 21558 89
imp 1087 21559
imp 21560 89
imp 21561 89
imp 4423 21562
imp 21563 89
imp 21564 89
imp 4368 21565
imp 21566 89
imp 21567 89
all 21568
imp 21569 89
imp 21570 89
all 21571
imp 21572 89
imp 21573 89
all 21574
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
all 21580
imp 21581 89
imp 4353 21582
imp 21583 4503
imp 21584 89
imp 21553 815
imp 21586 89
imp 21587 89
imp 4453 21588
imp 21589 89
imp 21590 89
imp 1087 21591
imp 21592 89
imp 21593 89
imp 4423 21594
imp 21595 89
imp 21596 89
imp 4368 21597
imp 21598 89
imp 21599 89
all 21600
imp 21601 89
imp 21602 89
all 21603
imp 21604 89
imp 21605 89
all 21606
imp 21607 89
imp 21608 89
all 21609
imp 21610 89
imp 21611 89
all 21612
imp 21613 89
imp 4353 21614
imp 21615 4537
imp 21616 89
imp 21617 104
imp 21585 21618
all 21619
all 21620
all 21621
all 21622
all 21623
= 1628 4461
imp 21625 89
all 21626
imp 21627 89
imp 21628 89
imp 4459 21629
imp 21630 89
imp 21631 4470
imp 21632 89
imp 21633 89
imp 4453 21634
imp 21635 89
imp 21636 89
imp 1087 21637
imp 21638 89
imp 21639 89
imp 4423 21640
imp 21641 89
imp 21642 89
imp 4368 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
imp 21648 89
all 21649
imp 21650 89
imp 21651 89
all 21652
imp 21653 89
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
all 21658
imp 21659 89
imp 4353 21660
imp 21661 4503
imp 21662 89
imp 21631 815
imp 21664 89
imp 21665 89
imp 4453 21666
imp 21667 89
imp 21668 89
imp 1087 21669
imp 21670 89
imp 21671 89
imp 4423 21672
imp 21673 89
imp 21674 89
imp 4368 21675
imp 21676 89
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
all 21690
imp 21691 89
imp 4353 21692
imp 21693 4537
imp 21694 89
imp 21695 104
imp 21663 21696
all 21697
all 21698
all 21699
all 21700
all 21701
all 21702
spec 4548 449 6086
spec 21703 406 21704
spec 21624 389 21705
spec 21538 411 21706
spec 21436 568 21707
spec 21359 426 21708
spec 21226 17 21709
spec 21091 1 21710
mp 21053 21711 6086
mp 19931 21712 6086
refl 17
law 21714
subst 21019 17 1 21713 21715
subst 21018 1 17 21716 13216
subst 20933 5 112 21017 21717
subst 20931 8 127 20932 21718
subst 20930 8900 127 21719 6086
intro 21720
mp 19932 6086 15847
intro 21722
dne 21723
mp 6905 21721 21724
intro 21725
mp 19931 6086 6086
intro 21727
intro 21728
mp 19932 6086 21729
intro 21730
dne 21731
mp 19931 21726 21732
intro 21733
mp 19933 6086 6086
intro 21735
intro 21736
mp 19935 6086 21737
intro 21738
dne 21739
mp 19933 21734 21740
intro 21741
mp 19833 6086 6086
intro 21743
intro 21744
mp 19935 6086 21745
intro 21746
dne 21747
mp 19833 21742 21748
intro 21749
mp 19936 21750 6086
mp 20929 6086 21751
intro 21752
gen 21753
mp 19938 6086 21754
intro 21755
dne 21756
mp 20928 6086 21757
intro 21758
gen 21759
mp 19941 20927 21760
intro 21761
dne 21762
intro 21763
mp 18775 6086 6086
intro 21765
intro 21766
mp 18777 6086 21767
intro 21768
dne 21769
mp 18775 21764 21770
intro 21771
mp 18774 6086 6086
intro 21773
intro 21774
mp 18777 6086 21775
intro 21776
dne 21777
mp 18774 21772 21778
intro 21779
mp 18778 6086 6086
intro 21781
intro 21782
mp 18780 6086 21783
intro 21784
dne 21785
mp 18778 21780 21786
intro 21787
mp 18621 6086 6086
intro 21789
intro 21790
mp 18780 6086 21791
intro 21792
dne 21793
mp 18621 21788 21794
intro 21795
mp 18781 21796 6086
mp 19819 6086 21797
intro 21798
gen 21799
mp 18783 6086 21800
intro 21801
dne 21802
mp 37 6086 21803
intro 21804
gen 21805
mp 18786 19818 21806
intro 21807
dne 21808
intro 21809
intro 21810
gen 21811
gen 21812
intro 21813
gen 21814
mp 18217 18546 21815
gen 21816
gen 21817
gen 21818
gen 21819
gen 21820
mp 4760 18154 21821
intro 21822
mp 4536 6086 6086
intro 21824
intro 21825
mp 4538 6086 21826
intro 21827
dne 21828
mp 4501 21829 6086
subst 6098 1 0 21830 6578
mp 4502 6086 6086
intro 21832
intro 21833
mp 4504 6086 21834
intro 21835
dne 21836
mp 4501 21837 6086
subst 17227 0 1 21831 21838
mp 104 6086 21839
intro 21840
mp 4500 6086 6086
intro 21842
intro 21843
mp 4504 6086 21844
intro 21845
dne 21846
mp 4353 21847 6086
= 568 240
= 406 813
imp 21850 89
imp 5403 21851
imp 21852 89
imp 21853 89
imp 16326 21854
imp 21855 89
imp 21856 89
imp 740 21857
imp 21858 89
imp 21859 89
imp 5374 21860
imp 21861 89
imp 21862 89
imp 5344 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
imp 17619 21880
= 240 0
imp 17650 21882
imp 21883 89
imp 21881 21884
mp 21881 6086 6086
intro 21886
intro 21887
mp 21885 6086 21888
intro 21889
dne 21890
mp 17619 21891 6086
= 426 568
= 411 426
= 389 411
= 406 389
= 449 406
= 934 1
* 411 426
* 21899 568
* 21900 240
* 389 411
* 21902 426
* 21903 568
= 21904 1
= 1 449
refl 406
law 21907
subst 21906 406 813 6086 21908
* 1 411
* 21910 426
* 21911 568
* 127 112
* 21913 17
* 21914 5
= 21912 21915
= 1 389
= 411 0
imp 5348 21918
* 59 934
= 21920 17
imp 21921 89
imp 596 21922
imp 21923 89
imp 21924 89
imp 1863 21925
imp 21926 89
imp 21927 89
imp 4613 21928
imp 21929 89
imp 21930 89
imp 5350 21931
imp 21932 89
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
all 21937
imp 21938 89
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 5333 21945
imp 21946 89
imp 21919 21947
imp 21948 89
= 389 0
imp 2255 21950
* 59 627
= 21952 17
imp 21953 89
imp 596 21954
imp 21955 89
imp 21956 89
imp 2282 21957
imp 21958 89
imp 21959 89
imp 1807 21960
imp 21961 89
imp 21962 89
imp 2258 21963
imp 21964 89
imp 21965 89
all 21966
imp 21967 89
imp 21968 89
all 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
imp 2240 21977
imp 21978 89
imp 21951 21979
imp 21980 89
imp 2255 191
imp 2282 4054
imp 21983 89
imp 21984 89
imp 1807 21985
imp 21986 89
imp 21987 89
imp 2258 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
all 21997
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
imp 2240 22002
imp 22003 89
imp 21982 22004
imp 22005 89
imp 22006 13192
imp 21981 22007
imp 11043 4088
imp 6809 4152
imp 22010 89
imp 22011 89
imp 6173 22012
imp 22013 89
imp 22014 89
imp 11045 22015
imp 22016 89
imp 22017 89
all 22018
imp 22019 89
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
imp 22026 89
all 22027
imp 22028 89
imp 11028 22029
imp 22030 89
imp 22009 22031
imp 22032 89
imp 11043 191
imp 6809 4054
imp 22035 89
imp 22036 89
imp 6173 22037
imp 22038 89
imp 22039 89
imp 11045 22040
imp 22041 89
imp 22042 89
all 22043
imp 22044 89
imp 22045 89
all 22046
imp 22047 89
imp 22048 89
all 22049
imp 22050 89
imp 22051 89
all 22052
imp 22053 89
imp 11028 22054
imp 22055 89
imp 22034 22056
imp 22057 89
imp 22058 104
imp 22033 22059
all 22060
= 442 112
imp 22062 89
all 22063
imp 22064 89
imp 22065 4088
= 113 421
imp 22067 89
all 22068
imp 22069 89
= 4094 451
imp 524 4155
imp 22072 89
imp 22073 89
imp 22071 22074
imp 22075 89
imp 22076 89
all 22077
imp 22078 89
imp 22079 89
all 22080
imp 22081 89
imp 22082 89
all 22083
imp 22084 89
imp 22085 89
all 22086
imp 22087 89
imp 22070 22088
imp 22089 89
imp 22066 22090
imp 22091 89
imp 22065 191
imp 524 4180
imp 22094 89
imp 22095 89
imp 22071 22096
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
imp 22101 89
all 22102
imp 22103 89
imp 22104 89
all 22105
imp 22106 89
imp 22107 89
all 22108
imp 22109 89
imp 22070 22110
imp 22111 89
imp 22093 22112
imp 22113 89
imp 22114 104
imp 22092 22115
all 22116
all 22117
spec 4206 765 6086
spec 22118 627 22119
spec 22061 411 22120
spec 22008 112 22121
mp 21949 22122 6086
mp 5374 22123 6086
refl 411
law 22125
subst 21917 411 112 22124 22126
* 127 1
* 22128 426
* 22129 568
= 22130 21915
= 13630 627
imp 22132 89
all 22133
imp 22134 89
imp 22135 632
= 639 627
= 495 1913
imp 22138 89
all 22139
imp 22140 89
+ 1918 240
= 17 22142
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
imp 22141 22147
imp 22148 89
imp 22149 89
imp 2453 22150
imp 22151 89
imp 22152 89
imp 466 22153
imp 22154 89
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 22161 719
imp 22162 89
imp 22163 89
imp 22137 22164
imp 22165 89
imp 22166 89
all 22167
imp 22168 89
imp 22169 89
all 22170
imp 22171 89
imp 22172 89
all 22173
imp 22174 89
imp 22175 89
all 22176
imp 22177 89
imp 18638 22178
imp 22179 89
imp 22136 22180
imp 22181 89
= 426 0
imp 22135 22183
* 59 449
= 22185 17
imp 22186 89
imp 596 22187
imp 22188 89
imp 22189 89
imp 710 22190
imp 22191 89
imp 22192 89
imp 22161 22193
imp 22194 89
imp 22195 89
imp 22137 22196
imp 22197 89
imp 22198 89
all 22199
imp 22200 89
imp 22201 89
all 22202
imp 22203 89
imp 22204 89
all 22205
imp 22206 89
imp 22207 89
all 22208
imp 22209 89
imp 18638 22210
imp 22211 89
imp 22184 22212
imp 22213 89
= 4369 415
imp 22215 89
all 22216
imp 22217 89
imp 22218 21918
= 1838 415
imp 4402 21928
imp 22221 89
imp 22222 89
imp 22220 22223
imp 22224 89
imp 22225 89
all 22226
imp 22227 89
imp 22228 89
all 22229
imp 22230 89
imp 22231 89
all 22232
imp 22233 89
imp 22234 89
all 22235
imp 22236 89
imp 18893 22237
imp 22238 89
imp 22219 22239
imp 22240 89
imp 22218 191
imp 1863 4054
imp 22243 89
imp 22244 89
imp 4402 22245
imp 22246 89
imp 22247 89
imp 22220 22248
imp 22249 89
imp 22250 89
all 22251
imp 22252 89
imp 22253 89
all 22254
imp 22255 89
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
all 22260
imp 22261 89
imp 18893 22262
imp 22263 89
imp 22242 22264
imp 22265 89
= 411 1
imp 22266 22267
imp 22241 22268
= 2419 765
imp 22270 89
all 22271
imp 22272 89
imp 22273 4088
= 2257 765
imp 2282 4152
imp 22276 89
imp 22277 89
imp 2450 22278
imp 22279 89
imp 22280 89
imp 22275 22281
imp 22282 89
imp 22283 89
all 22284
imp 22285 89
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
all 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 19850 22295
imp 22296 89
imp 22274 22297
imp 22298 89
imp 22273 191
imp 2450 21985
imp 22301 89
imp 22302 89
imp 22275 22303
imp 22304 89
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
all 22309
imp 22310 89
imp 22311 89
all 22312
imp 22313 89
imp 22314 89
all 22315
imp 22316 89
imp 19850 22317
imp 22318 89
imp 22300 22319
imp 22320 89
imp 22321 104
imp 22299 22322
all 22323
= 18643 112
imp 22325 89
all 22326
imp 22327 89
imp 22328 4088
= 113 627
imp 22330 89
all 22331
imp 22332 89
= 4094 525
imp 18673 4155
imp 22335 89
imp 22336 89
imp 22334 22337
imp 22338 89
imp 22339 89
all 22340
imp 22341 89
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
all 22346
imp 22347 89
imp 22348 89
all 22349
imp 22350 89
imp 22333 22351
imp 22352 89
imp 22329 22353
imp 22354 89
imp 22328 191
imp 18673 4180
imp 22357 89
imp 22358 89
imp 22334 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
imp 22364 89
all 22365
imp 22366 89
imp 22367 89
all 22368
imp 22369 89
imp 22370 89
all 22371
imp 22372 89
imp 22333 22373
imp 22374 89
imp 22356 22375
imp 22376 89
imp 22377 104
imp 22355 22378
all 22379
all 22380
spec 4206 389 6086
spec 22381 934 22382
spec 22324 426 22383
spec 22269 17 22384
mp 22214 22385 6086
imp 9595 447
= 943 5
imp 22388 89
all 22389
imp 22390 89
= 1838 127
= 169 389
imp 22393 89
all 22394
imp 22395 89
imp 22396 491
all 22397
all 22398
= 495 1725
imp 22400 89
all 22401
imp 22402 89
+ 1730 240
= 17 22404
imp 22405 89
all 22406
imp 22407 89
imp 22408 89
imp 22403 22409
imp 22410 89
imp 22411 89
imp 22399 22412
imp 22413 89
imp 22414 89
imp 466 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
all 22421
imp 22422 89
imp 22423 5353
imp 22424 89
imp 22425 89
imp 22392 22426
imp 22427 89
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
imp 22434 89
all 22435
imp 22436 89
imp 22437 89
all 22438
imp 22439 89
imp 22391 22440
imp 22441 89
imp 22387 22442
imp 22443 89
= 1 406
+ 627 389
= 22446 765
imp 5333 22447
imp 5340 21950
imp 22449 89
imp 22448 22450
imp 22451 89
+ 415 406
= 22453 525
imp 2240 22454
= 406 0
imp 2247 22456
imp 22457 89
imp 22455 22458
imp 22459 89
imp 2240 5330
imp 2247 191
imp 22462 89
imp 22461 22463
imp 22464 89
= 406 1
imp 22465 22466
imp 22460 22467
+ 765 5
= 22469 741
imp 11028 22470
imp 11035 4088
imp 22472 89
imp 22471 22473
imp 22474 89
imp 11028 2237
imp 11035 191
imp 22477 89
imp 22476 22478
imp 22479 89
imp 22480 104
imp 22475 22481
all 22482
= 18 428
imp 22070 22484
= 431 112
imp 22486 89
all 22487
imp 22488 89
imp 22489 4088
imp 22490 89
imp 22485 22491
imp 22492 89
= 25 428
imp 22070 22494
imp 22489 191
imp 22496 89
imp 22495 22497
imp 22498 89
imp 22499 104
imp 22493 22500
all 22501
all 22502
spec 4223 765 6086
spec 22503 627 22504
spec 22483 389 22505
spec 22468 127 22506
mp 22452 22507 6086
mp 5344 22508 6086
refl 389
law 22510
subst 22445 389 127 22509 22511
subst 22444 127 389 22512 6086
mp 22182 22386 22513
subst 13202 426 17 22514 13204
* 21913 1
* 22516 568
= 22517 21915
= 13476 768
imp 22519 89
all 22520
imp 22521 89
+ 773 389
= 17 22523
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
imp 22522 22528
imp 22529 89
imp 22530 89
imp 16315 22531
imp 22532 89
imp 22533 89
imp 466 22534
imp 22535 89
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
= 13630 1913
imp 22543 89
all 22544
imp 22545 89
+ 1918 406
= 17 22547
imp 22548 89
all 22549
imp 22550 89
imp 22551 89
imp 22546 22552
imp 22553 89
imp 22554 89
imp 1910 22555
imp 22556 89
imp 22557 89
imp 466 22558
imp 22559 89
imp 22560 89
all 22561
imp 22562 89
imp 22563 89
all 22564
imp 22565 89
imp 8913 89
imp 1910 22567
imp 22568 89
imp 22569 89
imp 466 22570
imp 22571 89
imp 22572 89
all 22573
imp 22574 89
imp 22575 89
all 22576
imp 22577 89
= 426 1
imp 22578 22579
imp 22566 22580
imp 9248 89
imp 11072 22582
imp 22583 89
imp 22584 89
imp 466 22585
imp 22586 89
imp 22587 89
all 22588
imp 22589 89
imp 22590 89
all 22591
imp 22592 89
imp 22593 104
imp 11083 22594
all 22595
imp 3800 761
all 22597
all 22598
imp 22599 3857
imp 22600 89
imp 22601 89
imp 466 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
imp 22599 3819
imp 22611 89
imp 22612 89
imp 466 22613
imp 22614 89
imp 22615 89
all 22616
imp 22617 89
imp 22618 89
all 22619
imp 22620 89
imp 22621 104
imp 22610 22622
all 22623
all 22624
spec 4345 415 6086
spec 22625 934 22626
spec 22596 568 22627
spec 22581 5 22628
mp 22542 22629 6086
mp 16326 22630 6086
subst 13211 568 5 22631 13213
* 21914 1
= 22633 21915
= 9106 5390
imp 22635 89
all 22636
imp 22637 89
+ 5395 568
= 428 22639
imp 22640 89
all 22641
imp 22642 89
imp 22643 89
imp 22638 22644
imp 22645 89
= 3874 2322
imp 22647 89
all 22648
imp 22649 89
+ 2327 426
= 421 22651
imp 22652 89
all 22653
imp 22654 89
imp 22655 89
imp 22650 22656
imp 22657 89
imp 2335 20930
imp 22658 22659
= 169 11085
imp 22661 89
all 22662
imp 22663 89
+ 11090 17
= 795 22665
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
imp 22664 22670
imp 22671 89
imp 11098 104
imp 22672 22673
all 22674
* 261 795
s 22676
= 169 22677
imp 22678 89
all 22679
imp 22680 89
* 1 22677
+ 22682 17
= 676 22683
imp 22684 89
all 22685
imp 22686 89
imp 22687 89
imp 22681 22688
imp 22689 89
= 7 22677
imp 22691 89
all 22692
imp 22693 89
+ 22682 5
= 676 22695
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
imp 22694 22700
imp 22701 89
imp 22702 104
imp 22690 22703
all 22704
all 22705
= 451 329
imp 22707 89
all 22708
imp 22709 89
imp 22710 89
imp 327 22711
imp 22712 89
= 451 341
imp 22714 89
all 22715
imp 22716 89
imp 22717 89
imp 340 22718
imp 22719 89
imp 22720 104
imp 22713 22721
all 22722
all 22723
all 22724
spec 354 741 6086
spec 22725 525 22726
spec 22706 627 22727
spec 22675 240 22728
spec 22660 1 22729
mp 22646 22730 6086
mp 5403 22731 6086
subst 13377 240 1 22732 14291
refl 813
law 22734
subst 22634 1 240 22733 22735
subst 22518 5 568 22632 22736
subst 22131 17 426 22515 22737
subst 21916 112 411 22127 22738
subst 21905 813 406 21909 22739
subst 21898 21901 406 22740 6086
intro 22741
mp 21850 6086 6086
intro 22743
intro 22744
mp 21852 6086 22745
intro 22746
dne 22747
mp 21850 22742 22748
intro 22749
mp 5403 6086 6086
intro 22751
intro 22752
mp 21852 6086 22753
intro 22754
dne 22755
mp 5403 22750 22756
intro 22757
mp 21853 6086 6086
intro 22759
intro 22760
mp 21855 6086 22761
intro 22762
dne 22763
mp 21853 22758 22764
intro 22765
mp 16326 6086 6086
intro 22767
intro 22768
mp 21855 6086 22769
intro 22770
dne 22771
mp 16326 22766 22772
intro 22773
mp 21856 6086 6086
intro 22775
intro 22776
mp 21858 6086 22777
intro 22778
dne 22779
mp 21856 22774 22780
intro 22781
mp 740 6086 6086
intro 22783
intro 22784
mp 21858 6086 22785
intro 22786
dne 22787
mp 740 22782 22788
intro 22789
mp 21859 6086 6086
intro 22791
intro 22792
mp 21861 6086 22793
intro 22794
dne 22795
mp 21859 22790 22796
intro 22797
mp 5374 6086 6086
intro 22799
intro 22800
mp 21861 6086 22801
intro 22802
dne 22803
mp 5374 22798 22804
intro 22805
mp 21862 6086 6086
intro 22807
intro 22808
mp 21864 6086 22809
intro 22810
dne 22811
mp 21862 22806 22812
intro 22813
mp 5344 6086 6086
intro 22815
intro 22816
mp 21864 6086 22817
intro 22818
dne 22819
mp 5344 22814 22820
intro 22821
mp 21865 22822 6086
mp 21897 6086 22823
intro 22824
gen 22825
mp 21867 6086 22826
intro 22827
dne 22828
mp 21896 6086 22829
intro 22830
gen 22831
mp 21870 6086 22832
intro 22833
dne 22834
mp 21895 6086 22835
intro 22836
gen 22837
mp 21873 6086 22838
intro 22839
dne 22840
mp 21894 6086 22841
intro 22842
gen 22843
mp 21876 6086 22844
intro 22845
dne 22846
mp 21893 6086 22847
intro 22848
gen 22849
mp 21879 21892 22850
intro 22851
dne 22852
intro 22853
mp 4469 6086 6086
intro 22855
intro 22856
mp 4471 6086 22857
intro 22858
dne 22859
mp 4469 22854 22860
intro 22861
mp 4468 6086 6086
intro 22863
intro 22864
mp 4471 6086 22865
intro 22866
dne 22867
mp 4468 22862 22868
intro 22869
mp 4472 6086 6086
intro 22871
intro 22872
mp 4474 6086 22873
intro 22874
dne 22875
mp 4472 22870 22876
intro 22877
mp 4453 6086 6086
intro 22879
intro 22880
mp 4474 6086 22881
intro 22882
dne 22883
mp 4453 22878 22884
intro 22885
mp 4475 6086 6086
intro 22887
intro 22888
mp 4477 6086 22889
intro 22890
dne 22891
mp 4475 22886 22892
intro 22893
mp 1087 6086 6086
intro 22895
intro 22896
mp 4477 6086 22897
intro 22898
dne 22899
mp 1087 22894 22900
intro 22901
mp 4478 6086 6086
intro 22903
intro 22904
mp 4480 6086 22905
intro 22906
dne 22907
mp 4478 22902 22908
intro 22909
mp 4423 6086 6086
intro 22911
intro 22912
mp 4480 6086 22913
intro 22914
dne 22915
mp 4423 22910 22916
intro 22917
mp 4481 6086 6086
intro 22919
intro 22920
mp 4483 6086 22921
intro 22922
dne 22923
mp 4481 22918 22924
intro 22925
mp 4368 6086 6086
intro 22927
intro 22928
mp 4483 6086 22929
intro 22930
dne 22931
mp 4368 22926 22932
intro 22933
mp 4484 22934 6086
mp 21849 6086 22935
intro 22936
gen 22937
mp 4486 6086 22938
intro 22939
dne 22940
mp 20929 6086 22941
intro 22942
gen 22943
mp 4489 6086 22944
intro 22945
dne 22946
mp 20928 6086 22947
intro 22948
gen 22949
mp 4492 6086 22950
intro 22951
dne 22952
mp 19819 6086 22953
intro 22954
gen 22955
mp 4495 6086 22956
intro 22957
dne 22958
mp 37 6086 22959
intro 22960
gen 22961
mp 4498 21848 22962
intro 22963
dne 22964
mp 104 6086 22965
intro 22966
mp 4501 21841 22967
intro 22968
dne 22969
intro 22970
intro 22971
gen 22972
gen 22973
gen 22974
gen 22975
gen 22976
gen 22977
gen 22978
gen 22979
mp 4549 21823 22980
intro 22981
= 169 1723
imp 22983 89
all 22984
imp 22985 89
imp 22986 4303
all 22987
all 22988
imp 18170 89
imp 22989 22990
imp 22991 89
imp 22992 89
imp 466 22993
imp 22994 89
imp 22995 89
all 22996
imp 22997 89
imp 22998 89
all 22999
imp 23000 89
imp 18200 89
imp 22989 23002
imp 23003 89
imp 23004 89
imp 466 23005
imp 23006 89
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
all 23011
imp 23012 89
imp 23013 104
imp 23001 23014
all 23015
all 23016
imp 4344 23017
all 23018
imp 3288 4273
all 23020
all 23021
imp 5268 89
imp 23022 23023
imp 23024 89
imp 23025 89
imp 466 23026
imp 23027 89
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
all 23032
imp 23033 89
imp 23022 3770
imp 23035 89
imp 23036 89
imp 466 23037
imp 23038 89
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
imp 23045 104
imp 23034 23046
all 23047
all 23048
ind 4344
imp 3288 4303
all 23051
all 23052
imp 23053 3770
imp 23054 89
imp 23055 89
imp 466 23056
imp 23057 89
imp 23058 89
all 23059
imp 23060 89
imp 23061 89
all 23062
imp 23063 89
imp 23064 3782
spec 4256 17 6086
spec 23065 1 23066
mp 23045 23067 6086
subst 6098 1 51 23068 6578
spec 23065 5 23066
mp 23034 23070 6086
subst 17227 51 1 23069 23071
intro 23072
intro 23073
gen 23074
gen 23075
mp 23049 23050 23076
* 5 389
s 23078
+ 23079 1
= 23080 477
imp 23081 89
all 23082
imp 23083 89
+ 482 23078
= 127 23085
imp 23086 89
all 23087
imp 23088 89
imp 23089 89
imp 23084 23090
imp 23091 89
imp 307 23092
imp 564 23093
all 23094
all 23095
imp 23096 585
imp 23097 89
imp 23098 89
imp 466 23099
imp 23100 89
imp 23101 89
all 23102
imp 23103 89
imp 23104 89
all 23105
imp 23106 89
* 1 127
= 17 23108
imp 23109 89
imp 23107 23110
imp 23111 89
imp 23112 89
all 23113
= 169 794
imp 23115 89
all 23116
imp 23117 89
imp 23118 23093
all 23119
all 23120
imp 4989 89
imp 23121 23122
imp 23123 89
imp 23124 89
imp 466 23125
imp 23126 89
imp 23127 89
all 23128
imp 23129 89
imp 23130 89
all 23131
imp 23132 89
* 5 406
s 23134
+ 23135 1
= 23136 477
imp 23137 89
all 23138
imp 23139 89
+ 482 23134
= 127 23141
imp 23142 89
all 23143
imp 23144 89
imp 23145 89
imp 23140 23146
imp 23147 89
imp 307 23148
imp 22396 23149
all 23150
all 23151
imp 1738 89
imp 23152 23153
imp 23154 89
imp 23155 89
imp 466 23156
imp 23157 89
imp 23158 89
all 23159
imp 23160 89
imp 23161 89
all 23162
imp 23163 89
* 1 240
= 5 23165
imp 23166 89
imp 23164 23167
imp 23168 89
imp 23169 89
all 23170
imp 23171 89
imp 23133 23172
imp 3732 23149
all 23174
all 23175
imp 23176 3785
imp 23177 89
imp 23178 89
imp 466 23179
imp 23180 89
imp 23181 89
all 23182
imp 23183 89
imp 23184 89
all 23185
imp 23186 89
* 5 449
s 23188
+ 23189 1
= 23190 477
imp 23191 89
all 23192
imp 23193 89
+ 482 23188
= 127 23195
imp 23196 89
all 23197
imp 23198 89
imp 23199 89
imp 23194 23200
imp 23201 89
imp 307 23202
imp 3800 23203
all 23204
all 23205
imp 23206 3819
imp 23207 89
imp 23208 89
imp 466 23209
imp 23210 89
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
all 23215
imp 23216 89
* 1 568
= 5 23218
imp 23219 89
imp 23217 23220
imp 23221 89
imp 23222 89
all 23223
imp 23224 89
imp 23187 23225
all 23226
spec 4328 112 6086
spec 23227 17 23228
spec 23173 5 23229
mp 23001 23230 6086
= 17 23165
imp 23232 89
imp 23164 23233
imp 23234 89
imp 23235 89
all 23236
imp 4963 89
imp 23121 23238
imp 23239 89
imp 23240 89
imp 466 23241
imp 23242 89
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
all 23247
imp 23248 89
= 169 390
imp 23250 89
all 23251
imp 23252 89
imp 23253 23149
all 23254
all 23255
imp 6928 89
imp 23256 23257
imp 23258 89
imp 23259 89
imp 466 23260
imp 23261 89
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
all 23266
imp 23267 89
imp 4001 23203
all 23269
all 23270
= 372 4006
imp 23272 89
all 23273
imp 23274 89
+ 4011 112
= 17 23276
imp 23277 89
all 23278
imp 23279 89
imp 23280 89
imp 23275 23281
imp 23282 89
imp 23283 89
imp 23271 23284
imp 23285 89
imp 23286 89
imp 466 23287
imp 23288 89
imp 23289 89
all 23290
imp 23291 89
imp 23292 89
all 23293
imp 23294 89
imp 23295 23220
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
imp 23268 23300
imp 3732 23203
all 23302
all 23303
imp 23304 3785
imp 23305 89
imp 23306 89
imp 466 23307
imp 23308 89
imp 23309 89
all 23310
imp 23311 89
imp 23312 89
all 23313
imp 23314 89
* 5 934
s 23316
+ 23317 1
= 23318 477
imp 23319 89
all 23320
imp 23321 89
+ 482 23316
= 127 23323
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
imp 23322 23328
imp 23329 89
imp 307 23330
imp 3800 23331
all 23332
all 23333
imp 23334 3819
imp 23335 89
imp 23336 89
imp 466 23337
imp 23338 89
imp 23339 89
all 23340
imp 23341 89
imp 23342 89
all 23343
imp 23344 89
* 1 426
= 5 23346
imp 23347 89
imp 23345 23348
imp 23349 89
imp 23350 89
all 23351
imp 23352 89
imp 23315 23353
all 23354
spec 4328 127 6086
spec 23355 112 23356
spec 23301 5 23357
mp 23249 23358 6086
* 5 240
* 17 568
= 23361 1
mp 23232 6086 6086
intro 23363
intro 23364
mp 23234 6086 23365
intro 23366
dne 23367
subst 21019 17 23165 23368 21715
= 23361 23218
imp 4806 89
imp 23152 23371
imp 23372 89
imp 23373 89
imp 466 23374
imp 23375 89
imp 23376 89
all 23377
imp 23378 89
imp 23379 89
all 23380
imp 23381 89
= 495 4006
imp 23383 89
all 23384
imp 23385 89
+ 4011 240
= 17 23387
imp 23388 89
all 23389
imp 23390 89
imp 23391 89
imp 23386 23392
imp 23393 89
imp 23394 89
imp 23271 23395
imp 23396 89
imp 23397 89
imp 466 23398
imp 23399 89
imp 23400 89
all 23401
imp 23402 89
imp 23403 89
all 23404
imp 23405 89
imp 23295 17227
imp 23406 23407
imp 3970 23331
all 23409
all 23410
imp 23411 4135
imp 23412 89
imp 23413 89
imp 466 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
imp 405 89
imp 23411 23423
imp 23424 89
imp 23425 89
imp 466 23426
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
all 23432
imp 23433 89
imp 23434 104
imp 23422 23435
all 23436
spec 23437 5 6086
spec 23408 1 23438
= 112 23360
imp 23440 89
imp 23382 23441
mp 23382 6086 6086
intro 23443
intro 23444
mp 23442 6086 23445
intro 23446
dne 23447
mp 23382 23439 23448
mp 23164 6086 6086
intro 23450
intro 23451
mp 23234 6086 23452
intro 23453
dne 23454
mp 23164 23449 23455
refl 23360
law 23457
subst 23370 5 1 23456 23458
subst 23362 23165 17 23369 23459
mp 23440 6086 6086
intro 23461
intro 23462
mp 23442 6086 23463
intro 23464
dne 23465
subst 20980 23360 17 23460 23466
mp 19819 6086 23467
intro 23468
gen 23469
mp 23237 23359 23470
intro 23471
dne 23472
mp 37 6086 23473
intro 23474
gen 23475
mp 23114 23231 23476
intro 23477
dne 23478
intro 23479
intro 23480
gen 23481
gen 23482
intro 23483
gen 23484
mp 23019 23077 23485
gen 23486
mp 4346 22982 23487
intro 23488
imp 23114 89
= 112 23165
imp 23491 89
imp 23164 23492
imp 23493 89
imp 23494 89
all 23495
imp 23496 89
* 241 17
s 23498
= 7 23499
imp 23500 89
all 23501
imp 23502 89
* 1 23499
+ 23504 5
= 112 23505
imp 23506 89
all 23507
imp 23508 89
imp 23509 89
imp 23503 23510
imp 23511 89
imp 23512 89
all 23513
= 240 300
imp 23515 89
all 23516
imp 23517 89
imp 23518 89
imp 298 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
all 23524
spec 3391 5 6086
spec 23525 1 23526
spec 3389 112 23527
= 127 23218
imp 23529 89
imp 23295 23530
imp 23531 89
imp 23532 89
all 23533
imp 23534 89
spec 23533 1 6086
= 127 459
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
imp 458 23541
imp 23542 89
= 568 300
imp 23544 89
all 23545
imp 23546 89
imp 23547 89
imp 298 23548
imp 23549 89
= 568 23085
imp 23551 89
all 23552
imp 23553 89
imp 23554 89
imp 23084 23555
imp 23556 89
imp 23550 23557
imp 564 23558
all 23559
all 23560
= 169 571
imp 23562 89
all 23563
imp 23564 89
+ 576 17
= 127 23566
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
imp 23565 23571
imp 23572 89
imp 23573 89
imp 23561 23574
imp 23575 89
imp 23576 89
imp 23543 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
spec 23162 17 6086
* 51 17
s 23584
= 454 23585
imp 23586 89
all 23587
imp 23588 89
* 1 23585
+ 23590 51
= 112 23591
imp 23592 89
all 23593
imp 23594 89
imp 23595 89
imp 23589 23596
imp 23597 89
* 475 127
s 23599
= 4290 23600
imp 23601 89
all 23602
imp 23603 89
* 1 23600
+ 23605 4288
= 240 23606
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
imp 23604 23611
imp 23612 89
imp 3703 23613
imp 3800 23614
all 23615
all 23616
imp 23617 23513
imp 23618 89
imp 23619 89
imp 23598 23620
imp 23621 89
spec 23580 5 6086
mp 23598 6086 6086
= 372 794
imp 23625 89
all 23626
imp 23627 89
= 7 3434
imp 23629 89
all 23630
imp 23631 89
* 1 3434
+ 23633 5
= 568 23634
imp 23635 89
all 23636
imp 23637 89
imp 23638 89
imp 23632 23639
imp 23640 89
* 853 240
s 23642
= 23080 23643
imp 23644 89
all 23645
imp 23646 89
* 1 23643
+ 23648 23078
= 568 23649
imp 23650 89
all 23651
imp 23652 89
imp 23653 89
imp 23647 23654
imp 23655 89
imp 23641 23656
imp 23628 23657
* 475 568
s 23659
= 23136 23660
imp 23661 89
all 23662
imp 23663 89
* 1 23660
+ 23665 23134
= 426 23666
imp 23667 89
all 23668
imp 23669 89
imp 23670 89
imp 23664 23671
imp 23672 89
imp 3561 23673
imp 23253 23674
all 23675
spec 23676 5 6086
spec 23658 1 23677
+ 426 1
= 23679 1723
imp 23680 89
all 23681
imp 23682 89
= 372 411
imp 23684 89
all 23685
imp 23686 89
= 420 5
imp 23688 89
all 23689
imp 23690 89
= 372 5
imp 23692 89
all 23693
imp 23694 89
imp 23691 23695
imp 23687 23696
= 239 17
imp 23698 89
all 23699
imp 23700 89
= 239 5
imp 23702 89
all 23703
imp 23704 89
imp 108 23705
imp 23701 23706
all 23707
spec 125 6 6086
spec 23708 568 23709
spec 23697 569 23710
mp 3800 23711 6086
spec 102 568 6086
mp 23683 23712 23713
mp 22986 23678 23714
mp 3703 23715 6086
intro 23716
intro 23717
gen 23718
gen 23719
mp 23617 6086 23720
mp 23512 23721 6086
intro 23722
mp 23619 23624 23723
intro 23724
mp 23622 23623 23725
intro 23726
mp 23582 23583 23727
intro 23728
mp 23164 6086 23729
* 18155 17
s 23731
= 4227 23732
imp 23733 89
all 23734
imp 23735 89
* 1 23732
+ 23737 4225
= 112 23738
imp 23739 89
all 23740
imp 23741 89
imp 23742 89
imp 23736 23743
imp 23744 89
= 239 23732
imp 23746 89
all 23747
imp 23748 89
+ 23737 127
= 112 23750
imp 23751 89
all 23752
imp 23753 89
imp 23754 89
imp 23749 23755
imp 23756 89
* 4918 112
s 23758
= 495 23759
imp 23760 89
all 23761
imp 23762 89
* 1 23759
+ 23764 240
= 127 23765
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
imp 23763 23770
imp 23771 89
= 7 23759
imp 23773 89
all 23774
imp 23775 89
+ 23764 5
= 127 23777
imp 23778 89
all 23779
imp 23780 89
imp 23781 89
imp 23776 23782
imp 23783 89
imp 23784 20980
imp 23772 23785
* 4761 127
s 23787
= 169 23788
imp 23789 89
all 23790
imp 23791 89
* 1 23788
+ 23793 17
= 240 23794
imp 23795 89
all 23796
imp 23797 89
imp 23798 89
imp 23792 23799
imp 23800 89
= 7 23788
imp 23802 89
all 23803
imp 23804 89
+ 23793 5
= 240 23806
imp 23807 89
all 23808
imp 23809 89
imp 23810 89
imp 23805 23811
imp 23812 89
imp 23813 104
imp 23801 23814
all 23815
= 169 3434
imp 23817 89
all 23818
imp 23819 89
+ 23633 17
= 568 23821
imp 23822 89
all 23823
imp 23824 89
imp 23825 89
imp 23820 23826
imp 23827 89
imp 23641 104
imp 23828 23829
all 23830
all 23831
= 426 329
imp 23833 89
all 23834
imp 23835 89
imp 23836 89
imp 327 23837
imp 23838 89
= 426 341
imp 23840 89
all 23841
imp 23842 89
imp 23843 89
imp 340 23844
imp 23845 89
imp 23846 104
imp 23839 23847
all 23848
all 23849
all 23850
spec 354 17 6086
spec 23851 5 23852
spec 23832 238 23853
spec 23816 112 23854
spec 23786 23165 23855
mp 23757 23856 6086
= 495 241
imp 23858 89
all 23859
imp 23860 89
= 9106 569
imp 23862 89
all 23863
imp 23864 89
* 569 112
s 23866
= 7 23867
imp 23868 89
all 23869
imp 23870 89
* 1 23867
+ 23872 5
= 127 23873
imp 23874 89
all 23875
imp 23876 89
imp 23877 89
imp 23871 23878
imp 23879 89
= 4260 23759
imp 23881 89
all 23882
imp 23883 89
+ 23764 4258
= 127 23885
imp 23886 89
all 23887
imp 23888 89
imp 23889 89
imp 23884 23890
imp 23891 89
imp 23880 23892
imp 23865 23893
imp 22986 23614
all 23895
spec 23896 127 6086
spec 23894 1 23897
spec 92 238 6086
mp 23861 23898 23899
mp 23512 23900 6086
mp 23745 23857 23901
mp 23491 23730 23902
intro 23903
mp 23494 23536 23904
intro 23905
mp 23535 6086 23906
intro 23907
gen 23908
mp 23514 23528 23909
intro 23910
dne 23911
intro 23912
mp 1237 6086 6086
intro 23914
intro 23915
mp 4277 6086 23916
intro 23917
dne 23918
mp 1237 23913 23919
intro 23920
mp 4276 6086 6086
intro 23922
intro 23923
mp 4277 6086 23924
intro 23925
dne 23926
mp 4276 23921 23927
intro 23928
mp 4278 6086 6086
intro 23930
intro 23931
mp 4280 6086 23932
intro 23933
dne 23934
mp 4278 23929 23935
intro 23936
mp 466 6086 6086
intro 23938
intro 23939
mp 4280 6086 23940
intro 23941
dne 23942
mp 466 23937 23943
intro 23944
mp 4281 23945 6086
mp 23497 6086 23946
intro 23947
gen 23948
mp 4283 6086 23949
intro 23950
dne 23951
mp 23490 6086 23952
intro 23953
gen 23954
mp 4286 6086 23955
intro 23956
dne 23957
intro 23958
gen 23959
gen 23960
gen 23961
mp 4329 23489 23962
intro 23963
= 5 51
= 17 51
= 239 23585
imp 23967 89
all 23968
imp 23969 89
+ 23590 127
= 112 23971
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
imp 23970 23976
imp 23977 89
= 7 23585
imp 23979 89
all 23980
imp 23981 89
+ 23590 5
= 112 23983
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
imp 23982 23988
imp 23989 89
imp 23990 5471
imp 23978 23991
* 51 112
s 23993
= 169 23994
imp 23995 89
all 23996
imp 23997 89
* 1 23994
+ 23999 17
= 127 24000
imp 24001 89
all 24002
imp 24003 89
imp 24004 89
imp 23998 24005
imp 24006 89
= 7 23994
imp 24008 89
all 24009
imp 24010 89
+ 23999 5
= 127 24012
imp 24013 89
all 24014
imp 24015 89
imp 24016 89
imp 24011 24017
imp 24018 89
imp 24019 104
imp 24007 24020
all 24021
= 568 329
imp 24023 89
all 24024
imp 24025 89
imp 24026 89
imp 327 24027
imp 24028 89
= 568 341
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
imp 340 24034
imp 24035 89
imp 24036 104
imp 24029 24037
all 24038
all 24039
all 24040
spec 354 5 6086
spec 24041 1 24042
spec 352 0 24043
spec 24022 17 24044
spec 23992 51 24045
mp 384 24046 6086
mp 466 24047 6086
intro 24048
mp 384 6086 6086
intro 24050
intro 24051
mp 4244 6086 24052
intro 24053
dne 24054
mp 384 24049 24055
intro 24056
mp 4243 6086 6086
intro 24058
intro 24059
mp 4244 6086 24060
intro 24061
dne 24062
mp 4243 24057 24063
intro 24064
mp 4245 6086 6086
intro 24066
intro 24067
mp 4247 6086 24068
intro 24069
dne 24070
mp 4245 24065 24071
intro 24072
mp 4247 6086 23940
intro 24074
dne 24075
mp 466 24073 24076
intro 24077
mp 4248 24078 6086
mp 23966 6086 24079
intro 24080
gen 24081
mp 4250 6086 24082
intro 24083
dne 24084
mp 23965 6086 24085
intro 24086
gen 24087
mp 4253 6086 24088
intro 24089
dne 24090
intro 24091
gen 24092
gen 24093
mp 4257 23964 24094
intro 24095
imp 132 89
= 18 25
= 13360 13
= 112 5
imp 24099 24100
all 24101
spec 46 5 6086
spec 24102 1 24103
spec 44 17 24104
= 8900 1
= 1 135
mp 4214 6086 6086
intro 24108
intro 24109
mp 4217 6086 24110
intro 24111
dne 24112
= 13281 5
imp 24114 89
all 24115
imp 24116 89
imp 24117 89
= 8 240
imp 24119 89
all 24120
imp 24121 89
imp 24118 24122
spec 206 112 6086
spec 24123 17 24124
mp 24097 24125 6086
mp 4093 24113 24126
refl 25
law 24128
subst 24107 25 112 24127 24129
mp 4209 6086 6086
intro 24131
intro 24132
mp 4212 6086 24133
intro 24134
dne 24135
mp 4093 24136 24126
subst 24106 112 25 24130 24137
mp 24098 24105 24138
mp 104 6086 24139
intro 24140
mp 4215 6086 6086
intro 24142
intro 24143
mp 4217 6086 24144
intro 24145
dne 24146
mp 132 24147 6086
subst 6098 1 0 24148 6578
mp 4210 6086 6086
intro 24150
intro 24151
mp 4212 6086 24152
intro 24153
dne 24154
mp 132 24155 6086
subst 17227 0 1 24149 24156
mp 104 6086 24157
intro 24158
mp 24097 24141 24159
intro 24160
dne 24161
intro 24162
intro 24163
gen 24164
gen 24165
gen 24166
gen 24167
mp 4224 24096 24168
intro 24169
imp 4087 89
= 495 5
imp 24172 89
all 24173
imp 24174 89
imp 24175 89
imp 24176 24122
spec 3283 112 6086
spec 24177 17 24178
mp 24171 24179 6086
imp 4004 23284
imp 24181 89
imp 24182 89
imp 466 24183
imp 24184 89
imp 24185 89
all 24186
imp 24187 89
imp 24188 89
all 24189
imp 24190 89
imp 24191 89
all 24192
spec 3768 127 6086
imp 596 89
all 24195
spec 3768 17 6086
= 69 193
imp 24198 89
all 24199
= 59 0
imp 24201 89
spec 198 59 6086
= 0 59
= 0 1
imp 24205 89
imp 3316 24206
spec 189 0 6086
spec 24207 59 24208
= 356 148
imp 24210 89
all 24211
imp 24212 89
imp 3316 24213
imp 3528 24214
spec 3323 5 6086
spec 24215 1 24216
imp 1253 89
imp 4098 24218
imp 24219 89
imp 24220 89
imp 466 24221
imp 24222 89
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
imp 24229 3316
spec 3843 568 6086
spec 24230 5 24231
mp 4146 24232 6086
mp 3312 24217 24233
imp 22399 23153
imp 24235 89
imp 24236 89
imp 466 24237
imp 24238 89
imp 24239 89
all 24240
imp 24241 89
imp 24242 89
all 24243
imp 24244 89
imp 24245 3316
spec 3843 112 6086
spec 24246 1 24247
mp 596 24248 6086
mp 3316 24234 24249
mp 3320 24209 24250
= 1 69
refl 59
law 24253
subst 24252 59 0 6086 24254
mp 24204 24251 24255
intro 24256
mp 24202 24203 24257
* 568 193
* 240 193
= 24259 24260
* 426 193
= 24262 24259
imp 24263 21893
* 411 193
= 24265 221
= 411 5
imp 24266 24267
all 24268
spec 229 568 6086
spec 24269 240 24270
spec 24264 1 24271
* 426 1
* 568 1
= 24273 24274
* 426 811
= 24276 1
* 69 568
* 240 69
* 811 426
= 24280 1
* 69 240
* 811 568
= 24283 1
* 17 240
* 5 24285
* 568 811
= 1 24287
= 24287 1
* 5 17
* 240 24290
* 17 112
* 568 24292
= 24293 1
* 240 17
* 5 24295
* 568 112
* 17 24297
= 24298 70
= 24274 23218
spec 66 240 6086
spec 24300 17 24301
refl 24296
law 24303
subst 24299 24295 24285 24302 24304
* 23360 17
* 23361 1
* 17 24274
= 24307 24308
* 148 1
* 112 59
= 24310 24311
all 24312
spec 86 5 6086
spec 24313 240 24314
spec 24309 17 24315
* 240 5
* 24317 17
* 568 17
* 24319 112
= 24320 4318
spec 24300 5 24301
refl 24318
law 24323
subst 24321 24317 23360 24322 24324
= 1 24320
* 24319 1
* 568 70
= 24327 24328
* 426 5
* 24330 1
* 426 59
= 24331 24332
all 24333
spec 86 240 6086
spec 24334 5 24335
spec 24329 17 24336
subst 24326 24318 24291 24337 24324
subst 24294 24318 24306 24325 24338
subst 24294 24306 24296 24316 24339
subst 24294 24296 24286 24305 24340
= 24287 24274
= 3325 4318
spec 66 17 6086
spec 24343 5 24344
refl 24279
law 24346
subst 24342 69 24290 24345 24347
subst 24289 24291 24286 24341 24348
subst 24288 24279 24286 24349 24347
* 24290 240
* 24292 1
* 17 3325
= 24352 24353
spec 24313 17 24314
spec 24354 240 24355
= 24283 23218
refl 24282
law 24358
subst 24357 69 24290 24345 24359
subst 24284 24351 24286 24356 24360
subst 24284 24286 24279 24350 24361
= 1 24283
imp 22399 23371
imp 24364 89
imp 24365 89
imp 466 24366
imp 24367 89
imp 24368 89
all 24369
imp 24370 89
imp 24371 89
all 24372
imp 24373 89
= 9106 650
imp 24375 89
all 24376
imp 24377 89
+ 655 568
= 17 24379
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
imp 24378 24384
imp 24385 89
imp 24386 89
imp 647 24387
imp 24388 89
imp 24389 89
imp 466 24390
imp 24391 89
imp 24392 89
all 24393
imp 24394 89
imp 24395 89
all 24396
imp 24397 89
= 427 411
= 13476 411
imp 24400 89
all 24401
imp 24402 89
imp 24403 21882
= 420 389
imp 24405 89
all 24406
imp 24407 89
= 450 934
imp 13857 89
imp 2503 24410
imp 24411 89
imp 24412 89
imp 466 24413
imp 24414 89
imp 24415 89
all 24416
imp 24417 89
imp 24418 89
all 24419
imp 24420 89
* 59 389
= 24422 17
imp 24423 89
imp 596 24424
imp 24425 89
imp 24426 89
imp 560 24427
imp 24428 89
imp 24429 89
imp 24421 24430
imp 24431 89
imp 24432 89
imp 24409 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
imp 24438 89
all 24439
imp 24440 89
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 24408 24447
imp 24448 89
imp 24404 24449
imp 24450 89
= 13630 389
imp 24452 89
all 24453
imp 24454 89
= 568 0
imp 24455 24456
= 2494 406
imp 24458 89
all 24459
imp 24460 89
= 2499 627
* 59 406
= 24463 17
imp 24464 89
imp 596 24465
imp 24466 89
imp 24467 89
imp 2514 24468
imp 24469 89
imp 24470 89
imp 22161 24471
imp 24472 89
imp 24473 89
imp 24462 24474
imp 24475 89
imp 24476 89
all 24477
imp 24478 89
imp 24479 89
all 24480
imp 24481 89
imp 24482 89
all 24483
imp 24484 89
imp 24485 89
all 24486
imp 24487 89
imp 24461 24488
imp 24489 89
imp 24457 24490
imp 24491 89
+ 411 240
= 24493 389
= 3874 1490
imp 24495 89
all 24496
imp 24497 89
+ 1495 426
= 17 24499
imp 24500 89
all 24501
imp 24502 89
imp 24503 89
imp 24498 24504
imp 24505 89
imp 24506 89
imp 3923 24507
imp 24508 89
imp 24509 89
imp 466 24510
imp 24511 89
imp 24512 89
all 24513
imp 24514 89
imp 24515 89
all 24516
imp 24517 89
* 3325 568
= 24519 127
imp 24191 24520
imp 24398 24521
imp 24518 24522
imp 24494 24523
imp 24492 24524
= 4369 406
imp 24526 89
all 24527
imp 24528 89
imp 24529 22183
= 2403 449
imp 24531 89
all 24532
imp 24533 89
= 2425 415
imp 2464 22190
imp 24536 89
imp 24537 89
imp 4402 24538
imp 24539 89
imp 24540 89
imp 24535 24541
imp 24542 89
imp 24543 89
all 24544
imp 24545 89
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
imp 24552 89
all 24553
imp 24554 89
imp 24534 24555
imp 24556 89
imp 24530 24557
imp 24558 89
+ 389 568
= 24560 406
= 13404 3895
imp 24562 89
all 24563
imp 24564 89
+ 3900 411
= 17 24566
imp 24567 89
all 24568
imp 24569 89
imp 24570 89
imp 24565 24571
imp 24572 89
imp 24573 89
imp 3893 24574
imp 24575 89
imp 24576 89
imp 466 24577
imp 24578 89
imp 24579 89
all 24580
imp 24581 89
imp 24582 89
all 24583
imp 24584 89
imp 3973 23423
imp 24586 89
imp 24587 89
imp 466 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 24593 89
all 24594
imp 24595 89
= 597 240
imp 24596 24597
imp 3934 24598
imp 24585 24599
imp 24561 24600
imp 24559 24601
all 24602
= 2419 449
imp 24604 89
all 24605
imp 24606 89
imp 24607 21918
= 4360 934
imp 24609 89
all 24610
imp 24611 89
= 11158 765
imp 15945 21925
imp 24614 89
imp 24615 89
imp 2450 24616
imp 24617 89
imp 24618 89
imp 24613 24619
imp 24620 89
imp 24621 89
all 24622
imp 24623 89
imp 24624 89
all 24625
imp 24626 89
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
all 24631
imp 24632 89
imp 24612 24633
imp 24634 89
imp 24608 24635
imp 24636 89
+ 406 426
= 24638 449
= 495 535
imp 24640 89
all 24641
imp 24642 89
+ 540 240
= 17 24644
imp 24645 89
all 24646
imp 24647 89
imp 24648 89
imp 24643 24649
imp 24650 89
imp 24651 89
imp 532 24652
imp 24653 89
imp 24654 89
imp 466 24655
imp 24656 89
imp 24657 89
all 24658
imp 24659 89
imp 24660 89
all 24661
imp 24662 89
imp 3893 15973
imp 24664 89
imp 24665 89
imp 466 24666
imp 24667 89
imp 24668 89
all 24669
imp 24670 89
imp 24671 89
all 24672
imp 24673 89
imp 24229 3936
imp 24674 24675
imp 24663 24676
imp 24639 24677
imp 24637 24678
all 24679
all 24680
= 18643 934
imp 24682 89
all 24683
imp 24684 89
imp 24685 21950
= 935 627
imp 24687 89
all 24688
imp 24689 89
= 958 525
imp 1029 21957
imp 24692 89
imp 24693 89
imp 18673 24694
imp 24695 89
imp 24696 89
imp 24691 24697
imp 24698 89
imp 24699 89
all 24700
imp 24701 89
imp 24702 89
all 24703
imp 24704 89
imp 24705 89
all 24706
imp 24707 89
imp 24708 89
all 24709
imp 24710 89
imp 24690 24711
imp 24712 89
imp 24686 24713
imp 24714 89
imp 596 24423
imp 560 24716
imp 24421 24717
imp 24409 24718
imp 24715 24719
all 24720
all 24721
all 24722
= 952 627
imp 24724 89
all 24725
imp 24726 89
imp 24727 436
= 634 415
imp 24729 89
all 24730
imp 24731 89
= 639 741
imp 710 3940
imp 24734 89
imp 24735 89
imp 994 24736
imp 24737 89
imp 24738 89
imp 24733 24739
imp 24740 89
imp 24741 89
all 24742
imp 24743 89
imp 24744 89
all 24745
imp 24746 89
imp 24747 89
all 24748
imp 24749 89
imp 24750 89
all 24751
imp 24752 89
imp 24732 24753
imp 24754 89
imp 24728 24755
imp 24756 89
imp 2514 4034
imp 22161 24758
imp 24462 24759
imp 24757 24760
all 24761
all 24762
all 24763
all 24764
= 2058 568
imp 24766 89
all 24767
imp 24768 89
imp 24769 436
= 3880 765
imp 24771 89
all 24772
imp 24773 89
= 3885 428
imp 2099 3943
imp 24776 89
imp 24777 89
imp 24775 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
imp 24783 89
all 24784
imp 24785 89
imp 24786 89
all 24787
imp 24788 89
imp 24789 89
all 24790
imp 24791 89
imp 24774 24792
imp 24793 89
imp 24770 24794
imp 24795 89
= 3965 415
imp 4402 4035
imp 24797 24798
imp 24796 24799
all 24800
all 24801
all 24802
all 24803
all 24804
spec 4044 411 6086
spec 24805 426 24806
spec 24765 240 24807
spec 24723 127 24808
spec 24681 112 24809
spec 24603 17 24810
spec 24525 5 24811
mp 24451 24812 6086
mp 24399 24813 6086
mp 24398 24814 6086
mp 4122 24815 6086
mp 24374 24816 6086
subst 24363 24282 112 24817 24359
subst 20980 24282 24279 24362 24818
imp 24403 24456
imp 560 24468
imp 24821 89
imp 24822 89
imp 24421 24823
imp 24824 89
imp 24825 89
imp 24409 24826
imp 24827 89
imp 24828 89
all 24829
imp 24830 89
imp 24831 89
all 24832
imp 24833 89
imp 24834 89
all 24835
imp 24836 89
imp 24837 89
all 24838
imp 24839 89
imp 24408 24840
imp 24841 89
imp 24820 24842
imp 24843 89
imp 24455 22183
imp 2514 22190
imp 24846 89
imp 24847 89
imp 22161 24848
imp 24849 89
imp 24850 89
imp 24462 24851
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
imp 24859 89
all 24860
imp 24861 89
imp 24862 89
all 24863
imp 24864 89
imp 24461 24865
imp 24866 89
imp 24845 24867
imp 24868 89
* 3325 426
= 24870 127
imp 24191 24871
imp 24398 24872
imp 24518 24873
imp 24494 24874
imp 24869 24875
imp 24529 21918
imp 2464 21925
imp 24878 89
imp 24879 89
imp 4402 24880
imp 24881 89
imp 24882 89
imp 24535 24883
imp 24884 89
imp 24885 89
all 24886
imp 24887 89
imp 24888 89
all 24889
imp 24890 89
imp 24891 89
all 24892
imp 24893 89
imp 24894 89
all 24895
imp 24896 89
imp 24534 24897
imp 24898 89
imp 24877 24899
imp 24900 89
= 3935 240
imp 24596 24902
imp 3934 24903
imp 24585 24904
imp 24561 24905
imp 24901 24906
all 24907
imp 24607 21950
imp 15945 21957
imp 24910 89
imp 24911 89
imp 2450 24912
imp 24913 89
imp 24914 89
imp 24613 24915
imp 24916 89
imp 24917 89
all 24918
imp 24919 89
imp 24920 89
all 24921
imp 24922 89
imp 24923 89
all 24924
imp 24925 89
imp 24926 89
all 24927
imp 24928 89
imp 24612 24929
imp 24930 89
imp 24909 24931
imp 24932 89
imp 24229 24423
imp 24674 24934
imp 24663 24935
imp 24639 24936
imp 24933 24937
all 24938
all 24939
imp 24685 22456
* 59 415
= 24942 17
imp 24943 89
imp 596 24944
imp 24945 89
imp 24946 89
imp 1029 24947
imp 24948 89
imp 24949 89
imp 18673 24950
imp 24951 89
imp 24952 89
imp 24691 24953
imp 24954 89
imp 24955 89
all 24956
imp 24957 89
imp 24958 89
all 24959
imp 24960 89
imp 24961 89
all 24962
imp 24963 89
imp 24964 89
all 24965
imp 24966 89
imp 24690 24967
imp 24968 89
imp 24941 24969
imp 24970 89
imp 596 24464
imp 560 24972
imp 24421 24973
imp 24409 24974
imp 24971 24975
all 24976
all 24977
all 24978
spec 24765 568 24807
spec 24979 127 24980
spec 24940 112 24981
spec 24908 17 24982
spec 24876 5 24983
mp 24844 24984 6086
mp 24399 24985 6086
mp 24398 24986 6086
mp 4122 24987 6086
mp 24374 24988 6086
subst 24281 112 24279 24819 24989
* 5 23361
= 1 24280
* 24290 568
spec 24354 568 24355
= 24280 23346
refl 24278
law 24996
subst 24995 69 24290 24345 24997
subst 24281 24993 24991 24994 24998
subst 24992 24278 24991 24999 24997
* 568 24290
* 426 24292
= 25002 1
* 5 24319
* 426 112
* 17 25005
= 25006 70
= 24273 23346
spec 66 568 6086
spec 25008 17 25009
refl 25004
law 25011
subst 25007 24319 23361 25010 25012
* 4225 17
* 17 426
* 25015 1
* 17 24273
= 25016 25017
spec 24313 568 24314
spec 25018 17 25019
* 568 5
* 25021 17
* 426 17
* 25023 112
= 25024 4318
spec 25008 5 25009
refl 25022
law 25027
subst 25025 25021 4225 25026 25028
= 1 25024
* 25023 1
* 426 70
= 25031 25032
* 411 5
* 25034 1
* 411 59
= 25035 25036
all 25037
spec 86 568 6086
spec 25038 5 25039
spec 25033 17 25040
subst 25030 25022 25001 25041 25028
subst 25003 25022 25014 25029 25042
subst 25003 25014 25004 25020 25043
subst 25003 25004 24991 25013 25044
= 24276 24273
* 568 69
refl 25047
law 25048
subst 25046 69 24290 24345 25049
subst 24277 25001 24991 25045 25050
subst 24277 24991 24278 25000 25051
subst 24277 24278 24279 24990 25052
subst 24275 69 193 6086 25053
mp 24261 24272 25054
mp 21849 6086 25055
intro 25056
gen 25057
mp 24200 24258 25058
intro 25059
dne 25060
mp 20929 6086 25061
intro 25062
gen 25063
mp 24196 24197 25064
intro 25065
dne 25066
mp 20928 6086 25067
intro 25068
gen 25069
mp 24193 24194 25070
intro 25071
dne 25072
mp 19819 6086 25073
intro 25074
gen 25075
mp 24193 24194 25076
intro 25077
dne 25078
mp 37 6086 25079
intro 25080
gen 25081
mp 4092 24180 25082
intro 25083
dne 25084
mp 104 6086 25085
intro 25086
= 495 127
imp 25088 89
all 25089
imp 25090 89
imp 25091 191
= 128 240
imp 25093 89
all 25094
imp 25095 89
= 927 411
imp 4098 1127
imp 25098 89
imp 25099 89
imp 466 25100
imp 25101 89
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
all 25106
imp 25107 89
imp 25108 4054
imp 25109 89
imp 25110 89
imp 675 25111
imp 25112 89
imp 25113 89
imp 25097 25114
imp 25115 89
imp 25116 89
all 25117
imp 25118 89
imp 25119 89
all 25120
imp 25121 89
imp 25122 89
all 25123
imp 25124 89
imp 25125 89
all 25126
imp 25127 89
imp 25096 25128
imp 25129 89
imp 25092 25130
imp 25131 89
imp 25132 191
imp 25091 25133
= 9106 17
imp 25135 89
all 25136
imp 25137 89
imp 25138 191
= 25 568
imp 25140 89
all 25141
imp 25142 89
= 3965 389
= 495 1490
imp 25145 89
all 25146
imp 25147 89
+ 1495 240
= 17 25149
imp 25150 89
all 25151
imp 25152 89
imp 25153 89
imp 25148 25154
imp 25155 89
imp 25156 89
imp 3923 25157
imp 25158 89
imp 25159 89
imp 466 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 25168 4057
imp 25169 89
imp 25170 89
imp 25144 25171
imp 25172 89
imp 25173 89
all 25174
imp 25175 89
imp 25176 89
all 25177
imp 25178 89
imp 25179 89
all 25180
imp 25181 89
imp 25182 89
all 25183
imp 25184 89
imp 25143 25185
imp 25186 89
imp 25139 25187
imp 25188 89
imp 25189 191
imp 25138 25190
all 25191
spec 4082 112 6086
spec 25192 17 25193
spec 25134 1 25194
mp 4087 25195 6086
mp 4201 25196 6086
subst 6098 1 0 25197 6578
spec 25134 5 25194
mp 4087 25199 6086
mp 4176 25200 6086
subst 17227 0 1 25198 25201
mp 104 6086 25202
intro 25203
mp 24171 25087 25204
intro 25205
dne 25206
intro 25207
intro 25208
gen 25209
gen 25210
gen 25211
gen 25212
mp 4207 24170 25213
intro 25214
mp 4050 6086 6086
intro 25216
intro 25217
mp 4077 6086 25218
intro 25219
dne 25220
mp 4049 25221 6086
intro 25222
intro 25223
gen 25224
gen 25225
gen 25226
mp 4083 25215 25227
intro 25228
mp 3961 6086 6086
intro 25230
intro 25231
mp 3963 6086 25232
intro 25233
dne 25234
spec 3882 112 6086
mp 3966 25236 6086
intro 25237
mp 3884 25235 25238
= 24282 112
= 24283 127
* 21913 426
= 25242 240
* 240 127
* 25244 411
= 25245 568
* 568 240
* 25247 389
= 25248 1
imp 13488 89
imp 3893 25250
imp 25251 89
imp 25252 89
imp 466 25253
imp 25254 89
imp 25255 89
all 25256
imp 25257 89
imp 25258 89
all 25259
imp 25260 89
imp 13642 89
imp 532 25262
imp 25263 89
imp 25264 89
imp 466 25265
imp 25266 89
imp 25267 89
all 25268
imp 25269 89
imp 25270 89
all 25271
imp 25272 89
imp 9138 89
imp 532 25274
imp 25275 89
imp 25276 89
imp 466 25277
imp 25278 89
imp 25279 89
all 25280
imp 25281 89
imp 25282 89
all 25283
imp 25284 89
imp 25285 22579
imp 25273 25286
imp 9193 89
imp 2503 25288
imp 25289 89
imp 25290 89
imp 466 25291
imp 25292 89
imp 25293 89
all 25294
imp 25295 89
imp 25296 89
all 25297
imp 25298 89
imp 25299 104
imp 2514 25300
all 25301
spec 3872 406 6086
spec 25302 568 25303
spec 25287 17 25304
mp 25261 25305 6086
mp 3920 25306 6086
subst 13211 568 17 25307 13213
* 23165 389
= 25309 112
imp 13416 89
imp 3923 25311
imp 25312 89
imp 25313 89
imp 466 25314
imp 25315 89
imp 25316 89
all 25317
imp 25318 89
imp 25319 89
all 25320
imp 25321 89
imp 9591 89
imp 3893 25323
imp 25324 89
imp 25325 89
imp 466 25326
imp 25327 89
imp 25328 89
all 25329
imp 25330 89
imp 25331 89
all 25332
imp 25333 89
imp 25334 20930
imp 25261 25335
imp 25285 104
imp 560 25337
all 25338
spec 3872 389 6086
spec 25339 240 25340
spec 25336 5 25341
mp 25322 25342 6086
mp 3934 25343 6086
subst 13377 240 5 25344 14291
* 70 389
= 25346 112
imp 20957 89
imp 4098 25348
imp 25349 89
imp 25350 89
imp 466 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
all 25357
imp 25358 89
= 13404 650
imp 25360 89
all 25361
imp 25362 89
+ 655 411
= 17 25364
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
imp 25363 25369
imp 25370 89
imp 25371 89
imp 647 25372
imp 25373 89
imp 25374 89
imp 466 25375
imp 25376 89
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
all 25381
imp 25382 89
imp 5280 89
imp 647 25384
imp 25385 89
imp 25386 89
imp 466 25387
imp 25388 89
imp 25389 89
all 25390
imp 25391 89
imp 25392 89
all 25393
imp 25394 89
imp 25395 17180
imp 25383 25396
imp 1503 89
imp 3923 25398
imp 25399 89
imp 25400 89
imp 466 25401
imp 25402 89
imp 25403 89
all 25404
imp 25405 89
imp 25406 89
all 25407
imp 25408 89
imp 25409 104
imp 3934 25410
all 25411
spec 3872 426 6086
spec 25412 127 25413
spec 25397 1 25414
mp 25359 25415 6086
imp 3546 491
all 25417
all 25418
* 261 5
s 25420
= 239 25421
imp 25422 89
all 25423
imp 25424 89
* 1 25421
+ 25426 127
= 17 25427
imp 25428 89
all 25429
imp 25430 89
imp 25431 89
imp 25425 25432
imp 25433 89
imp 25434 89
imp 25419 25435
imp 25436 89
imp 25437 89
imp 466 25438
imp 25439 89
imp 25440 89
all 25441
imp 25442 89
imp 25443 89
all 25444
imp 25445 89
+ 389 426
= 3885 25447
+ 1 411
= 13273 25449
= 127 411
imp 25450 25451
= 13375 13
= 240 5
imp 25453 25454
all 25455
spec 46 112 6086
spec 25456 426 25457
spec 25452 389 25458
= 18887 1
+ 406 411
= 1 25461
refl 25447
law 25463
subst 25462 25447 406 6086 25464
subst 25460 406 25447 25465 6086
mp 25448 25459 25466
subst 25446 112 426 25467 6086
mp 24229 25416 25468
subst 14294 127 1 25469 15746
subst 25347 1 127 25470 6086
subst 25310 5 240 25345 25471
subst 25249 17 568 25308 25472
intro 25473
mp 3936 6086 6086
intro 25475
intro 25476
mp 3938 6086 25477
intro 25478
dne 25479
mp 3936 25474 25480
intro 25481
mp 596 6086 6086
intro 25483
intro 25484
mp 3938 6086 25485
intro 25486
dne 25487
mp 596 25482 25488
intro 25489
mp 3939 6086 6086
intro 25491
intro 25492
mp 3941 6086 25493
intro 25494
dne 25495
mp 3939 25490 25496
intro 25497
mp 3934 6086 6086
intro 25499
intro 25500
mp 3941 6086 25501
intro 25502
dne 25503
mp 3934 25498 25504
intro 25505
mp 3942 6086 6086
intro 25507
intro 25508
mp 3944 6086 25509
intro 25510
dne 25511
mp 3942 25506 25512
intro 25513
mp 3920 6086 6086
intro 25515
intro 25516
mp 3944 6086 25517
intro 25518
dne 25519
mp 3920 25514 25520
intro 25521
mp 3945 6086 6086
intro 25523
intro 25524
mp 3947 6086 25525
intro 25526
dne 25527
mp 3945 25522 25528
intro 25529
mp 3886 6086 6086
intro 25531
intro 25532
mp 3947 6086 25533
intro 25534
dne 25535
mp 3886 25530 25536
intro 25537
mp 3948 25538 6086
mp 25246 6086 25539
intro 25540
gen 25541
mp 3950 6086 25542
intro 25543
dne 25544
mp 25243 6086 25545
intro 25546
gen 25547
mp 3953 6086 25548
intro 25549
dne 25550
mp 25241 6086 25551
intro 25552
gen 25553
mp 3956 6086 25554
intro 25555
dne 25556
mp 25240 6086 25557
intro 25558
gen 25559
mp 3959 25239 25560
intro 25561
dne 25562
intro 25563
intro 25564
intro 25565
intro 25566
intro 25567
gen 25568
gen 25569
gen 25570
gen 25571
gen 25572
gen 25573
gen 25574
mp 4045 25229 25575
intro 25576
imp 22986 491
all 25578
all 25579
imp 25580 22990
imp 25581 89
imp 25582 89
imp 466 25583
imp 25584 89
imp 25585 89
all 25586
imp 25587 89
imp 25588 89
all 25589
imp 25590 89
imp 25580 23002
imp 25592 89
imp 25593 89
imp 466 25594
imp 25595 89
imp 25596 89
all 25597
imp 25598 89
imp 25599 89
all 25600
imp 25601 89
imp 25602 104
imp 25591 25603
all 25604
all 25605
imp 3872 25606
all 25607
imp 3291 23023
imp 25609 89
imp 25610 89
imp 466 25611
imp 25612 89
imp 25613 89
all 25614
imp 25615 89
imp 25616 89
all 25617
imp 25618 89
imp 3781 104
imp 25619 25620
all 25621
all 25622
ind 3872
spec 3783 1 6086
mp 3781 25625 6086
subst 6098 1 51 25626 6578
spec 3783 5 6086
mp 25619 25628 6086
subst 17227 51 1 25627 25629
intro 25630
intro 25631
gen 25632
gen 25633
mp 25623 25624 25634
= 17 266
imp 25636 89
imp 596 25637
imp 25638 89
imp 25639 89
all 25640
imp 23118 491
all 25642
all 25643
imp 25644 23122
imp 25645 89
imp 25646 89
imp 466 25647
imp 25648 89
imp 25649 89
all 25650
imp 25651 89
imp 25652 89
all 25653
imp 25654 89
= 5 249
imp 25656 89
imp 24245 25657
imp 25658 89
imp 25659 89
all 25660
imp 25661 89
imp 25655 25662
spec 3840 17 6086
spec 25663 5 25664
mp 25591 25665 6086
= 17 249
imp 25667 89
imp 24245 25668
imp 25669 89
imp 25670 89
all 25671
imp 25644 23238
imp 25673 89
imp 25674 89
imp 466 25675
imp 25676 89
imp 25677 89
all 25678
imp 25679 89
imp 25680 89
all 25681
imp 25682 89
imp 23253 491
all 25684
all 25685
imp 25686 23257
imp 25687 89
imp 25688 89
imp 466 25689
imp 25690 89
imp 25691 89
all 25692
imp 25693 89
imp 25694 89
all 25695
imp 25696 89
* 241 1
= 5 25698
imp 25699 89
imp 24191 25700
imp 25701 89
imp 25702 89
all 25703
imp 25704 89
imp 25697 25705
spec 3840 112 6086
spec 25706 5 25707
mp 25683 25708 6086
= 23498 1
mp 25667 6086 6086
intro 25711
intro 25712
mp 25669 6086 25713
intro 25714
dne 25715
subst 21019 17 249 25716 21715
= 23498 25698
imp 4004 23395
imp 25719 89
imp 25720 89
imp 466 25721
imp 25722 89
imp 25723 89
all 25724
imp 25725 89
imp 25726 89
all 25727
imp 25728 89
imp 24191 17227
imp 25729 25730
imp 24596 104
imp 4146 25732
all 25733
spec 25734 5 6086
spec 25731 1 25735
= 112 246
imp 25737 89
imp 24374 25738
mp 24374 6086 6086
intro 25740
intro 25741
mp 25739 6086 25742
intro 25743
dne 25744
mp 24374 25736 25745
mp 24245 6086 6086
intro 25747
intro 25748
mp 25669 6086 25749
intro 25750
dne 25751
mp 24245 25746 25752
refl 246
law 25754
subst 25718 5 1 25753 25755
subst 25710 249 17 25717 25756
mp 25737 6086 6086
intro 25758
intro 25759
mp 25739 6086 25760
intro 25761
dne 25762
subst 20980 246 17 25757 25763
mp 19819 6086 25764
intro 25765
gen 25766
mp 25672 25709 25767
intro 25768
dne 25769
mp 37 6086 25770
intro 25771
gen 25772
mp 25641 25666 25773
intro 25774
dne 25775
intro 25776
intro 25777
gen 25778
gen 25779
intro 25780
gen 25781
mp 25608 25635 25782
mp 3873 25577 25783
intro 25784
imp 3796 3316
all 25786
imp 3843 25787
all 25788
imp 3781 3316
all 25790
ind 3843
spec 3307 0 6086
subst 3316 51 1 25627 25793
intro 25794
gen 25795
mp 25791 25792 25796
= 5 266
imp 25798 89
imp 596 25799
imp 25800 89
imp 25801 89
all 25802
imp 25803 89
imp 25602 25804
spec 3840 5 6086
spec 25805 1 25806
mp 3796 25807 6086
subst 5473 5 3831 6086 6095
= 356 261
imp 25810 89
all 25811
imp 25812 89
= 356 238
imp 25814 89
all 25815
imp 25816 89
= 356 246
imp 25818 89
all 25819
imp 25820 89
imp 3316 25821
imp 25817 25822
spec 3323 168 6086
spec 25823 1 25824
spec 3307 17 6086
mp 25813 25825 25826
imp 596 3316
spec 25828 1 6086
mp 3830 25829 6086
mp 3316 25827 25830
subst 3316 3831 5 25809 25831
intro 25832
mp 3832 6086 6086
intro 25834
intro 25835
mp 3834 6086 25836
intro 25837
dne 25838
mp 3832 25833 25839
intro 25840
mp 3830 6086 6086
intro 25842
intro 25843
mp 3834 6086 25844
intro 25845
dne 25846
mp 3830 25841 25847
intro 25848
mp 3835 25849 6086
mp 3312 6086 25850
intro 25851
gen 25852
mp 3837 25808 25853
intro 25854
dne 25855
intro 25856
gen 25857
intro 25858
gen 25859
mp 25789 25797 25860
mp 3844 25785 25861
intro 25862
imp 25641 89
= 112 249
imp 25865 89
imp 24245 25866
imp 25867 89
imp 25868 89
all 25869
imp 25870 89
= 127 25698
imp 25872 89
imp 24191 25873
imp 25874 89
imp 25875 89
all 25876
imp 25877 89
spec 25876 1 6086
= 568 483
imp 25880 89
all 25881
imp 25882 89
imp 25883 89
imp 481 25884
imp 25885 89
imp 23550 25886
imp 564 25887
all 25888
all 25889
imp 25890 23574
imp 25891 89
imp 25892 89
imp 23543 25893
imp 25894 89
imp 25895 89
all 25896
imp 25897 89
spec 24243 17 6086
= 474 23600
imp 25900 89
all 25901
imp 25902 89
+ 23605 472
= 240 25904
imp 25905 89
all 25906
imp 25907 89
imp 25908 89
imp 25903 25909
imp 25910 89
imp 3703 25911
imp 3800 25912
all 25913
all 25914
imp 25915 23513
imp 25916 89
imp 25917 89
imp 23598 25918
imp 25919 89
spec 25896 5 6086
+ 25421 1
= 25922 23643
imp 25923 89
all 25924
imp 25925 89
+ 23648 25420
= 568 25927
imp 25928 89
all 25929
imp 25930 89
imp 25931 89
imp 25926 25932
imp 25933 89
imp 23641 25934
imp 23628 25935
= 474 23660
imp 25937 89
all 25938
imp 25939 89
+ 23665 472
= 426 25941
imp 25942 89
all 25943
imp 25944 89
imp 25945 89
imp 25940 25946
imp 25947 89
imp 3561 25948
imp 23253 25949
all 25950
spec 25951 5 6086
spec 25936 1 25952
mp 22986 25953 23714
mp 3703 25954 6086
intro 25955
intro 25956
gen 25957
gen 25958
mp 25915 6086 25959
mp 23512 25960 6086
intro 25961
mp 25917 23624 25962
intro 25963
mp 25920 25921 25964
intro 25965
mp 25898 25899 25966
intro 25967
mp 24245 6086 25968
+ 3805 1
= 25970 23732
imp 25971 89
all 25972
imp 25973 89
+ 23737 3804
= 112 25975
imp 25976 89
all 25977
imp 25978 89
imp 25979 89
imp 25974 25980
imp 25981 89
spec 23786 249 23855
mp 23757 25983 6086
+ 571 1
= 25985 23759
imp 25986 89
all 25987
imp 25988 89
+ 23764 570
= 127 25990
imp 25991 89
all 25992
imp 25993 89
imp 25994 89
imp 25989 25995
imp 25996 89
imp 23880 25997
imp 23865 25998
imp 22986 25912
all 26000
spec 26001 127 6086
spec 25999 1 26002
mp 23861 26003 23899
mp 23512 26004 6086
mp 25982 25984 26005
mp 25865 25969 26006
intro 26007
mp 25868 25879 26008
intro 26009
mp 25878 6086 26010
intro 26011
gen 26012
mp 23514 23528 26013
intro 26014
dne 26015
intro 26016
mp 3786 6086 23916
intro 26018
dne 26019
mp 1237 26017 26020
intro 26021
mp 3735 6086 6086
intro 26023
intro 26024
mp 3786 6086 26025
intro 26026
dne 26027
mp 3735 26022 26028
intro 26029
mp 3787 6086 6086
intro 26031
intro 26032
mp 3789 6086 26033
intro 26034
dne 26035
mp 3787 26030 26036
intro 26037
mp 3789 6086 23940
intro 26039
dne 26040
mp 466 26038 26041
intro 26042
mp 3790 26043 6086
mp 25871 6086 26044
intro 26045
gen 26046
mp 3792 6086 26047
intro 26048
dne 26049
mp 25864 6086 26050
intro 26051
gen 26052
mp 3795 6086 26053
intro 26054
dne 26055
intro 26056
gen 26057
gen 26058
mp 3841 25863 26059
intro 26060
mp 3771 6086 24052
intro 26062
dne 26063
mp 384 24049 26064
intro 26065
mp 3291 6086 6086
intro 26067
intro 26068
mp 3771 6086 26069
intro 26070
dne 26071
mp 3291 26066 26072
intro 26073
mp 3772 6086 6086
intro 26075
intro 26076
mp 3774 6086 26077
intro 26078
dne 26079
mp 3772 26074 26080
intro 26081
mp 3774 6086 23940
intro 26083
dne 26084
mp 466 26082 26085
intro 26086
mp 3775 26087 6086
mp 23966 6086 26088
intro 26089
gen 26090
mp 3777 6086 26091
intro 26092
dne 26093
mp 23965 6086 26094
intro 26095
gen 26096
mp 3780 6086 26097
intro 26098
dne 26099
intro 26100
gen 26101
mp 3784 26061 26102
intro 26103
imp 3796 89
all 26105
imp 26106 89
imp 3768 26107
all 26108
imp 3781 89
all 26110
imp 26111 89
ind 3768
spec 26110 51 6086
mp 3303 26114 6086
intro 26115
mp 26112 26113 26116
imp 25602 89
all 26118
imp 26119 89
spec 26118 58 6086
* 241 112
s 26122
+ 26123 1
= 26124 18157
imp 26125 89
all 26126
imp 26127 89
+ 18162 26122
= 17 26129
imp 26130 89
all 26131
imp 26132 89
imp 26133 89
imp 26128 26134
imp 26135 89
imp 26136 89
imp 25580 26137
imp 26138 89
imp 26139 89
imp 466 26140
imp 26141 89
imp 26142 89
all 26143
imp 26144 89
imp 26145 89
all 26146
imp 26147 89
imp 3830 26148
spec 3764 5 6086
spec 26149 1 26150
mp 3728 26151 6086
mp 3762 26121 26152
intro 26153
mp 26120 6086 26154
intro 26155
gen 26156
mp 3767 6086 26157
intro 26158
dne 26159
intro 26160
gen 26161
mp 26109 26117 26162
mp 3769 26104 26163
intro 26164
* 241 127
s 26166
+ 26167 1
= 26168 18157
imp 26169 89
all 26170
imp 26171 89
+ 18162 26166
= 17 26173
imp 26174 89
all 26175
imp 26176 89
imp 26177 89
imp 26172 26178
imp 26179 89
imp 26180 89
imp 25580 26181
imp 26182 89
imp 26183 89
imp 466 26184
imp 26185 89
imp 26186 89
all 26187
imp 26188 89
imp 26189 89
all 26190
imp 26191 89
* 569 240
s 26193
+ 26194 1
= 26195 4920
imp 26196 89
all 26197
imp 26198 89
+ 4925 26193
= 17 26200
imp 26201 89
all 26202
imp 26203 89
imp 26204 89
imp 26199 26205
imp 26206 89
imp 26207 89
imp 25644 26208
imp 26209 89
imp 26210 89
imp 466 26211
imp 26212 89
imp 26213 89
all 26214
imp 26215 89
imp 26216 89
all 26217
imp 26218 89
= 7 3431
imp 26220 89
all 26221
imp 26222 89
* 1 3431
+ 26224 5
= 568 26225
imp 26226 89
all 26227
imp 26228 89
imp 26229 89
imp 26223 26230
imp 26231 89
imp 26232 307
imp 23118 26233
all 26234
all 26235
imp 26236 89
imp 26207 26237
imp 26238 89
imp 26239 89
all 26240
imp 26241 89
imp 26242 89
all 26243
imp 3561 307
imp 23253 26245
all 26246
all 26247
imp 26248 89
imp 6928 26249
imp 26250 89
imp 26251 89
all 26252
imp 26253 89
imp 26254 89
all 26255
imp 26256 89
* 261 17
= 389 3649
imp 26259 89
all 26260
imp 26261 89
imp 26262 89
imp 3647 26263
imp 26264 89
imp 26265 307
imp 3641 26266
all 26267
all 26268
imp 26269 89
imp 3637 26270
imp 26271 89
imp 26272 89
all 26273
imp 26274 89
imp 26275 89
all 26276
imp 26277 89
all 26278
all 26279
spec 3672 5 6086
spec 26280 1 26281
spec 3670 261 26282
spec 26257 26258 26283
* 1723 568
s 26285
+ 26286 1
= 26287 4763
imp 26288 89
all 26289
imp 26290 89
+ 4768 26285
= 17 26292
imp 26293 89
all 26294
imp 26295 89
imp 26296 89
imp 26291 26297
imp 26298 89
imp 26299 89
imp 25686 26300
imp 26301 89
imp 26302 89
imp 466 26303
imp 26304 89
imp 26305 89
all 26306
imp 26307 89
imp 26308 89
all 26309
imp 26310 89
= 169 1111
imp 26312 89
all 26313
imp 26314 89
imp 26315 491
all 26316
all 26317
* 794 426
s 26319
+ 26320 1
= 26321 9109
imp 26322 89
all 26323
imp 26324 89
+ 9114 26319
= 17 26326
imp 26327 89
all 26328
imp 26329 89
imp 26330 89
imp 26325 26331
imp 26332 89
imp 26333 89
imp 26318 26334
imp 26335 89
imp 26336 89
imp 466 26337
imp 26338 89
imp 26339 89
all 26340
imp 26341 89
imp 26342 89
all 26343
imp 26344 89
= 112 459
imp 26346 89
all 26347
imp 26348 89
imp 26349 89
imp 458 26350
imp 26351 89
= 240 483
imp 26353 89
all 26354
imp 26355 89
imp 26356 89
imp 481 26357
imp 26358 89
imp 23521 26359
imp 23253 26360
all 26361
all 26362
= 112 26292
imp 26364 89
all 26365
imp 26366 89
imp 26367 89
imp 26291 26368
imp 26369 89
imp 26370 89
imp 26363 26371
imp 26372 89
imp 26373 89
imp 26352 26374
imp 26375 89
imp 26376 89
all 26377
imp 26378 89
spec 26343 5 6086
spec 26377 1 6086
= 454 23994
imp 26382 89
all 26383
imp 26384 89
+ 23999 51
= 127 26386
imp 26387 89
all 26388
imp 26389 89
imp 26390 89
imp 26385 26391
imp 26392 89
= 356 569
imp 26394 89
all 26395
imp 26396 89
= 356 1723
imp 26398 89
all 26399
imp 26400 89
* 51 127
s 26402
= 7 26403
imp 26404 89
all 26405
imp 26406 89
* 1 26403
+ 26408 5
= 240 26409
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
imp 26407 26414
imp 26415 89
imp 26416 23990
imp 26401 26417
spec 26235 0 6086
spec 26418 51 26419
spec 3307 240 6086
mp 26397 26420 26421
mp 26393 26422 6086
mp 466 6086 26423
= 5 426
imp 26425 89
* 475 240
s 26427
= 474 26428
imp 26429 89
all 26430
imp 26431 89
* 1 26428
+ 26433 472
= 568 26434
imp 26435 89
all 26436
imp 26437 89
imp 26438 89
imp 26432 26439
imp 26440 89
+ 475 1
= 26442 794
imp 26443 89
all 26444
imp 26445 89
+ 853 1
= 26447 390
imp 26448 89
all 26449
imp 26450 89
* 853 568
s 26452
= 7 26453
imp 26454 89
all 26455
imp 26456 89
* 1 26453
+ 26458 5
= 426 26459
imp 26460 89
all 26461
imp 26462 89
imp 26463 89
imp 26457 26464
imp 26465 89
= 7 855
imp 26467 89
all 26468
imp 26469 89
+ 860 5
= 240 26471
imp 26472 89
all 26473
imp 26474 89
imp 26475 89
imp 26470 26476
imp 26477 89
imp 26466 26478
imp 26451 26479
imp 3656 26232
imp 26315 26481
all 26482
spec 26483 6 6086
spec 26480 58 26484
= 26447 6
imp 26486 89
all 26487
imp 26488 89
imp 23695 26489
spec 175 6 6086
spec 26490 426 26491
mp 564 26492 6086
mp 26446 26485 26493
= 372 389
imp 26495 89
all 26496
imp 26497 89
* 261 568
s 26499
= 7 26500
imp 26501 89
all 26502
imp 26503 89
* 1 26500
+ 26505 5
= 426 26506
imp 26507 89
all 26508
imp 26509 89
imp 26510 89
imp 26504 26511
imp 26512 89
= 25922 26453
imp 26514 89
all 26515
imp 26516 89
+ 26458 25420
= 426 26518
imp 26519 89
all 26520
imp 26521 89
imp 26522 89
imp 26517 26523
imp 26524 89
imp 26513 26525
imp 26498 26526
* 475 426
s 26528
= 474 26529
imp 26530 89
all 26531
imp 26532 89
* 1 26529
+ 26534 472
= 411 26535
imp 26536 89
all 26537
imp 26538 89
imp 26539 89
imp 26533 26540
imp 26541 89
imp 3656 26542
imp 4001 26543
all 26544
spec 26545 5 6086
spec 26527 1 26546
mp 564 26547 6086
all 26483
= 169 648
imp 26550 89
all 26551
imp 26552 89
imp 26553 3689
all 26554
all 26555
= 372 390
imp 26557 89
all 26558
imp 26559 89
imp 348 26513
imp 26560 26561
imp 26556 26562
= 169 1139
imp 26564 89
all 26565
imp 26566 89
* 168 389
s 26568
= 7 26569
imp 26570 89
all 26571
imp 26572 89
* 1 26569
+ 26574 5
= 406 26575
imp 26576 89
all 26577
imp 26578 89
imp 26579 89
imp 26573 26580
imp 26581 89
imp 26582 3656
imp 26567 26583
all 26584
all 26585
imp 26232 3656
imp 26315 26587
imp 26586 26588
all 26589
* 168 406
s 26591
= 7 26592
imp 26593 89
all 26594
imp 26595 89
* 1 26592
+ 26597 5
= 449 26598
imp 26599 89
all 26600
imp 26601 89
imp 26602 89
imp 26596 26603
imp 26604 89
imp 26605 3688
imp 3546 26606
all 26607
all 26608
imp 3561 3688
imp 3696 26610
imp 26609 26611
all 26612
all 26613
* 168 449
s 26615
= 7 26616
imp 26617 89
all 26618
imp 26619 89
* 1 26616
+ 26621 5
= 934 26622
imp 26623 89
all 26624
imp 26625 89
imp 26626 89
imp 26620 26627
imp 26628 89
= 406 3554
imp 26630 89
all 26631
imp 26632 89
imp 26633 89
imp 3552 26634
imp 26635 89
imp 26629 26636
imp 3546 26637
all 26638
all 26639
= 411 3602
imp 26641 89
all 26642
imp 26643 89
imp 26644 89
imp 3600 26645
imp 26646 89
imp 26647 26582
imp 3696 26648
imp 26640 26649
all 26650
all 26651
all 26652
* 168 934
s 26654
= 7 26655
imp 26656 89
all 26657
imp 26658 89
* 1 26655
+ 26660 5
= 627 26661
imp 26662 89
all 26663
imp 26664 89
imp 26665 89
imp 26659 26666
imp 26667 89
imp 26668 3561
imp 3546 26669
all 26670
all 26671
imp 3703 26605
imp 3696 26673
imp 26672 26674
all 26675
all 26676
all 26677
all 26678
= 415 3681
imp 26680 89
all 26681
imp 26682 89
imp 26683 89
imp 3679 26684
imp 26685 89
imp 26686 3561
imp 3546 26687
all 26688
all 26689
= 934 3554
imp 26691 89
all 26692
imp 26693 89
imp 26694 89
imp 3552 26695
imp 26696 89
imp 3703 26697
imp 3696 26698
imp 26690 26699
all 26700
all 26701
all 26702
all 26703
all 26704
spec 3712 240 6086
spec 26705 127 26706
spec 26679 112 26707
spec 26653 17 26708
spec 26614 1723 26709
spec 26590 5 26710
spec 26563 1 26711
mp 26549 26712 6086
mp 23118 26713 6086
mp 307 26714 6086
mp 26232 26548 26715
mp 26441 26494 26716
intro 26717
= 25 411
imp 26719 89
all 26720
imp 26721 89
imp 17227 89
imp 26723 23695
imp 121 26724
spec 210 5 6086
spec 26725 426 26726
= 372 6
imp 26728 89
all 26729
imp 26730 89
imp 26731 121
spec 3339 5 6086
spec 26732 426 26733
mp 23118 26734 6086
mp 26722 26727 26735
mp 26426 26736 6086
mp 564 26718 26737
mp 490 6086 26738
intro 26739
* 6 17
s 26741
+ 26742 1
s 6
* 26744 127
s 26745
= 26743 26746
imp 26747 89
all 26748
imp 26749 89
* 1 26746
+ 26751 26741
= 240 26752
imp 26753 89
all 26754
imp 26755 89
imp 26756 89
imp 26750 26757
imp 26758 89
subst 5473 5 426 6086 6095
+ 392 1
* 6748 127
s 26762
= 26761 26763
imp 26764 89
all 26765
imp 26766 89
* 1 26763
+ 26768 391
= 240 26769
imp 26770 89
all 26771
imp 26772 89
imp 26773 89
imp 26767 26774
imp 26775 89
* 794 112
s 26777
= 7 26778
imp 26779 89
all 26780
imp 26781 89
* 1 26778
+ 26783 5
= 127 26784
imp 26785 89
all 26786
imp 26787 89
imp 26788 89
imp 26782 26789
imp 26790 89
= 3874 26778
imp 26792 89
all 26793
imp 26794 89
+ 26783 426
= 127 26796
imp 26797 89
all 26798
imp 26799 89
imp 26800 89
imp 26795 26801
imp 26802 89
* 390 127
s 26804
= 13404 26805
imp 26806 89
all 26807
imp 26808 89
* 1 26805
+ 26810 411
= 240 26811
imp 26812 89
all 26813
imp 26814 89
imp 26815 89
imp 26809 26816
imp 26817 89
= 7 26805
imp 26819 89
all 26820
imp 26821 89
+ 26810 5
= 240 26823
imp 26824 89
all 26825
imp 26826 89
imp 26827 89
imp 26822 26828
imp 26829 89
imp 26830 22579
imp 26818 26831
* 1111 240
s 26833
= 169 26834
imp 26835 89
all 26836
imp 26837 89
* 1 26834
+ 26839 17
= 568 26840
imp 26841 89
all 26842
imp 26843 89
imp 26844 89
imp 26838 26845
imp 26846 89
= 7 26834
imp 26848 89
all 26849
imp 26850 89
+ 26839 5
= 568 26852
imp 26853 89
all 26854
imp 26855 89
imp 26856 89
imp 26851 26857
imp 26858 89
imp 26859 104
imp 26847 26860
all 26861
= 169 26500
imp 26863 89
all 26864
imp 26865 89
+ 26505 17
= 426 26867
imp 26868 89
all 26869
imp 26870 89
imp 26871 89
imp 26866 26872
imp 26873 89
imp 26513 104
imp 26874 26875
all 26876
all 26877
= 411 329
imp 26879 89
all 26880
imp 26881 89
imp 26882 89
imp 327 26883
imp 26884 89
= 411 341
imp 26886 89
all 26887
imp 26888 89
imp 26889 89
imp 340 26890
imp 26891 89
imp 26892 104
imp 26885 26893
all 26894
all 26895
all 26896
spec 354 112 6086
spec 26897 17 26898
spec 26878 426 26899
spec 26862 568 26900
spec 26832 1 26901
* 794 240
s 26903
= 3874 26904
imp 26905 89
all 26906
imp 26907 89
* 1 26904
+ 26909 426
= 568 26910
imp 26911 89
all 26912
imp 26913 89
imp 26914 89
imp 26908 26915
imp 26916 89
= 13404 794
imp 26918 89
all 26919
imp 26920 89
= 13476 390
imp 26922 89
all 26923
imp 26924 89
* 390 568
s 26926
= 7 26927
imp 26928 89
all 26929
imp 26930 89
* 1 26927
+ 26932 5
= 426 26933
imp 26934 89
all 26935
imp 26936 89
imp 26937 89
imp 26931 26938
imp 26939 89
imp 26940 26830
imp 26925 26941
spec 26483 426 6086
spec 26942 568 26943
spec 92 1723 6086
mp 26921 26944 26945
mp 26917 26946 6086
mp 26803 26902 26947
= 169 3475
imp 26949 89
all 26950
imp 26951 89
* 1 3475
+ 26953 17
= 240 26954
imp 26955 89
all 26956
imp 26957 89
imp 26958 89
imp 26952 26959
imp 26960 89
subst 26961 5 426 6086 6086
mp 26791 26948 26962
subst 26776 568 1 26963 6086
subst 26759 426 5 26760 26964
mp 490 6086 26965
intro 26966
mp 26426 26740 26967
intro 26968
dne 26969
intro 26970
intro 26971
gen 26972
gen 26973
mp 25644 6086 26974
mp 26207 26975 6086
intro 26976
mp 26210 26424 26977
intro 26978
mp 26213 26381 26979
intro 26980
mp 26379 26380 26981
intro 26982
intro 26983
mp 26236 6086 6086
intro 26985
intro 26986
mp 26238 6086 26987
intro 26988
dne 26989
mp 26236 26984 26990
intro 26991
mp 26207 6086 6086
intro 26993
intro 26994
mp 26238 6086 26995
intro 26996
dne 26997
mp 26207 26992 26998
intro 26999
mp 26239 27000 6086
mp 26345 6086 27001
intro 27002
gen 27003
mp 26241 6086 27004
intro 27005
dne 27006
mp 26311 6086 27007
intro 27008
gen 27009
mp 26244 26284 27010
intro 27011
dne 27012
intro 27013
mp 3637 6086 6086
intro 27015
intro 27016
mp 3718 6086 27017
intro 27018
dne 27019
mp 3637 27014 27020
intro 27021
mp 3716 6086 6086
intro 27023
intro 27024
mp 3718 6086 27025
intro 27026
dne 27027
mp 3716 27022 27028
intro 27029
mp 3719 6086 6086
intro 27031
intro 27032
mp 3721 6086 27033
intro 27034
dne 27035
mp 3719 27030 27036
intro 27037
mp 3721 6086 23940
intro 27039
dne 27040
mp 466 27038 27041
intro 27042
mp 3722 27043 6086
mp 26219 6086 27044
intro 27045
gen 27046
mp 3724 6086 27047
intro 27048
dne 27049
mp 26192 6086 27050
intro 27051
gen 27052
mp 3727 6086 27053
intro 27054
dne 27055
intro 27056
gen 27057
gen 27058
mp 3765 26165 27059
intro 27060
* 261 426
s 27062
= 7 27063
imp 27064 89
all 27065
imp 27066 89
* 1 27063
+ 27068 5
= 411 27069
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
imp 27067 27074
imp 27075 89
imp 27076 89
all 27077
imp 3688 89
all 27079
imp 27080 89
= 406 300
imp 27082 89
all 27083
imp 27084 89
imp 27085 89
imp 298 27086
imp 27087 89
imp 27088 89
all 27089
imp 27090 89
all 27091
spec 3391 568 6086
spec 27092 240 27093
spec 27081 5 27094
= 169 27063
imp 27096 89
all 27097
imp 27098 89
+ 27068 17
= 411 27100
imp 27101 89
all 27102
imp 27103 89
imp 27104 89
imp 27099 27105
imp 27106 89
* 238 411
s 27108
= 7 27109
imp 27110 89
all 27111
imp 27112 89
* 1 27109
+ 27114 5
= 389 27115
imp 27116 89
all 27117
imp 27118 89
imp 27119 89
imp 27113 27120
imp 27121 89
* 238 568
s 27123
= 169 27124
imp 27125 89
all 27126
imp 27127 89
* 1 27124
+ 27129 17
= 426 27130
imp 27131 89
all 27132
imp 27133 89
imp 27134 89
imp 27128 27135
imp 27136 89
= 7 27124
imp 27138 89
all 27139
imp 27140 89
+ 27129 5
= 426 27142
imp 27143 89
all 27144
imp 27145 89
imp 27146 89
imp 27141 27147
imp 27148 89
imp 27149 104
imp 27137 27150
* 241 426
s 27152
= 169 27153
imp 27154 89
all 27155
imp 27156 89
* 1 27153
+ 27158 17
= 411 27159
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
imp 27157 27164
imp 27165 89
= 7 27153
imp 27167 89
all 27168
imp 27169 89
+ 27158 5
= 411 27171
imp 27172 89
all 27173
imp 27174 89
imp 27175 89
imp 27170 27176
imp 27177 89
imp 27178 104
imp 27166 27179
all 27180
* 261 411
s 27182
= 169 27183
imp 27184 89
all 27185
imp 27186 89
* 1 27183
+ 27188 17
= 389 27189
imp 27190 89
all 27191
imp 27192 89
imp 27193 89
imp 27187 27194
imp 27195 89
= 7 27183
imp 27197 89
all 27198
imp 27199 89
+ 27188 5
= 389 27201
imp 27202 89
all 27203
imp 27204 89
imp 27205 89
imp 27200 27206
imp 27207 89
imp 27208 104
imp 27196 27209
all 27210
all 27211
= 406 329
imp 27213 89
all 27214
imp 27215 89
imp 27216 89
imp 327 27217
imp 27218 89
= 406 341
imp 27220 89
all 27221
imp 27222 89
imp 27223 89
imp 340 27224
imp 27225 89
imp 27226 104
imp 27219 27227
all 27228
all 27229
all 27230
spec 354 240 6086
spec 27231 127 27232
spec 27212 17 27233
spec 27181 1 27234
spec 27151 5 27235
= 372 127
imp 27237 89
all 27238
imp 27239 89
= 239 240
imp 27241 89
all 27242
imp 27243 89
imp 27122 27149
imp 27244 27245
imp 3641 26583
all 27247
spec 27248 17 6086
spec 27246 1 27249
mp 27240 27250 6086
mp 27076 27251 6086
mp 23641 27236 27252
mp 23828 27253 6086
subst 27122 1 5 27254 6086
mp 27107 6086 27255
intro 27256
gen 27257
mp 27078 27095 27258
intro 27259
dne 27260
intro 27261
intro 27262
intro 27263
gen 27264
gen 27265
gen 27266
gen 27267
gen 27268
gen 27269
gen 27270
mp 3713 27061 27271
intro 27272
imp 3418 3355
imp 3316 27274
all 27275
+ 240 17
+ 27277 1
= 27278 5
imp 27279 89
all 27280
imp 27281 89
imp 27282 89
imp 27276 27283
imp 27284 89
imp 27285 89
imp 3316 27286
imp 27287 89
imp 27288 89
all 27289
+ 4094 1
= 27291 5
imp 27292 89
all 27293
imp 27294 89
imp 27295 89
imp 3358 27296
imp 27297 89
imp 27298 89
imp 3316 27299
imp 27300 89
imp 27301 89
all 27302
imp 27303 89
spec 3368 113 6086
spec 27304 5 27305
imp 3688 307
imp 3800 27307
all 27308
all 27309
imp 27310 89
imp 3856 27311
imp 27312 89
imp 27313 89
all 27314
imp 27315 89
imp 27316 89
all 27317
imp 27318 89
imp 3656 3609
imp 3641 27320
all 27321
all 27322
imp 27323 89
all 27324
imp 24122 3355
imp 3316 27326
all 27327
= 3880 5
imp 27329 89
all 27330
imp 27331 89
imp 3688 3609
imp 3800 27333
all 27334
all 27335
imp 27336 89
all 27337
imp 27338 89
imp 27332 27339
imp 27328 27340
imp 3316 27341
= 23679 5
imp 27343 89
all 27344
imp 27345 89
imp 26582 3609
imp 3546 27347
all 27348
all 27349
imp 27350 89
all 27351
imp 27352 89
imp 27346 27353
imp 3358 27354
imp 3316 27355
all 27356
= 449 3554
imp 27358 89
all 27359
imp 27360 89
imp 27361 89
imp 3552 27362
imp 27363 89
imp 27364 3609
imp 3546 27365
all 27366
all 27367
imp 27368 89
all 27369
imp 27370 89
imp 23691 27371
imp 3358 27372
imp 3316 27373
all 27374
all 27375
spec 3622 127 6086
spec 27376 112 27377
spec 27357 17 27378
spec 27342 1 27379
mp 3316 27380 6086
mp 27276 27381 6086
= 13281 27277
imp 27383 89
all 27384
imp 27385 89
= 3880 4094
imp 27387 89
all 27388
imp 27389 89
imp 27295 27332
imp 27390 27391
= 23679 17
imp 27393 89
all 27394
imp 27395 89
imp 108 27346
imp 27396 27397
all 27398
spec 125 127 6086
spec 27399 13295 27400
spec 27392 1 27401
= 13295 13295
spec 27384 5 6086
refl 13295
law 27405
mp 27403 27404 27406
intro 27407
mp 27386 27402 27408
mp 27282 27409 6086
mp 24117 27382 27410
imp 26582 307
imp 564 27412
all 27413
all 27414
imp 27415 89
imp 4841 27416
imp 27417 89
imp 27418 89
all 27419
imp 27420 89
imp 27421 89
all 27422
imp 27423 89
= 239 26123
imp 27425 89
all 27426
imp 27427 89
* 1 26123
+ 27429 127
= 5 27430
imp 27431 89
all 27432
imp 27433 89
imp 27434 89
imp 27428 27435
imp 27436 89
= 127 26225
imp 27438 89
all 27439
imp 27440 89
imp 27441 89
imp 26223 27442
imp 27443 89
= 112 26225
imp 27445 89
all 27446
imp 27447 89
imp 27448 89
imp 26223 27449
imp 27450 89
imp 27444 27451
imp 3800 27452
all 27453
all 27454
imp 27455 89
imp 27437 27456
imp 27457 89
imp 27458 89
all 27459
imp 24122 3466
imp 3316 27461
all 27462
= 8 568
imp 27464 89
all 27465
imp 27466 89
imp 27467 3532
imp 3316 27468
all 27469
* 569 127
s 27471
= 169 27472
imp 27473 89
all 27474
imp 27475 89
* 1 27472
+ 27477 17
= 5 27478
imp 27479 89
all 27480
imp 27481 89
imp 27482 89
imp 27476 27483
imp 27484 89
= 240 3554
imp 27486 89
all 27487
imp 27488 89
imp 27489 89
imp 3552 27490
imp 27491 89
imp 27492 3568
imp 564 27493
all 27494
all 27495
imp 27496 89
imp 27485 27497
imp 27498 89
imp 27499 89
all 27500
imp 27501 89
imp 3351 27502
imp 27470 27503
imp 3528 27504
imp 3351 3422
imp 3316 27506
all 27507
= 5 23821
imp 27509 89
all 27510
imp 27511 89
imp 27512 89
imp 23820 27513
imp 27514 89
= 568 3649
imp 27516 89
all 27517
imp 27518 89
imp 27519 89
imp 3647 27520
imp 27521 89
= 112 3649
imp 27523 89
all 27524
imp 27525 89
imp 27526 89
imp 3647 27527
imp 27528 89
imp 27522 27529
imp 3546 27530
all 27531
all 27532
imp 27533 89
imp 27515 27534
imp 27535 89
imp 27536 89
all 27537
imp 27538 89
imp 3418 27539
imp 27508 27540
imp 3414 27541
all 27542
spec 3584 1 6086
spec 3583 5 27544
spec 27543 112 27545
spec 27505 17 27546
mp 3312 27547 6086
mp 27463 27548 6086
= 27291 17
imp 27550 89
all 27551
imp 27552 89
= 113 4094
imp 27554 89
all 27555
imp 27556 89
= 128 427
imp 27558 89
all 27559
imp 27560 89
+ 427 1
= 27562 5
imp 27563 89
all 27564
imp 27565 89
imp 27566 3594
imp 27561 27567
= 13281 17
imp 27569 89
all 27570
imp 27571 89
imp 108 24117
imp 27572 27573
all 27574
spec 125 17 6086
spec 27575 27277 27576
spec 27568 5 27577
+ 17 240
= 27579 27277
spec 27555 240 6086
spec 13361 240 13362
mp 27580 27581 27582
intro 27583
mp 27557 27578 27584
mp 27553 27585 6086
mp 117 27549 27586
= 9106 1725
imp 27588 89
all 27589
imp 27590 89
+ 1730 568
= 17 27592
imp 27593 89
all 27594
imp 27595 89
imp 27596 89
imp 27591 27597
imp 27598 89
imp 26605 307
imp 22396 27600
all 27601
all 27602
imp 27603 89
imp 27599 27604
imp 27605 89
imp 27606 89
all 27607
imp 27608 89
imp 27609 89
all 27610
imp 27611 89
spec 27610 1 6086
imp 3688 27451
imp 3800 27614
all 27615
all 27616
imp 27617 89
imp 27437 27618
imp 27619 89
spec 27419 17 6086
mp 27437 6086 6086
= 240 26506
imp 27623 89
all 27624
imp 27625 89
imp 27626 89
imp 26504 27627
imp 27628 89
= 127 26506
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
imp 26504 27634
imp 27635 89
imp 27629 27636
imp 23687 27637
= 240 3649
imp 27639 89
all 27640
imp 27641 89
imp 27642 89
imp 3647 27643
imp 27644 89
imp 27522 27645
imp 22396 27646
all 27647
spec 27648 5 6086
spec 27638 1 27649
mp 3800 27650 6086
* 261 389
s 27652
= 7 27653
imp 27654 89
all 27655
imp 27656 89
* 1 27653
+ 27658 5
= 406 27659
imp 27660 89
all 27661
imp 27662 89
imp 27663 89
imp 27657 27664
imp 27665 89
imp 27666 27629
imp 23687 27667
imp 26605 27522
imp 22396 27669
all 27670
spec 27671 5 6086
spec 27668 1 27672
mp 3800 27673 6086
mp 3688 27674 6086
mp 27444 27651 27675
intro 27676
intro 27677
gen 27678
gen 27679
mp 27617 27622 27680
intro 27681
mp 27620 27621 27682
intro 27683
mp 27421 27613 27684
intro 27685
intro 27686
mp 27455 6086 6086
intro 27688
intro 27689
mp 27457 6086 27690
intro 27691
dne 27692
mp 27455 27687 27693
intro 27694
intro 27622
intro 27696
mp 27457 6086 27697
intro 27698
dne 27699
mp 27437 27695 27700
intro 27701
mp 27458 27702 6086
mp 27612 6086 27703
intro 27704
gen 27705
mp 27460 27587 27706
intro 27707
dne 27708
mp 27424 6086 27709
intro 27710
gen 27711
mp 27325 27411 27712
intro 27713
dne 27714
intro 27715
mp 27282 6086 6086
intro 27717
intro 27718
mp 27284 6086 27719
intro 27720
dne 27721
mp 27282 27716 27722
intro 27723
mp 27276 6086 6086
intro 27725
intro 27726
mp 27284 6086 27727
intro 27728
dne 27729
mp 27276 27724 27730
intro 27731
mp 27285 6086 6086
intro 27733
intro 27734
mp 27287 6086 27735
intro 27736
dne 27737
mp 27285 27732 27738
intro 27739
mp 3316 6086 6086
intro 27741
intro 27742
mp 27287 6086 27743
intro 27744
dne 27745
mp 3316 27740 27746
intro 27747
mp 27288 27748 6086
mp 27319 6086 27749
intro 27750
gen 27751
mp 27290 27306 27752
intro 27753
dne 27754
gen 27755
gen 27756
gen 27757
gen 27758
mp 3673 27273 27759
intro 27760
= 169 127
imp 27762 89
all 27763
imp 27764 89
imp 3656 27451
imp 27765 27766
all 27767
all 27768
imp 27769 89
all 27770
imp 27771 89
imp 3351 27772
all 27773
= 25 17
imp 27775 89
all 27776
imp 27777 89
spec 27773 5 6086
spec 92 5 6086
mp 27778 27779 27780
intro 27781
= 169 238
imp 27783 89
all 27784
imp 27785 89
imp 27786 27766
all 27787
all 27788
imp 27789 89
all 27790
imp 27791 89
imp 3473 27792
imp 27773 27793
all 27794
= 2 17
imp 27796 89
all 27797
imp 27798 89
imp 3288 3610
all 27800
all 27801
imp 27802 89
all 27803
imp 27804 89
imp 27799 27805
ind 27773
= 0 300
imp 27808 89
all 27809
imp 27810 89
imp 27811 89
imp 298 27812
imp 27813 89
imp 26232 27814
imp 3288 27815
all 27816
all 27817
spec 27803 0 6086
= 169 17
imp 27820 89
all 27821
imp 27822 89
spec 181 5 6086
= 372 0
imp 27825 89
all 27826
imp 27827 89
imp 97 23695
imp 27828 27829
spec 23708 0 23709
spec 27830 5 27831
mp 3288 27832 6086
spec 97 5 6086
mp 27799 27833 27834
mp 27823 27824 27835
intro 27836
dne 27837
intro 27838
intro 27839
gen 27840
gen 27841
mp 27818 27819 27842
intro 27843
intro 27844
mp 27806 27807 27845
mp 3351 6086 6086
= 169 241
imp 27848 89
all 27849
imp 27850 89
imp 3688 3568
imp 27851 27852
all 27853
all 27854
imp 27855 89
all 27856
imp 27857 89
imp 26513 89
all 27859
imp 3656 89
all 27861
imp 27862 89
= 389 300
imp 27864 89
all 27865
imp 27866 89
imp 27867 89
imp 298 27868
imp 27869 89
imp 27870 89
all 27871
imp 27872 89
all 27873
spec 3391 240 6086
spec 27874 127 27875
spec 27863 5 27876
imp 26582 27529
imp 3732 27878
all 27879
all 27880
imp 27881 89
all 27882
imp 27883 89
* 238 240
s 27885
= 169 27886
imp 27887 89
all 27888
imp 27889 89
* 1 27886
+ 27891 17
= 5 27892
imp 27893 89
all 27894
imp 27895 89
imp 27896 89
imp 27890 27897
imp 27898 89
imp 27645 27529
imp 3641 27900
all 27901
all 27902
imp 27903 89
imp 27899 27904
imp 27905 89
imp 27906 89
all 27907
= 356 240
imp 27909 89
all 27910
imp 27911 89
= 59 568
imp 27913 89
all 27914
imp 27915 89
imp 24122 27916
imp 3316 27917
all 27918
* 241 568
s 27920
= 169 27921
imp 27922 89
all 27923
imp 27924 89
* 1 27921
+ 27926 17
= 5 27927
imp 27928 89
all 27929
imp 27930 89
imp 27931 89
imp 27925 27932
imp 27933 89
= 568 3681
imp 27935 89
all 27936
imp 27937 89
imp 27938 89
imp 3679 27939
imp 27940 89
= 112 3681
imp 27942 89
all 27943
imp 27944 89
imp 27945 89
imp 3679 27946
imp 27947 89
imp 27941 27948
imp 3800 27949
all 27950
all 27951
imp 27952 89
imp 27934 27953
imp 27954 89
imp 27955 89
all 27956
imp 27957 89
imp 24122 27958
imp 27919 27959
imp 27912 27960
= 356 568
imp 27962 89
all 27963
imp 27964 89
= 59 426
imp 27966 89
all 27967
imp 27968 89
imp 3351 27969
imp 3316 27970
all 27971
= 5 27100
imp 27973 89
all 27974
imp 27975 89
imp 27976 89
imp 27099 27977
imp 27978 89
= 426 26575
imp 27980 89
all 27981
imp 27982 89
imp 27983 89
imp 26573 27984
imp 27985 89
= 112 26575
imp 27987 89
all 27988
imp 27989 89
imp 27990 89
imp 26573 27991
imp 27992 89
imp 27986 27993
imp 3546 27994
all 27995
all 27996
imp 27997 89
imp 27979 27998
imp 27999 89
imp 28000 89
all 28001
imp 28002 89
imp 27467 28003
imp 27972 28004
imp 27965 28005
all 28006
= 411 3554
imp 28008 89
all 28009
imp 28010 89
imp 28011 89
imp 3552 28012
imp 28013 89
imp 28014 3568
imp 3546 28015
all 28016
all 28017
imp 28018 89
imp 3542 28019
imp 28020 89
imp 28021 89
all 28022
imp 28023 89
imp 3351 28024
imp 3535 28025
imp 3528 28026
all 28027
all 28028
spec 3584 5 6086
spec 28029 112 28030
spec 28007 17 28031
spec 27961 1 28032
mp 3414 28033 6086
= 8 426
imp 28035 89
all 28036
imp 28037 89
imp 28038 27916
imp 3316 28039
spec 28040 1 6086
mp 3316 28041 6086
= 128 568
imp 28043 89
all 28044
imp 28045 89
= 25 240
imp 28047 89
all 28048
imp 28049 89
imp 24117 108
imp 28050 28051
spec 125 1 6086
spec 124 112 28053
spec 28052 240 28054
mp 3418 28055 6086
mp 28046 28056 6086
mp 27467 28042 28057
intro 28058
intro 28059
gen 28060
mp 3425 28034 28061
= 23679 127
imp 28063 89
all 28064
imp 28065 89
imp 23691 108
imp 26722 28067
spec 124 568 28053
spec 28068 112 28069
* 238 426
s 28071
= 7 28072
imp 28073 89
all 28074
imp 28075 89
* 1 28072
+ 28077 5
= 411 28078
imp 28079 89
all 28080
imp 28081 89
imp 28082 89
imp 28076 28083
imp 28084 89
= 8 411
imp 28086 89
all 28087
imp 28088 89
imp 28085 28089
= 8 389
imp 28091 89
all 28092
imp 28093 89
imp 3688 28094
all 28095
= 8 406
imp 28097 89
all 28098
imp 28099 89
imp 27088 28100
all 28101
all 28102
spec 3589 568 6086
spec 28103 240 28104
spec 28096 17 28105
spec 28090 1 28106
mp 26513 28107 6086
mp 28038 28070 28108
mp 28066 28109 6086
mp 3418 28062 28110
imp 26605 27948
imp 22986 28112
all 28113
all 28114
imp 28115 89
all 28116
imp 28117 89
spec 28116 1 6086
= 5 240
imp 28120 89
= 372 426
imp 28122 89
all 28123
imp 28124 89
= 568 27201
imp 28126 89
all 28127
imp 28128 89
imp 28129 89
imp 27200 28130
imp 28131 89
= 127 27201
imp 28133 89
all 28134
imp 28135 89
imp 28136 89
imp 27200 28137
imp 28138 89
imp 28132 28139
imp 28125 28140
= 240 26575
imp 28142 89
all 28143
imp 28144 89
imp 28145 89
imp 26573 28146
imp 28147 89
imp 27986 28148
imp 564 28149
all 28150
spec 28151 5 6086
spec 28141 1 28152
mp 3641 28153 6086
* 261 406
s 28155
= 7 28156
imp 28157 89
all 28158
imp 28159 89
* 1 28156
+ 28161 5
= 449 28162
imp 28163 89
all 28164
imp 28165 89
imp 28166 89
imp 28160 28167
imp 28168 89
imp 28169 28132
imp 28125 28170
imp 26629 27986
imp 564 28172
all 28173
spec 28174 5 6086
spec 28171 1 28175
mp 3641 28176 6086
mp 26582 28177 6086
mp 27645 28154 28178
intro 28179
spec 26725 240 26726
spec 26732 240 26733
mp 3732 28182 6086
mp 25143 28181 28183
mp 28121 28184 6086
mp 3641 28180 28185
mp 27529 6086 28186
intro 28187
* 6 411
s 28189
= 169 28190
imp 28191 89
all 28192
imp 28193 89
* 1 28190
+ 28195 17
= 127 28196
imp 28197 89
all 28198
imp 28199 89
imp 28200 89
imp 28194 28201
imp 28202 89
subst 5473 5 240 6086 6095
* 569 389
s 28205
= 7 28206
imp 28207 89
all 28208
imp 28209 89
* 1 28206
+ 28211 5
= 406 28212
imp 28213 89
all 28214
imp 28215 89
imp 28216 89
imp 28210 28217
imp 28218 89
* 1723 411
s 28220
= 7 28221
imp 28222 89
all 28223
imp 28224 89
* 1 28221
+ 28226 5
= 127 28227
imp 28228 89
all 28229
imp 28230 89
imp 28231 89
imp 28225 28232
imp 28233 89
= 239 28206
imp 28235 89
all 28236
imp 28237 89
+ 28211 127
= 406 28239
imp 28240 89
all 28241
imp 28242 89
imp 28243 89
imp 28238 28244
imp 28245 89
* 1723 406
s 28247
= 495 28248
imp 28249 89
all 28250
imp 28251 89
* 1 28248
+ 28253 240
= 449 28254
imp 28255 89
all 28256
imp 28257 89
imp 28258 89
imp 28252 28259
imp 28260 89
= 7 28248
imp 28262 89
all 28263
imp 28264 89
+ 28253 5
= 449 28266
imp 28267 89
all 28268
imp 28269 89
imp 28270 89
imp 28265 28271
imp 28272 89
imp 28273 20980
imp 28261 28274
* 794 449
s 28276
= 169 28277
imp 28278 89
all 28279
imp 28280 89
* 1 28277
+ 28282 17
= 934 28283
imp 28284 89
all 28285
imp 28286 89
imp 28287 89
imp 28281 28288
imp 28289 89
= 7 28277
imp 28291 89
all 28292
imp 28293 89
+ 28282 5
= 934 28295
imp 28296 89
all 28297
imp 28298 89
imp 28299 89
imp 28294 28300
imp 28301 89
imp 28302 104
imp 28290 28303
all 28304
* 261 934
s 28306
= 169 28307
imp 28308 89
all 28309
imp 28310 89
* 1 28307
+ 28312 17
= 627 28313
imp 28314 89
all 28315
imp 28316 89
imp 28317 89
imp 28311 28318
imp 28319 89
= 7 28307
imp 28321 89
all 28322
imp 28323 89
+ 28312 5
= 627 28325
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
imp 28324 28330
imp 28331 89
imp 28332 104
imp 28320 28333
all 28334
all 28335
= 415 329
imp 28337 89
all 28338
imp 28339 89
imp 28340 89
imp 327 28341
imp 28342 89
= 415 341
imp 28344 89
all 28345
imp 28346 89
imp 28347 89
imp 340 28348
imp 28349 89
imp 28350 104
imp 28343 28351
all 28352
all 28353
all 28354
spec 354 389 6086
spec 28355 411 28356
spec 28336 240 28357
spec 28305 112 28358
spec 28275 1 28359
mp 28246 28360 6086
mp 28219 28361 6086
subst 28234 112 1 28362 6086
intro 28363
* 6 406
s 28365
= 169 28366
imp 28367 89
all 28368
imp 28369 89
* 1 28366
+ 28371 17
= 449 28372
imp 28373 89
all 28374
imp 28375 89
imp 28376 89
imp 28370 28377
imp 28378 89
subst 13377 240 5 28204 14291
subst 28379 5 240 28380 6086
mp 28219 28364 28381
subst 28203 240 5 28204 28382
mp 27529 6086 28383
intro 28384
mp 28121 28188 28385
intro 28386
dne 28387
intro 28388
intro 28389
gen 28390
gen 28391
mp 27881 28119 28392
intro 28393
intro 28394
mp 27903 6086 6086
intro 28396
intro 28397
mp 27905 6086 28398
intro 28399
dne 28400
mp 27903 28395 28401
intro 28402
mp 27899 6086 6086
intro 28404
intro 28405
mp 27905 6086 28406
intro 28407
dne 28408
mp 27899 28403 28409
intro 28410
mp 27906 28411 6086
mp 28118 6086 28412
intro 28413
gen 28414
mp 27908 28111 28415
intro 28416
dne 28417
mp 27884 6086 28418
intro 28419
gen 28420
mp 27860 27877 28421
intro 28422
dne 28423
mp 27858 6086 28424
intro 28425
gen 28426
mp 27771 27847 28427
intro 28428
dne 28429
intro 28430
= 25 168
imp 28432 89
all 28433
imp 28434 89
imp 186 108
imp 28435 28436
spec 124 193 28053
spec 28437 17 28438
spec 102 1 6086
mp 102 28439 28440
mp 3473 28441 6086
mp 3351 28431 28442
intro 28443
intro 28444
gen 28445
mp 27795 27846 28446
mp 27774 27782 28447
intro 28448
intro 28449
intro 28450
gen 28451
gen 28452
gen 28453
gen 28454
mp 3623 27761 28455
intro 28456
mp 304 6086 6086
intro 28458
intro 28459
mp 306 6086 28460
intro 28461
dne 28462
+ 5 299
= 28464 127
spec 28048 299 6086
* 5 323
+ 17 28467
= 28468 1
subst 14294 127 300 6086 15746
spec 13307 299 13308
subst 28469 300 127 28470 28471
mp 28465 28466 28472
intro 28473
mp 28050 6086 28474
intro 28475
gen 28476
mp 303 28463 28477
intro 28478
dne 28479
intro 28480
gen 28481
gen 28482
gen 28483
gen 28484
mp 3590 28457 28485
intro 28486
= 7 127
imp 28488 89
all 28489
imp 28490 89
* 6 240
s 28492
* 28493 1
* 27886 17
s 28495
= 28494 28496
imp 28497 89
all 28498
imp 28499 89
imp 28491 28500
all 28501
imp 28502 89
all 28503
imp 204 3422
imp 3316 28505
all 28506
* 6 568
s 28508
* 28509 1
* 26500 17
s 28511
= 28510 28512
imp 28513 89
all 28514
imp 28515 89
imp 3473 28516
all 28517
imp 28518 89
all 28519
imp 28520 89
imp 28507 28521
imp 3414 28522
spec 3490 17 6086
spec 28523 5 28524
mp 3528 28525 6086
mp 3535 28526 6086
= 372 27886
imp 28528 89
all 28529
imp 28530 89
+ 27891 112
= 5 28532
imp 28533 89
all 28534
imp 28535 89
imp 28536 89
imp 28531 28537
imp 28538 89
imp 3656 27529
imp 3641 28540
all 28541
all 28542
imp 28543 89
imp 28539 28544
imp 28545 89
imp 28546 89
all 28547
imp 28548 89
* 323 5
s 28550
* 322 240
+ 28552 17
* 28551 28553
+ 240 28554
= 28555 329
imp 28556 89
all 28557
imp 28558 89
imp 28559 89
imp 327 28560
imp 28561 89
* 27921 112
s 28563
* 27920 426
+ 28565 127
* 28564 28566
+ 426 28567
= 28568 3554
imp 28569 89
all 28570
imp 28571 89
imp 28572 89
imp 3552 28573
imp 28574 89
imp 3561 28575
imp 3546 28576
all 28577
all 28578
imp 28579 89
imp 28562 28580
imp 28581 89
s 308
* 293 127
+ 28584 5
* 28583 28585
+ 127 28586
spec 28547 28587 6086
= 25 322
imp 28589 89
all 28590
imp 28591 89
imp 121 26731
spec 175 5 6086
spec 28593 293 28594
= 128 322
imp 28596 89
all 28597
imp 28598 89
= 25 127
imp 28600 89
all 28601
imp 28602 89
= 113 240
imp 28604 89
all 28605
imp 28606 89
imp 24117 121
imp 28607 28608
= 128 17
imp 28610 89
all 28611
imp 28612 89
imp 108 3594
imp 28613 28614
all 28615
spec 125 5 6086
spec 28616 112 28617
spec 28609 293 28618
mp 28603 28619 6086
+ 26402 1
= 28621 322
imp 28622 89
all 28623
imp 28624 89
= 128 26402
imp 28626 89
all 28627
imp 28628 89
* 51 240
= 13281 28630
imp 28631 89
all 28632
imp 28633 89
+ 28630 1
= 28635 5
imp 28636 89
all 28637
imp 28638 89
imp 28639 24117
imp 28634 28640
= 3880 17
imp 28642 89
all 28643
imp 28644 89
imp 108 27332
imp 28645 28646
all 28647
spec 125 112 6086
spec 28648 23993 28649
spec 28641 293 28650
= 112 23993
imp 20980 24117
spec 110 112 6086
spec 28653 23993 28654
= 1 26402
spec 56 112 6086
refl 23993
law 28658
subst 28656 23993 112 28657 28659
mp 28652 28655 28660
mp 28629 28651 28661
= 128 127
imp 28663 89
all 28664
imp 28665 89
= 28635 246
imp 28667 89
all 28668
imp 28669 89
imp 24117 28670
imp 25817 28671
= 356 241
imp 28673 89
all 28674
imp 28675 89
+ 23584 1
= 28677 3804
imp 28678 89
all 28679
imp 28680 89
imp 108 28681
imp 28676 28682
all 28683
= 28677 148
imp 28685 89
all 28686
imp 28687 89
imp 108 28688
imp 3528 28689
all 28690
all 28691
spec 157 51 6086
spec 28692 168 28693
spec 28684 112 28694
spec 28672 112 28695
mp 25813 28696 25826
spec 92 112 6086
mp 28666 28697 28698
mp 28625 28662 28699
mp 28599 28620 28700
mp 28592 28595 28701
mp 327 6086 28702
* 1 28585
+ 28704 127
* 28705 294
+ 28706 5
= 28587 28707
spec 28557 28705 6086
s 3505
* 28710 28553
+ 240 28711
* 1 28553
+ 28713 240
* 28714 323
+ 28715 17
= 28712 28716
* 27886 1
s 28718
* 27885 568
+ 28720 5
* 28719 28721
+ 568 28722
* 1 28721
+ 28724 568
* 28725 27886
+ 28726 5
= 28723 28727
all 28728
* 27921 1
s 28730
* 27920 17
+ 28732 5
* 28731 28733
+ 17 28734
* 1 28733
+ 28736 17
* 28737 27921
+ 28738 5
= 28735 28739
all 28740
all 28741
spec 3503 293 6086
spec 28742 127 28743
spec 28729 5 28744
spec 28717 1 28745
mp 28708 28709 28746
intro 28747
mp 28559 28703 28748
intro 28749
mp 28562 6086 28750
* 3548 1
= 28752 28567
imp 28753 89
all 28754
imp 28755 89
* 27063 1
= 28757 5
imp 28758 89
all 28759
imp 28760 89
+ 411 5
= 28762 27100
imp 28763 89
all 28764
imp 28765 89
imp 28766 89
imp 27099 28767
imp 28768 89
imp 28761 28769
imp 27107 28770
+ 28720 112
* 28496 28772
= 169 27109
imp 28774 89
all 28775
imp 28776 89
+ 27114 17
= 389 28778
imp 28779 89
all 28780
imp 28781 89
imp 28782 89
imp 28777 28783
imp 28784 89
* 27109 1
= 28786 5
imp 28787 89
all 28788
imp 28789 89
+ 389 5
= 28791 28778
imp 28792 89
all 28793
imp 28794 89
imp 28795 89
imp 28777 28796
imp 28797 89
imp 28790 28798
imp 28785 28799
all 28800
= 169 27653
imp 28802 89
all 28803
imp 28804 89
+ 27658 17
= 406 28806
imp 28807 89
all 28808
imp 28809 89
imp 28810 89
imp 28805 28811
imp 28812 89
* 27653 1
= 28814 5
imp 28815 89
all 28816
imp 28817 89
+ 406 5
= 28819 28806
imp 28820 89
all 28821
imp 28822 89
imp 28823 89
imp 28805 28824
imp 28825 89
imp 28818 28826
imp 28813 28827
all 28828
all 28829
= 449 329
imp 28831 89
all 28832
imp 28833 89
imp 28834 89
imp 327 28835
imp 28836 89
+ 449 5
= 28838 329
imp 28839 89
all 28840
imp 28841 89
imp 28842 89
imp 327 28843
imp 28844 89
imp 3509 28845
imp 28837 28846
all 28847
all 28848
all 28849
spec 3523 568 6086
spec 28850 240 28851
spec 28830 5 28852
spec 28801 1 28853
spec 28771 28773 28854
mp 3561 28855 6086
= 28752 28564
imp 28857 89
all 28858
imp 28859 89
* 569 426
s 28861
* 28862 127
s 28863
= 28757 28864
imp 28865 89
all 28866
imp 28867 89
* 28864 5
= 28757 28869
imp 28870 89
all 28871
imp 28872 89
imp 28868 28873
= 28786 17
imp 28875 89
all 28876
imp 28877 89
= 28786 69
imp 28879 89
all 28880
imp 28881 89
imp 28878 28882
all 28883
spec 3336 28493 6086
spec 28884 28496 28885
spec 28874 28772 28886
* 6 426
s 28888
* 28889 1
= 28890 28864
imp 28891 89
all 28892
imp 28893 89
imp 4553 28894
spec 28895 5 6086
mp 3546 28896 6086
mp 28860 28887 28897
mp 28756 28856 28898
intro 28899
intro 28900
gen 28901
gen 28902
mp 28579 28751 28903
intro 28904
mp 28582 28588 28905
intro 28906
mp 28549 6086 28907
intro 28908
gen 28909
mp 28504 28527 28910
intro 28911
dne 28912
intro 28913
intro 28914
intro 28915
gen 28916
gen 28917
gen 28918
gen 28919
mp 3585 28487 28920
intro 28921
mp 327 6086 6086
intro 28923
intro 28924
mp 335 6086 28925
intro 28926
dne 28927
mp 327 6086 28928
mp 333 6086 6086
intro 28930
intro 28931
mp 335 6086 28932
intro 28933
dne 28934
+ 568 17
= 28936 28532
imp 28937 89
all 28938
imp 28939 89
= 28718 17
imp 28941 89
all 28942
+ 27926 127
= 927 28944
imp 28945 89
all 28946
imp 28947 89
* 8 27886
+ 28949 112
= 28936 28950
spec 28946 8 6086
* 18 27921
+ 28953 127
= 13360 28954
* 5 27886
+ 28956 112
subst 13211 568 28957 6086 13213
* 17 27921
+ 28959 127
+ 28960 1
= 28961 28954
* 27921 5
= 1 28963
refl 28718
law 28965
subst 28964 28718 17 6086 28966
subst 21019 17 28718 28967 21715
+ 28960 28963
= 28969 1
* 127 240
* 1 28971
* 5 28971
+ 23360 112
+ 28973 28974
+ 5 28975
+ 23165 28976
+ 28972 28977
+ 1 28978
= 1 28954
= 28954 1
+ 28973 23360
+ 5 28982
+ 23165 28983
+ 28972 28984
+ 1 28985
+ 28986 112
* 240 568
* 5 28988
* 17 28988
+ 28990 23361
+ 17 28991
+ 4225 28992
+ 28989 28993
+ 5 28994
+ 28995 127
= 28996 1
+ 28985 112
+ 1 28998
+ 28994 127
+ 5 29000
= 29001 8
= 29000 1
+ 28984 112
+ 28972 29004
+ 28993 127
+ 28989 29006
+ 28989 1
= 29007 29008
= 29006 1
+ 28983 112
+ 23165 29011
+ 28992 127
+ 4225 29013
+ 4225 1
= 29014 29015
= 29013 1
+ 28982 112
+ 5 29018
+ 28991 127
+ 17 29020
= 29021 25
+ 28991 1
+ 23361 1
+ 28990 29024
= 29023 29025
* 568 426
* 112 29027
+ 29028 5
+ 29029 1
+ 29028 8
= 29030 29031
all 29032
spec 23 28973 6086
spec 29033 23360 29034
spec 29026 112 29035
refl 29019
law 29037
subst 29022 29018 28975 29036 29038
+ 28992 1
+ 17 29023
= 29040 29041
spec 13351 28982 13352
spec 29042 112 29043
subst 29017 29019 28976 29039 29044
refl 29012
law 29046
subst 29016 29011 28976 29045 29047
+ 28993 1
+ 4225 29040
= 29049 29050
+ 25015 5
+ 29052 1
+ 25015 8
= 29053 29054
all 29055
spec 23 23165 6086
spec 29056 28983 29057
spec 29051 112 29058
subst 29010 29012 28977 29048 29059
refl 29005
law 29061
subst 29009 29004 28977 29060 29062
+ 28994 1
+ 28989 29049
= 29064 29065
* 17 29027
+ 29067 5
+ 29068 1
+ 29067 8
= 29069 29070
all 29071
spec 23 28972 6086
spec 29072 28984 29073
spec 29066 112 29074
subst 29003 29005 28978 29063 29075
refl 28999
law 29077
subst 29002 28998 28978 29076 29078
+ 28995 1
+ 5 29064
= 29080 29081
spec 23 1 6086
spec 22 28985 29083
spec 29082 112 29084
subst 28997 28999 28979 29079 29085
= 28954 13273
= 28953 1
+ 28971 240
+ 51 29089
* 13 29090
+ 28988 568
+ 51 29092
* 13230 29093
= 29094 1
+ 28972 23165
+ 1 29096
+ 29097 28983
+ 28989 4225
+ 5 29099
+ 29100 28992
= 29101 1
+ 29096 28983
+ 1 29103
+ 29099 28992
+ 5 29105
= 29106 8
+ 29099 1
+ 28989 29015
= 29108 29109
spec 29072 23165 29073
spec 29110 28983 29111
refl 29104
law 29113
subst 29107 29103 28985 29112 29114
+ 29100 1
+ 5 29108
= 29116 29117
spec 22 29096 29083
spec 29118 28983 29119
subst 29102 29104 28986 29115 29120
* 1 29090
* 5 29090
+ 29122 29123
* 5 29093
* 17 29093
+ 29125 29126
= 29127 1
+ 29097 29123
+ 29100 29126
= 29130 29116
= 29126 1
* 5 51
* 5 29089
+ 29133 29134
* 17 51
* 17 29092
+ 29136 29137
= 29138 1
+ 5 29134
+ 17 29137
= 29141 25
+ 28988 1
* 17 29143
+ 28990 70
= 29144 29145
* 112 8
+ 148 3325
= 29147 29148
all 29149
spec 74 5 6086
spec 29150 28971 29151
spec 29146 240 29152
refl 29140
law 29154
subst 29142 29134 28982 29153 29155
+ 1 29137
= 29138 29157
spec 53 5 6086
refl 29135
law 29160
subst 29158 29133 5 29159 29161
subst 29139 29140 28983 29156 29162
* 17 356
+ 29136 70
= 29164 29165
spec 29150 51 29151
spec 29166 29089 29167
subst 29132 29135 28983 29163 29168
refl 29129
law 29170
subst 29131 29123 28983 29169 29171
+ 1 29126
= 29127 29173
= 29125 1
* 1 29089
+ 52 29176
* 5 29092
+ 29133 29178
= 29179 1
+ 1 29176
+ 5 29178
= 29182 8
* 5 29143
+ 28989 59
= 29184 29185
spec 74 1 6086
spec 73 28971 29187
spec 29186 240 29188
refl 29181
law 29190
subst 29183 29176 29096 29189 29191
+ 1 29178
= 29179 29193
spec 53 1 6086
refl 29177
law 29196
subst 29194 52 1 29195 29197
subst 29180 29181 29097 29192 29198
* 5 356
+ 29133 59
= 29200 29201
spec 73 51 29187
spec 29202 29089 29203
subst 29175 29177 29097 29199 29204
refl 29124
law 29206
subst 29174 29122 29097 29205 29207
subst 29128 29129 29098 29172 29208
* 13230 1
+ 59 70
= 29210 29211
spec 80 1 6086
spec 79 5 29213
spec 29212 29090 29214
subst 29095 29124 29098 29209 29215
subst 29095 29098 28986 29121 29216
* 13 27886
* 13230 27921
= 29219 29210
= 27921 1
+ 29089 51
+ 29092 51
= 29223 1
+ 51 240
+ 28971 29225
+ 28988 356
+ 51 29143
= 29227 29228
+ 29027 8
+ 29027 1
+ 5 29231
= 29230 29232
all 29233
spec 34 28971 6086
spec 29234 51 29235
spec 29229 240 29236
+ 240 51
+ 28971 29238
+ 568 51
+ 28988 29240
= 29241 29143
+ 1 568
= 3880 29243
spec 15 240 6086
spec 29244 51 29245
refl 29239
law 29247
subst 29242 29238 29225 29246 29248
+ 29092 1
+ 28988 3880
= 29250 29251
+ 29027 5
+ 29253 1
= 29254 29230
all 29255
spec 23 28971 6086
spec 29256 240 29257
spec 29252 51 29258
subst 29224 29239 29226 29249 29259
subst 29224 29226 29090 29237 29260
s 29089
= 1 29223
+ 29089 0
s 29264
+ 29092 0
s 29266
= 29267 193
add0 29089
law 29269
refl 29265
law 29271
subst 29268 29264 29089 29270 29272
addS 29089 0
law 29274
subst 29224 29265 29262 29273 29275
refl 29222
law 29277
subst 29263 29222 29262 29276 29278
= 27921 193
= 27920 1
+ 51 127
* 29282 240
* 29225 568
= 29284 1
+ 240 28971
spec 29244 28971 29245
+ 28630 28971
* 51 568
+ 29289 28988
+ 1 28988
= 29290 29291
spec 56 240 6086
refl 29288
law 29294
subst 29292 28630 240 29293 29295
* 29225 1
* 240 1
+ 55 29298
= 29297 29299
+ 51 5
* 29301 1
+ 55 59
= 29302 29303
all 29304
spec 80 51 6086
spec 29305 127 29306
spec 29300 240 29307
subst 29285 29288 29286 29296 29308
subst 29285 29286 29089 29287 29309
= 27920 23218
= 241 1
+ 127 51
= 13281 13375
spec 15 127 6086
spec 29314 51 29315
= 1 29238
= 29238 1
+ 127 0
s 29319
+ 240 0
s 29321
= 29322 193
add0 127
law 29324
refl 29320
law 29326
subst 29323 29319 127 29325 29327
addS 127 0
law 29329
subst 29318 29320 238 29328 29330
refl 29313
law 29332
subst 29317 29313 238 29331 29333
subst 29312 29313 29282 29316 29334
refl 27885
law 29336
subst 29311 238 29282 29335 29337
subst 29281 29283 29089 29310 29338
refl 27886
law 29340
subst 29280 27885 29089 29339 29341
subst 29221 29262 29222 29279 29342
subst 29221 29222 29090 29261 29343
refl 29218
law 29345
subst 29220 27886 29090 29344 29346
= 28953 27926
refl 28949
law 29349
subst 29348 8 13 13309 29350
subst 29088 29218 29091 29347 29351
subst 29088 29091 28986 29217 29352
refl 28950
law 29354
subst 29087 28949 28986 29353 29355
subst 28981 28987 28979 29086 29356
subst 28980 28950 28979 29357 29355
+ 28976 29097
+ 23361 127
+ 28990 29360
+ 17 29361
+ 29362 29100
= 29363 1
+ 23165 28975
+ 28972 29365
+ 1 29366
+ 5 29367
+ 4225 29361
+ 28989 29369
+ 5 29370
+ 17 29371
= 29372 1
+ 5 29366
+ 1 29374
+ 17 29370
+ 5 29376
= 29377 8
= 29376 1
+ 5 29365
+ 28972 29380
+ 17 29369
+ 28989 29382
= 29383 29008
+ 17 29015
+ 4225 25
= 29385 29386
spec 13326 23165 13327
spec 29387 28975 29388
refl 29381
law 29390
subst 29384 29380 28977 29389 29391
+ 17 29008
+ 28989 25
= 29393 29394
spec 13326 28972 13327
spec 29395 29365 29396
subst 29379 29381 28978 29392 29397
refl 29375
law 29399
subst 29378 29374 28978 29398 29400
spec 32 29366 13328
subst 29373 29375 28979 29401 29402
+ 28975 29097
+ 5 29404
+ 29361 29100
+ 17 29406
= 29407 25
= 29406 1
+ 23165 28974
+ 28972 29410
+ 1 29411
+ 28973 29412
+ 4225 29360
+ 28989 29414
+ 5 29415
+ 28990 29416
= 29417 1
+ 28973 29411
+ 1 29419
+ 28990 29415
+ 5 29421
= 29422 8
= 29421 1
+ 28973 29410
+ 28972 29425
+ 28990 29414
+ 28989 29427
= 29428 29008
+ 28990 29015
+ 28990 1
+ 4225 29431
= 29430 29432
+ 29028 1
+ 5 29434
= 29031 29435
all 29436
spec 34 28973 6086
spec 29437 23165 29438
spec 29433 28974 29439
refl 29426
law 29441
subst 29429 29425 29365 29440 29442
+ 28990 29008
+ 28989 29431
= 29444 29445
spec 29437 28972 29438
spec 29446 29410 29447
subst 29424 29426 29366 29443 29448
refl 29420
law 29450
subst 29423 29419 29366 29449 29451
+ 28990 8
+ 5 29431
= 29453 29454
spec 29437 1 29438
spec 29455 29411 29456
subst 29418 29420 29367 29452 29457
+ 28974 29097
+ 28973 29459
+ 29360 29100
+ 28990 29461
= 29462 29431
= 29461 1
+ 23165 112
+ 28972 29465
+ 1 29466
+ 23360 29467
+ 4225 127
+ 28989 29469
+ 5 29470
+ 23361 29471
= 29472 1
+ 23360 29466
+ 1 29474
+ 23361 29470
+ 5 29476
= 29477 8
= 29476 1
+ 23360 29465
+ 28972 29480
+ 23361 29469
+ 28989 29482
= 29483 29008
+ 23361 29015
+ 4225 29024
= 29485 29486
* 112 426
+ 29488 8
+ 29488 1
+ 5 29490
= 29489 29491
all 29492
spec 34 23360 6086
spec 29493 23165 29494
spec 29487 112 29495
refl 29481
law 29497
subst 29484 29480 29410 29496 29498
+ 23361 29008
+ 28989 29024
= 29500 29501
spec 29493 28972 29494
spec 29502 29465 29503
subst 29479 29481 29411 29499 29504
refl 29475
law 29506
subst 29478 29474 29411 29505 29507
+ 23361 8
+ 5 29024
= 29509 29510
spec 29493 1 29494
spec 29511 29466 29512
subst 29473 29475 29412 29508 29513
+ 112 29097
+ 23360 29515
+ 127 29100
+ 23361 29517
= 29518 29024
= 29517 1
+ 112 29096
+ 1 29521
+ 127 29099
+ 5 29523
= 29524 8
= 29523 1
+ 112 23165
+ 28972 29527
+ 127 4225
+ 28989 29529
= 29530 29008
spec 13274 23165 13275
refl 29528
law 29533
subst 29531 29527 29465 29532 29534
+ 127 29008
+ 28989 128
= 29536 29537
spec 13284 28972 13285
spec 29538 23165 29539
subst 29526 29528 29466 29535 29540
refl 29522
law 29542
subst 29525 29521 29466 29541 29543
spec 13250 29096 13286
subst 29520 29522 29467 29544 29545
refl 29516
law 29547
subst 29519 29515 29467 29546 29548
+ 29360 1
+ 23361 128
= 29550 29551
+ 29488 5
+ 29553 1
= 29554 29489
all 29555
spec 23 23360 6086
spec 29556 112 29557
spec 29552 29097 29558
subst 29464 29516 29468 29549 29559
subst 29464 29468 29412 29514 29560
refl 29460
law 29562
subst 29463 29459 29412 29561 29563
+ 29361 1
+ 28990 29550
= 29565 29566
spec 29033 28974 29034
spec 29567 29097 29568
subst 29409 29460 29413 29564 29569
subst 29409 29413 29367 29458 29570
refl 29405
law 29572
subst 29408 29404 29367 29571 29573
+ 29362 1
+ 17 29565
= 29575 29576
spec 13351 28975 13352
spec 29577 29097 29578
subst 29364 29405 29368 29574 29579
subst 29364 29368 28979 29403 29580
+ 28976 28718
+ 29362 28963
= 29583 29575
= 28963 1
* 29090 1
* 29093 5
= 29587 1
* 29089 1
+ 55 29589
* 29092 5
+ 357 29591
= 29592 1
+ 1 29589
+ 5 29591
= 29595 8
= 29591 1
* 28971 1
+ 29598 29298
* 28988 5
+ 29600 25021
= 29601 1
+ 28972 29298
+ 28989 25021
= 29604 29008
spec 24300 1 24301
refl 29603
law 29607
subst 29605 29298 23165 29606 29608
+ 1 25021
= 29601 29610
= 29600 1
* 127 23165
* 240 4225
= 29614 1
* 23108 240
* 23360 1
* 5 29298
= 29617 29618
spec 86 1 6086
spec 85 127 29620
spec 29619 240 29621
* 22128 240
* 24317 568
= 29624 23218
= 29298 23165
spec 66 127 6086
spec 29626 1 29627
refl 29623
law 29629
subst 29625 22128 23108 29628 29630
= 1 29624
* 24317 1
* 240 59
= 29633 29634
* 25021 1
* 568 59
= 29636 29637
all 29638
spec 86 127 6086
spec 29639 1 29640
spec 29635 240 29641
subst 29632 29623 29613 29642 29630
subst 29615 29623 29616 29631 29643
subst 29615 29616 28972 29622 29644
* 127 29298
* 240 25021
= 29647 29298
refl 29646
law 29649
subst 29648 29298 23165 29606 29650
* 28988 1
* 240 24274
= 29652 29653
spec 29639 240 29640
spec 29654 1 29655
subst 29612 29646 29613 29651 29656
subst 29612 29613 28972 29645 29657
refl 29599
law 29659
subst 29611 29598 28972 29658 29660
subst 29602 29603 29096 29609 29661
* 29092 1
+ 29652 24274
= 29663 29664
* 29253 1
* 29027 1
+ 29667 59
= 29666 29668
all 29669
spec 80 28971 6086
spec 29670 240 29671
spec 29665 1 29672
subst 29597 29599 29096 29662 29673
refl 29594
law 29675
subst 29596 29589 29096 29674 29676
+ 1 29591
= 29592 29678
spec 56 1 6086
refl 29590
law 29681
subst 29679 55 1 29680 29682
subst 29593 29594 29097 29677 29683
* 29093 1
+ 55 29663
= 29685 29686
spec 29305 29089 29306
spec 29687 1 29688
subst 29588 29590 29097 29684 29689
= 28963 64
subst 29691 27886 29090 29344 28966
subst 29585 29586 29097 29690 29692
refl 29582
law 29694
subst 29584 28718 29097 29693 29695
+ 1 28963
= 28969 29697
= 28960 1
= 28960 13273
= 28959 1
= 28959 70
refl 28956
law 29703
subst 29702 27886 29090 29344 29704
subst 29701 29123 28983 29169 29705
refl 28957
law 29707
subst 29700 28956 28983 29706 29708
subst 29699 29011 28976 29045 29709
+ 28957 28718
refl 29711
law 29712
subst 29698 28957 28976 29710 29713
subst 28970 29582 29359 29696 29714
subst 28970 29359 28979 29581 29715
subst 28970 28979 28950 29358 29716
subst 28962 28718 17 28968 29717
subst 28955 28957 568 28958 29718
mp 28951 28952 29719
intro 29720
mp 28948 6086 29721
intro 29722
gen 29723
mp 28943 6086 29724
intro 29725
dne 29726
mp 28940 6086 29727
intro 29728
gen 29729
mp 332 28935 29730
intro 29731
dne 29732
mp 3514 28929 29733
intro 29734
intro 29735
intro 29736
gen 29737
gen 29738
gen 29739
gen 29740
gen 29741
mp 3524 28922 29742
intro 29743
+ 21913 17
* 3624 29745
+ 112 29746
= 29747 1
* 5 112
* 1 29749
* 1 24292
* 112 112
* 17 29752
* 1 29753
+ 17 24292
+ 5 29755
+ 29754 29756
+ 29751 29757
+ 29750 29758
+ 64 29759
* 5 29745
+ 29761 112
* 29762 238
+ 29763 17
= 1 29764
= 29764 1
+ 29754 29755
+ 29751 29767
+ 29750 29768
+ 64 29769
+ 29770 5
* 17 127
* 5 29772
* 112 127
* 5 29774
* 127 127
* 112 29776
* 5 29777
+ 112 29774
+ 29778 29779
+ 29775 29780
+ 29773 29781
+ 24290 29782
+ 29783 17
= 29784 1
+ 29769 5
+ 64 29786
+ 29782 17
+ 24290 29788
+ 24290 1
= 29789 29790
= 29788 1
+ 29768 5
+ 29750 29793
+ 29781 17
+ 29773 29795
+ 29773 1
= 29796 29797
= 29795 1
+ 29767 5
+ 29751 29800
+ 29780 17
+ 29775 29802
+ 29775 1
= 29803 29804
= 29802 1
+ 29755 5
+ 29754 29807
+ 29779 17
+ 29778 29809
+ 29778 1
= 29810 29811
= 29809 1
+ 5 24292
+ 17 29814
spec 13247 24292 13253
+ 24292 5
+ 17 29817
+ 29774 17
+ 112 29819
= 29820 113
+ 29774 1
+ 1 29774
= 29822 29823
spec 15 24292 6086
spec 29824 5 29825
refl 29818
law 29827
subst 29821 29817 29814 29826 29828
+ 29779 1
+ 112 29822
= 29830 29831
spec 13298 24292 13299
spec 29832 5 29833
subst 29813 29818 29815 29829 29834
subst 29813 29815 29756 29816 29835
refl 29808
law 29837
subst 29812 29807 29756 29836 29838
+ 29780 1
+ 29778 29830
= 29840 29841
* 240 240
* 127 29843
* 17 29844
+ 29845 5
+ 29846 1
+ 29845 8
= 29847 29848
all 29849
spec 23 29754 6086
spec 29850 29755 29851
spec 29842 5 29852
subst 29806 29808 29757 29839 29853
refl 29801
law 29855
subst 29805 29800 29757 29854 29856
+ 29781 1
+ 29775 29840
= 29858 29859
* 17 28971
+ 29861 5
+ 29862 1
+ 29861 8
= 29863 29864
all 29865
spec 23 29751 6086
spec 29866 29767 29867
spec 29860 5 29868
subst 29799 29801 29758 29857 29869
refl 29794
law 29871
subst 29798 29793 29758 29870 29872
+ 29782 1
+ 29773 29858
= 29874 29875
* 112 240
* 17 29877
+ 29878 5
+ 29879 1
+ 29878 8
= 29880 29881
all 29882
spec 23 29750 6086
spec 29883 29768 29884
spec 29876 5 29885
subst 29792 29794 29759 29873 29886
refl 29787
law 29888
subst 29791 29786 29759 29887 29889
+ 29783 1
+ 24290 29874
= 29891 29892
+ 29817 1
+ 24292 8
= 29894 29895
all 29896
spec 23 64 6086
spec 29897 29769 29898
spec 29893 5 29899
subst 29785 29787 29760 29890 29900
= 29764 42
= 29763 1
+ 29751 17
+ 64 29904
+ 51 112
* 29905 29906
+ 29775 112
+ 24290 29908
* 29909 29282
= 29910 1
+ 64 29750
+ 29912 29768
+ 24290 29773
+ 29914 1
+ 24290 29797
= 29915 29916
spec 29897 29750 29898
spec 29917 29768 29918
* 64 29906
* 29904 29906
+ 29920 29921
* 24290 29282
* 29908 29282
+ 29923 29924
= 29925 1
+ 29912 29921
+ 29914 29924
= 29928 29915
= 29924 1
+ 29751 29754
+ 29931 29755
+ 29775 29778
+ 29933 1
+ 29775 29811
= 29934 29935
spec 29866 29754 29867
spec 29936 29755 29937
* 29751 29906
* 17 29906
+ 29939 29940
* 29775 29282
* 112 29282
+ 29942 29943
= 29944 1
+ 29931 29940
+ 29933 29943
= 29947 29934
= 29943 1
+ 29136 24292
* 112 51
+ 29951 29774
= 29952 29823
spec 53 17 6086
refl 29950
law 29955
subst 29953 29136 17 29954 29956
* 112 356
+ 29951 3325
= 29958 29959
* 127 8
* 127 5
+ 29962 22128
= 29961 29963
all 29964
spec 74 17 6086
spec 29965 51 29966
spec 29960 112 29967
subst 29949 29950 29755 29957 29968
refl 29946
law 29970
subst 29948 29940 29755 29969 29971
+ 1 29943
= 29944 29973
= 29942 1
* 29751 51
* 29751 112
+ 29976 29977
* 29775 51
* 29775 127
+ 29979 29980
= 29981 1
+ 29751 29977
+ 29775 29980
= 29984 29804
= 29980 1
* 24292 112
* 1 29987
* 29774 127
* 5 29989
= 29990 59
* 29774 1
* 112 22128
= 29992 29993
* 29962 1
* 127 59
= 29995 29996
all 29997
spec 86 17 6086
spec 29998 112 29999
spec 29994 112 30000
refl 29988
law 30002
subst 29991 29987 29753 30001 30003
* 29775 1
* 5 29992
= 30005 30006
spec 85 24292 29620
spec 30007 112 30008
subst 29986 29988 29754 30004 30009
refl 29983
law 30011
subst 29985 29977 29754 30010 30012
+ 1 29980
= 29981 30014
spec 53 29751 6086
refl 29978
law 30017
subst 30015 29976 29751 30016 30018
subst 29982 29983 29931 30013 30019
* 29775 356
+ 29979 30005
= 30021 30022
* 29861 8
* 29861 5
* 29861 1
+ 30025 30026
= 30024 30027
all 30028
spec 74 29751 6086
spec 30029 51 30030
spec 30023 112 30031
subst 29975 29978 29931 30020 30032
refl 29941
law 30034
subst 29974 29939 29931 30033 30035
subst 29945 29946 29932 29972 30036
* 29908 1
+ 30005 3325
= 30038 30039
* 29862 1
+ 30026 59
= 30041 30042
all 30043
spec 80 29751 6086
spec 30044 17 30045
spec 30040 29906 30046
subst 29930 29941 29932 30037 30047
subst 29930 29932 29768 29938 30048
refl 29927
law 30050
subst 29929 29921 29768 30049 30051
+ 1 29924
= 29925 30053
= 29923 1
* 64 51
* 64 112
+ 30056 30057
* 24290 51
* 24290 127
+ 30059 30060
= 30061 1
+ 64 30057
+ 24290 30060
= 30064 29790
* 24290 1
* 5 70
= 30066 30067
spec 85 5 29620
spec 30068 112 30069
refl 30063
law 30071
subst 30065 30057 29750 30070 30072
+ 1 30060
= 30061 30074
spec 53 64 6086
refl 30058
law 30077
subst 30075 30056 64 30076 30078
subst 30062 30063 29912 30073 30079
* 24290 356
+ 30059 30066
= 30081 30082
* 24292 8
* 24292 5
+ 30085 24352
= 30084 30086
all 30087
spec 74 64 6086
spec 30088 51 30089
spec 30083 112 30090
subst 30055 30058 29912 30080 30091
refl 29922
law 30093
subst 30054 29920 29912 30092 30094
subst 29926 29927 29913 30052 30095
* 29909 1
+ 30066 30038
= 30097 30098
* 29817 1
+ 24352 59
= 30100 30101
all 30102
spec 80 64 6086
spec 30103 29904 30104
spec 30099 29906 30105
subst 29911 29922 29913 30096 30106
subst 29911 29913 29770 29919 30107
* 29905 261
* 29909 238
= 30110 30097
= 238 1
+ 112 51
spec 13274 51 13275
= 1 29313
= 29313 1
+ 112 0
s 30117
= 29320 193
add0 112
law 30120
refl 30118
law 30122
subst 30119 30117 112 30121 30123
addS 112 0
law 30125
subst 30116 30118 261 30124 30126
refl 30113
law 30128
subst 30115 30113 261 30127 30129
subst 30112 30113 29906 30114 30130
refl 30109
law 30132
subst 30111 261 29906 30131 30133
* 1 238
= 29763 30135
= 29762 1
+ 64 29751
+ 30138 17
+ 24290 29775
+ 30140 1
+ 24290 29804
= 30141 30142
spec 29897 29751 29898
spec 30143 17 30144
= 29762 13360
= 29761 1
* 1 29814
* 5 25
+ 24290 59
= 30149 30150
spec 73 5 29187
spec 30151 24292 30152
= 29761 59
= 29745 1
= 29745 42
= 22128 23108
spec 66 112 6086
spec 30157 17 30158
refl 3493
law 30160
subst 30156 811 24292 30159 30161
subst 30155 29817 29814 29826 30162
refl 3496
law 30164
subst 30154 3493 29814 30163 30165
subst 30147 30148 30138 30153 30166
refl 3497
law 30168
subst 30146 3496 30138 30167 30169
subst 30137 30139 29905 30145 30170
refl 3498
law 30172
subst 30136 3497 29905 30171 30173
subst 29903 30109 29907 30134 30174
subst 29903 29907 29770 30108 30175
refl 3499
law 30177
subst 29902 3498 29770 30176 30178
subst 29766 29771 29760 29901 30179
subst 29765 3499 29760 30180 30178
+ 29754 29814
+ 29751 30182
+ 29750 30183
+ 64 30184
+ 17 30185
+ 17 29774
+ 29778 30187
+ 29775 30188
+ 29773 30189
+ 24290 30190
+ 112 30191
= 30192 1
+ 17 30184
+ 64 30194
+ 112 30190
+ 24290 30196
= 30197 29790
= 30196 1
+ 17 30183
+ 29750 30200
+ 112 30189
+ 29773 30202
= 30203 29797
= 30202 1
+ 17 30182
+ 29751 30206
+ 112 30188
+ 29775 30208
= 30209 29804
= 30208 1
+ 29754 29815
+ 112 30187
+ 29778 30213
= 30214 29811
refl 30212
law 30216
subst 30215 29815 29756 29816 30217
+ 112 29811
+ 29778 113
= 30219 30220
spec 13251 29754 13252
spec 30221 29814 30222
subst 30211 30212 29757 30218 30223
refl 30207
law 30225
subst 30210 30206 29757 30224 30226
+ 112 29804
+ 29775 113
= 30228 30229
spec 13251 29751 13252
spec 30230 30182 30231
subst 30205 30207 29758 30227 30232
refl 30201
law 30234
subst 30204 30200 29758 30233 30235
+ 112 29797
+ 29773 113
= 30237 30238
spec 13251 29750 13252
spec 30239 30183 30240
subst 30199 30201 29759 30236 30241
refl 30195
law 30243
subst 30198 30194 29759 30242 30244
+ 112 29790
+ 24290 113
= 30246 30247
spec 13251 64 13252
spec 30248 30184 30249
subst 30193 30195 29760 30245 30250
= 29747 113
= 29746 1
+ 1 4318
+ 51 30254
* 30255 29814
* 5 127
+ 5 30257
+ 51 30258
* 30259 30187
= 30260 1
+ 29750 29931
+ 64 30262
+ 29814 30263
+ 29773 29933
+ 24290 30265
+ 30187 30266
= 30267 1
+ 29754 24292
+ 29751 30269
+ 29750 30270
+ 64 30271
+ 5 30272
+ 29778 29774
+ 29775 30274
+ 29773 30275
+ 24290 30276
+ 17 30277
= 30278 1
+ 5 30271
+ 64 30280
+ 17 30276
+ 24290 30282
= 30283 29790
= 30282 1
+ 5 30270
+ 29750 30286
+ 17 30275
+ 29773 30288
= 30289 29797
= 30288 1
+ 5 30269
+ 29751 30292
+ 17 30274
+ 29775 30294
= 30295 29804
+ 17 29811
+ 29778 25
= 30297 30298
spec 13326 29754 13327
spec 30299 24292 30300
refl 30293
law 30302
subst 30296 30292 30182 30301 30303
+ 17 29804
+ 29775 25
= 30305 30306
spec 13326 29751 13327
spec 30307 30269 30308
subst 30291 30293 30183 30304 30309
refl 30287
law 30311
subst 30290 30286 30183 30310 30312
+ 17 29797
+ 29773 25
= 30314 30315
spec 13326 29750 13327
spec 30316 30270 30317
subst 30285 30287 30184 30313 30318
refl 30281
law 30320
subst 30284 30280 30184 30319 30321
+ 17 29790
+ 24290 25
= 30323 30324
spec 13326 64 13327
spec 30325 30271 30326
subst 30279 30281 30185 30322 30327
+ 24292 30263
+ 5 30329
+ 29774 30266
+ 17 30331
= 30332 25
= 30331 1
+ 24292 30262
+ 64 30335
+ 29774 30265
+ 24290 30337
= 30338 29790
= 30337 1
+ 24292 29931
+ 29750 30341
+ 29774 29933
+ 29773 30343
= 30344 29797
= 30343 1
+ 24292 29754
+ 29751 30347
+ 29774 29778
+ 29775 30349
= 30350 29804
spec 29824 29754 29825
refl 30348
law 30353
subst 30351 30347 30269 30352 30354
+ 29774 29804
+ 29775 29822
= 30356 30357
+ 28971 8
+ 28971 1
+ 5 30360
= 30359 30361
all 30362
spec 34 24292 6086
spec 30363 29751 30364
spec 30358 29754 30365
subst 30346 30348 30270 30355 30366
refl 30342
law 30368
subst 30345 30341 30270 30367 30369
+ 29774 29797
+ 29773 29822
= 30371 30372
spec 30363 29750 30364
spec 30373 29931 30374
subst 30340 30342 30271 30370 30375
refl 30336
law 30377
subst 30339 30335 30271 30376 30378
+ 29774 29790
+ 24290 29822
= 30380 30381
spec 30363 64 30364
spec 30382 30262 30383
subst 30334 30336 30272 30379 30384
refl 30330
law 30386
subst 30333 30329 30272 30385 30387
+ 30187 1
+ 17 29822
= 30389 30390
spec 13351 24292 13352
spec 30391 30263 30392
subst 30268 30330 30273 30388 30393
subst 30268 30273 30185 30328 30394
* 51 29814
* 30254 29814
+ 30396 30397
* 51 30187
* 30258 30187
+ 30399 30400
= 30401 1
+ 29814 30397
+ 30187 30400
= 30404 30389
= 30400 1
+ 29750 29754
+ 30138 30407
+ 29773 29778
+ 30140 30409
= 30410 1
+ 29751 30407
+ 64 30412
+ 29775 30409
+ 24290 30414
= 30415 29790
+ 29775 29797
+ 29773 29804
= 30417 30418
+ 29861 1
+ 5 30420
= 29864 30421
all 30422
spec 34 29751 6086
spec 30423 29750 30424
spec 30419 29754 30425
refl 30413
law 30427
subst 30416 30412 30262 30426 30428
spec 30143 30407 30144
subst 30411 30413 30263 30429 30430
* 4318 29814
+ 30148 30432
* 5 30187
* 30257 30187
+ 30434 30435
= 30436 1
+ 30138 30432
+ 30140 30435
= 30439 30141
= 30435 1
* 4318 5
* 4318 24292
+ 30442 30443
* 30257 17
* 30257 29774
+ 30445 30446
= 30447 1
+ 29750 30443
+ 29773 30446
= 30450 29797
= 30446 1
* 112 24292
* 1 30453
* 127 29774
* 5 30455
= 30456 59
= 30455 1
* 811 112
* 21913 127
= 30460 23108
refl 30459
law 30462
subst 30461 811 24292 30159 30463
= 1 30460
* 127 3325
= 22516 30466
all 29635
spec 86 112 6086
spec 30468 17 30469
spec 30467 112 30470
subst 30465 30459 30453 30471 30463
subst 30458 30459 29987 30464 30472
subst 30458 29987 29753 30001 30473
refl 30454
law 30475
subst 30457 30453 29753 30474 30476
* 30257 1
* 5 22128
= 30478 30479
spec 85 112 29620
spec 30480 24292 30481
subst 30452 30454 29754 30477 30482
refl 30449
law 30484
subst 30451 30443 29754 30483 30485
+ 1 30446
= 30447 30487
= 30445 1
* 1 148
* 5 146
= 30491 59
spec 30157 5 30158
refl 30490
law 30494
subst 30492 148 29749 30493 30495
spec 30480 5 30481
subst 30489 30490 29750 30496 30497
refl 30444
law 30499
subst 30488 30442 29750 30498 30500
subst 30448 30449 30407 30486 30501
* 30257 25
+ 30445 30478
= 30503 30504
* 24285 8
* 24285 5
* 24285 1
+ 30507 30508
= 30506 30509
all 30510
spec 74 4318 6086
spec 30511 5 30512
spec 30505 24292 30513
subst 30441 30444 30407 30502 30514
refl 30438
law 30516
subst 30440 30432 30407 30515 30517
+ 1 30435
= 30436 30519
refl 30433
law 30521
subst 30520 30148 30138 30153 30522
subst 30437 30438 30408 30518 30523
* 30258 1
+ 59 30478
= 30525 30526
spec 79 4318 29213
spec 30527 29814 30528
subst 30406 30433 30408 30524 30529
subst 30406 30408 30263 30431 30530
refl 30403
law 30532
subst 30405 30397 30263 30531 30533
+ 1 30400
= 30401 30535
= 30399 1
* 51 24292
+ 357 30538
* 51 29774
+ 23584 30540
= 30541 1
+ 5 30538
+ 17 30540
= 30544 25
spec 56 24292 6086
refl 30543
law 30547
subst 30545 30538 24292 30546 30548
+ 1 30540
= 30541 30550
spec 56 5 6086
refl 30539
law 30553
subst 30551 357 5 30552 30554
subst 30542 30543 29814 30549 30555
* 51 25
+ 23584 55
= 30557 30558
* 51 8
+ 357 55
= 30560 30561
all 30562
spec 74 51 6086
spec 30563 5 30564
spec 30559 24292 30565
subst 30537 30539 29814 30556 30566
refl 30398
law 30568
subst 30536 30396 29814 30567 30569
subst 30402 30403 30264 30534 30570
* 30259 1
+ 55 30525
= 30572 30573
spec 29305 30254 29306
spec 30574 29814 30575
subst 30261 30398 30264 30571 30576
subst 30261 30264 30185 30395 30577
* 30255 3493
* 30259 29745
= 30580 30572
refl 30579
law 30582
subst 30581 3493 29814 30163 30583
* 1 29745
= 29746 30585
= 3624 1
+ 30254 51
+ 30258 51
= 30589 1
+ 51 4318
+ 1 30591
+ 5 356
+ 51 8
= 30593 30594
spec 34 1 6086
spec 33 51 30596
spec 30595 4318 30597
+ 4318 51
+ 1 30599
+ 30257 51
+ 5 30601
= 30602 8
+ 30257 1
+ 1 30257
= 30604 30605
spec 15 4318 6086
spec 30606 51 30607
refl 30600
law 30609
subst 30603 30599 30591 30608 30610
+ 30258 1
+ 5 30604
= 30612 30613
spec 22 4318 29083
spec 30614 51 30615
subst 30590 30600 30592 30611 30616
subst 30590 30592 30255 30598 30617
s 30254
= 1 30589
+ 30254 0
s 30621
+ 30258 0
s 30623
= 30624 193
add0 30254
law 30626
refl 30622
law 30628
subst 30625 30621 30254 30627 30629
addS 30254 0
law 30631
subst 30590 30622 30619 30630 30632
refl 30588
law 30634
subst 30620 30588 30619 30633 30635
= 3624 193
= 246 1
* 29906 1
* 29282 5
= 30640 1
+ 55 3325
+ 357 29962
= 30643 1
+ 1 3325
+ 5 29962
= 30646 8
spec 30157 1 30158
refl 30645
law 30649
subst 30647 3325 4318 30648 30650
+ 1 29962
= 30643 30652
refl 30642
law 30654
subst 30653 55 1 29680 30655
subst 30644 30645 30254 30651 30656
* 29282 1
+ 55 22128
= 30658 30659
spec 29305 112 29306
spec 30660 1 30661
subst 30641 30642 30254 30657 30662
= 246 64
refl 266
law 30665
subst 30664 261 29906 30131 30666
subst 30638 30639 30254 30663 30667
refl 3492
law 30669
subst 30637 266 30254 30668 30670
subst 30587 30619 30588 30636 30671
subst 30587 30588 30255 30618 30672
refl 3494
law 30674
subst 30586 3492 30255 30673 30675
subst 30253 30579 30256 30584 30676
subst 30253 30256 30185 30578 30677
refl 3495
law 30679
subst 30252 3494 30185 30678 30680
subst 29748 30186 29760 30251 30681
subst 29748 29760 3499 30181 30682
gen 30683
gen 30684
gen 30685
gen 30686
mp 3504 29744 30687
intro 30688
imp 3473 28500
all 30690
imp 30691 89
all 30692
imp 30693 89
imp 204 30694
all 30695
spec 30695 1 6086
spec 92 1 6086
mp 92 30697 30698
intro 30699
imp 278 28500
all 30701
imp 30702 89
all 30703
imp 30704 89
imp 234 30705
imp 30695 30706
all 30707
imp 388 3482
all 30709
imp 30710 89
all 30711
imp 30712 89
imp 97 30713
ind 30695
* 6 112
s 30716
* 30717 1
* 294 0
s 30719
= 30718 30720
imp 30721 89
all 30722
imp 30723 89
imp 388 30724
all 30725
spec 30711 0 6086
spec 181 1 6086
imp 97 186
imp 3288 30729
imp 108 23695
imp 4049 30731
all 30732
spec 125 193 6086
spec 30733 0 30734
spec 30730 1 30735
mp 388 30736 6086
spec 97 1 6086
mp 97 30737 30738
mp 180 30728 30739
intro 30740
dne 30741
intro 30742
gen 30743
mp 30726 30727 30744
intro 30745
intro 30746
mp 30714 30715 30747
spec 28437 5 28438
mp 102 30749 28440
mp 234 30750 6086
mp 204 6086 30751
= 7 238
imp 30753 89
all 30754
imp 30755 89
* 27921 17
s 30757
= 28510 30758
imp 30759 89
all 30760
imp 30761 89
imp 30756 30762
all 30763
imp 30764 89
all 30765
imp 30766 89
* 3434 5
= 30768 28719
imp 30769 89
all 30770
imp 30771 89
imp 30772 89
all 30773
= 113 112
imp 30775 89
all 30776
imp 30777 89
* 3548 5
= 30779 28731
imp 30780 89
all 30781
imp 30782 89
imp 30783 89
all 30784
imp 30785 89
imp 28491 30786
imp 28666 30787
imp 27919 30788
imp 27912 30789
imp 27467 27969
imp 3316 30791
all 30792
* 3643 5
s 28757
= 30794 30795
imp 30796 89
all 30797
imp 30798 89
imp 30799 89
all 30800
imp 30801 89
imp 234 30802
imp 28050 30803
imp 30793 30804
imp 27965 30805
all 30806
= 356 426
imp 30808 89
all 30809
imp 30810 89
= 59 411
imp 30812 89
all 30813
imp 30814 89
imp 3418 30815
imp 3316 30816
all 30817
* 3675 5
* 27183 1
s 30820
= 30819 30821
imp 30822 89
all 30823
imp 30824 89
imp 30825 89
all 30826
imp 30827 89
imp 234 30828
imp 3429 30829
imp 30818 30830
imp 30811 30831
all 30832
all 30833
spec 3450 112 6086
spec 30834 17 30835
spec 30807 17 30836
spec 30790 5 30837
mp 3414 30838 6086
mp 3425 30839 6086
spec 92 17 6086
mp 30778 30840 30841
mp 3696 30842 6086
* 28862 17
s 30844
= 28890 30845
imp 30846 89
all 30847
imp 30848 89
imp 1241 30849
all 30850
imp 30851 89
all 30852
imp 30853 89
* 28190 1
* 28221 17
s 30856
= 30855 30857
imp 30858 89
all 30859
imp 30860 89
imp 18174 30861
all 30862
imp 30863 89
all 30864
imp 30865 89
* 127 30845
+ 30867 17
* 28862 30868
s 30869
= 28890 30870
imp 30871 89
all 30872
imp 30873 89
imp 1241 30874
all 30875
* 17 28719
+ 30877 1
spec 30864 30878 6086
* 3675 1
= 30880 5
imp 30881 89
all 30882
imp 30883 89
s 28963
* 28564 30885
* 112 30885
+ 30887 5
* 27921 30888
s 30889
= 1 30870
* 28862 1
s 30892
* 127 30893
+ 30894 1
* 28862 30895
s 30896
* 28864 30893
= 30897 30898
* 28221 1
s 30900
* 5 30901
+ 30902 1
* 28221 30903
s 30904
* 28221 5
s 30906
* 30907 30901
= 30905 30908
all 30909
spec 3461 27921 6086
spec 30910 112 30911
spec 30899 5 30912
refl 30890
law 30914
subst 30891 30890 30886 30913 30915
imp 20934 89
* 28864 30845
= 28890 30918
imp 30919 89
all 30920
imp 30921 89
* 28221 240
s 30923
= 30880 30924
imp 30925 89
all 30926
imp 30927 89
* 30924 5
= 30880 30929
imp 30930 89
all 30931
imp 30932 89
imp 30928 30933
= 28814 17
imp 30935 89
all 30936
imp 30937 89
= 28814 69
imp 30939 89
all 30940
imp 30941 89
imp 30938 30942
all 30943
* 193 568
s 30945
spec 3336 30946 6086
spec 30944 28564 30947
spec 30934 30885 30948
= 7 240
imp 30950 89
all 30951
imp 30952 89
= 30855 30924
imp 30954 89
all 30955
imp 30956 89
imp 4553 30957
spec 30958 1 6086
spec 210 1 6086
spec 209 127 30960
spec 3339 1 6086
spec 3338 127 30962
mp 1241 30963 6086
mp 24122 30961 30964
mp 30917 30965 6086
mp 30953 30959 30966
mp 28894 30949 30967
mp 30922 6086 30968
intro 30969
* 28221 112
s 30971
* 30924 30972
= 30855 30973
imp 30974 89
all 30975
imp 30976 89
subst 6098 1 127 6086 6578
* 569 411
s 30979
* 30980 1
= 30981 5
imp 30982 89
all 30983
imp 30984 89
* 30885 28564
= 1 30918
* 28864 1
* 1 28864
= 30988 30989
spec 66 28564 6086
spec 30990 30885 30991
refl 30886
law 30993
subst 30987 30886 30986 30992 30994
* 27153 1
= 30996 30845
imp 30997 89
all 30998
imp 30999 89
= 30981 30972
imp 31001 89
all 31002
imp 31003 89
* 30972 5
= 30981 31005
imp 31006 89
all 31007
imp 31008 89
imp 31004 31009
* 1723 389
s 31011
* 31012 1
= 31013 17
imp 31014 89
all 31015
imp 31016 89
= 31013 69
imp 31018 89
all 31019
imp 31020 89
imp 31017 31021
all 31022
spec 3336 27124 6086
spec 31023 30885 31024
spec 31010 28564 31025
* 27124 17
= 31027 30885
spec 30998 17 6086
mp 31028 31029 6086
intro 31030
mp 31000 31026 31031
subst 30985 30986 30886 30995 31032
subst 30977 127 1 30978 31033
mp 30922 6086 31034
intro 31035
mp 30917 30970 31036
intro 31037
dne 31038
subst 30884 30886 30890 30916 31039
intro 31040
gen 31041
mp 30876 30879 31042
intro 31043
mp 30866 6086 31044
intro 31045
gen 31046
mp 30771 6086 31047
intro 31048
dne 31049
mp 30854 6086 31050
intro 31051
gen 31052
mp 30774 30843 31053
intro 31054
dne 31055
mp 30767 6086 31056
intro 31057
gen 31058
mp 30693 30752 31059
intro 31060
dne 31061
intro 31062
intro 31063
gen 31064
mp 30708 30748 31065
mp 30696 30700 31066
intro 31067
intro 31068
gen 31069
gen 31070
mp 3491 30689 31071
intro 31072
s 148
* 17 31074
+ 31075 5
* 112 31076
s 31077
= 31078 1
* 17 17
* 5 31080
* 1 31081
* 1 17
+ 31083 24290
+ 31082 31084
+ 51 31085
s 811
* 31087 31074
= 1 31088
= 31088 1
+ 51 24290
+ 51 31083
* 31091 31092
+ 51 24292
+ 51 29749
* 31094 31095
= 31096 1
+ 31082 24290
+ 31092 31098
* 5 29753
+ 31100 24292
+ 31095 31101
= 31102 1
+ 31083 31098
+ 51 31104
+ 29749 31101
+ 51 31106
= 31107 356
+ 31100 1
+ 29749 31109
+ 29749 1
+ 31100 31111
= 31110 31112
+ 29772 8
+ 29772 1
+ 5 31115
= 31114 31116
all 31117
spec 34 31083 6086
spec 31118 31082 31119
spec 31113 24290 31120
refl 31105
law 31122
subst 31108 31104 31085 31121 31123
+ 31095 1
+ 51 31111
= 31125 31126
+ 29301 1
= 31128 30594
all 31129
spec 23 51 6086
spec 31130 31083 31131
spec 31127 31098 31132
subst 31103 31105 31086 31124 31133
* 51 31092
* 24290 31092
+ 31135 31136
* 51 31095
* 24292 31095
+ 31138 31139
= 31140 1
+ 31092 31136
+ 31095 31139
= 31143 31125
= 31139 1
+ 24290 31082
+ 24292 1
+ 1 24292
= 31147 31148
spec 15 24290 6086
spec 31149 31082 31150
* 24290 31083
+ 30059 31152
* 24292 51
* 24292 29749
+ 31154 31155
= 31156 1
+ 24290 31152
+ 24292 31155
= 31159 31147
= 31155 1
* 1 31080
* 5 31162
* 5 29752
* 17 31164
= 31165 1
* 64 31080
spec 30068 31080 30069
* 59 31080
* 69 29752
* 1 29752
= 31170 31171
= 70 31083
spec 66 5 6086
spec 31173 1 31174
refl 31169
law 31176
subst 31172 59 64 31175 31177
= 1 31170
spec 24313 1 24314
spec 84 31080 31180
subst 31179 31169 31163 31181 31177
subst 31166 31169 31167 31178 31182
subst 31166 31167 31082 31168 31183
* 17 31083
* 5 31185
* 112 29749
* 17 31187
= 31188 70
= 31187 1
* 31083 17
* 29749 1
* 5 3325
= 31192 31193
spec 85 17 29620
spec 31194 17 31195
* 70 17
* 148 112
= 31198 4318
spec 24343 1 24344
refl 31197
law 31201
subst 31199 70 31083 31200 31202
= 1 31198
spec 29998 1 29999
spec 24312 17 31205
subst 31204 31197 31185 31206 31202
subst 31190 31197 31191 31203 31207
subst 31190 31191 31162 31196 31208
refl 31186
law 31210
subst 31189 31185 31162 31209 31211
spec 24354 31083 24355
subst 31161 31186 31163 31212 31213
subst 31161 31163 31082 31184 31214
refl 31158
law 31216
subst 31160 31152 31082 31215 31217
+ 1 31155
= 31156 31219
spec 53 24290 6086
refl 31153
law 31222
subst 31220 30059 24290 31221 31223
subst 31157 31158 31146 31218 31224
* 24292 356
+ 31154 24352
= 31226 31227
* 29774 8
* 29774 5
+ 31230 29992
= 31229 31231
all 31232
spec 74 24290 6086
spec 31233 51 31234
spec 31228 31083 31235
subst 31145 31153 31146 31225 31236
subst 31145 31146 31098 31151 31237
refl 31142
law 31239
subst 31144 31136 31098 31238 31240
+ 1 31139
= 31140 31242
= 31138 1
* 51 51
* 51 31083
+ 31245 31246
* 51 29749
+ 31245 31248
= 31249 1
+ 51 31246
+ 51 31248
= 31252 356
spec 56 31083 6086
refl 31251
law 31255
subst 31253 31246 31083 31254 31256
+ 1 31248
= 31249 31258
spec 56 51 6086
refl 31247
law 31261
subst 31259 31245 51 31260 31262
subst 31250 31251 31092 31257 31263
* 51 356
+ 31245 55
= 31265 31266
spec 30563 51 30564
spec 31267 31083 31268
subst 31244 31247 31092 31264 31269
refl 31137
law 31271
subst 31243 31135 31092 31270 31272
subst 31141 31142 31099 31241 31273
* 31094 1
+ 55 24352
= 31275 31276
spec 29305 24290 29306
spec 31277 31092 31278
subst 31097 31137 31099 31274 31279
subst 31097 31099 31086 31134 31280
* 31091 3452
* 31094 31074
= 31283 31275
= 31074 1
+ 31083 51
+ 1 29749
= 31111 31287
spec 15 31083 6086
spec 31288 51 31289
s 31083
+ 29749 51
= 1 31292
= 31292 1
+ 31083 0
s 31295
+ 29749 0
s 31297
= 31298 193
add0 31083
law 31300
refl 31296
law 31302
subst 31299 31295 31083 31301 31303
addS 31083 0
law 31305
subst 31294 31296 31291 31304 31306
refl 31286
law 31308
subst 31293 31286 31291 31307 31309
= 31074 193
refl 3452
law 31312
subst 31311 70 31083 31200 31313
subst 31285 31291 31286 31310 31314
subst 31285 31286 31092 31290 31315
refl 31282
law 31317
subst 31284 3452 31092 31316 31318
* 1 31074
= 31088 31320
= 31087 1
+ 24290 51
spec 31149 51 31150
s 24290
+ 24292 51
= 1 31326
= 31326 1
+ 24290 0
s 31329
+ 24292 0
s 31331
= 31332 193
add0 24290
law 31334
refl 31330
law 31336
subst 31333 31329 24290 31335 31337
addS 24290 0
law 31339
subst 31328 31330 31325 31338 31340
refl 31323
law 31342
subst 31327 31323 31325 31341 31343
= 31087 193
refl 3457
law 31346
subst 31345 69 24290 24345 31347
subst 31322 31325 31323 31344 31348
subst 31322 31323 31091 31324 31349
refl 3458
law 31351
subst 31321 3457 31091 31350 31352
subst 31090 31282 31093 31319 31353
subst 31090 31093 31086 31281 31354
subst 31089 3458 31086 31355 31352
+ 31085 51
+ 29749 24292
+ 31100 31358
+ 31359 51
= 31360 1
+ 51 31084
+ 31082 31362
+ 31100 356
+ 51 31109
= 31364 31365
* 17 29777
+ 31367 8
+ 31367 1
+ 5 31369
= 31368 31370
all 31371
spec 34 31082 6086
spec 31372 51 31373
spec 31366 31084 31374
+ 31084 51
+ 31082 31376
+ 31358 51
+ 31100 31378
= 31379 31109
= 31378 1
+ 31083 31091
+ 29749 356
= 31383 31126
spec 31118 51 31119
spec 31384 24290 31385
+ 31083 31323
+ 29749 31326
= 31388 31111
refl 31387
law 31390
subst 31389 31323 31091 31324 31391
+ 31358 1
+ 29749 31147
= 31393 31394
+ 29772 5
+ 31396 1
= 31397 31114
all 31398
spec 23 31083 6086
spec 31399 24290 31400
spec 31395 51 31401
subst 31381 31387 31382 31392 31402
subst 31381 31382 31362 31386 31403
refl 31377
law 31405
subst 31380 31376 31362 31404 31406
+ 31359 1
+ 31100 31393
= 31408 31409
+ 31367 5
+ 31411 1
= 31412 31368
all 31413
spec 23 31082 6086
spec 31414 31084 31415
spec 31410 51 31416
subst 31361 31377 31363 31407 31417
subst 31361 31363 31086 31375 31418
s 31085
= 1 31360
+ 31085 0
s 31422
+ 31359 0
s 31424
= 31425 193
add0 31085
law 31427
refl 31423
law 31429
subst 31426 31422 31085 31428 31430
addS 31085 0
law 31432
subst 31361 31423 31420 31431 31433
refl 31357
law 31435
subst 31421 31357 31420 31434 31436
= 31078 193
= 31077 1
* 1 24290
+ 31440 5
+ 1 31441
* 17 31442
* 5 24292
+ 31444 17
+ 5 31445
* 112 31446
= 31447 1
* 17 31441
+ 70 31449
* 112 31445
+ 148 31451
= 31452 1
+ 31083 31449
+ 29749 31451
= 31455 31111
= 31451 1
* 17 31440
+ 31458 69
* 112 31444
+ 31460 811
= 31461 1
+ 31082 69
+ 31100 811
= 31464 31109
refl 31463
law 31466
subst 31465 69 24290 24345 31467
+ 1 811
= 31461 31469
= 31460 1
* 17 24290
* 1 31472
* 5 30453
= 31474 59
= 30453 1
* 24290 17
spec 24354 17 24355
* 69 17
= 30459 4318
refl 31479
law 31481
subst 31480 69 24290 24345 31482
= 1 30459
* 811 1
* 112 70
= 31485 31486
spec 29998 5 29999
spec 31487 17 31488
subst 31484 31479 31472 31489 31482
subst 31476 31479 31477 31483 31490
subst 31476 31477 31081 31478 31491
refl 31473
law 31493
subst 31475 31472 31081 31492 31494
* 31083 24290
spec 31194 24290 31195
* 70 24290
* 148 24292
= 31499 29751
refl 31498
law 31501
subst 31500 70 31083 31200 31502
= 1 31499
spec 24312 24290 31205
subst 31504 31498 31458 31505 31502
subst 31471 31498 31496 31503 31506
subst 31471 31496 31473 31497 31507
subst 31471 31473 31082 31495 31508
refl 31459
law 31510
subst 31470 31458 31082 31509 31511
subst 31462 31463 31098 31468 31512
+ 31444 1
* 112 31514
+ 31460 3325
= 31515 31516
spec 29965 31440 29966
spec 31517 5 31518
subst 31457 31459 31098 31513 31519
refl 31454
law 31521
subst 31456 31449 31098 31520 31522
+ 1 31451
= 31452 31524
refl 31450
law 31526
subst 31525 70 31083 31200 31527
subst 31453 31454 31104 31523 31528
spec 29965 1 29966
spec 29149 31441 31530
subst 31448 31450 31104 31529 31531
subst 31448 31104 31085 31121 31532
= 31077 3325
= 31076 1
+ 31441 1
+ 31445 5
= 31537 1
+ 31440 13
+ 31444 8
+ 5 31514
= 31540 31541
* 17 29774
+ 31543 8
+ 31543 1
+ 5 31545
= 31544 31546
all 31547
spec 34 31440 6086
spec 31548 1 31549
spec 31542 5 31550
+ 31440 8
+ 31444 18
= 31553 31514
refl 31552
law 31555
subst 31554 8 13 13309 31556
+ 31445 1
+ 31444 25
= 31558 31559
+ 31543 5
+ 31561 1
= 31562 31544
all 31563
spec 23 31440 6086
spec 31564 5 31565
spec 31560 1 31566
subst 31538 31552 31539 31557 31567
subst 31538 31539 31442 31551 31568
= 31076 13
= 31075 1
* 5 31092
* 17 31095
= 31573 1
+ 5 31440
spec 13307 31440 13308
* 5 31083
+ 29133 31577
* 17 29749
+ 29136 31579
= 31580 1
+ 5 31577
+ 17 31579
= 31583 25
= 31579 1
* 64 17
spec 30068 17 30069
* 59 17
* 69 112
= 31589 4318
refl 31588
law 31591
subst 31590 59 64 31175 31592
= 1 31589
spec 84 17 31180
subst 31594 31588 31577 31595 31592
subst 31585 31588 31586 31593 31596
subst 31585 31586 31440 31587 31597
refl 31582
law 31599
subst 31584 31577 31440 31598 31600
+ 1 31579
= 31580 31602
refl 31578
law 31604
subst 31603 29133 5 29159 31605
subst 31581 31582 31575 31601 31606
spec 29166 31083 29167
subst 31574 31578 31575 31607 31608
subst 31574 31575 31441 31576 31609
= 31075 70
refl 3453
law 31612
subst 31611 3452 31092 31316 31613
subst 31571 31572 31441 31610 31614
refl 3454
law 31616
subst 31570 3453 31441 31615 31617
subst 31535 31536 31442 31569 31618
refl 3455
law 31620
subst 31534 3454 31442 31619 31621
subst 31439 31443 31085 31533 31622
refl 3456
law 31624
subst 31438 3455 31085 31623 31625
subst 31079 31420 31357 31437 31626
subst 31079 31357 31086 31419 31627
subst 31079 31086 3458 31356 31628
gen 31629
gen 31630
gen 31631
mp 3462 31073 31632
intro 31633
* 26500 5
* 27124 1
s 31636
= 31635 31637
imp 31638 89
all 31639
imp 31640 89
imp 31641 89
all 31642
imp 31643 89
= 58 240
imp 31645 89
all 31646
spec 27918 193 6086
spec 3307 1 6086
mp 3307 31648 31649
imp 3594 186
imp 27765 31651
spec 30733 17 30734
spec 31652 112 31653
+ 193 5
= 31655 17
spec 3471 5 6086
+ 6 17
= 31658 1
+ 51 13
+ 168 5
= 1 31661
= 31661 1
+ 51 17
+ 31664 5
= 31665 1
+ 51 18
= 31667 356
refl 30594
law 31669
subst 31668 8 13 13309 31670
+ 31664 1
+ 51 25
= 31672 31673
spec 31130 5 31131
spec 31674 1 31675
subst 31666 30594 31660 31671 31676
= 31661 13
= 168 1
+ 5 51
spec 13307 51 13308
+ 17 51
= 1 31682
= 31682 1
+ 5 0
s 31685
+ 17 0
s 31687
= 31688 193
add0 5
law 31690
refl 31686
law 31692
subst 31689 31685 5 31691 31693
addS 5 0
law 31695
subst 31684 31686 6 31694 31696
refl 31680
law 31698
subst 31683 31680 6 31697 31699
subst 31679 31680 29301 31681 31700
refl 7
law 31702
subst 31678 6 29301 31701 31703
subst 31663 31128 31660 31677 31704
subst 31662 7 31660 31705 31703
+ 356 5
spec 31130 1 31131
spec 31129 5 31708
= 31658 42
= 6 1
+ 1 51
spec 15 1 6086
spec 14 51 31713
= 1 31680
= 31680 1
+ 1 0
s 31717
= 31686 193
add0 1
law 31720
refl 31718
law 31722
subst 31719 31717 1 31721 31723
addS 1 0
law 31725
subst 31716 31718 193 31724 31726
refl 31712
law 31728
subst 31715 31712 193 31727 31729
subst 31711 31712 356 31714 31730
refl 31655
law 31732
subst 31710 193 356 31731 31733
subst 31659 31707 31660 31709 31734
subst 31659 31660 7 31706 31735
subst 31659 7 17 6086 31736
mp 31656 31657 31737
intro 31738
mp 3473 31654 31739
mp 4093 31740 6086
mp 28491 31650 31741
* 28072 5
s 30996
= 31743 31744
imp 31745 89
all 31746
imp 31747 89
imp 31748 89
all 31749
imp 31750 89
* 26500 1
* 26499 26499
* 26499 31753
s 31754
= 31752 31755
imp 31756 89
all 31757
= 356 26499
imp 31759 89
all 31760
imp 31761 89
spec 3402 3430 6086
spec 25823 240 25824
mp 25813 31764 25826
mp 27965 31765 6086
mp 31762 31763 31766
* 241 411
s 31768
* 31769 5
s 30981
= 31770 31771
imp 31772 89
all 31773
imp 31774 89
imp 31775 89
all 31776
imp 31777 89
* 238 17
* 238 28071
* 31779 31780
+ 31781 5
* 28072 31782
= 31783 31744
imp 31784 89
all 31785
imp 31786 89
* 261 26499
* 25420 31788
+ 31789 1
spec 31776 31790 6086
* 26500 31790
* 27124 31789
s 31793
= 31792 31794
spec 31785 31789 6086
= 31783 1
* 26500 31789
+ 31798 31752
* 28072 31781
+ 31800 31743
= 31801 1
+ 31798 31755
* 28071 28071
* 28071 31804
s 31805
+ 31800 31806
= 31807 1
* 3547 31789
s 31809
+ 31798 31810
* 27062 31781
s 31812
+ 31800 31813
= 31814 1
+ 26500 3547
* 31816 31789
s 31817
+ 28072 27062
* 31819 31781
s 31820
* 1 31781
s 31822
= 31821 31823
= 1 27153
= 27153 1
+ 261 168
* 31827 568
s 31828
+ 238 261
* 31830 426
s 31831
= 31832 1
+ 26499 3547
s 31834
= 1 31819
+ 28072 1
+ 28071 1
s 31838
= 31837 31839
spec 11 26499 6086
spec 31840 3547 31841
refl 31816
law 31843
subst 31836 31816 31835 31842 31844
= 31832 193
* 31830 1
+ 249 266
= 31847 31848
+ 241 5
* 31850 1
+ 25698 59
= 31851 31852
all 31853
spec 80 261 6086
spec 31854 168 31855
spec 31849 568 31856
refl 31829
law 31858
subst 31846 31828 31834 31857 31859
subst 31833 31835 31816 31845 31860
s 23346
= 27153 31862
+ 261 17
s 31864
= 1 31830
addS 261 17
law 31867
refl 31827
law 31869
subst 31866 31827 31865 31868 31870
= 241 193
+ 238 112
= 1 31873
refl 31864
law 31875
subst 31874 31864 127 6086 31876
refl 238
law 31878
subst 31872 127 31864 31877 31879
subst 29312 31865 31827 31871 31880
refl 27124
law 31882
subst 31863 238 31827 31881 31883
subst 31826 31829 31816 31861 31884
subst 31825 27124 31816 31885 31883
refl 31818
law 31887
subst 31824 31816 27124 31886 31888
+ 31798 31809
s 31890
+ 31800 31812
s 31892
= 31893 193
= 1 31820
* 31819 1
* 28072 1
* 27062 1
+ 31897 31898
= 31896 31899
+ 31769 5
* 31901 1
* 31769 1
+ 31903 59
= 31902 31904
all 31905
spec 80 26500 6086
spec 31906 3547 31907
spec 31900 31789 31908
refl 31817
law 31910
subst 31895 31817 31890 31909 31911
refl 31891
law 31913
subst 31894 31890 31817 31912 31914
addS 31798 31809
law 31916
subst 31815 31891 31818 31915 31917
subst 31815 31818 31794 31889 31918
+ 31800 193
= 31807 31920
= 1 31812
= 31812 1
* 168 25420
* 568 31788
* 31924 31925
* 426 31780
* 1 31927
= 31928 31805
* 261 31779
= 1 31930
= 31930 1
* 261 472
* 238 26258
= 31934 249
refl 31933
law 31936
subst 31935 472 568 6086 31937
+ 31444 29749
+ 24290 31939
+ 5 31940
= 1 31934
= 31934 1
+ 5 24290
* 29906 31944
* 29282 29755
= 31946 1
+ 31944 31939
+ 29755 1
+ 17 31147
= 31949 31950
spec 13351 24290 13352
spec 31951 31939 31952
* 51 31944
* 112 31944
+ 31954 31955
* 51 29755
* 127 29755
+ 31957 31958
= 31959 1
+ 31944 31955
+ 29755 31958
= 31962 31949
= 31958 1
+ 29749 31444
+ 1 29772
= 31115 31966
spec 15 29749 6086
spec 31967 31444 31968
* 112 24290
+ 148 31970
* 127 24292
+ 146 31972
= 31973 1
+ 29749 31970
+ 29772 31972
= 31976 31115
= 31972 1
* 5 811
* 17 21913
= 31980 70
refl 31979
law 31982
subst 31981 811 24292 30159 31983
* 29749 17
* 29772 1
* 17 22128
= 31986 31987
spec 24313 112 24314
spec 31988 17 31989
* 148 17
* 146 112
= 31992 4318
refl 31991
law 31994
subst 31993 148 29749 30493 31995
= 1 31992
* 146 1
* 127 70
= 31998 31999
spec 30468 5 30469
spec 32000 17 32001
subst 31997 31991 31970 32002 31995
subst 31978 31991 31985 31996 32003
subst 31978 31985 31979 31990 32004
subst 31978 31979 31444 31984 32005
refl 31975
law 32007
subst 31977 31970 31444 32006 32008
+ 1 31972
= 31973 32010
refl 31971
law 32012
subst 32011 148 29749 30493 32013
subst 31974 31975 31965 32009 32014
* 127 25
+ 146 22128
= 32016 32017
* 240 8
+ 24317 29298
= 32019 32020
all 32021
spec 74 112 6086
spec 32022 5 32023
spec 32018 24290 32024
subst 31964 31971 31965 32015 32025
subst 31964 31965 31939 31969 32026
refl 31961
law 32028
subst 31963 31955 31939 32027 32029
+ 1 31958
= 31959 32031
= 31957 1
* 51 24290
+ 357 32034
+ 23584 30538
= 32036 1
+ 5 32034
+ 17 30538
= 32039 25
spec 56 24290 6086
refl 32038
law 32042
subst 32040 32034 24290 32041 32043
+ 1 30538
= 32036 32045
refl 32035
law 32047
subst 32046 357 5 30552 32048
subst 32037 32038 31944 32044 32049
spec 30559 24290 30565
subst 32033 32035 31944 32050 32051
refl 31956
law 32053
subst 32032 31954 31944 32052 32054
subst 31960 31961 31948 32030 32055
spec 30660 31944 30661
subst 31947 31956 31948 32056 32057
subst 31947 31948 31941 31953 32058
* 29906 472
* 29282 26258
= 32061 30658
= 26258 1
* 31664 5
* 29906 17
= 32065 1
+ 357 69
+ 23584 811
= 32068 1
+ 5 69
+ 17 811
= 32071 25
refl 32070
law 32073
subst 32072 69 24290 24345 32074
= 32068 31469
refl 32067
law 32077
subst 32076 357 5 30552 32078
subst 32069 32070 31944 32075 32079
= 30639 30642
spec 29305 17 29306
spec 32081 5 32082
subst 32066 32067 31944 32080 32083
= 26258 31083
= 261 1
spec 13361 51 13362
= 1 30113
= 30113 1
= 30118 193
add0 17
law 32091
refl 31688
law 32093
subst 32090 31687 17 32092 32094
addS 17 0
law 32096
subst 32089 31688 168 32095 32097
refl 31682
law 32099
subst 32088 31682 168 32098 32100
subst 32086 31682 31664 32087 32101
refl 472
law 32103
subst 32085 168 31664 32102 32104
subst 32063 32064 31944 32084 32105
refl 32060
law 32107
subst 32062 472 31944 32106 32108
* 1 26258
= 31934 32110
subst 32111 261 29906 30131 31937
subst 31943 32060 31945 32109 32112
subst 31943 31945 31941 32059 32113
subst 31942 31933 31941 32114 31937
+ 5 29749
* 31664 32116
+ 17 29772
* 29906 32118
= 32119 1
+ 24290 31444
+ 32116 32121
+ 24292 31543
+ 32118 32123
= 32124 1
+ 29749 32121
+ 5 32126
+ 29772 32123
+ 17 32128
= 32129 25
= 32128 1
+ 24290 31965
+ 29772 31543
+ 24292 32133
= 32134 31147
refl 32132
law 32136
subst 32135 31965 31939 31969 32137
+ 29772 31147
+ 24292 31115
= 32139 32140
+ 29877 8
+ 29877 1
+ 5 32143
= 32142 32144
all 32145
spec 34 29749 6086
spec 32146 24290 32147
spec 32141 31444 32148
subst 32131 32132 31940 32138 32149
refl 32127
law 32151
subst 32130 32126 31940 32150 32152
+ 32118 1
+ 17 31115
= 32154 32155
spec 13351 29749 13352
spec 32156 32121 32157
subst 32125 32127 31941 32153 32158
* 51 32116
* 17 32116
+ 32160 32161
* 51 32118
* 112 32118
+ 32163 32164
= 32165 1
+ 32116 32161
+ 32118 32164
= 32168 32154
= 32164 1
+ 69 31579
* 112 29772
+ 811 32172
= 32173 1
+ 24290 31579
+ 24292 32172
= 32176 31147
= 32172 1
* 24290 112
spec 24354 112 24355
* 811 127
= 32181 23108
refl 31589
law 32183
subst 32182 69 24290 24345 32184
= 1 32181
spec 31487 112 31488
subst 32186 31589 31579 32187 32184
subst 32178 31589 32179 32185 32188
subst 32178 32179 31444 32180 32189
refl 32175
law 32191
subst 32177 31579 31444 32190 32192
+ 1 32172
= 32173 32194
refl 32171
law 32196
subst 32195 69 24290 24345 32197
subst 32174 32175 32121 32193 32198
* 112 25
+ 811 3325
= 32200 32201
spec 29965 5 29966
spec 32202 29749 32203
subst 32170 32171 32121 32199 32204
refl 32167
law 32206
subst 32169 32161 32121 32205 32207
+ 1 32164
= 32165 32209
= 32163 1
+ 357 31248
* 51 29772
+ 23584 32213
= 32214 1
+ 5 31248
+ 17 32213
= 32217 25
spec 56 29749 6086
refl 32216
law 32220
subst 32218 31248 29749 32219 32221
+ 1 32213
= 32214 32223
refl 32212
law 32225
subst 32224 357 5 30552 32226
subst 32215 32216 32116 32222 32227
spec 30559 29749 30565
subst 32211 32212 32116 32228 32229
refl 32162
law 32231
subst 32210 32160 32116 32230 32232
subst 32166 32167 32122 32208 32233
spec 32081 32116 32082
subst 32120 32162 32122 32234 32235
subst 32120 32122 31941 32159 32236
* 31664 25420
* 29906 31779
= 32239 30639
= 31779 1
* 29906 5
* 29282 17
= 32243 1
+ 357 148
+ 23584 146
= 32246 1
+ 5 148
+ 17 146
= 32249 25
refl 32248
law 32251
subst 32250 148 29749 30493 32252
+ 1 146
= 32246 32254
refl 32245
law 32256
subst 32255 357 5 30552 32257
subst 32247 32248 32116 32253 32258
spec 30660 5 30661
subst 32244 32245 32116 32259 32260
= 31779 31083
refl 25420
law 32263
subst 32262 261 29906 30131 32264
subst 32241 32242 32116 32261 32265
refl 32238
law 32267
subst 32240 25420 32116 32266 32268
* 1 31779
= 31930 32270
refl 31924
law 32272
subst 32271 168 31664 32102 32273
subst 31932 32238 32117 32269 32274
subst 31932 32117 31941 32237 32275
subst 31932 31941 31933 32115 32276
subst 31932 31933 26499 31938 32277
subst 31931 31924 26499 32278 32273
* 28071 1
= 32280 31805
= 1 31927
= 31927 1
* 568 261
* 32284 26499
* 426 238
* 32286 28071
* 1 28071
= 32287 32288
spec 25008 261 25009
refl 32285
law 32291
subst 32289 32284 26499 32290 32292
= 1 32287
* 32286 1
* 426 249
= 32295 32296
spec 25038 261 25039
spec 32297 26499 32298
subst 32294 32285 31925 32299 32292
subst 32283 32285 31753 32293 32300
refl 31925
law 32302
subst 32282 31925 31753 32301 32303
refl 31754
law 32305
subst 32281 31753 31925 32304 32306
subst 31929 26499 31924 32279 32307
* 31779 1
* 27062 32309
* 31930 24273
= 32310 32311
* 27108 59
* 411 1
* 246 32314
= 32313 32315
all 32316
* 23498 59
* 3804 70
= 32318 32319
all 32320
all 32321
spec 3409 168 6086
spec 32322 568 32323
spec 32317 25420 32324
spec 32312 31788 32325
subst 31923 31926 31754 32308 32326
refl 31809
law 32328
subst 31922 31809 31754 32327 32329
refl 31803
law 32331
subst 31921 31754 31809 32330 32332
subst 31808 31811 31794 31919 32333
+ 31800 1
= 31801 32335
refl 31799
law 32337
subst 32336 31752 31755 6086 32338
subst 31802 31803 31794 32334 32339
+ 31781 1
* 28072 32341
+ 31800 31897
= 32342 32343
* 31769 8
+ 31770 31903
= 32345 32346
all 32347
spec 74 26500 6086
spec 32348 31789 32349
spec 32344 1 32350
subst 31797 31799 31794 32340 32351
mp 31795 31796 32352
intro 32353
mp 31787 31791 32354
intro 32355
mp 31778 6086 32356
intro 32357
gen 32358
mp 31758 31767 32359
intro 32360
dne 32361
mp 31751 6086 32362
intro 32363
gen 32364
mp 31647 31742 32365
intro 32366
dne 32367
mp 31644 6086 32368
intro 32369
gen 32370
mp 233 6086 32371
intro 32372
dne 32373
intro 32374
intro 32375
intro 32376
intro 32377
gen 32378
gen 32379
gen 32380
gen 32381
mp 3451 31634 32382
intro 32383
* 21913 69
= 32385 1
* 112 83
* 112 69
* 127 32388
= 32389 1
* 112 30067
* 146 148
= 1 32392
spec 32000 70 32001
refl 3405
law 32395
subst 32393 3405 32391 32394 32396
= 32389 22128
= 32388 1
* 17 148
= 1 32400
= 32400 1
= 32400 70
refl 30067
law 32404
subst 32403 70 31083 31200 32405
subst 32402 31577 31440 31598 32406
subst 32401 30067 31440 32407 32405
* 17 64
= 31970 1
* 1 69
= 31979 59
refl 32411
law 32413
subst 32412 69 24290 24345 32414
* 31083 5
spec 31194 5 31195
* 70 5
= 31991 31083
refl 32418
law 32420
subst 32419 70 31083 31200 32421
= 1 31991
spec 24312 5 31205
subst 32423 32418 32409 32424 32421
subst 32410 32418 32416 32422 32425
subst 32410 32416 32411 32417 32426
subst 32410 32411 31440 32415 32427
= 32388 3325
refl 83
law 32430
subst 32429 59 64 31175 32431
subst 32399 32409 31440 32428 32432
subst 32399 31440 30067 32408 32433
refl 32387
law 32435
subst 32398 83 30067 32434 32436
subst 32390 32391 3405 32397 32437
spec 30467 59 30470
subst 32386 32387 3405 32438 32439
gen 32440
gen 32441
gen 32442
gen 32443
mp 3410 32384 32444
intro 32445
spec 3393 1 6086
mp 3316 32447 6086
* 17 31080
s 32449
= 3831 32450
imp 32451 89
all 32452
imp 32453 89
s 59
* 6 32455
= 32456 3397
spec 32452 32455 6086
s 64
* 193 32459
* 1 1
* 1 32461
s 32462
= 32460 32463
subst 5473 5 193 6086 6095
* 6 5
s 32466
* 26744 32467
= 32468 1
+ 32461 32462
+ 32461 32470
+ 32461 32471
+ 1 32472
+ 1 32473
+ 1 32474
+ 51 32475
+ 51 32476
* 193 193
* 193 32478
s 32479
* 6 6
* 6 32481
s 32482
= 1 32483
= 32483 1
+ 32476 51
+ 3395 3396
+ 3395 32487
+ 3395 32488
+ 5 32489
+ 5 32490
+ 5 32491
+ 51 32492
+ 32493 51
= 32494 1
+ 32475 51
+ 51 32496
+ 32492 51
+ 51 32498
= 32499 356
= 32498 1
+ 51 32474
+ 1 32502
spec 30595 32474 30597
+ 32474 51
+ 1 32505
+ 32491 51
+ 5 32507
= 32508 8
= 32507 1
+ 51 32473
+ 1 32511
spec 30595 32473 30597
+ 32473 51
+ 1 32514
+ 32490 51
+ 5 32516
= 32517 8
= 32516 1
+ 51 32472
+ 1 32520
spec 30595 32472 30597
+ 32472 51
+ 1 32523
+ 32489 51
+ 5 32525
= 32526 8
= 32525 1
+ 51 32471
+ 32461 32529
+ 3395 356
+ 3395 1
+ 51 32532
= 32531 32533
+ 31080 8
+ 31080 1
+ 5 32536
= 32535 32537
all 32538
spec 34 32461 6086
spec 32539 51 32540
spec 32534 32471 32541
+ 32471 51
+ 32461 32543
+ 32488 51
+ 3395 32545
= 32546 32532
= 32545 1
+ 51 32470
+ 32461 32549
spec 32534 32470 32541
+ 32470 51
+ 32461 32552
+ 32487 51
+ 3395 32554
= 32555 32532
= 32554 1
+ 51 32462
+ 32461 32558
spec 32534 32462 32541
+ 32462 51
+ 32461 32561
+ 3396 51
+ 3395 32563
= 32564 32532
+ 3396 1
+ 1 3396
= 32566 32567
spec 15 32462 6086
spec 32568 51 32569
refl 32562
law 32571
subst 32565 32561 32558 32570 32572
+ 32487 1
+ 3395 32566
= 32574 32575
+ 31080 5
+ 32577 1
= 32578 32535
all 32579
spec 23 32461 6086
spec 32580 32462 32581
spec 32576 51 32582
subst 32557 32562 32559 32573 32583
subst 32557 32559 32549 32560 32584
refl 32553
law 32586
subst 32556 32552 32549 32585 32587
+ 32488 1
+ 3395 32574
= 32589 32590
spec 32580 32470 32581
spec 32591 51 32592
subst 32548 32553 32550 32588 32593
subst 32548 32550 32529 32551 32594
refl 32544
law 32596
subst 32547 32543 32529 32595 32597
+ 32489 1
+ 3395 32589
= 32599 32600
spec 32580 32471 32581
spec 32601 51 32602
subst 32528 32544 32530 32598 32603
subst 32528 32530 32520 32542 32604
refl 32524
law 32606
subst 32527 32523 32520 32605 32607
+ 32490 1
+ 5 32599
= 32609 32610
spec 22 32472 29083
spec 32611 51 32612
subst 32519 32524 32521 32608 32613
subst 32519 32521 32511 32522 32614
refl 32515
law 32616
subst 32518 32514 32511 32615 32617
+ 32491 1
+ 5 32609
= 32619 32620
spec 22 32473 29083
spec 32621 51 32622
subst 32510 32515 32512 32618 32623
subst 32510 32512 32502 32513 32624
refl 32506
law 32626
subst 32509 32505 32502 32625 32627
+ 32492 1
+ 5 32619
= 32629 32630
spec 22 32474 29083
spec 32631 51 32632
subst 32501 32506 32503 32628 32633
subst 32501 32503 32476 32504 32634
refl 32497
law 32636
subst 32500 32496 32476 32635 32637
+ 32493 1
+ 51 32629
= 32639 32640
spec 31130 32475 31131
spec 32641 51 32642
subst 32495 32497 32477 32638 32643
s 32476
= 1 32494
+ 32476 0
s 32647
+ 32493 0
s 32649
= 32650 193
add0 32476
law 32652
refl 32648
law 32654
subst 32651 32647 32476 32653 32655
addS 32476 0
law 32657
subst 32495 32648 32645 32656 32658
refl 32486
law 32660
subst 32646 32486 32645 32659 32661
= 32483 193
= 32482 1
+ 1 32461
+ 1 32665
+ 51 32666
* 356 32667
+ 5 3395
+ 5 32669
+ 51 32670
* 29301 32671
= 32672 1
+ 1 32471
+ 32667 32674
+ 5 32488
+ 32671 32676
= 32677 1
+ 32666 32674
+ 51 32679
+ 32670 32676
+ 51 32681
= 32682 356
= 32681 1
+ 32665 32674
+ 1 32685
+ 32669 32676
+ 5 32687
= 32688 8
= 32687 1
+ 32461 32674
+ 1 32691
+ 3395 32676
+ 5 32693
= 32694 8
+ 3395 8
+ 5 32532
= 32696 32697
spec 32539 1 32540
spec 32698 32471 32699
refl 32692
law 32701
subst 32695 32691 32473 32700 32702
+ 32669 1
= 32704 32697
spec 22 32461 29083
spec 32705 32674 32706
subst 32690 32692 32474 32703 32707
refl 32686
law 32709
subst 32689 32685 32474 32708 32710
+ 32670 1
+ 5 32704
= 32712 32713
spec 22 32665 29083
spec 32714 32674 32715
subst 32684 32686 32475 32711 32716
refl 32680
law 32718
subst 32683 32679 32475 32717 32719
+ 32671 1
+ 51 32712
= 32721 32722
spec 31130 32666 31131
spec 32723 32674 32724
subst 32678 32680 32476 32720 32725
* 51 32667
* 1 32667
+ 32727 32728
* 51 32671
* 5 32671
+ 32730 32731
= 32732 1
+ 32667 32728
+ 32671 32731
= 32735 32721
= 32731 1
* 1 32666
+ 52 32738
* 5 32670
+ 29133 32740
= 32741 1
+ 1 32738
+ 5 32740
= 32744 8
= 32740 1
* 1 32665
+ 32461 32747
* 5 32669
+ 3395 32749
= 32750 32532
* 5 8
+ 3395 59
= 32752 32753
spec 73 1 29187
spec 32754 32461 32755
refl 32748
law 32757
subst 32751 32747 32470 32756 32758
spec 32754 32665 32755
subst 32746 32748 32471 32759 32760
refl 32743
law 32762
subst 32745 32738 32471 32761 32763
+ 1 32740
= 32741 32765
refl 32739
law 32767
subst 32766 52 1 29195 32768
subst 32742 32743 32674 32764 32769
spec 29202 32666 29203
subst 32737 32739 32674 32770 32771
refl 32734
law 32773
subst 32736 32728 32674 32772 32774
+ 1 32731
= 32732 32776
= 32730 1
* 51 32666
+ 31245 32779
* 51 32670
+ 31245 32781
= 32782 1
+ 51 32779
+ 51 32781
= 32785 356
= 32781 1
* 51 32665
+ 55 32788
* 51 32669
+ 357 32790
= 32791 1
+ 1 32788
+ 5 32790
= 32794 8
= 32790 1
* 51 32461
+ 55 32797
* 51 3395
+ 357 32799
= 32800 1
+ 1 32797
+ 5 32799
= 32803 8
spec 56 32461 6086
refl 32802
law 32806
subst 32804 32797 32461 32805 32807
+ 1 32799
= 32800 32809
refl 32798
law 32811
subst 32810 55 1 29680 32812
subst 32801 32802 32665 32808 32813
spec 30563 1 30564
spec 30562 32461 32815
subst 32796 32798 32665 32814 32816
refl 32793
law 32818
subst 32795 32788 32665 32817 32819
+ 1 32790
= 32791 32821
refl 32789
law 32823
subst 32822 55 1 29680 32824
subst 32792 32793 32666 32820 32825
spec 30562 32665 32815
subst 32787 32789 32666 32826 32827
refl 32784
law 32829
subst 32786 32779 32666 32828 32830
+ 1 32781
= 32782 32832
refl 32780
law 32834
subst 32833 31245 51 31260 32835
subst 32783 32784 32667 32831 32836
spec 31267 32666 31268
subst 32778 32780 32667 32837 32838
refl 32729
law 32840
subst 32777 32727 32667 32839 32841
subst 32733 32734 32675 32775 32842
spec 29305 1 29306
spec 29304 32667 32844
subst 32673 32729 32675 32843 32845
subst 32673 32675 32476 32726 32846
* 356 32478
* 29301 32481
= 32849 29302
= 32481 1
* 356 356
* 29301 29301
= 32853 1
+ 356 32665
spec 31129 32665 31708
* 1 356
+ 31265 32857
* 51 29301
* 5 29301
+ 32859 32860
= 32861 1
+ 356 32857
+ 29301 32860
= 32864 31128
= 32860 1
+ 52 32461
+ 29133 3395
+ 1 3395
= 32868 32869
refl 32867
law 32871
subst 32870 52 1 29195 32872
spec 29202 1 29203
subst 32866 32867 32665 32873 32874
refl 32863
law 32876
subst 32865 32857 32665 32875 32877
+ 1 32860
= 32861 32879
= 32859 1
+ 31245 357
= 32882 1
+ 51 55
+ 51 357
= 32885 356
refl 32884
law 32887
subst 32886 55 1 29680 32888
+ 1 357
= 32882 32890
refl 31266
law 32892
subst 32891 31245 51 31260 32893
subst 32883 32884 356 32889 32894
spec 31267 1 31268
subst 32881 31266 356 32895 32896
refl 32858
law 32898
subst 32880 31265 356 32897 32899
subst 32862 32863 32855 32878 32900
spec 29304 356 32844
subst 32854 32858 32855 32901 32902
subst 32854 32855 32667 32856 32903
* 356 193
* 29301 6
= 32906 29302
refl 32905
law 32908
subst 32907 193 356 31731 32909
* 1 6
= 32481 32911
refl 32478
law 32913
subst 32912 193 356 31731 32914
subst 32851 32905 32852 32910 32915
subst 32851 32852 32667 32904 32916
refl 32848
law 32918
subst 32850 32478 32667 32917 32919
* 1 32481
= 32482 32921
refl 32479
law 32923
subst 32922 193 356 31731 32924
subst 32664 32848 32668 32920 32925
subst 32664 32668 32476 32847 32926
refl 32480
law 32928
subst 32663 32479 32476 32927 32929
subst 32485 32645 32486 32662 32930
subst 32485 32486 32477 32644 32931
subst 32484 32480 32477 32932 32929
+ 51 356
+ 51 32665
* 32934 32935
+ 51 29301
+ 51 32669
* 32937 32938
= 32939 1
+ 1 32674
+ 51 32941
+ 32935 32942
+ 5 32676
+ 51 32944
+ 32938 32945
= 32946 1
+ 32665 32942
+ 51 32948
+ 32669 32945
+ 51 32950
= 32951 356
= 32950 1
+ 32461 32942
+ 1 32954
+ 3395 32945
+ 5 32956
= 32957 8
= 32956 1
+ 32461 32941
+ 51 32960
+ 3395 32944
+ 51 32962
= 32963 356
= 32962 1
spec 32698 32674 32699
subst 32965 32692 32474 32703 32966
refl 32961
law 32968
subst 32964 32960 32474 32967 32969
spec 32534 32941 32541
subst 32959 32961 32502 32970 32971
refl 32955
law 32973
subst 32958 32954 32502 32972 32974
spec 32705 32942 32706
subst 32953 32955 32503 32975 32976
subst 32953 32503 32476 32504 32977
refl 32949
law 32979
subst 32952 32948 32476 32978 32980
+ 32938 1
+ 51 32704
= 32982 32983
spec 31130 32665 31131
spec 32984 32942 32985
subst 32947 32949 32477 32981 32986
* 51 32935
* 356 32935
+ 32988 32989
* 51 32938
* 29301 32938
+ 32991 32992
= 32993 1
+ 32935 32989
+ 32938 32992
= 32996 32982
= 32992 1
+ 1 32470
+ 32935 32999
+ 5 32487
+ 32938 33001
= 33002 1
+ 32665 32999
+ 51 33004
+ 32669 33001
+ 51 33006
= 33007 356
= 33006 1
+ 32461 32999
+ 1 33010
+ 3395 33001
+ 5 33012
= 33013 8
spec 32698 32470 32699
refl 33011
law 33016
subst 33014 33010 32674 33015 33017
spec 32705 32999 32706
subst 33009 33011 32941 33018 33019
refl 33005
law 33021
subst 33008 33004 32941 33020 33022
spec 32984 32999 32985
subst 33003 33005 32942 33023 33024
* 1 32935
+ 32988 33026
* 5 32938
+ 32991 33028
= 33029 1
+ 32935 33026
+ 32938 33028
= 33032 32982
= 33028 1
+ 52 32747
+ 29133 32749
= 33036 1
+ 1 32747
+ 5 32749
= 33039 8
refl 33038
law 33041
subst 33040 32747 32470 32756 33042
+ 1 32749
= 33036 33044
refl 33035
law 33046
subst 33045 52 1 29195 33047
subst 33037 33038 32999 33043 33048
spec 29202 32665 29203
subst 33034 33035 32999 33049 33050
refl 33031
law 33052
subst 33033 33026 32999 33051 33053
+ 1 33028
= 33029 33055
= 32991 1
+ 31245 32788
+ 31245 32790
= 33059 1
+ 51 32788
+ 51 32790
= 33062 356
refl 33061
law 33064
subst 33063 32788 32665 32817 33065
= 33059 32821
refl 33058
law 33068
subst 33067 31245 51 31260 33069
subst 33060 33061 32935 33066 33070
spec 31267 32665 31268
subst 33057 33058 32935 33071 33072
refl 33027
law 33074
subst 33056 32988 32935 33073 33075
subst 33030 33031 33000 33054 33076
spec 29304 32935 32844
subst 32998 33027 33000 33077 33078
subst 32998 33000 32942 33025 33079
refl 32995
law 33081
subst 32997 32989 32942 33080 33082
+ 1 32992
= 32993 33084
refl 32990
law 33086
subst 33085 32988 32935 33073 33087
subst 32994 32995 32943 33083 33088
* 32937 1
+ 55 29302
= 33090 33091
spec 29305 356 29306
spec 33092 32935 33093
subst 32940 32990 32943 33089 33094
subst 32940 32943 32477 32987 33095
* 193 1
s 33097
* 32934 33098
* 32937 32467
= 33100 33090
= 32467 1
+ 32665 51
+ 32669 51
= 33104 1
+ 51 32461
+ 1 33106
spec 30595 32461 30597
+ 32461 51
+ 1 33109
+ 3395 51
+ 5 33111
= 33112 8
= 32532 32869
spec 15 32461 6086
spec 33114 51 33115
refl 33110
law 33117
subst 33113 33109 33106 33116 33118
spec 32705 51 32706
subst 33105 33110 33107 33119 33120
subst 33105 33107 32935 33108 33121
s 32665
= 1 33104
+ 32665 0
s 33125
+ 32669 0
s 33127
= 33128 193
add0 32665
law 33130
refl 33126
law 33132
subst 33129 33125 32665 33131 33133
addS 32665 0
law 33135
subst 33105 33126 33123 33134 33136
refl 33103
law 33138
subst 33124 33103 33123 33137 33139
= 32467 193
= 32466 1
* 356 1
* 29301 5
= 33144 1
+ 55 32461
+ 357 3395
= 33147 32869
refl 33146
law 33149
subst 33148 55 1 29680 33150
spec 29304 1 32844
subst 33145 33146 32665 33151 33152
= 32466 64
refl 33097
law 33155
subst 33154 193 356 31731 33156
subst 33142 33143 32665 33153 33157
refl 33098
law 33159
subst 33141 33097 32665 33158 33160
subst 33102 33123 33103 33140 33161
subst 33102 33103 32935 33122 33162
refl 33099
law 33164
subst 33101 33098 32935 33163 33165
* 1 32467
= 32468 33167
s 193
= 26744 1
+ 356 51
+ 29301 51
= 33172 1
+ 51 31712
+ 51 31680
= 33175 356
refl 33174
law 33177
subst 33176 31712 356 31714 33178
spec 31129 51 31708
subst 33173 33174 32934 33179 33180
s 356
= 1 33172
+ 356 0
s 33184
+ 29301 0
s 33186
= 33187 193
add0 356
law 33189
refl 33185
law 33191
subst 33188 33184 356 33190 33192
addS 356 0
law 33194
subst 33173 33185 33182 33193 33195
refl 33171
law 33197
subst 33183 33171 33182 33196 33198
= 26744 193
refl 33169
law 33201
subst 33200 193 356 31731 33202
subst 33170 33182 33171 33199 33203
subst 33170 33171 32934 33181 33204
* 33169 33098
refl 33206
law 33207
subst 33168 33169 32934 33205 33208
subst 32469 33099 32936 33166 33209
subst 32469 32936 32477 33096 33210
subst 32469 32477 32480 32933 33211
subst 32464 193 5 32465 33212
mp 32457 32458 33213
intro 33214
mp 32454 6086 33215
intro 33216
gen 33217
mp 196 32448 33218
intro 33219
dne 33220
intro 33221
gen 33222
mp 3403 32446 33223
intro 33224
spec 198 1 6086
spec 24207 1 24208
mp 3316 33227 6086
subst 6098 1 0 6086 6578
mp 24205 33228 33229
intro 33230
mp 192 33226 33231
intro 33232
gen 33233
mp 3394 33225 33234
intro 33235
imp 316 89
all 33237
+ 3505 5
= 33239 17
imp 33240 89
all 33241
imp 33242 89
imp 33243 89
imp 340 33244
imp 33245 89
imp 33246 89
all 33247
imp 33248 89
* 193 5
spec 3380 33250 6086
spec 33249 17 33251
imp 348 89
all 33253
imp 33254 89
spec 33253 1 6086
= 33239 240
imp 33257 89
all 33258
imp 33259 89
imp 33260 89
imp 340 33261
imp 33262 89
imp 33263 348
* 3431 1
+ 33265 5
= 33266 568
imp 33267 89
all 33268
imp 33269 89
imp 33270 89
imp 26223 33271
imp 33272 89
imp 33273 26232
all 33274
= 309 426
imp 33276 89
all 33277
imp 33278 89
imp 33279 89
imp 298 33280
imp 33281 89
= 426 300
imp 33283 89
all 33284
imp 33285 89
imp 33286 89
imp 298 33287
imp 33288 89
imp 33282 33289
all 33290
all 33291
spec 3385 112 6086
spec 33292 17 33293
spec 33275 5 33294
spec 33264 1 33295
mp 316 33296 6086
mp 307 33256 33297
intro 33298
mp 33255 6086 33299
intro 33300
gen 33301
mp 33238 33252 33302
intro 33303
dne 33304
gen 33305
gen 33306
gen 33307
mp 3392 33236 33308
intro 33309
mp 298 6086 6086
intro 33311
intro 33312
mp 315 6086 33313
intro 33314
dne 33315
mp 298 6086 33316
mp 313 6086 6086
intro 33318
intro 33319
mp 315 6086 33320
intro 33321
dne 33322
spec 331 1 6086
+ 28550 17
= 33325 42
= 3505 328
spec 66 294 6086
spec 33327 1 33328
refl 309
law 33330
subst 33326 308 299 33329 33331
= 1 33325
subst 33333 309 127 6086 33331
subst 17180 309 300 33332 33334
mp 301 33324 33335
intro 33336
mp 333 6086 33337
intro 33338
gen 33339
mp 312 33323 33340
intro 33341
dne 33342
mp 304 33317 33343
intro 33344
intro 33345
gen 33346
gen 33347
gen 33348
gen 33349
mp 3386 33310 33350
intro 33351
= 279 168
imp 33353 89
all 33354
imp 33355 89
imp 33356 89
imp 278 33357
imp 33358 89
imp 33359 89
all 33360
imp 33361 89
imp 3379 33362
all 33363
= 7 168
imp 33365 89
all 33366
imp 33367 89
+ 3831 5
= 33369 0
imp 33370 89
all 33371
imp 33372 89
imp 33373 89
imp 33368 33374
imp 33375 89
imp 33376 89
all 33377
imp 33378 89
ind 3379
+ 58 0
= 33381 0
imp 33382 89
all 33383
imp 33384 89
imp 33385 89
imp 3307 33386
imp 33387 89
spec 33377 0 6086
mp 3307 6086 31649
* 193 0
+ 33391 0
= 33392 0
spec 33383 0 6086
* 6 0
+ 33395 0
= 33396 1
mul0 193
law 33398
add0 33391
law 33400
subst 33397 33391 0 33399 33401
mp 33393 33394 33402
intro 33403
mp 33385 33390 33404
intro 33405
mp 33388 33389 33406
intro 33407
mp 33379 33380 33408
+ 249 5
= 33410 261
imp 33411 89
all 33412
imp 33413 89
imp 33414 89
imp 30756 33415
imp 33416 89
imp 33417 89
all 33418
imp 33419 89
mp 3373 6086 6086
intro 33421
intro 33422
mp 3375 6086 33423
intro 33424
dne 33425
+ 25698 5
= 33427 238
imp 33428 89
all 33429
imp 33430 89
imp 33431 89
imp 1241 33432
imp 33433 89
imp 33434 89
all 33435
imp 33436 89
= 6 261
imp 33438 89
= 26442 238
imp 33440 89
all 33441
imp 33442 89
+ 249 168
= 33444 261
imp 33445 89
all 33446
imp 33447 89
imp 33448 89
imp 33443 33449
imp 33450 89
spec 33435 6 6086
imp 31679 89
= 26447 5
imp 33454 89
all 33455
imp 33456 89
imp 33453 33457
imp 23695 33458
spec 210 6 6086
spec 33459 261 33460
mp 27786 33461 6086
mp 33439 33462 6086
mp 33443 6086 33463
+ 266 6
= 33465 168
spec 33446 1 6086
+ 246 168
= 33468 1
s 279
+ 246 17
s 33471
= 33472 193
refl 33470
law 33474
subst 33473 279 17 6086 33475
addS 266 5
law 33477
subst 33469 33470 168 33476 33478
mp 33466 33467 33479
intro 33480
mp 33448 33464 33481
intro 33482
mp 33451 33452 33483
intro 33484
mp 33437 6086 33485
intro 33486
+ 249 0
= 33488 261
imp 33489 89
all 33490
imp 33491 89
imp 33492 89
imp 25817 33493
imp 33494 89
spec 33435 0 6086
spec 3307 112 6086
mp 25817 6086 33497
* 261 193
+ 33499 0
= 33500 168
spec 33490 193 6086
* 238 6
+ 33503 0
= 33504 1
+ 266 261
+ 246 238
= 33507 1
+ 64 1
+ 64 168
= 33509 33510
= 1 238
= 1 168
refl 6
law 33514
subst 33513 6 261 6086 33515
refl 261
law 33517
subst 33512 261 6 33516 33518
+ 58 6
refl 33520
law 33521
subst 33511 6 261 33519 33522
subst 33508 33465 168 33479 33523
mulS 261 1
law 33525
add0 33499
law 33527
subst 33505 33499 33506 33526 33528
subst 33505 33506 168 33524 33529
mp 33501 33502 33530
intro 33531
mp 33492 33498 33532
intro 33533
mp 33495 33496 33534
intro 33535
mp 33437 6086 33536
intro 33537
mp 33439 33487 33538
intro 33539
dne 33540
mp 33437 6086 33541
intro 33542
gen 33543
mp 3372 33426 33544
intro 33545
dne 33546
intro 33547
mp 278 6086 6086
intro 33549
intro 33550
mp 3375 6086 33551
intro 33552
dne 33553
mp 278 33548 33554
mp 33420 6086 33555
intro 33556
gen 33557
mp 3378 6086 33558
intro 33559
dne 33560
intro 33561
gen 33562
mp 33364 33409 33563
gen 33564
mp 3381 33352 33565
intro 33566
= 8 261
imp 33568 89
all 33569
imp 33570 89
imp 33571 3355
imp 3316 33572
all 33573
imp 33574 3359
imp 33575 89
imp 33576 89
imp 3316 33577
imp 33578 89
imp 33579 89
all 33580
imp 33581 89
imp 3367 33582
all 33583
imp 216 89
all 33585
imp 33586 89
imp 33587 3355
imp 3316 33588
all 33589
imp 33590 200
imp 33591 89
imp 33592 89
imp 3316 33593
imp 33594 89
imp 33595 89
all 33596
imp 33597 89
ind 3367
= 59 168
imp 33600 89
all 33601
imp 33602 89
imp 33587 33603
imp 3316 33604
all 33605
imp 102 89
imp 33606 33607
imp 33608 89
imp 33609 89
imp 3307 33610
imp 33611 89
spec 33596 193 6086
= 356 0
imp 33614 89
all 33615
imp 33616 89
spec 181 0 6086
imp 108 3316
imp 3312 33619
all 33620
spec 125 51 6086
spec 33621 1 33622
spec 33620 0 33623
mp 3316 33624 6086
mp 33587 33625 6086
mp 33617 33618 33626
intro 33627
dne 33628
intro 33629
intro 33630
gen 33631
mp 33606 6086 33632
mp 102 33633 28440
intro 33634
mp 33609 33390 33635
intro 33636
mp 33612 33613 33637
intro 33638
mp 33598 33599 33639
= 8 238
imp 33641 89
all 33642
imp 33643 89
imp 33644 3355
imp 3316 33645
all 33646
imp 3594 89
imp 33647 33648
imp 33649 89
imp 33650 89
imp 3316 33651
imp 33652 89
imp 33653 89
all 33654
imp 33655 89
* 5 168
= 356 33657
imp 33658 89
all 33659
imp 33660 89
* 17 261
= 59 33662
imp 33663 89
all 33664
imp 33665 89
imp 33571 33666
imp 3316 33667
all 33668
= 113 33657
imp 33670 89
all 33671
imp 33672 89
imp 33673 89
imp 33669 33674
imp 33675 89
imp 33676 89
imp 33661 33677
imp 33678 89
spec 33654 32911 6086
= 356 168
imp 33681 89
all 33682
imp 33683 89
spec 3323 1 6086
spec 3322 6 33685
mp 3316 33686 6086
spec 3307 5 6086
mp 33684 33687 33688
mp 33661 6086 33689
imp 33513 89
= 70 112
imp 33692 89
all 33693
imp 33694 89
= 70 148
imp 33696 89
all 33697
imp 33698 89
imp 33695 33699
spec 3336 1 6086
spec 3335 5 33701
spec 33700 168 33702
imp 3418 3466
imp 3316 33704
spec 33705 1 6086
mp 3316 33706 6086
spec 3338 17 30962
spec 209 168 30960
mp 33571 33709 6086
mp 33691 33710 6086
mp 278 33708 33711
mp 3351 33707 33712
mp 3355 33703 33713
mp 33666 6086 33714
intro 33715
= 64 33657
spec 33664 5 6086
= 31083 33662
subst 6098 1 168 6086 6578
* 1 261
= 266 33721
spec 66 168 6086
spec 33722 5 33723
subst 33719 168 1 33720 33724
mp 33717 33718 33725
intro 33726
mp 33666 6086 33727
intro 33728
mp 33691 33716 33729
intro 33730
dne 33731
intro 33732
intro 33733
gen 33734
mp 33669 6086 33735
= 8 33657
imp 33737 89
all 33738
imp 33739 89
spec 27575 1 27576
spec 28615 32911 33741
mp 121 33742 6086
spec 3346 1 6086
spec 3345 6 33744
mp 33684 33745 33688
mp 33740 33743 33746
mp 33673 33736 33747
intro 33748
mp 33676 33690 33749
intro 33750
mp 33679 33680 33751
intro 33752
intro 33753
mp 121 6086 6086
intro 33755
intro 33756
mp 3360 6086 33757
intro 33758
dne 33759
mp 121 33754 33760
intro 33761
mp 3358 6086 6086
intro 33763
intro 33764
mp 3360 6086 33765
intro 33766
dne 33767
mp 3358 33762 33768
intro 33769
mp 3361 6086 6086
intro 33771
intro 33772
mp 3363 6086 33773
intro 33774
dne 33775
mp 3361 33770 33776
intro 33777
mp 3363 6086 27743
intro 33779
dne 33780
mp 3316 33778 33781
intro 33782
mp 3364 33783 6086
mp 33656 6086 33784
intro 33785
gen 33786
mp 3366 6086 33787
intro 33788
dne 33789
intro 33790
gen 33791
mp 33584 33640 33792
gen 33793
mp 3369 33567 33794
intro 33795
+ 29136 1
= 33797 69
imp 33798 89
all 33799
imp 33800 89
= 25 29136
imp 33802 89
all 33803
imp 33804 89
= 113 29951
imp 33806 89
all 33807
imp 33808 89
+ 29951 1
= 33810 5
imp 33811 89
all 33812
imp 33813 89
imp 33814 121
imp 33809 33815
spec 28616 29133 28617
spec 33816 59 33817
= 5 29133
imp 17227 121
spec 110 5 6086
spec 33820 29133 33821
= 1 29136
refl 29133
law 33824
subst 33823 29133 5 29159 33825
mp 33819 33822 33826
mp 33805 33818 33827
= 33810 148
imp 33829 89
all 33830
imp 33831 89
imp 3316 33832
imp 30778 33833
= 147 29962
imp 33835 89
all 33836
imp 33837 89
imp 108 33838
imp 28666 33839
all 33840
= 13281 112
imp 33842 89
all 33843
imp 33844 89
+ 24295 1
= 33846 148
imp 33847 89
all 33848
imp 33849 89
imp 108 33850
imp 33845 33851
all 33852
all 33853
spec 157 5 6086
spec 33854 5 33855
spec 33841 51 33856
spec 33834 1 33857
mp 27778 33858 27780
mp 3316 33859 6086
mp 33801 33828 33860
intro 33861
gen 33862
gen 33863
mp 3347 33796 33864
intro 33865
+ 31682 1
= 33867 31680
imp 33868 89
all 33869
imp 33870 89
= 13296 18
imp 33872 89
all 33873
imp 33874 89
imp 33875 28613
all 33876
spec 166 5 6086
spec 33877 1 33878
spec 164 51 33879
= 169 31680
imp 33881 89
all 33882
imp 33883 89
= 33867 168
imp 33885 89
all 33886
imp 33887 89
+ 30113 1
= 33889 261
imp 33890 89
all 33891
imp 33892 89
= 33889 5
imp 33894 89
all 33895
imp 33896 89
imp 23695 33897
imp 33893 33898
+ 29313 1
= 33900 17
imp 33901 89
all 33902
imp 33903 89
= 33900 5
imp 33905 89
all 33906
imp 33907 89
imp 108 33908
imp 33904 33909
all 33910
spec 125 31680 6086
spec 33911 6 33912
spec 33899 31712 33913
= 31680 6
imp 31684 33897
spec 110 31680 6086
spec 33916 6 33917
subst 33513 6 29301 31701 33515
subst 31684 29301 6 33919 31681
mp 33915 33918 33920
mp 33888 33914 33921
= 7 31680
imp 33923 89
all 33924
imp 33925 89
= 372 168
imp 33927 89
all 33928
imp 33929 89
imp 186 23695
imp 33930 33931
spec 23708 193 23709
spec 33932 31712 33933
mp 173 33934 6086
= 193 31712
imp 31711 186
spec 110 193 6086
spec 33937 31712 33938
subst 31715 31712 356 31714 31729
subst 31711 356 31712 33940 31731
mp 33936 33939 33941
mp 33926 33935 33942
mp 33884 33922 33943
mp 33871 33880 33944
intro 33945
gen 33946
gen 33947
mp 3340 33866 33948
intro 33949
= 22128 811
imp 33951 89
all 33952
imp 33953 89
* 112 64
= 33955 69
spec 33952 64 6086
* 127 24290
= 33958 1
* 3325 5
* 29962 17
= 33961 31083
refl 33960
law 33963
subst 33962 3325 17 6086 33964
= 1 33961
spec 30468 1 30469
spec 29997 5 33967
subst 33966 33960 33955 33968 33964
subst 33959 33960 69 33965 33969
mp 33956 33957 33970
intro 33971
mp 33954 6086 33972
intro 33973
gen 33974
mp 3328 6086 33975
intro 33976
dne 33977
intro 33978
gen 33979
gen 33980
gen 33981
mp 3337 33950 33982
intro 33983
+ 31245 1
= 33985 69
imp 33986 89
all 33987
imp 33988 89
= 356 31245
imp 33990 89
all 33991
imp 33992 89
= 33985 5
imp 33994 89
all 33995
imp 33996 89
imp 33997 3316
imp 33993 33998
spec 33621 31245 33622
spec 33999 59 34000
= 51 31245
= 51 1
imp 34003 3316
spec 110 51 6086
spec 34004 31245 34005
= 1 31245
refl 31245
law 34008
subst 34007 31245 51 31260 34009
mp 34002 34006 34010
mp 33993 34001 34011
= 33985 148
imp 34013 89
all 34014
imp 34015 89
imp 3316 34016
imp 3528 34017
= 28677 29962
imp 34019 89
all 34020
imp 34021 89
imp 108 34022
imp 3414 34023
all 34024
spec 28692 5 28693
spec 34025 51 34026
spec 34018 1 34027
mp 3312 34028 6086
mp 3316 34029 6086
mp 33989 34012 34030
intro 34031
intro 34032
gen 34033
gen 34034
mp 3324 33984 34035
intro 34036
imp 97 3307
spec 175 0 6086
spec 34038 1 34039
mp 97 34040 30738
gen 34041
mp 3308 34037 34042
intro 34043
= 51 459
imp 34045 89
all 34046
imp 34047 89
imp 34048 89
imp 458 34049
imp 34050 89
= 51 300
imp 34052 89
all 34053
imp 34054 89
imp 34055 89
imp 298 34056
imp 34057 89
= 51 483
imp 34059 89
all 34060
imp 34061 89
imp 34062 89
imp 481 34063
imp 34064 89
imp 34058 34065
imp 3288 34066
all 34067
all 34068
imp 34051 89
imp 34069 34070
imp 34071 89
imp 34072 89
imp 34051 34073
imp 34074 89
imp 34075 89
all 34076
imp 34077 89
spec 3301 51 6086
s 31245
= 454 34080
imp 34081 89
all 34082
imp 34083 89
* 1 34080
+ 34085 51
= 51 34086
imp 34087 89
all 34088
imp 34089 89
imp 34090 89
imp 34084 34091
imp 34092 89
* 168 51
s 34094
= 7 34095
imp 34096 89
all 34097
imp 34098 89
* 1 34095
+ 34100 5
= 51 34101
imp 34102 89
all 34103
imp 34104 89
imp 34105 89
imp 34099 34106
imp 34107 89
* 475 51
s 34109
= 474 34110
imp 34111 89
all 34112
imp 34113 89
* 1 34110
+ 34115 472
= 51 34116
imp 34117 89
all 34118
imp 34119 89
imp 34120 89
imp 34114 34121
imp 34122 89
imp 34108 34123
imp 3288 34124
all 34125
all 34126
imp 34093 89
imp 34127 34128
imp 34129 89
imp 34130 89
imp 34093 34131
imp 34132 89
spec 34076 51 6086
+ 453 0
= 34135 34080
spec 34082 0 6086
= 34135 1
+ 51 51
= 1 34080
= 34080 1
= 1 34139
= 34139 1
+ 51 0
s 34144
= 34145 193
add0 51
law 34147
refl 34145
law 34149
subst 34146 34144 51 34148 34150
addS 51 0
law 34152
subst 34143 34145 453 34151 34153
refl 34139
law 34155
subst 34142 34139 453 34154 34156
= 34080 193
refl 34080
law 34159
subst 34158 31245 51 31260 34160
subst 34141 453 34139 34157 34161
subst 34140 34080 34139 34162 34160
+ 34139 0
add0 34139
law 34165
= 34135 31717
refl 34135
law 34168
subst 34167 453 34139 34157 34169
subst 34138 34164 34139 34166 34170
subst 34138 34139 34080 34163 34171
mp 34136 34137 34172
intro 34173
mp 34084 6086 34174
* 0 34080
+ 34176 51
= 51 34177
spec 34088 0 6086
= 1 34177
= 34177 1
+ 0 51
spec 3 51 6086
= 34177 31712
= 34176 1
* 0 34139
spec 49 34139 6086
= 34176 48
refl 34176
law 34189
subst 34188 34080 34139 34162 34190
subst 34185 34186 0 34187 34191
refl 34177
law 34193
subst 34184 34176 0 34192 34194
subst 34181 34182 51 34183 34195
subst 34180 34177 51 34196 34194
mp 34178 34179 34197
intro 34198
mp 34090 34175 34199
intro 34200
mp 34093 6086 34201
mp 34127 6086 27842
mp 34093 34203 34201
intro 34204
mp 34130 34202 34205
intro 34206
mp 34133 34134 34207
intro 34208
mp 34078 34079 34209
intro 34210
mp 3303 34044 34211
intro 34212
imp 204 89
spec 236 1 6086
spec 235 5 34215
mp 34214 34216 6086
mp 186 6086 34217
intro 34218
dne 34219
intro 34220
gen 34221
gen 34222
mp 3284 34213 34223
intro 34224
spec 23992 0 24045
mp 384 34226 6086
mp 371 34227 6086
intro 34228
mp 3261 6086 6086
intro 34230
intro 34231
mp 3263 6086 34232
intro 34233
dne 34234
mp 3261 34229 34235
intro 34236
mp 3263 6086 24052
intro 34238
dne 34239
mp 384 34237 34240
intro 34241
mp 3264 6086 6086
intro 34243
intro 34244
mp 3266 6086 34245
intro 34246
dne 34247
mp 3264 34242 34248
intro 34249
mp 371 6086 6086
intro 34251
intro 34252
mp 3266 6086 34253
intro 34254
dne 34255
mp 371 34250 34256
intro 34257
mp 3267 34258 6086
mp 632 6086 34259
intro 34260
gen 34261
mp 3269 6086 34262
intro 34263
dne 34264
mp 4088 6086 34265
intro 34266
gen 34267
mp 3272 6086 34268
intro 34269
dne 34270
intro 34271
gen 34272
gen 34273
gen 34274
gen 34275
gen 34276
gen 34277
mp 3280 34225 34278
intro 34279
imp 18786 89
imp 18977 6906
imp 34282 89
imp 34283 89
imp 18875 34284
imp 34285 89
imp 34286 89
all 34287
imp 34288 89
imp 34289 89
all 34290
imp 34291 89
= 169 23867
imp 34293 89
all 34294
imp 34295 89
+ 23872 17
= 127 34297
imp 34298 89
all 34299
imp 34300 89
imp 34301 89
imp 34296 34302
imp 34303 89
= 852 23759
imp 34305 89
all 34306
imp 34307 89
+ 23764 18
= 127 34309
imp 34310 89
all 34311
imp 34312 89
imp 34313 89
imp 34308 34314
imp 34315 89
imp 34316 89
imp 18977 34317
imp 34318 89
imp 34319 89
imp 34304 34320
imp 34321 89
imp 34322 89
all 34323
imp 34324 89
imp 34325 89
all 34326
= 239 238
imp 34328 89
all 34329
imp 34330 89
spec 2771 112 6086
spec 92 261 6086
mp 34331 34332 34333
imp 19931 9095
imp 34335 89
imp 34336 89
imp 19833 34337
imp 34338 89
imp 34339 89
all 34340
imp 34341 89
imp 34342 89
all 34343
imp 34344 89
imp 20142 11135
imp 34346 89
imp 34347 89
imp 20044 34348
imp 34349 89
imp 34350 89
all 34351
imp 34352 89
imp 34353 89
all 34354
imp 34355 89
imp 3985 19822
imp 34357 89
imp 34358 89
imp 371 34359
imp 34360 89
imp 34361 89
all 34362
imp 34363 89
imp 34364 89
all 34365
imp 34366 89
= 240 25
imp 34368 89
imp 19931 34369
imp 34370 89
imp 34371 89
imp 34367 34372
imp 34373 89
imp 34374 89
all 34375
imp 34376 89
spec 34354 5 6086
spec 34375 1 6086
= 240 364
imp 34380 89
all 34381
imp 34382 89
imp 34383 89
imp 362 34384
imp 34385 89
= 240 1731
imp 34387 89
all 34388
imp 34389 89
imp 34390 89
imp 1729 34391
imp 34392 89
= 411 861
imp 34394 89
all 34395
imp 34396 89
imp 34397 89
imp 859 34398
imp 34399 89
imp 34400 89
imp 18596 34401
imp 34402 89
imp 34403 89
imp 26885 34404
imp 34405 89
imp 34406 89
all 34407
imp 34408 89
imp 34409 89
all 34410
imp 34411 89
imp 1742 34412
all 34413
imp 34414 89
imp 34393 34415
imp 34416 89
imp 34417 89
imp 34386 34418
imp 34419 89
imp 34420 89
all 34421
imp 34422 89
spec 18873 112 6086
= 356 23994
imp 34425 89
all 34426
imp 34427 89
+ 23999 0
= 127 34429
imp 34430 89
all 34431
imp 34432 89
imp 34433 89
imp 34428 34434
imp 34435 89
= 852 26453
imp 34437 89
all 34438
imp 34439 89
+ 26458 18
= 426 34441
imp 34442 89
all 34443
imp 34444 89
imp 34445 89
imp 34440 34446
imp 34447 89
imp 34448 89
imp 2891 34449
imp 34450 89
imp 34451 89
imp 26874 34452
imp 34453 89
imp 34454 89
all 34455
imp 34456 89
imp 34457 89
all 34458
imp 34459 89
imp 1488 34460
all 34461
imp 34462 89
imp 34304 34463
imp 34464 89
imp 34465 89
imp 34436 34466
imp 34467 89
spec 34421 17 6086
mp 34436 6086 6086
mp 34304 6086 6086
* 853 426
s 34472
= 852 34473
imp 34474 89
all 34475
imp 34476 89
* 1 34473
+ 34478 18
= 411 34479
imp 34480 89
all 34481
imp 34482 89
imp 34483 89
imp 34477 34484
imp 34485 89
imp 34486 89
imp 18596 34487
imp 34488 89
imp 34489 89
imp 27107 34490
imp 34491 89
imp 34492 89
all 34493
imp 34494 89
imp 34495 89
all 34496
imp 34497 89
imp 4780 34498
spec 34499 1 6086
imp 23691 186
imp 564 34501
spec 30733 568 30734
spec 34502 569 34503
mp 1488 34504 6086
mp 23683 34505 23713
mp 4937 34500 34506
intro 34507
gen 34508
mp 34462 34471 34509
intro 34510
mp 34465 34470 34511
intro 34512
mp 34468 34469 34513
intro 34514
mp 34423 34424 34515
intro 34516
mp 18875 6086 34517
mp 18977 6086 6086
= 9106 23788
imp 34520 89
all 34521
imp 34522 89
+ 23793 568
= 240 34524
imp 34525 89
all 34526
imp 34527 89
imp 34528 89
imp 34523 34529
imp 34530 89
imp 23813 17180
imp 34531 34532
* 9107 240
s 34534
= 169 34535
imp 34536 89
all 34537
imp 34538 89
* 1 34535
+ 34540 17
= 568 34541
imp 34542 89
all 34543
imp 34544 89
imp 34545 89
imp 34539 34546
imp 34547 89
= 7 34535
imp 34549 89
all 34550
imp 34551 89
+ 34540 5
= 568 34553
imp 34554 89
all 34555
imp 34556 89
imp 34557 89
imp 34552 34558
imp 34559 89
imp 34560 104
imp 34548 34561
all 34562
spec 26878 241 26899
spec 34563 127 34564
spec 34533 8 34565
mp 23772 34566 6086
mp 34316 34567 6086
mp 6905 34519 34568
intro 34569
mp 34283 34518 34570
intro 34571
mp 34286 34379 34572
intro 34573
mp 34377 34378 34574
intro 34575
intro 34576
mp 34316 6086 6086
intro 34578
intro 34579
mp 34318 6086 34580
intro 34581
dne 34582
mp 34316 34577 34583
intro 34584
intro 34519
intro 34586
mp 34318 6086 34587
intro 34588
dne 34589
mp 18977 34585 34590
intro 34591
mp 34319 6086 6086
intro 34593
intro 34594
mp 34321 6086 34595
intro 34596
dne 34597
mp 34319 34592 34598
intro 34599
intro 34471
intro 34601
mp 34321 6086 34602
intro 34603
dne 34604
mp 34304 34600 34605
intro 34606
mp 34322 34607 6086
mp 34356 6086 34608
intro 34609
gen 34610
mp 34324 6086 34611
intro 34612
dne 34613
mp 34345 6086 34614
intro 34615
gen 34616
mp 34327 34334 34617
intro 34618
dne 34619
intro 34620
mp 2772 6086 6086
intro 34622
intro 34623
mp 2774 6086 34624
intro 34625
dne 34626
mp 2772 34621 34627
intro 34628
mp 2774 6086 23916
intro 34630
dne 34631
mp 1237 34629 34632
intro 34633
mp 2775 6086 6086
intro 34635
intro 34636
mp 2777 6086 34637
intro 34638
dne 34639
mp 2775 34634 34640
intro 34641
mp 2777 6086 34253
intro 34643
dne 34644
mp 371 34642 34645
intro 34646
mp 2778 34647 6086
mp 34292 6086 34648
intro 34649
gen 34650
mp 2780 6086 34651
intro 34652
dne 34653
mp 34281 6086 34654
intro 34655
gen 34656
mp 2783 6086 34657
intro 34658
dne 34659
intro 34660
gen 34661
gen 34662
gen 34663
gen 34664
gen 34665
gen 34666
gen 34667
mp 3102 34280 34668
intro 34669
s 450
+ 34671 1
= 34672 627
imp 34673 89
all 34674
imp 34675 89
imp 6224 11101
imp 34677 89
imp 34678 89
imp 1087 34679
imp 34680 89
imp 34681 89
imp 11069 34682
imp 34683 89
imp 34684 89
imp 11039 34685
imp 34686 89
imp 34687 89
all 34688
imp 34689 89
imp 34690 89
all 34691
imp 34692 89
imp 34693 89
all 34694
imp 34695 89
imp 34696 89
all 34697
imp 34698 89
imp 34699 89
all 34700
imp 34701 89
imp 34676 34702
imp 34676 89
imp 34704 191
imp 34705 89
imp 34703 34706
imp 34707 89
imp 34708 869
imp 34709 89
imp 34710 89
imp 336 34711
imp 34712 89
imp 34713 89
all 34714
imp 34715 89
imp 34716 89
all 34717
imp 34718 89
imp 1742 34719
all 34720
imp 34721 89
imp 4806 34722
imp 34723 89
imp 34724 89
imp 371 34725
imp 34726 89
imp 34727 89
all 34728
imp 34729 89
imp 34730 89
all 34731
imp 34732 89
s 13188
+ 34734 1
= 34735 411
imp 34736 89
all 34737
imp 34738 89
= 4360 627
imp 34740 89
all 34741
imp 34742 89
= 18887 934
imp 34743 34744
= 634 449
imp 34746 89
all 34747
imp 34748 89
imp 34749 436
imp 34750 89
imp 34745 34751
imp 34752 89
= 18643 449
imp 34754 89
all 34755
imp 34756 89
imp 34757 447
= 11158 525
imp 18673 18906
imp 34760 89
imp 34761 89
imp 34759 34762
imp 34763 89
imp 34764 89
all 34765
imp 34766 89
imp 34767 89
all 34768
imp 34769 89
imp 34770 89
all 34771
imp 34772 89
imp 34773 89
all 34774
imp 34775 89
imp 34743 34776
imp 34777 89
imp 34758 34778
imp 34779 89
imp 3006 18710
all 34781
all 34782
imp 34783 3022
imp 34784 89
imp 34785 89
imp 466 34786
imp 34787 89
imp 34788 89
all 34789
imp 34790 89
imp 34791 89
all 34792
imp 34793 89
* 648 415
s 34795
= 7 34796
imp 34797 89
all 34798
imp 34799 89
* 1 34796
+ 34801 5
= 765 34802
imp 34803 89
all 34804
imp 34805 89
imp 34806 89
imp 34800 34807
imp 34808 89
imp 34809 815
imp 34810 89
imp 34811 89
imp 34794 34812
imp 34813 89
imp 34814 89
imp 3002 34815
imp 34816 89
imp 34817 89
imp 34780 34818
imp 34819 89
imp 34820 89
imp 34753 34821
imp 34822 89
imp 34823 89
all 34824
imp 34825 89
imp 34826 89
all 34827
imp 34828 89
imp 34829 89
all 34830
imp 34831 89
imp 34832 89
all 34833
imp 34834 89
imp 34835 89
all 34836
imp 34837 89
imp 34739 34838
imp 34739 89
imp 34840 191
imp 34841 89
imp 34839 34842
imp 34843 89
imp 34844 18776
imp 34845 89
imp 34846 89
imp 34733 34847
imp 34848 89
imp 34849 89
all 34850
imp 34851 89
imp 34852 89
all 34853
imp 34854 89
s 2499
+ 34856 1
= 34857 415
imp 34858 89
all 34859
imp 34860 89
imp 21373 11710
imp 34862 89
imp 34863 89
imp 1087 34864
imp 34865 89
imp 34866 89
imp 11692 34867
imp 34868 89
imp 34869 89
imp 11662 34870
imp 34871 89
imp 34872 89
all 34873
imp 34874 89
imp 34875 89
all 34876
imp 34877 89
imp 34878 89
all 34879
imp 34880 89
imp 34881 89
all 34882
imp 34883 89
imp 34884 89
all 34885
imp 34886 89
imp 34861 34887
imp 34861 89
imp 34889 191
imp 34890 89
imp 34888 34891
imp 34892 89
imp 34893 869
imp 34894 89
imp 34895 89
imp 336 34896
imp 34897 89
imp 34898 89
all 34899
imp 34900 89
imp 34901 89
all 34902
imp 34903 89
imp 6618 34904
all 34905
imp 34906 89
imp 4019 34907
imp 34908 89
imp 34909 89
imp 371 34910
imp 34911 89
imp 34912 89
all 34913
imp 34914 89
imp 34915 89
all 34916
imp 34917 89
imp 34918 16019
imp 34919 89
imp 34920 89
all 34921
imp 34922 89
imp 34923 89
all 34924
imp 34925 89
imp 16016 34317
imp 34927 89
imp 34928 89
imp 34304 34929
imp 34930 89
imp 34931 89
all 34932
imp 34933 89
imp 34934 89
all 34935
spec 2216 112 6086
mp 34331 34937 34333
s 2425
+ 34939 1
= 34940 765
imp 34941 89
all 34942
imp 34943 89
imp 1091 1358
all 34945
all 34946
imp 34947 1127
imp 34948 89
imp 34949 89
imp 466 34950
imp 34951 89
imp 34952 89
all 34953
imp 34954 89
imp 34955 89
all 34956
imp 34957 89
imp 34958 12016
imp 34959 89
imp 34960 89
imp 1087 34961
imp 34962 89
imp 34963 89
imp 11984 34964
imp 34965 89
imp 34966 89
imp 11954 34967
imp 34968 89
imp 34969 89
all 34970
imp 34971 89
imp 34972 89
all 34973
imp 34974 89
imp 34975 89
all 34976
imp 34977 89
imp 34978 89
all 34979
imp 34980 89
imp 34981 89
all 34982
imp 34983 89
imp 34944 34984
imp 34944 89
imp 34986 191
imp 34987 89
imp 34985 34988
imp 34989 89
imp 34990 869
imp 34991 89
imp 34992 89
imp 336 34993
imp 34994 89
imp 34995 89
all 34996
imp 34997 89
imp 34998 89
all 34999
imp 35000 89
imp 410 35001
all 35002
imp 35003 89
imp 4134 35004
imp 35005 89
imp 35006 89
imp 371 35007
imp 35008 89
imp 35009 89
all 35010
imp 35011 89
imp 35012 89
all 35013
imp 35014 89
imp 16224 9095
imp 35016 89
imp 35017 89
imp 35015 35018
imp 35019 89
imp 35020 89
all 35021
imp 35022 89
imp 35023 89
all 35024
imp 35025 89
imp 1257 11284
all 35027
imp 35028 89
imp 1126 35029
imp 35030 89
imp 35031 89
imp 371 35032
imp 35033 89
imp 35034 89
all 35035
imp 35036 89
imp 35037 89
all 35038
imp 35039 89
imp 17685 11135
imp 35041 89
imp 35042 89
imp 35040 35043
imp 35044 89
imp 35045 89
all 35046
imp 35047 89
imp 35048 89
all 35049
imp 35050 89
imp 3985 35004
imp 35052 89
imp 35053 89
imp 371 35054
imp 35055 89
imp 35056 89
all 35057
imp 35058 89
imp 35059 89
all 35060
imp 35061 89
imp 16224 34369
imp 35063 89
imp 35064 89
imp 35062 35065
imp 35066 89
imp 35067 89
all 35068
imp 35069 89
spec 35049 5 6086
spec 35068 1 6086
imp 34708 34401
imp 35073 89
imp 35074 89
imp 26885 35075
imp 35076 89
imp 35077 89
all 35078
imp 35079 89
imp 35080 89
all 35081
imp 35082 89
imp 1742 35083
all 35084
imp 35085 89
imp 34393 35086
imp 35087 89
imp 35088 89
imp 34386 35089
imp 35090 89
imp 35091 89
all 35092
imp 35093 89
spec 34916 112 6086
imp 2370 34449
imp 35096 89
imp 35097 89
imp 26874 35098
imp 35099 89
imp 35100 89
all 35101
imp 35102 89
imp 35103 89
all 35104
imp 35105 89
imp 1488 35106
all 35107
imp 35108 89
imp 34304 35109
imp 35110 89
imp 35111 89
imp 34436 35112
imp 35113 89
spec 35092 17 6086
imp 34708 34487
imp 35116 89
imp 35117 89
imp 27107 35118
imp 35119 89
imp 35120 89
all 35121
imp 35122 89
imp 35123 89
all 35124
imp 35125 89
imp 4780 35126
spec 35127 1 6086
mp 4937 35128 34506
intro 35129
gen 35130
mp 35108 34471 35131
intro 35132
mp 35111 34470 35133
intro 35134
mp 35114 35115 35135
intro 35136
mp 35094 35095 35137
intro 35138
mp 34918 6086 35139
mp 6905 18104 34568
intro 35141
mp 16018 35140 35142
intro 35143
mp 34920 35072 35144
intro 35145
mp 35070 35071 35146
intro 35147
intro 35148
mp 34927 6086 34580
intro 35150
dne 35151
mp 34316 35149 35152
intro 35153
mp 34927 6086 18106
intro 35155
dne 35156
mp 16016 35154 35157
intro 35158
mp 34928 6086 6086
intro 35160
intro 35161
mp 34930 6086 35162
intro 35163
dne 35164
mp 34928 35159 35165
intro 35166
mp 34930 6086 34602
intro 35168
dne 35169
mp 34304 35167 35170
intro 35171
mp 34931 35172 6086
mp 35051 6086 35173
intro 35174
gen 35175
mp 34933 6086 35176
intro 35177
dne 35178
mp 35026 6086 35179
intro 35180
gen 35181
mp 34936 34938 35182
intro 35183
dne 35184
intro 35185
mp 2217 6086 6086
intro 35187
intro 35188
mp 2219 6086 35189
intro 35190
dne 35191
mp 2217 35186 35192
intro 35193
mp 2219 6086 23916
intro 35195
dne 35196
mp 1237 35194 35197
intro 35198
mp 2220 6086 6086
intro 35200
intro 35201
mp 2222 6086 35202
intro 35203
dne 35204
mp 2220 35199 35205
intro 35206
mp 2222 6086 34253
intro 35208
dne 35209
mp 371 35207 35210
intro 35211
mp 2223 35212 6086
mp 34926 6086 35213
intro 35214
gen 35215
mp 2225 6086 35216
intro 35217
dne 35218
mp 34855 6086 35219
intro 35220
gen 35221
mp 2228 6086 35222
intro 35223
dne 35224
intro 35225
gen 35226
gen 35227
gen 35228
gen 35229
gen 35230
gen 35231
gen 35232
mp 2650 34670 35233
intro 35234
imp 9595 5662
all 35236
imp 35237 89
imp 9591 35238
imp 35239 89
imp 35240 89
imp 371 35241
imp 35242 89
imp 35243 89
all 35244
imp 35245 89
imp 35246 89
all 35247
imp 35248 89
imp 35249 869
imp 35250 89
imp 35251 89
imp 336 35252
imp 35253 89
imp 35254 89
all 35255
imp 35256 89
imp 35257 89
all 35258
imp 35259 89
imp 1742 35260
all 35261
imp 35262 89
imp 4806 35263
imp 35264 89
imp 35265 89
imp 371 35266
imp 35267 89
imp 35268 89
all 35269
imp 35270 89
imp 35271 89
all 35272
imp 35273 89
imp 6618 16144
all 35275
imp 35276 89
imp 23283 35277
imp 35278 89
imp 35279 89
imp 371 35280
imp 35281 89
imp 35282 89
all 35283
imp 35284 89
imp 35285 89
all 35286
imp 35287 89
imp 35288 18776
imp 35289 89
imp 35290 89
imp 35274 35291
imp 35292 89
imp 35293 89
all 35294
imp 35295 89
imp 35296 89
all 35297
imp 35298 89
imp 6618 9167
all 35300
imp 35301 89
imp 4019 35302
imp 35303 89
imp 35304 89
imp 371 35305
imp 35306 89
imp 35307 89
all 35308
imp 35309 89
imp 35310 89
all 35311
imp 35312 89
imp 405 15907
imp 35314 89
imp 35315 89
imp 371 35316
imp 35317 89
imp 35318 89
all 35319
imp 35320 89
imp 35321 89
all 35322
imp 35323 89
imp 35324 6906
imp 35325 89
imp 35326 89
imp 35313 35327
imp 35328 89
imp 35329 89
all 35330
imp 35331 89
imp 35332 89
all 35333
imp 35334 89
imp 35324 34317
imp 35336 89
imp 35337 89
imp 34304 35338
imp 35339 89
imp 35340 89
all 35341
imp 35342 89
imp 35343 89
all 35344
spec 1459 112 6086
mp 34331 35346 34333
imp 410 9222
all 35348
imp 35349 89
imp 4134 35350
imp 35351 89
imp 35352 89
imp 371 35353
imp 35354 89
imp 35355 89
all 35356
imp 35357 89
imp 35358 89
all 35359
imp 35360 89
imp 17226 9095
imp 35362 89
imp 35363 89
imp 35361 35364
imp 35365 89
imp 35366 89
all 35367
imp 35368 89
imp 35369 89
all 35370
imp 35371 89
imp 9093 11135
imp 35373 89
imp 35374 89
imp 8956 35375
imp 35376 89
imp 35377 89
all 35378
imp 35379 89
imp 35380 89
all 35381
imp 35382 89
imp 3985 35350
imp 35384 89
imp 35385 89
imp 371 35386
imp 35387 89
imp 35388 89
all 35389
imp 35390 89
imp 35391 89
all 35392
imp 35393 89
imp 17226 34369
imp 35395 89
imp 35396 89
imp 35394 35397
imp 35398 89
imp 35399 89
all 35400
imp 35401 89
spec 35381 5 6086
spec 35400 1 6086
imp 35249 34401
imp 35405 89
imp 35406 89
imp 26885 35407
imp 35408 89
imp 35409 89
all 35410
imp 35411 89
imp 35412 89
all 35413
imp 35414 89
imp 1742 35415
all 35416
imp 35417 89
imp 34393 35418
imp 35419 89
imp 35420 89
imp 34386 35421
imp 35422 89
imp 35423 89
all 35424
imp 35425 89
spec 35311 112 6086
imp 1697 34449
imp 35428 89
imp 35429 89
imp 26874 35430
imp 35431 89
imp 35432 89
all 35433
imp 35434 89
imp 35435 89
all 35436
imp 35437 89
imp 1488 35438
all 35439
imp 35440 89
imp 34304 35441
imp 35442 89
imp 35443 89
imp 34436 35444
imp 35445 89
spec 35424 17 6086
imp 35249 34487
imp 35448 89
imp 35449 89
imp 27107 35450
imp 35451 89
imp 35452 89
all 35453
imp 35454 89
imp 35455 89
all 35456
imp 35457 89
imp 4780 35458
spec 35459 1 6086
mp 4937 35460 34506
intro 35461
gen 35462
mp 35440 34471 35463
intro 35464
mp 35443 34470 35465
intro 35466
mp 35446 35447 35467
intro 35468
mp 35426 35427 35469
intro 35470
mp 35313 6086 35471
mp 35324 6086 6086
mp 6905 35473 34568
intro 35474
mp 35326 35472 35475
intro 35476
mp 35329 35404 35477
intro 35478
mp 35402 35403 35479
intro 35480
intro 35481
mp 35336 6086 34580
intro 35483
dne 35484
mp 34316 35482 35485
intro 35486
intro 35473
intro 35488
mp 35336 6086 35489
intro 35490
dne 35491
mp 35324 35487 35492
intro 35493
mp 35337 6086 6086
intro 35495
intro 35496
mp 35339 6086 35497
intro 35498
dne 35499
mp 35337 35494 35500
intro 35501
mp 35339 6086 34602
intro 35503
dne 35504
mp 34304 35502 35505
intro 35506
mp 35340 35507 6086
mp 35383 6086 35508
intro 35509
gen 35510
mp 35342 6086 35511
intro 35512
dne 35513
mp 35372 6086 35514
intro 35515
gen 35516
mp 35345 35347 35517
intro 35518
dne 35519
intro 35520
mp 1460 6086 6086
intro 35522
intro 35523
mp 1462 6086 35524
intro 35525
dne 35526
mp 1460 35521 35527
intro 35528
mp 1462 6086 23916
intro 35530
dne 35531
mp 1237 35529 35532
intro 35533
mp 1463 6086 6086
intro 35535
intro 35536
mp 1465 6086 35537
intro 35538
dne 35539
mp 1463 35534 35540
intro 35541
mp 1465 6086 34253
intro 35543
dne 35544
mp 371 35542 35545
intro 35546
mp 1466 35547 6086
mp 35335 6086 35548
intro 35549
gen 35550
mp 1468 6086 35551
intro 35552
dne 35553
mp 35299 6086 35554
intro 35555
gen 35556
mp 1471 6086 35557
intro 35558
dne 35559
intro 35560
gen 35561
gen 35562
gen 35563
gen 35564
gen 35565
gen 35566
gen 35567
mp 2034 35235 35568
intro 35569
mp 1202 6086 6086
intro 35571
intro 35572
mp 1204 6086 35573
intro 35574
dne 35575
mp 1202 34229 35576
intro 35577
mp 1204 6086 24052
intro 35579
dne 35580
mp 384 35578 35581
intro 35582
mp 1205 6086 6086
intro 35584
intro 35585
mp 1207 6086 35586
intro 35587
dne 35588
mp 1205 35583 35589
intro 35590
mp 1207 6086 34253
intro 35592
dne 35593
mp 371 35591 35594
intro 35595
mp 1208 35596 6086
mp 632 6086 35597
intro 35598
gen 35599
mp 1210 6086 35600
intro 35601
dne 35602
mp 4088 6086 35603
intro 35604
gen 35605
mp 1213 6086 35606
intro 35607
dne 35608
intro 35609
gen 35610
gen 35611
gen 35612
gen 35613
gen 35614
gen 35615
mp 1221 35570 35616
intro 35617
mp 907 6086 6086
intro 35619
intro 35620
mp 909 6086 35621
intro 35622
dne 35623
mp 907 34229 35624
intro 35625
mp 909 6086 24052
intro 35627
dne 35628
mp 384 35626 35629
intro 35630
mp 910 6086 6086
intro 35632
intro 35633
mp 912 6086 35634
intro 35635
dne 35636
mp 910 35631 35637
intro 35638
mp 912 6086 34253
intro 35640
dne 35641
mp 371 35639 35642
intro 35643
mp 913 35644 6086
mp 632 6086 35645
intro 35646
gen 35647
mp 915 6086 35648
intro 35649
dne 35650
mp 4088 6086 35651
intro 35652
gen 35653
mp 918 6086 35654
intro 35655
dne 35656
intro 35657
gen 35658
gen 35659
gen 35660
gen 35661
gen 35662
gen 35663
mp 926 35618 35664
intro 35665
+ 3505 17
= 35667 240
imp 35668 89
all 35669
imp 35670 89
imp 35671 89
imp 327 35672
imp 35673 89
+ 28718 112
= 35675 568
imp 35676 89
all 35677
imp 35678 89
imp 35679 89
imp 28531 35680
imp 35681 89
= 7 27886
imp 35683 89
all 35684
imp 35685 89
+ 28718 5
= 35687 568
imp 35688 89
all 35689
imp 35690 89
imp 35691 89
imp 35686 35692
imp 35693 89
imp 35694 17227
imp 35682 35695
+ 28730 17
= 35697 426
imp 35698 89
all 35699
imp 35700 89
imp 35701 89
imp 27925 35702
imp 35703 89
= 7 27921
imp 35705 89
all 35706
imp 35707 89
+ 28730 5
= 35709 426
imp 35710 89
all 35711
imp 35712 89
imp 35713 89
imp 35708 35714
imp 35715 89
imp 35716 104
imp 35704 35717
all 35718
= 267 411
imp 35720 89
all 35721
imp 35722 89
imp 35723 89
imp 265 35724
imp 35725 89
= 279 411
imp 35727 89
all 35728
imp 35729 89
imp 35730 89
imp 278 35731
imp 35732 89
imp 35733 104
imp 35726 35734
all 35735
all 35736
spec 291 127 6086
spec 35737 293 35738
spec 35719 5 35739
spec 35696 1 35740
+ 27891 5
= 568 35742
imp 35743 89
all 35744
imp 35745 89
imp 35746 89
imp 35686 35747
imp 35748 89
imp 35749 35694
+ 28752 5
= 35751 426
imp 35752 89
all 35753
imp 35754 89
imp 35755 89
imp 3552 35756
imp 35757 89
imp 3561 35758
all 35759
= 411 300
imp 35761 89
all 35762
imp 35763 89
imp 35764 89
imp 298 35765
imp 35766 89
= 309 411
imp 35768 89
all 35769
imp 35770 89
imp 35771 89
imp 298 35772
imp 35773 89
imp 35767 35774
all 35775
all 35776
spec 320 127 6086
spec 35777 112 35778
spec 35760 17 35779
spec 35750 5 35780
mp 336 35781 6086
mp 35674 35741 35782
spec 35750 1 35780
mp 348 35784 6086
mp 33263 35783 35785
intro 35786
intro 35787
gen 35788
gen 35789
gen 35790
gen 35791
gen 35792
mp 355 35666 35793
intro 35794
mp 306 6086 33313
intro 35796
dne 35797
mp 298 6086 35798
spec 35669 1 6086
= 33325 1
subst 35801 300 127 28470 33332
mp 310 35800 35802
intro 35803
mp 35671 6086 35804
intro 35805
gen 35806
mp 303 28463 35807
intro 35808
dne 35809
mp 313 35799 35810
intro 35811
intro 35812
gen 35813
gen 35814
gen 35815
gen 35816
mp 321 35795 35817
intro 35818
imp 251 89
all 35820
= 247 33471
= 13273 13360
imp 35823 20928
spec 25456 17 25457
spec 35824 246 35825
+ 23498 127
= 35827 1
+ 25698 112
+ 23498 112
= 35829 35830
imp 3351 17227
imp 121 35832
spec 214 5 6086
spec 35833 1 35834
= 372 241
imp 35836 89
all 35837
imp 35838 89
= 239 569
imp 35840 89
all 35841
imp 35842 89
+ 3804 112
= 35844 568
+ 25698 127
= 35846 568
imp 35847 204
imp 35845 35848
imp 35843 35849
= 495 1723
imp 35851 89
all 35852
imp 35853 89
+ 570 127
= 35855 426
* 569 1
+ 35857 240
= 35858 426
imp 35859 204
imp 35856 35860
imp 35854 35861
all 35862
= 9106 794
imp 35864 89
all 35865
imp 35866 89
+ 1724 240
= 35868 411
* 1723 1
+ 35870 17
= 35871 411
imp 35872 204
imp 35869 35873
imp 35867 35874
all 35875
all 35876
= 239 390
imp 35878 89
all 35879
imp 35880 89
+ 4005 112
= 35882 389
* 794 1
+ 35884 17
= 35885 389
imp 35886 204
imp 35883 35887
imp 35881 35888
all 35889
all 35890
all 35891
= 247 406
= 250 406
imp 35894 204
imp 35893 35895
imp 245 35896
all 35897
all 35898
all 35899
all 35900
spec 259 240 6086
spec 35901 127 35902
spec 35892 17 35903
spec 35877 112 35904
spec 35863 1 35905
spec 35850 5 35906
mp 35839 35907 6086
mp 251 35908 6086
mp 248 35909 6086
mp 108 35835 35910
= 495 569
imp 35912 89
all 35913
imp 35914 89
= 35827 568
= 35829 568
imp 35917 3351
imp 35916 35918
imp 35915 35919
= 9106 1723
imp 35921 89
all 35922
imp 35923 89
+ 570 240
= 35925 426
+ 35857 127
= 35927 426
imp 35928 204
imp 35926 35929
imp 35924 35930
all 35931
= 3874 794
imp 35933 89
all 35934
imp 35935 89
+ 1724 568
= 35937 411
imp 35938 35873
imp 35936 35939
all 35940
all 35941
spec 35892 112 35903
spec 35942 17 35943
spec 35932 5 35944
spec 35920 1 35945
mp 245 35946 6086
mp 248 35947 6086
mp 251 35948 6086
mp 204 35911 35949
subst 5473 5 1 35950 6095
subst 6098 1 5 35951 6578
refl 33471
law 35953
subst 35831 5 1 35952 35954
= 1 35844
refl 250
law 35957
subst 35956 250 240 6086 35958
subst 20930 250 33471 35955 35959
subst 35828 240 33471 35960 6086
mp 35822 35826 35961
mp 19819 6086 35962
intro 35963
gen 35964
mp 35821 6086 35965
intro 35966
dne 35967
mp 37 6086 35968
intro 35969
gen 35970
mp 270 6086 35971
intro 35972
dne 35973
intro 35974
mp 283 6086 6086
intro 35976
intro 35977
mp 285 6086 35978
intro 35979
dne 35980
mp 283 35975 35981
intro 35982
mp 285 6086 33551
intro 35984
dne 35985
mp 278 35983 35986
intro 35987
mp 286 35988 6086
intro 35989
mp 271 6086 6086
intro 35991
intro 35992
mp 273 6086 35993
intro 35994
dne 35995
mp 271 35990 35996
intro 35997
mp 265 6086 6086
intro 35999
intro 36000
mp 273 6086 36001
intro 36002
dne 36003
mp 265 35998 36004
intro 36005
mp 274 36006 6086
intro 36007
intro 36008
gen 36009
gen 36010
gen 36011
gen 36012
mp 292 35819 36013
intro 36014
s 35827
+ 36016 1
= 36017 35827
imp 36018 89
all 36019
imp 36020 89
spec 181 247 6086
+ 35844 1
= 36023 35827
imp 36024 89
all 36025
imp 36026 89
= 36017 35844
imp 36028 89
all 36029
imp 36030 89
+ 23866 240
s 36032
+ 36033 1
* 569 17
+ 36035 127
= 36034 36036
imp 36037 89
all 36038
imp 36039 89
+ 36036 1
= 36041 5
imp 36042 89
all 36043
imp 36044 89
= 36034 5
imp 36046 89
all 36047
imp 36048 89
imp 36045 36049
imp 36040 36050
* 1723 127
+ 36052 568
s 36053
+ 36054 1
= 36055 17
imp 36056 89
all 36057
imp 36058 89
= 36055 5
imp 36060 89
all 36061
imp 36062 89
imp 108 36063
imp 36059 36064
all 36065
s 247
spec 125 36067 6086
spec 36066 250 36068
spec 36051 247 36069
+ 23498 241
+ 36071 1
= 36072 35844
imp 36073 89
all 36074
imp 36075 89
= 36017 36071
imp 36077 89
all 36078
imp 36079 89
+ 23866 569
= 36034 36081
imp 36082 89
all 36083
imp 36084 89
+ 36081 1
= 36086 5
imp 36087 89
all 36088
imp 36089 89
imp 36090 36049
imp 36085 36091
spec 36066 33507 36068
spec 36092 250 36093
+ 23498 238
+ 36095 1
= 36096 36071
imp 36097 89
all 36098
imp 36099 89
= 36017 36095
imp 36101 89
all 36102
imp 36103 89
+ 23866 241
= 36034 36105
imp 36106 89
all 36107
imp 36108 89
+ 36105 1
= 36110 5
imp 36111 89
all 36112
imp 36113 89
imp 36114 36049
imp 36109 36115
+ 246 261
spec 36066 36117 36068
spec 36116 33507 36118
= 36067 36117
= 36016 1
imp 36121 36049
spec 110 36067 6086
spec 36122 36117 36123
= 1 36095
addS 246 112
law 36126
refl 36117
law 36128
subst 36125 36117 36067 36127 36129
mp 36120 36124 36130
mp 36104 36119 36131
+ 23498 1
= 36133 23498
imp 36134 89
all 36135
imp 36136 89
+ 23866 1
= 36138 23866
imp 36139 89
all 36140
imp 36141 89
+ 23866 5
= 36110 36143
imp 36144 89
all 36145
imp 36146 89
imp 24175 36147
imp 36142 36148
+ 36052 1
= 36150 36052
imp 36151 89
all 36152
imp 36153 89
+ 36052 17
+ 36155 1
+ 36052 5
= 36156 36157
imp 36158 89
all 36159
imp 36160 89
imp 108 36161
imp 36154 36162
all 36163
+ 26903 1
= 36165 112
imp 36166 89
all 36167
imp 36168 89
+ 26903 17
+ 36170 1
= 36171 135
imp 36172 89
all 36173
imp 36174 89
imp 108 36175
imp 36169 36176
all 36177
all 36178
spec 144 246 6086
spec 36179 246 36180
spec 36164 261 36181
spec 36149 238 36182
spec 92 246 6086
mp 36137 36183 36184
mp 245 36185 6086
mp 36100 36132 36186
mp 36080 36094 36187
+ 3804 1
= 36189 35844
imp 36190 89
all 36191
imp 36192 89
= 36072 3804
imp 36194 89
all 36195
imp 36196 89
= 36086 36035
imp 36198 89
all 36199
imp 36200 89
+ 36035 1
= 36202 5
imp 36203 89
all 36204
imp 36205 89
imp 36206 36090
imp 36201 36207
+ 36052 1723
+ 36209 1
= 36210 17
imp 36211 89
all 36212
imp 36213 89
= 36210 5
imp 36215 89
all 36216
imp 36217 89
imp 108 36218
imp 36214 36219
all 36220
spec 125 33507 6086
spec 36221 249 36222
spec 36208 250 36223
* 241 168
+ 36225 1
= 36226 3804
imp 36227 89
all 36228
imp 36229 89
= 36072 36225
imp 36231 89
all 36232
imp 36233 89
* 569 261
= 36086 36235
imp 36236 89
all 36237
imp 36238 89
+ 36235 1
= 36240 5
imp 36241 89
all 36242
imp 36243 89
imp 36244 36090
imp 36239 36245
spec 36221 33503 36222
spec 36246 249 36247
= 33507 33503
= 36071 1
imp 36250 36090
spec 110 33507 6086
spec 36251 33503 36252
= 1 36225
mulS 238 5
law 36255
refl 33503
law 36257
subst 36254 33503 33507 36256 36258
mp 36249 36253 36259
mp 36234 36248 36260
= 36240 570
imp 36262 89
all 36263
imp 36264 89
imp 23695 36265
imp 23865 36266
= 3874 1723
imp 36268 89
all 36269
imp 36270 89
* 1723 17
+ 36272 1
= 36273 1724
imp 36274 89
all 36275
imp 36276 89
imp 108 36277
imp 36271 36278
all 36279
= 13404 112
imp 36281 89
all 36282
imp 36283 89
* 794 17
+ 36285 1
= 36286 148
imp 36287 89
all 36288
imp 36289 89
imp 108 36290
imp 36284 36291
all 36292
all 36293
spec 157 238 6086
spec 36294 238 36295
spec 36280 6 36296
spec 36267 1 36297
mp 23861 36298 23899
mp 186 36299 6086
mp 36230 36261 36300
mp 36197 36224 36301
= 250 250
spec 36191 17 6086
mp 36303 36304 35958
intro 36305
mp 36193 36302 36306
mp 36076 36188 36307
mp 36031 36070 36308
= 250 247
= 35844 1
imp 36311 36045
spec 110 250 6086
spec 36312 247 36313
= 1 35827
refl 247
law 36316
subst 36315 247 240 6086 36317
subst 36311 240 247 36318 6086
mp 36310 36314 36319
mp 36027 36309 36320
mp 36021 36022 36321
intro 36322
mp 186 36323 34217
intro 36324
dne 36325
intro 36326
intro 36327
intro 36328
gen 36329
gen 36330
gen 36331
gen 36332
gen 36333
gen 36334
mp 260 36015 36335
intro 36336
imp 6098 89
spec 209 5 30960
imp 3359 3351
spec 206 5 6086
spec 36340 1 36341
mp 200 36342 6086
mp 204 36339 36343
spec 33820 1 33821
subst 6098 1 5 6086 6578
mp 104 36345 36346
mp 108 6086 36347
intro 36348
mp 36338 36344 36349
intro 36350
gen 36351
gen 36352
mp 237 36337 36353
intro 36354
imp 117 89
= 221 220
* 112 193
= 220 36358
= 17 112
imp 36359 36360
imp 4093 36361
= 36358 221
imp 36363 24100
imp 28613 36364
all 36365
spec 226 5 6086
spec 36366 17 36367
spec 36362 1 36368
imp 33648 3418
spec 206 17 6086
spec 36370 5 36371
mp 36356 36372 6086
mp 3429 36369 36373
* 112 6
= 1 36375
refl 220
law 36377
subst 36376 220 221 6086 36378
mp 36357 36374 36379
subst 5473 5 17 36380 6095
mp 37 6086 36381
intro 36382
= 36358 220
imp 36384 19819
imp 132 36385
* 127 193
= 36387 221
= 127 5
imp 36388 36389
imp 27572 36390
all 36391
spec 226 17 6086
spec 36392 5 36393
spec 36386 1 36394
mp 117 36395 6086
mp 222 36396 6086
mp 37 6086 36397
intro 36398
mp 36356 36383 36399
intro 36400
dne 36401
intro 36402
gen 36403
gen 36404
gen 36405
mp 230 36355 36406
intro 36407
= 32911 0
= 127 128
= 1 29319
refl 30117
law 36412
subst 36411 30117 112 30121 36413
subst 36410 0 1 33229 36414
subst 20980 113 17 6086 36415
intro 36416
= 33509 0
= 29790 0
imp 36419 191
spec 218 64 6086
spec 36420 1 36421
+ 24290 5
= 36423 1
= 1 33657
mulS 1 5
law 36426
refl 32911
law 36428
subst 36425 32911 33509 36427 36429
subst 36424 32911 0 6086 36430
mp 36418 36422 36431
mp 191 36417 36432
intro 36433
+ 36375 32911
+ 36375 0
= 36435 36436
+ 1 33657
= 36438 31717
= 33657 0
imp 36439 36440
+ 1 33662
= 36442 13
= 33662 5
imp 36443 36444
all 36445
spec 46 32911 6086
spec 36446 0 36447
spec 36441 36375 36448
* 127 168
+ 36450 33657
= 36451 1
* 113 6
* 13295 168
= 36454 1
* 17 6
* 112 168
= 36457 1
+ 36450 0
= 1 36459
add0 36375
law 36461
refl 36436
law 36463
subst 36460 36436 36375 36462 36464
= 1 36450
refl 36375
law 36467
subst 36466 36375 36456 6086 36468
subst 36458 36375 36436 36465 36469
* 1 168
= 36454 36471
refl 36453
law 36473
subst 36472 113 17 6086 36474
subst 36455 36456 36436 36470 36475
+ 29749 112
+ 64 36477
+ 1 36478
= 1 36454
* 13360 29301
+ 5 127
* 36482 31664
= 36483 1
+ 1 64
+ 36485 36477
+ 31944 1
+ 5 29790
= 36487 36488
spec 22 64 29083
spec 36489 36477 36490
* 1 29301
* 112 29301
+ 36492 36493
* 5 31664
* 127 31664
+ 36495 36496
= 36497 1
+ 36485 36493
+ 31944 36496
= 36500 36487
= 36496 1
+ 112 29749
spec 13274 29749 13275
+ 29951 148
* 127 51
+ 36506 146
= 36507 1
+ 112 148
+ 127 146
= 36510 128
refl 36509
law 36512
subst 36511 148 29749 30493 36513
= 36507 32254
spec 53 112 6086
refl 36505
law 36517
subst 36515 29951 112 36516 36518
subst 36508 36509 36503 36514 36519
* 127 356
+ 36506 22128
= 36521 36522
spec 32022 51 32023
spec 36523 5 36524
subst 36502 36505 36503 36520 36525
subst 36502 36503 36477 36504 36526
refl 36499
law 36528
subst 36501 36493 36477 36527 36529
+ 1 36496
= 36497 36531
= 36495 1
+ 52 64
+ 29133 24290
+ 1 24290
= 36535 36536
refl 36534
law 36538
subst 36537 52 1 29195 36539
spec 29202 5 29203
subst 36533 36534 36485 36540 36541
refl 36494
law 36543
subst 36532 36492 36485 36542 36544
subst 36498 36499 36486 36530 36545
* 36482 1
+ 59 22128
= 36547 36548
spec 79 112 29213
spec 36549 29301 36550
subst 36484 36494 36486 36546 36551
subst 36484 36486 36479 36491 36552
* 13360 6
* 36482 168
= 36555 36547
refl 36554
law 36557
subst 36556 6 29301 31701 36558
spec 13274 1 13275
subst 36472 113 13360 36560 36474
subst 36455 36554 36481 36559 36561
subst 36455 36481 36479 36553 36562
subst 36480 36453 36479 36563 36474
+ 36477 36485
+ 29772 127
+ 36566 31944
= 36567 1
+ 64 112
+ 1 36569
+ 29749 36570
+ 24290 127
+ 5 36572
+ 29772 36573
= 36574 1
+ 29749 36569
+ 1 36576
+ 29772 36572
+ 5 36578
= 36579 8
+ 29772 29790
+ 24290 31115
= 36581 36582
spec 32146 64 32147
spec 36583 112 36584
refl 36577
law 36586
subst 36580 36576 36478 36585 36587
spec 32146 1 32147
spec 31117 36569 36589
subst 36575 36577 36479 36588 36590
+ 112 36485
+ 29749 36592
+ 127 31944
+ 29772 36594
= 36595 31115
= 36594 1
+ 112 64
+ 1 36598
+ 127 24290
+ 5 36600
= 36601 8
spec 13274 64 13275
refl 36599
law 36604
subst 36602 36598 36569 36603 36605
spec 13250 64 13286
subst 36597 36599 36570 36606 36607
refl 36593
law 36609
subst 36596 36592 36570 36608 36610
+ 36566 1
+ 29772 128
= 36612 36613
+ 29877 5
+ 36615 1
= 36616 32142
all 36617
spec 23 29749 6086
spec 36618 112 36619
spec 36614 36485 36620
subst 36568 36593 36571 36611 36621
subst 36568 36571 36479 36591 36622
+ 36477 32911
+ 36566 33657
= 36625 36612
= 33657 1
= 33657 59
subst 36628 6 29301 31701 36429
subst 36627 36492 36485 36542 36629
refl 36624
law 36631
subst 36626 32911 36485 36630 36632
= 36451 36438
= 36450 1
= 36450 22128
subst 36636 6 29301 31701 36468
subst 36635 36493 36477 36527 36637
refl 36435
law 36639
subst 36634 36375 36477 36638 36640
subst 36452 36624 36565 36633 36641
subst 36452 36565 36479 36623 36642
subst 36452 36479 36453 36564 36643
subst 36452 36453 36436 36476 36644
mp 36437 36449 36645
mp 36409 36434 36646
mp 19819 6086 36647
intro 36648
gen 36649
mp 116 6086 36650
intro 36651
dne 36652
intro 36653
intro 36654
gen 36655
gen 36656
gen 36657
mp 227 36408 36658
intro 36659
+ 5 193
= 36661 0
= 193 0
imp 36662 36663
imp 217 36664
all 36665
= 31717 0
= 0 0
imp 36667 36668
ind 217
refl 0
law 36671
intro 36672
mp 36669 36670 36673
= 9 0
nz 8
law 36676
= 851 1
+ 17 6
= 1 36679
addS 5 1
law 36681
refl 36661
law 36683
subst 36680 36661 9 36682 36684
subst 36678 36661 0 6086 36685
mp 36675 36677 36686
intro 36687
dne 36688
intro 36689
intro 36690
gen 36691
mp 36666 36674 36692
gen 36693
mp 219 36660 36694
intro 36695
spec 23708 1 23709
spec 30732 5 36697
spec 26725 1 26726
mp 108 36699 6086
mp 187 36700 6086
mp 186 36698 36701
mp 204 36702 6086
mp 27823 27824 36703
intro 36704
dne 36705
intro 36706
intro 36707
gen 36708
gen 36709
mp 215 36696 36710
intro 36711
mp 192 33226 6086
spec 4085 1 6086
+ 238 5
= 36715 1
= 1 133
refl 135
law 36718
subst 36717 135 17 6086 36719
subst 21019 17 135 36720 21715
= 36715 128
+ 51 13360
+ 112 193
+ 127 6
= 1 36725
= 36725 1
+ 112 356
+ 127 29301
= 36729 1
+ 51 113
+ 51 13295
= 36732 356
refl 36731
law 36734
subst 36733 113 13360 36560 36735
+ 127 356
+ 51 128
= 36737 36738
spec 13284 51 13285
spec 36739 1 36740
subst 36730 36731 36723 36736 36741
= 36725 128
refl 36724
law 36744
subst 36743 193 356 31731 36745
subst 36727 36728 36723 36742 36746
subst 36726 36724 36723 36747 36745
+ 29906 1
+ 29282 5
= 36750 1
+ 29282 1
= 36752 36738
spec 31130 112 31131
spec 36753 1 36754
subst 36751 36731 36723 36736 36755
= 36715 13
refl 372
law 36758
subst 36757 261 29906 30131 36759
subst 36716 36749 36723 36756 36760
subst 36716 36723 36724 36748 36761
subst 36722 193 5 32465 36762
subst 36716 135 17 36721 36763
mp 4046 36714 36764
intro 36765
mp 4087 6086 36766
intro 36767
gen 36768
mp 196 36713 36769
intro 36770
dne 36771
mp 4049 6086 36772
intro 36773
= 112 113
= 1 30117
refl 31687
law 36777
subst 36776 31687 17 32092 36778
subst 36775 0 1 33229 36779
subst 5471 25 5 6086 36780
mp 37 6086 36781
intro 36782
dne 36783
mp 4049 6086 36784
intro 36785
mp 192 36774 36786
intro 36787
dne 36788
mp 4049 6086 36789
intro 36790
gen 36791
mp 107 6086 36792
intro 36793
dne 36794
intro 36795
intro 36796
gen 36797
gen 36798
mp 211 36712 36799
intro 36800
= 8 168
imp 36802 89
all 36803
imp 36804 89
imp 3281 36805
all 36806
imp 206 36807
all 36808
imp 97 89
imp 36810 33587
all 36811
ind 206
mp 97 6086 30738
intro 36814
dne 36815
intro 36816
gen 36817
mp 36812 36813 36818
= 25 261
imp 36820 89
all 36821
imp 36822 89
spec 175 1 6086
spec 174 17 36824
spec 36370 1 6086
= 239 6
imp 36827 89
all 36828
imp 36829 89
imp 3594 36830
spec 175 17 6086
spec 36831 1 36832
mp 121 36833 6086
subst 23705 193 5 32465 36834
mp 4049 6086 36835
intro 36836
mp 3359 36826 36837
mp 3351 36825 36838
subst 33644 193 5 32465 36839
mp 36823 6086 36840
intro 36841
gen 36842
mp 196 36713 36843
intro 36844
dne 36845
mp 36805 6086 36846
intro 36847
spec 97 6 6086
subst 33571 0 1 33229 36849
mp 36805 6086 36850
intro 36851
mp 192 36848 36852
intro 36853
dne 36854
intro 36855
gen 36856
intro 36857
gen 36858
mp 36809 36819 36859
mp 207 36801 36860
intro 36861
imp 36663 89
= 6 193
imp 36864 89
all 36865
imp 36866 89
imp 36863 36867
imp 198 36868
all 36869
imp 36668 89
= 0 193
imp 36872 89
all 36873
imp 36874 89
imp 36871 36875
ind 198
mp 36668 6086 36672
intro 36878
dne 36879
intro 36880
mp 36876 36877 36881
= 193 193
spec 36865 1 6086
refl 193
law 36885
mp 36883 36884 36886
intro 36887
intro 36888
intro 36889
gen 36890
mp 36870 36882 36891
mp 199 36862 36892
intro 36893
mp 186 36698 6086
spec 110 1 6086
spec 109 5 36896
subst 5473 5 1 6086 6095
mp 6098 36897 36898
mp 204 36895 36899
mp 27823 27824 36900
intro 36901
intro 36902
gen 36903
gen 36904
mp 190 36894 36905
intro 36906
nz 1
law 36908
= 36661 31685
+ 1 6
= 36911 31717
= 6 0
imp 36912 36913
+ 1 168
= 36915 13
= 168 5
imp 36916 36917
all 36918
spec 46 193 6086
spec 36919 0 36920
spec 36914 5 36921
= 36679 1
= 1 31687
refl 31685
law 36925
subst 36924 31685 5 31691 36926
subst 31663 5 31685 36927 6086
+ 17 29301
= 36929 1
+ 17 356
= 36931 31673
spec 13326 51 13327
spec 36932 1 36933
subst 36930 30594 31660 31671 36934
= 36679 25
subst 36936 193 356 31731 36684
subst 36923 30593 31660 36935 36937
subst 36923 31660 7 31706 36938
subst 36923 7 31685 36928 36939
mp 36910 36922 36940
mp 36663 36909 36941
mp 89 6086 36942
intro 36943
gen 36944
mp 179 6086 36945
intro 36946
dne 36947
intro 36948
gen 36949
mp 182 36907 36950
intro 36951
spec 33928 1 6086
+ 261 5
= 36954 193
subst 24107 25 5 6086 24129
subst 5473 5 25 36956 6095
= 36954 1
+ 51 42
s 25
s 135
= 1 36961
= 36961 1
+ 42 51
+ 13233 51
= 36965 1
+ 1 31664
spec 30595 17 30597
+ 1 31682
+ 5 30113
= 36970 8
refl 36969
law 36972
subst 36971 31682 31664 32087 36973
+ 13233 1
= 36975 13259
spec 22 17 29083
spec 36976 51 36977
subst 36966 36969 36967 36974 36978
subst 36966 36967 36959 36968 36979
s 42
= 1 36965
+ 42 0
s 36983
+ 13233 0
s 36985
= 36986 193
add0 42
law 36988
refl 36984
law 36990
subst 36987 36983 42 36989 36991
addS 42 0
law 36993
subst 36966 36984 36981 36992 36994
refl 36964
law 36996
subst 36982 36964 36981 36995 36997
= 36961 193
refl 36960
law 37000
subst 36999 25 42 13363 37001
subst 36963 36981 36964 36998 37002
subst 36963 36964 36959 36980 37003
subst 36962 36960 36959 37004 37001
+ 29906 5
= 37006 1
+ 51 135
= 37008 356
refl 31673
law 37010
subst 37009 25 42 13363 37011
= 36749 36731
spec 31130 17 31131
spec 37013 1 37014
subst 37007 31673 36959 37012 37015
= 36954 13
refl 169
law 37018
subst 37017 168 31664 32102 37019
subst 36958 31672 36959 37016 37020
subst 36958 36959 36960 37005 37021
subst 36955 25 5 36957 37022
mp 170 36953 37023
intro 37024
mp 33930 6086 37025
intro 37026
gen 37027
mp 107 6086 37028
intro 37029
dne 37030
intro 37031
gen 37032
gen 37033
mp 176 36952 37034
intro 37035
spec 130 1 6086
+ 113 5
= 37038 18
= 13296 113
= 13295 112
imp 37040 37041
= 27278 8
= 27277 5
imp 37043 37044
all 37045
spec 40 113 6086
spec 37046 17 37047
spec 37042 5 37048
+ 13295 17
= 37050 1
+ 133 5
= 1 37052
= 37052 1
+ 13236 5
= 37055 1
+ 5 13360
spec 32 112 13328
+ 17 13295
= 37059 25
refl 13259
law 37061
subst 37060 113 13360 36560 37062
spec 13349 1 13353
subst 37056 13259 37057 37063 37064
subst 37056 37057 13234 37058 37065
= 37052 13
refl 159
law 37068
subst 37067 135 13233 13276 37069
subst 37054 36975 13234 37066 37070
subst 37053 159 13234 37071 37069
+ 13360 5
+ 36482 17
= 37074 1
+ 36482 1
= 37076 13249
spec 22 112 29083
spec 37077 5 37078
subst 37075 13270 13234 13279 37079
= 37050 42
refl 37038
law 37082
subst 37081 113 13360 36560 37083
subst 37051 37073 13234 37080 37084
subst 37051 13234 159 37072 37085
subst 37051 159 18 6086 37086
mp 37039 37049 37087
mp 114 37037 37088
intro 37089
mp 132 6086 37090
intro 37091
gen 37092
mp 162 6086 37093
intro 37094
dne 37095
intro 37096
gen 37097
gen 37098
gen 37099
mp 167 37036 37100
intro 37101
* 240 112
+ 37103 1
= 37104 146
imp 37105 89
all 37106
imp 37107 89
* 568 127
+ 37109 1
= 37110 37103
imp 37111 89
all 37112
imp 37113 89
+ 29749 22128
+ 37103 37115
= 37116 146
spec 37112 37115 6086
+ 29772 64
+ 37109 37119
= 37120 4318
= 1 28936
refl 3510
law 37123
subst 37122 3510 127 6086 37124
subst 14294 127 3510 37125 15746
* 28936 5
+ 29772 37127
+ 37109 37128
* 28936 1
= 37129 37130
= 1 13295
refl 113
law 37133
subst 37132 113 17 6086 37134
subst 21019 17 113 37135 21715
= 37129 1
+ 29749 29877
+ 23165 37138
+ 64 37139
* 3510 113
* 28936 13295
= 1 37142
= 37142 1
+ 5 240
* 37145 13360
+ 17 568
* 37147 36482
= 37148 1
+ 64 29749
+ 23165 29877
+ 37150 37151
+ 24290 29772
* 127 568
+ 4225 37154
+ 37153 37155
= 37156 1
+ 29749 37151
+ 64 37158
+ 29772 37155
+ 24290 37160
= 37161 29790
+ 29772 29015
+ 4225 31115
= 37163 37164
spec 32146 23165 32147
spec 37165 29877 37166
refl 37159
law 37168
subst 37162 37158 37139 37167 37169
+ 37153 1
= 37171 36582
spec 29897 29749 29898
spec 37172 37151 37173
subst 37157 37159 37140 37170 37174
* 5 13360
* 240 13360
+ 37176 37177
* 17 36482
* 568 36482
+ 37179 37180
= 37181 1
+ 37150 37177
+ 37153 37180
= 37184 37171
= 37180 1
+ 29298 37103
+ 25021 37109
= 37188 1
+ 23165 37103
+ 4225 37109
= 37191 29015
spec 24300 112 24301
refl 37190
law 37194
subst 37192 37103 29877 37193 37195
+ 1 37109
= 37188 37197
refl 37187
law 37199
subst 37198 29298 23165 29606 37200
subst 37189 37190 37151 37196 37201
* 568 8
+ 25021 24274
= 37203 37204
* 426 8
+ 24330 24273
= 37206 37207
all 37208
spec 74 240 6086
spec 37209 1 37210
spec 37205 112 37211
subst 37186 37187 37151 37202 37212
refl 37183
law 37214
subst 37185 37177 37151 37213 37215
+ 1 37180
= 37181 37217
= 37179 1
+ 59 29749
+ 69 29772
= 37221 31966
refl 37220
law 37223
subst 37222 59 64 31175 37224
spec 29150 1 29151
spec 72 112 37226
subst 37219 37220 37150 37225 37227
refl 37178
law 37229
subst 37218 37176 37150 37228 37230
subst 37182 37183 37152 37216 37231
* 37147 1
+ 70 24274
= 37233 37234
* 135 1
+ 3325 59
= 37236 37237
all 37238
spec 80 5 6086
spec 37239 240 37240
spec 37235 13360 37241
subst 37149 37178 37152 37232 37242
subst 37149 37152 37140 37175 37243
* 37145 113
* 37147 13295
= 37246 37233
refl 37245
law 37248
subst 37247 113 13360 36560 37249
* 1 13295
= 37142 37251
spec 29244 5 29245
refl 37141
law 37254
subst 37252 3510 37145 37253 37255
subst 37144 37245 37146 37250 37256
subst 37144 37146 37140 37244 37257
subst 37143 37141 37140 37258 37255
+ 23165 29749
+ 64 37260
+ 29877 37261
+ 4225 29772
+ 24290 37263
+ 37154 37264
= 37265 1
+ 29877 37260
+ 64 37267
+ 37154 37263
+ 24290 37269
= 37270 29790
= 37269 1
+ 29877 29749
+ 23165 37273
+ 37154 29772
+ 4225 37275
= 37276 29015
+ 37154 1
+ 1 37154
= 37278 37279
spec 15 29877 6086
spec 37280 29749 37281
refl 37274
law 37283
subst 37277 37273 37138 37282 37284
+ 37154 29015
+ 4225 37278
= 37286 37287
* 240 426
+ 37289 8
+ 37289 1
+ 5 37291
= 37290 37292
all 37293
spec 34 29877 6086
spec 37294 23165 37295
spec 37288 29749 37296
subst 37272 37274 37139 37285 37297
refl 37268
law 37299
subst 37271 37267 37139 37298 37300
+ 37154 29790
+ 24290 37278
= 37302 37303
spec 37294 64 37295
spec 37304 37260 37305
subst 37266 37268 37140 37301 37306
* 3510 1
+ 29749 37308
+ 29877 37309
+ 37154 37128
= 37311 37278
= 37128 1
+ 64 23165
+ 29749 37314
+ 24290 4225
+ 29772 37316
= 37317 1
+ 29749 23165
+ 64 37319
+ 29772 4225
+ 24290 37321
= 37322 29790
spec 31967 23165 31968
refl 37320
law 37325
subst 37323 37319 37260 37324 37326
spec 36583 23165 36584
subst 37318 37320 37261 37327 37328
= 37128 31115
= 37127 1
* 37145 1
* 37147 5
= 37333 1
+ 59 29298
+ 69 25021
= 37336 1
+ 64 29298
+ 24290 25021
= 37339 29790
refl 37338
law 37341
subst 37340 29298 23165 29606 37342
= 37336 29610
refl 37335
law 37345
subst 37344 59 64 31175 37346
subst 37337 37338 37314 37343 37347
spec 37235 1 37241
subst 37334 37335 37314 37348 37349
= 37127 64
refl 37308
law 37352
subst 37351 3510 37145 37253 37353
subst 37331 37332 37314 37350 37354
refl 37309
law 37356
subst 37330 37308 37314 37355 37357
subst 37313 37315 37261 37329 37358
refl 37310
law 37360
subst 37312 37309 37261 37359 37361
+ 1 37128
= 37129 37363
+ 37103 37309
refl 37365
law 37366
subst 37364 37103 29877 37193 37367
subst 37137 37310 37262 37362 37368
subst 37137 37262 37140 37307 37369
subst 37137 37140 37141 37259 37370
subst 37131 113 17 37136 37371
subst 37121 3510 127 37126 37372
mp 37117 37118 37373
intro 37374
mp 37114 6086 37375
intro 37376
gen 37377
mp 116 6086 37378
intro 37379
dne 37380
mp 37108 6086 37381
intro 37382
gen 37383
mp 131 6086 37384
intro 37385
dne 37386
intro 37387
intro 37388
gen 37389
gen 37390
gen 37391
gen 37392
mp 158 37102 37393
intro 37394
+ 3965 1
= 37396 133
imp 37397 89
all 37398
imp 37399 89
+ 568 127
+ 37401 1
= 37402 3965
imp 37403 89
all 37404
imp 37405 89
+ 3965 8
= 37407 133
spec 37404 8 6086
+ 37401 18
= 37410 13360
+ 28936 1
= 37410 37412
= 37410 1
+ 112 240
+ 5 37415
+ 1 37416
+ 3510 113
+ 28936 13295
= 1 37419
= 37419 1
+ 37145 13360
+ 37147 36482
= 37423 1
+ 1 37415
+ 5 37425
spec 32 37415 13328
+ 240 13360
+ 5 37428
+ 568 36482
+ 17 37430
= 37431 25
= 37430 1
+ 1 3965
+ 5 37401
= 37435 8
spec 29244 112 29245
refl 37434
law 37438
subst 37436 3965 37415 37437 37439
+ 568 8
+ 5 3880
= 37441 37442
+ 426 8
+ 5 23679
= 37444 37445
all 37446
spec 34 240 6086
spec 37447 1 37448
spec 37443 112 37449
subst 37433 37434 37425 37440 37450
refl 37429
law 37452
subst 37432 37428 37425 37451 37453
+ 37147 1
+ 17 3880
= 37455 37456
spec 13351 240 13352
spec 37457 13360 37458
subst 37424 37429 37426 37454 37459
subst 37424 37426 37417 37427 37460
+ 37145 113
+ 37147 13295
= 37463 37455
refl 37462
law 37465
subst 37464 113 13360 36560 37466
+ 1 13295
= 37419 37468
refl 37418
law 37470
subst 37469 3510 37145 37253 37471
subst 37421 37462 37422 37467 37472
subst 37421 37422 37417 37461 37473
subst 37420 37418 37417 37474 37471
+ 37415 13
+ 127 568
+ 37477 13230
= 37478 1
+ 1 37145
+ 112 37480
+ 5 37147
+ 127 37482
= 37483 1
+ 112 37145
+ 1 37485
+ 127 37147
+ 5 37487
= 37488 8
+ 127 25
= 37490 13348
spec 13284 5 13285
spec 37491 240 37492
refl 37486
law 37494
subst 37489 37485 37416 37493 37495
spec 13250 37145 13286
subst 37484 37486 37417 37496 37497
+ 240 13
+ 112 37499
+ 568 13230
+ 127 37501
= 37502 128
= 37501 1
+ 1 3510
+ 5 28936
= 37506 8
refl 37505
law 37508
subst 37507 3510 37145 37253 37509
spec 37443 5 37449
subst 37504 37505 37480 37510 37511
refl 37500
law 37513
subst 37503 37499 37480 37512 37514
+ 37477 1
+ 127 3880
= 37516 37517
+ 3510 1
= 37519 13280
all 37520
spec 23 112 6086
spec 37521 240 37522
spec 37518 13 37523
subst 37479 37500 37481 37515 37524
subst 37479 37481 37417 37498 37525
+ 37415 8
+ 37477 18
= 37528 37516
refl 37527
law 37530
subst 37529 8 13 13309 37531
= 37410 13198
refl 37407
law 37534
subst 37533 3965 37415 37437 37535
subst 37414 37527 37476 37532 37536
subst 37414 37476 37417 37526 37537
subst 37414 37417 37418 37475 37538
subst 37413 113 17 37136 37539
subst 37411 3510 127 37126 37540
mp 37408 37409 37541
intro 37542
mp 37406 6086 37543
intro 37544
gen 37545
mp 116 6086 37546
intro 37547
dne 37548
mp 37400 6086 37549
intro 37550
gen 37551
mp 131 6086 37552
intro 37553
dne 37554
intro 37555
intro 37556
gen 37557
gen 37558
gen 37559
gen 37560
mp 145 37395 37561
intro 37562
= 13248 17
spec 33843 8 6086
+ 240 18
= 37566 1
= 37566 13
= 1 27277
subst 37569 13295 112 6086 27406
subst 20934 112 13295 37570 21016
+ 1 36482
+ 27277 5
= 1 37573
= 37573 1
+ 27579 5
= 37576 1
+ 5 13273
spec 32 127 13328
+ 17 3510
= 37580 25
spec 29314 1 29315
refl 13249
law 37583
subst 37581 128 13273 37582 37584
+ 27579 1
+ 17 13281
= 37586 37587
spec 13351 127 13352
spec 37588 1 37589
subst 37577 13249 37578 37585 37590
subst 37577 37578 37572 37579 37591
= 37573 13
spec 29314 5 29315
refl 13296
law 37595
subst 37593 13295 36482 37594 37596
subst 37575 37076 37572 37592 37597
subst 37574 13296 37572 37598 37596
+ 127 13
+ 240 13230
= 37601 1
+ 5 27277
= 37603 8
refl 37468
law 37605
subst 37604 13295 36482 37594 37606
all 37443
spec 34 127 6086
spec 37608 1 37609
spec 13283 5 37610
subst 37602 37468 37572 37607 37611
= 37566 13281
refl 13248
law 37614
subst 37613 8 13 13309 37615
subst 37567 37600 37572 37612 37616
subst 37567 37572 13296 37599 37617
subst 37568 13295 112 37571 37618
subst 37567 113 17 37136 37619
mp 37564 37565 37620
intro 37621
mp 33845 6086 37622
intro 37623
gen 37624
mp 116 6086 37625
intro 37626
dne 37627
mp 28613 6086 37628
intro 37629
gen 37630
mp 116 6086 37631
intro 37632
dne 37633
intro 37634
intro 37635
gen 37636
gen 37637
gen 37638
mp 126 37563 37639
intro 37640
= 31685 1
spec 106 0 6086
= 31687 1
subst 37644 5 1 6086 31691
mp 37642 37643 37645
intro 37646
intro 37647
gen 37648
gen 37649
mp 111 37641 37650
intro 37651
= 31712 193
spec 100 51 6086
= 1 6
subst 37655 193 356 31731 36886
subst 31716 356 193 37656 31714
mp 37653 37654 37657
intro 37658
gen 37659
mp 103 37652 37660
intro 37661
spec 95 1 6086
spec 3 1 6086
mp 3 37663 37664
intro 37665
gen 37666
mp 98 37662 37667
intro 37668
= 31717 1
spec 90 0 6086
mp 37670 37671 31721
intro 37672
gen 37673
mp 93 37669 37674
intro 37675
* 69 193
* 17 221
= 37677 37678
imp 84 37679
all 37680
* 59 0
* 1 0
* 5 37683
= 37682 37684
ind 84
* 69 0
= 37687 1
* 5 0
* 17 0
= 37690 70
= 1 37689
mul0 1
law 37693
refl 37683
law 37695
subst 37692 37683 0 37694 37696
refl 37689
law 37698
subst 37691 0 37683 37697 37699
= 1 37690
mul0 5
law 37702
subst 37701 37689 0 37703 37699
subst 24205 37689 37684 37700 37704
mul0 59
law 37706
subst 37688 0 37684 37705 37707
mp 37685 37686 37708
* 811 6
= 37710 1
+ 82 69
+ 812 811
= 37713 1
+ 83 69
+ 32388 811
= 37716 1
+ 59 5
* 17 37718
+ 69 17
* 112 37720
= 37721 3325
= 1 36456
mulS 5 1
law 37724
refl 221
law 37726
subst 37723 221 37718 37725 37727
refl 37719
law 37729
subst 37722 37718 221 37728 37730
= 1 37721
+ 69 1
* 112 37733
+ 32388 3325
= 37734 37735
spec 29965 59 29966
spec 37736 5 37737
subst 37732 37719 37715 37738 37730
subst 37717 37719 37678 37731 37739
= 37713 31469
refl 37712
law 37742
subst 37741 82 83 6086 37743
subst 37714 37715 37678 37740 37744
mulS 69 1
law 37746
subst 37711 37712 37678 37745 37747
intro 37748
gen 37749
mp 37681 37709 37750
gen 37751
gen 37752
mp 87 37676 37753
intro 37754
* 8900 5
= 37756 1
* 1 18
* 5 8900
= 37759 1
+ 31083 64
+ 29749 24290
= 37762 1
+ 70 64
+ 148 24290
+ 148 1
= 37765 37766
spec 66 1 6086
spec 65 5 37768
refl 37764
law 37770
subst 37767 64 59 37769 37771
= 37762 36536
spec 65 17 37768
refl 37761
law 37775
subst 37773 31083 70 37774 37776
subst 37763 37764 77 37772 37777
* 5 113
+ 29749 59
= 37779 37780
spec 73 17 29187
spec 37781 5 37782
subst 37760 37761 77 37778 37783
* 8900 1
* 1 8900
= 37785 37786
spec 66 18 6086
spec 37787 1 37788
subst 37757 37758 77 37784 37789
gen 37790
gen 37791
gen 37792
mp 81 37755 37793
intro 37794
* 17 36661
+ 69 220
= 37796 37797
imp 72 37798
all 37799
* 5 31717
+ 59 37689
= 37801 37802
ind 72
* 17 31685
= 37805 1
= 69 1
+ 59 0
+ 69 0
= 37809 37733
refl 37808
law 37811
subst 37810 0 37689 37704 37812
= 1 37809
add0 59
law 37815
subst 37814 37808 59 37816 37812
subst 37807 37808 37802 37813 37817
= 37805 70
refl 37801
law 37820
subst 37819 31717 1 31721 37821
subst 37806 59 37802 37818 37822
mp 37803 37804 37823
* 112 36679
= 37825 1
* 17 9
* 112 851
= 37828 1
+ 68 17
* 112 18
+ 37831 112
= 37832 1
+ 71 17
+ 811 148
+ 37835 112
= 37836 1
+ 70 17
+ 69 37838
+ 148 112
+ 811 37840
+ 811 1
= 37841 37842
mulS 17 1
law 37844
subst 36376 220 37838 37845 36378
refl 37839
law 37847
subst 37843 37838 220 37846 37848
+ 37835 1
+ 811 37766
= 37850 37851
+ 21913 5
+ 37853 1
+ 21913 8
= 37854 37855
all 37856
spec 23 69 6086
spec 37857 70 37858
spec 37852 17 37859
subst 37837 37839 37797 37849 37860
= 37832 13360
refl 37830
law 37863
subst 37862 68 71 6086 37864
subst 37833 37834 37797 37861 37865
mulS 17 8
law 37867
subst 37829 37830 37797 37866 37868
= 37825 3325
refl 37796
law 37871
subst 37870 36661 9 36682 37872
subst 37826 37827 37797 37869 37873
intro 37874
gen 37875
mp 37800 37824 37876
gen 37877
gen 37878
mp 75 37795 37879
intro 37880
= 221 33250
imp 65 37882
all 37883
= 37683 48
ind 65
= 37689 1
* 0 5
= 1 37888
spec 49 1 6086
refl 48
law 37891
subst 37889 48 0 37890 37892
subst 37887 0 48 37893 37694
mp 37885 37886 37894
= 36456 1
= 37720 1
+ 64 5
= 1 26741
spec 62 1 6086
spec 61 5 37900
refl 33250
law 37902
subst 37899 33250 37898 37901 37903
= 37720 42
refl 37718
law 37906
subst 37905 59 64 6086 37907
subst 37897 37898 33250 37904 37908
subst 37896 37718 33250 37909 37725
intro 37910
gen 37911
mp 37884 37895 37912
gen 37913
mp 67 37881 37914
intro 37915
* 6 193
+ 221 193
= 37917 37918
imp 61 37919
all 37920
+ 37683 0
= 33391 37922
ind 61
= 33395 1
+ 37689 0
= 1 37926
add0 37683
law 37928
refl 37922
law 37930
subst 37927 37922 37683 37929 37931
subst 24205 37683 37922 37932 37697
subst 37925 0 37922 37933 33399
mp 37923 37924 37934
* 168 6
= 37936 1
+ 472 168
= 37938 1
+ 60 6
+ 69 5
+ 37941 168
= 37942 1
+ 60 5
s 37944
+ 37941 17
s 37946
= 37947 1
+ 37718 1
s 37949
+ 37720 5
s 37951
= 37952 1
+ 37718 193
+ 37720 6
= 37955 36911
refl 37954
law 37957
subst 37956 37718 221 37728 37958
= 1 37955
addS 37718 1
law 37961
subst 37960 37954 37950 37962 37958
subst 37953 37954 37918 37959 37963
= 37947 193
+ 37941 1
+ 37733 5
= 37966 37967
+ 3493 1
+ 37842 5
= 37969 37970
all 37971
spec 29 59 6086
spec 37972 1 37973
spec 37968 5 37974
refl 37945
law 37976
subst 37965 37944 37949 37975 37977
subst 37948 37950 37918 37964 37978
addS 60 5
law 37980
subst 37943 37945 37918 37979 37981
= 37938 36915
subst 37983 58 60 6086 33522
subst 37939 37940 37918 37982 37984
mulS 6 1
law 37986
subst 37937 33520 37918 37985 37987
intro 37988
gen 37989
mp 37921 37935 37990
gen 37991
mp 63 37916 37992
intro 37993
* 51 193
= 37995 193
imp 56 37996
all 37997
* 51 0
= 37999 0
ind 56
mul0 51
law 38002
mp 38000 38001 38003
* 51 6
= 38005 1
+ 55 51
+ 357 51
= 38008 1
+ 55 0
s 38010
+ 357 0
s 38012
= 38013 1
s 55
= 358 193
refl 38015
law 38017
subst 38016 55 1 6086 38018
= 38013 193
add0 55
law 38021
refl 38011
law 38023
subst 38020 38010 55 38022 38024
subst 38014 38015 193 38019 38025
addS 55 0
law 38027
subst 38009 38011 193 38026 38028
mulS 51 1
law 38030
subst 38006 38007 193 38029 38031
intro 38032
gen 38033
mp 37998 38004 38034
mp 57 37994 38035
intro 38036
= 29133 1
+ 37683 1
+ 37689 5
= 38040 1
= 38040 13
refl 38039
law 38043
subst 38042 37683 0 37694 38044
subst 38041 2 1 37664 38045
mulS 1 0
law 38047
subst 38038 38039 1 38046 38048
gen 38049
mp 54 38037 38050
intro 38051
* 0 193
= 38053 0
imp 49 38054
all 38055
* 0 0
= 38057 0
ind 49
mul0 0
law 38060
mp 38058 38059 38061
* 0 6
= 38063 1
+ 48 0
+ 37888 0
= 38066 1
add0 48
law 38068
subst 38067 48 0 6086 38069
mulS 0 1
law 38071
subst 38064 38065 0 38070 38072
intro 38073
gen 38074
mp 38056 38062 38075
mp 50 38052 38076
intro 38077
= 113 25
imp 38079 19819
= 128 8
imp 38081 36389
all 38082
spec 40 17 6086
spec 38083 5 38084
spec 38080 1 38085
= 135 1
= 13233 1
spec 14 5 31713
subst 38088 13 8 38089 6086
subst 38087 42 8 38090 13363
mp 36 38086 38091
intro 38092
gen 38093
gen 38094
gen 38095
mp 47 38078 38096
intro 38097
+ 17 193
= 38099 36661
imp 38100 37
imp 38 38101
all 38102
= 31685 31717
imp 38104 104
ind 38
subst 37644 31717 1 31721 6086
subst 17227 31685 1 38107 36927
intro 38108
mp 38105 38106 38109
= 36960 9
inj 25 8
law 38112
+ 112 6
= 38114 1
subst 38115 36661 9 36682 6086
= 1 38114
addS 17 1
law 38118
refl 38099
law 38120
subst 38117 38099 36960 38119 38121
subst 36963 38099 9 38116 38122
mp 38111 38113 38123
mp 36 6086 38124
intro 38125
intro 38126
gen 38127
mp 38103 38110 38128
gen 38129
gen 38130
mp 41 38098 38131
intro 38132
+ 112 18
= 38134 1
+ 8900 5
= 38136 1
+ 13230 1
+ 13222 1
= 38139 13246
spec 13351 17 13352
spec 38140 1 38141
= 38136 13
spec 13361 5 13362
refl 19
law 38145
subst 38143 18 13230 38144 38146
subst 38137 38138 31 38142 38147
= 1 38136
+ 8900 1
= 38150 13245
spec 13298 5 13299
spec 38151 1 38152
subst 38149 19 20 38153 38146
subst 38135 19 31 38148 38154
gen 38155
gen 38156
gen 38157
mp 35 38133 38158
intro 38159
+ 17 13
+ 135 17
= 1 38162
spec 13298 1 13299
spec 13350 5 38164
refl 26
law 38166
subst 38163 26 38161 38165 38167
= 38134 113
refl 20
law 38170
subst 38169 8 13 13309 38171
subst 38135 38161 26 38168 38172
subst 38137 20 26 38173 38153
gen 38174
gen 38175
gen 38176
mp 30 38160 38177
intro 38178
+ 18 193
+ 17 36661
= 38180 38181
imp 21 38182
all 38183
+ 8 0
+ 5 31717
= 38185 38186
ind 21
+ 18 0
= 38189 1
= 1 31685
refl 31717
law 38192
subst 38191 31717 1 31721 38193
subst 24098 1 31717 38194 13216
add0 8
law 38196
subst 38190 8 38186 38195 38197
mp 38187 38188 38198
+ 8900 6
= 38200 1
s 19
s 38136
= 38203 1
s 20
s 38134
= 38206 1
+ 17 9
+ 112 851
= 38209 113
refl 38208
law 38211
subst 38210 9 36661 36685 38212
= 1 38209
addS 17 8
law 38215
subst 38214 38208 38205 38216 38212
subst 38207 38208 38181 38213 38217
= 38203 193
refl 38202
law 38220
subst 38219 19 20 6086 38221
subst 38204 38205 38181 38218 38222
addS 18 1
law 38224
subst 38201 38202 38181 38223 38225
intro 38226
gen 38227
mp 38184 38199 38228
gen 38229
gen 38230
mp 24 38179 38231
intro 38232
= 36661 31655
imp 14 38234
all 38235
= 31717 2
ind 14
+ 0 5
= 1 38239
refl 2
law 38241
subst 38240 2 1 37664 38242
subst 37642 1 2 38243 31721
mp 38237 38238 38244
s 13
= 1 31658
spec 11 1 6086
spec 10 5 38248
subst 38247 31655 38246 38249 31733
= 851 193
refl 9
law 38252
subst 38251 8 13 6086 38253
subst 36678 38246 31655 38250 38254
subst 36923 9 31655 38255 36682
intro 38256
gen 38257
mp 38236 38245 38258
gen 38259
mp 16 38233 38260
intro 38261
+ 6 193
s 36661
= 38263 38264
imp 10 38265
all 38266
+ 193 0
= 38268 31718
ind 10
+ 6 0
= 38271 1
subst 36864 1 31717 38194 36886
add0 193
law 38274
subst 38272 193 31718 38273 38275
mp 38269 38270 38276
+ 168 6
= 38278 1
s 7
s 31661
= 38281 1
s 9
s 851
= 38284 193
refl 38283
law 38286
subst 38285 9 36661 36685 38287
= 38281 193
refl 38280
law 38290
subst 38289 7 9 6086 38291
subst 38282 38283 38264 38288 38292
addS 6 1
law 38294
subst 38279 38280 38264 38293 38295
intro 38296
gen 38297
mp 38267 38277 38298
gen 38299
mp 12 38262 38300
intro 38301
+ 0 193
= 38303 193
imp 3 38304
all 38305
= 6580 0
ind 3
mp 38307 38308 6583
+ 0 6
= 38310 1
s 2
s 38239
= 38313 193
refl 38312
law 38315
subst 38314 2 1 6086 38316
addS 0 1
law 38318
subst 38311 38312 193 38317 38319
intro 38320
gen 38321
mp 38306 38309 38322
mp 4 38302 38323"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n6)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n15))) + n13)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ n4)) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (n16 + n11)) + n19) = n2) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((∀ n24 : Nat, (((n16 + n24) = n2) → False)) → False) → ((n16 + n19) = n2)) → ((((∀ n24 : Nat, (((n2 + n24) = n16) → False)) → False) → (n19 = 0)) → False)) → False) → ((((((((∀ n24 : Nat, ((((Nat.succ n2) + n24) = n16) → False)) → False) → (n20 = 0)) → ((((∀ n24 : Nat, (((n16 + n24) = n2) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((((n16 + n24) = n2) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n2) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n2) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n2) * n29))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n16) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n16) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n16) * n29))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n24) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n26 * n27) * n20) = n25) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = n11) → False)) → False) → (n21 = 0)) → ((((∀ n24 : Nat, (((n11 + n24) = n19) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((((n11 + n24) = n19) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n19) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n19) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n19) * n29))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n11) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n11) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n11) * n29))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n24) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n26 * n27) * n21) = n25) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n11) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ (n27 * n3)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n11) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n11) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n16) * n1))) → False)) → False) → (((∀ n24 : Nat, ((n0 = ((n24 * (Nat.succ ((Nat.succ n16) * n1))) + n23)) → False)) → False) → False)) → False) → ((n18 = (((n20 * n21) * n22) * n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n19 : Nat, ((((Nat.succ (n16 + n11)) + n19) = n2) → False)) → False) → False) → (n18 = 0)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (n17 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n7)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n13)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n4) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (n16 + n11)) + n19) = n2) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((∀ n24 : Nat, (((n16 + n24) = n2) → False)) → False) → ((n16 + n19) = n2)) → ((((∀ n24 : Nat, (((n2 + n24) = n16) → False)) → False) → (n19 = 0)) → False)) → False) → ((((((((∀ n24 : Nat, ((((Nat.succ n2) + n24) = n16) → False)) → False) → (n20 = 0)) → ((((∀ n24 : Nat, (((n16 + n24) = n2) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((((n16 + n24) = n2) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n2) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n2) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n2) * n29))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n16) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n16) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n16) * n29))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n24) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n26 * n27) * n20) = n25) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = n11) → False)) → False) → (n21 = 0)) → ((((∀ n24 : Nat, (((n11 + n24) = n19) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((((n11 + n24) = n19) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n19) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n19) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n19) * n29))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n11) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n11) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n11) * n29))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n24) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n26 * n27) * n21) = n25) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n11) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ (n27 * n3)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n11) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n11) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n16) * n1))) → False)) → False) → (((∀ n24 : Nat, ((n0 = ((n24 * (Nat.succ ((Nat.succ n16) * n1))) + n23)) → False)) → False) → False)) → False) → ((n18 = (((n20 * n21) * n22) * n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n19 : Nat, ((((Nat.succ (n16 + n11)) + n19) = n2) → False)) → False) → False) → (n18 = 0)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (n17 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (n4 + n11)) + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((((((∀ n19 : Nat, (((n4 + n19) = n2) → False)) → False) → ((n4 + n14) = n2)) → ((((∀ n19 : Nat, (((n2 + n19) = n4) → False)) → False) → (n14 = 0)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n2) + n19) = n4) → False)) → False) → (n15 = 0)) → ((((∀ n19 : Nat, (((n4 + n19) = n2) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n4 + n19) = n2) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n2) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n2) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n2) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n4) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n4) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n15) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = n11) → False)) → False) → (n16 = 0)) → ((((∀ n19 : Nat, (((n11 + n19) = n14) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n11 + n19) = n14) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n14) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n14) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n11) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n11) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n11) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n16) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n11) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n3)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n11) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n4) * n1))) + n18)) → False)) → False) → False)) → False) → ((n13 = (((n15 * n16) * n17) * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n14 : Nat, ((((Nat.succ (n4 + n11)) + n14) = n2) → False)) → False) → False) → (n13 = 0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n6 = (n7 + n8)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n6)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n5)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n15))) + n13)))) ∧ (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ n4))) → (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ (n16 + n11)) + n19) = n2)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((((∃ n24 : Nat, ((n16 + n24) = n2)) → ((n16 + n19) = n2)) ∧ ((∃ n24 : Nat, ((n2 + n24) = n16)) → (n19 = 0))) ∧ ((((∃ n24 : Nat, (((Nat.succ n2) + n24) = n16)) → (n20 = 0)) ∧ ((∃ n24 : Nat, ((n16 + n24) = n2)) → (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((n16 + n24) = n2) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n2)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n2) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n2) * n29))) + n25)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n16)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n16) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n16) * n29))) + n26)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n24)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)))))))) ∧ (((n26 * n27) * n20) = n25))))))))))) ∧ ((((∃ n24 : Nat, (((Nat.succ n19) + n24) = n11)) → (n21 = 0)) ∧ ((∃ n24 : Nat, ((n11 + n24) = n19)) → (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((n11 + n24) = n19) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n19)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n19) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n19) * n29))) + n25)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n11)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n11) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n11) * n29))) + n26)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n24)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)))))))) ∧ (((n26 * n27) * n21) = n25))))))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n11)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ (n27 * n3)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 * n3))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n11) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n11) * n25))) + n22)))))))) ∧ (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n16) * n1)))) ∧ (∃ n24 : Nat, (n0 = ((n24 * (Nat.succ ((Nat.succ n16) * n1))) + n23)))) ∧ (n18 = (((n20 * n21) * n22) * n23))))))))))))) ∧ (((∃ n19 : Nat, (((Nat.succ (n16 + n11)) + n19) = n2)) → False) → (n18 = 0))) ∧ ((∃ n19 : Nat, (((Nat.succ (n17 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + n18))))))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n7)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n5)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n13)))) ∧ (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n4)) → (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ (n16 + n11)) + n19) = n2)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((((∃ n24 : Nat, ((n16 + n24) = n2)) → ((n16 + n19) = n2)) ∧ ((∃ n24 : Nat, ((n2 + n24) = n16)) → (n19 = 0))) ∧ ((((∃ n24 : Nat, (((Nat.succ n2) + n24) = n16)) → (n20 = 0)) ∧ ((∃ n24 : Nat, ((n16 + n24) = n2)) → (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((n16 + n24) = n2) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n2)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n2) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n2) * n29))) + n25)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n16)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n16) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n16) * n29))) + n26)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n24)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)))))))) ∧ (((n26 * n27) * n20) = n25))))))))))) ∧ ((((∃ n24 : Nat, (((Nat.succ n19) + n24) = n11)) → (n21 = 0)) ∧ ((∃ n24 : Nat, ((n11 + n24) = n19)) → (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((n11 + n24) = n19) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n19)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n19) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n19) * n29))) + n25)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n11)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n11) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n11) * n29))) + n26)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n24)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)))))))) ∧ (((n26 * n27) * n21) = n25))))))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n11)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ (n27 * n3)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 * n3))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n11) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n11) * n25))) + n22)))))))) ∧ (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n16) * n1)))) ∧ (∃ n24 : Nat, (n0 = ((n24 * (Nat.succ ((Nat.succ n16) * n1))) + n23)))) ∧ (n18 = (((n20 * n21) * n22) * n23))))))))))))) ∧ (((∃ n19 : Nat, (((Nat.succ (n16 + n11)) + n19) = n2)) → False) → (n18 = 0))) ∧ ((∃ n19 : Nat, (((Nat.succ (n17 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + n18))))))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n5)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ (n4 + n11)) + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((((∃ n19 : Nat, ((n4 + n19) = n2)) → ((n4 + n14) = n2)) ∧ ((∃ n19 : Nat, ((n2 + n19) = n4)) → (n14 = 0))) ∧ ((((∃ n19 : Nat, (((Nat.succ n2) + n19) = n4)) → (n15 = 0)) ∧ ((∃ n19 : Nat, ((n4 + n19) = n2)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n4 + n19) = n2) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n2)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n2) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n2) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n4)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n4) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n15) = n20))))))))))) ∧ ((((∃ n19 : Nat, (((Nat.succ n14) + n19) = n11)) → (n16 = 0)) ∧ ((∃ n19 : Nat, ((n11 + n19) = n14)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n11 + n19) = n14) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n14)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n14) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n11)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n11) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n11) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n16) = n20))))))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n11)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n3)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n3))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n11) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n17)))))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n4) * n1))) + n18)))) ∧ (n13 = (((n15 * n16) * n17) * n18))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ (n4 + n11)) + n14) = n2)) → False) → (n13 = 0))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) → (n6 = (n7 + n8)))))))))))))) :=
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
