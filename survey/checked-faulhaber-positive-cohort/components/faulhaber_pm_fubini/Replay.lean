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
v n3
s 22
+ 23 2
= 24 6
imp 25 8
all 26
imp 27 8
+ 13 22
= 12 29
imp 30 8
all 31
imp 32 8
imp 33 8
imp 28 34
imp 35 8
s 4
+ 37 2
= 38 0
imp 39 8
all 40
imp 41 8
s 12
+ 43 2
v n4
* 23 45
s 46
= 44 47
imp 48 8
all 49
imp 50 8
v n5
* 2 47
+ 53 12
= 52 54
imp 55 8
all 56
imp 57 8
imp 58 8
imp 51 59
imp 60 8
v n9
s 62
* 63 4
s 64
= 24 65
imp 66 8
all 67
imp 68 8
* 2 65
+ 70 22
= 12 71
imp 72 8
all 73
imp 74 8
imp 75 8
imp 69 76
imp 77 8
v n10
= 38 79
imp 80 8
all 81
imp 82 8
v n8
+ 84 22
s 85
+ 86 2
v n14
= 87 88
imp 89 8
all 90
imp 91 8
v n13
+ 93 2
v n19
= 94 95
imp 96 8
all 97
imp 98 8
v n12
+ 100 45
v n18
= 101 102
imp 99 103
+ 95 2
= 105 93
imp 106 8
all 107
imp 108 8
= 45 0
imp 109 110
imp 111 8
imp 104 112
imp 113 8
s 95
+ 115 2
= 116 93
imp 117 8
all 118
imp 119 8
= 22 0
imp 120 121
v n16
+ 123 22
v n22
= 124 125
s 1
+ 127 2
= 128 6
imp 129 8
all 130
imp 131 8
+ 13 1
= 12 133
imp 134 8
all 135
imp 136 8
imp 137 8
imp 132 138
imp 139 8
v n27
= 44 141
imp 142 8
all 143
imp 144 8
* 43 22
s 146
= 38 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 4
= 45 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
* 43 4
s 161
+ 162 2
s 43
* 164 22
s 165
= 163 166
imp 167 8
all 168
imp 169 8
* 2 166
+ 171 161
= 45 172
imp 173 8
all 174
imp 175 8
imp 176 8
imp 170 177
imp 178 8
imp 160 179
imp 145 180
all 181
all 182
s 52
+ 184 2
v n25
s 186
* 187 4
s 188
= 185 189
imp 190 8
all 191
imp 192 8
* 2 189
+ 194 52
= 12 195
imp 196 8
all 197
imp 198 8
imp 199 8
imp 193 200
imp 201 8
imp 202 8
imp 183 203
imp 204 8
imp 205 8
imp 140 206
imp 207 8
imp 208 8
all 209
imp 210 8
imp 211 8
all 212
imp 213 8
v n21
= 44 215
imp 216 8
all 217
imp 218 8
imp 219 180
all 220
all 221
s 45
+ 223 2
* 115 4
s 225
= 224 226
imp 227 8
all 228
imp 229 8
* 2 226
+ 231 45
= 12 232
imp 233 8
all 234
imp 235 8
imp 236 8
imp 230 237
imp 238 8
imp 239 8
imp 222 240
imp 241 8
imp 242 8
imp 140 243
imp 244 8
imp 245 8
all 246
imp 247 8
imp 248 8
all 249
imp 250 8
= 44 84
imp 252 8
all 253
imp 254 8
imp 255 180
all 256
all 257
v n6
s 259
* 260 4
s 261
= 24 262
imp 263 8
all 264
imp 265 8
* 2 262
+ 267 22
= 12 268
imp 269 8
all 270
imp 271 8
imp 272 8
imp 266 273
imp 274 8
imp 275 8
imp 258 276
imp 277 8
imp 278 8
imp 140 279
imp 280 8
imp 281 8
all 282
imp 283 8
imp 284 8
all 285
imp 286 8
* 4 2
v n7
* 288 289
= 290 12
imp 291 8
imp 287 292
imp 293 8
imp 294 8
imp 251 295
imp 296 8
imp 297 8
imp 214 298
imp 299 8
imp 300 8
imp 126 301
imp 302 8
imp 303 8
all 304
imp 305 8
imp 306 8
all 307
imp 308 8
imp 309 8
all 310
imp 311 8
imp 312 8
all 313
imp 314 8
imp 99 315
imp 316 8
imp 122 317
imp 318 8
= 185 84
imp 320 8
all 321
imp 322 8
= 12 0
imp 323 324
+ 84 2
= 326 52
imp 327 8
all 328
imp 329 8
v n11
+ 331 22
= 332 84
= 44 93
imp 334 8
all 335
imp 336 8
imp 337 180
all 338
all 339
s 331
* 341 4
s 342
= 185 343
imp 344 8
all 345
imp 346 8
* 2 343
+ 348 52
= 12 349
imp 350 8
all 351
imp 352 8
imp 353 8
imp 347 354
imp 355 8
imp 356 8
imp 340 357
imp 358 8
imp 359 8
imp 140 360
imp 361 8
imp 362 8
all 363
imp 364 8
imp 365 8
all 366
imp 367 8
= 44 123
imp 369 8
all 370
imp 371 8
imp 372 180
all 373
all 374
s 88
* 376 4
s 377
= 224 378
imp 379 8
all 380
imp 381 8
* 2 378
+ 383 45
= 12 384
imp 385 8
all 386
imp 387 8
imp 388 8
imp 382 389
imp 390 8
imp 391 8
imp 375 392
imp 393 8
imp 394 8
imp 140 395
imp 396 8
imp 397 8
all 398
imp 399 8
imp 400 8
all 401
imp 402 8
* 288 259
= 404 12
imp 405 8
imp 287 406
imp 407 8
imp 408 8
imp 403 409
imp 410 8
imp 411 8
imp 368 412
imp 413 8
imp 414 8
imp 333 415
imp 416 8
imp 417 8
all 418
imp 419 8
imp 420 8
all 421
imp 422 8
imp 423 8
all 424
imp 425 8
imp 426 8
all 427
imp 428 8
imp 330 429
imp 430 8
imp 325 431
imp 432 8
= 44 100
imp 434 8
all 435
imp 436 8
* 4 125
s 438
+ 439 2
= 440 166
imp 441 8
all 442
imp 443 8
+ 171 438
= 45 445
imp 446 8
all 447
imp 448 8
imp 449 8
imp 444 450
imp 451 8
imp 160 452
imp 437 453
all 454
all 455
s 79
* 457 4
s 458
= 224 459
imp 460 8
all 461
imp 462 8
* 2 459
+ 464 45
= 12 465
imp 466 8
all 467
imp 468 8
imp 469 8
imp 463 470
imp 471 8
imp 472 8
imp 456 473
imp 474 8
imp 475 8
imp 140 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 481 8
all 482
imp 483 8
s 93
v n20
* 485 486
s 487
= 38 488
imp 489 8
all 490
imp 491 8
* 2 488
+ 493 4
= 215 494
imp 495 8
all 496
imp 497 8
imp 498 8
imp 492 499
imp 500 8
* 22 12
* 502 4
* 503 2
= 52 504
imp 505 8
imp 501 506
imp 507 8
imp 508 8
imp 484 509
imp 510 8
imp 511 8
imp 433 512
imp 513 8
imp 514 8
imp 319 515
imp 516 8
imp 517 8
imp 114 518
imp 519 8
imp 520 8
all 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 529 8
all 530
imp 531 8
imp 532 8
all 533
imp 534 8
imp 92 535
imp 92 8
= 2 0
imp 537 538
imp 539 8
imp 536 540
imp 541 8
+ 12 4
s 543
+ 544 2
s 23
* 546 45
s 547
= 545 548
imp 549 8
all 550
imp 551 8
* 2 548
+ 553 543
= 52 554
imp 555 8
all 556
imp 557 8
imp 558 8
imp 552 559
imp 560 8
imp 561 8
imp 542 562
imp 563 8
imp 564 8
imp 61 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 570 8
all 571
imp 572 8
imp 83 573
all 574
imp 575 8
imp 78 576
imp 577 8
imp 578 8
imp 21 579
imp 580 8
imp 581 8
all 582
imp 583 8
imp 584 8
all 585
imp 586 8
imp 587 562
imp 588 8
imp 589 8
imp 61 590
imp 591 8
imp 592 8
all 593
imp 594 8
imp 595 8
all 596
imp 597 8
imp 42 598
all 599
imp 600 8
imp 36 601
imp 602 8
imp 603 8
imp 21 604
imp 605 8
imp 606 8
all 607
imp 608 8
imp 609 8
all 610
imp 611 8
imp 612 538
all 613
all 614
all 615
all 616
all 617
all 618
* 223 4
s 620
= 24 621
imp 622 8
all 623
imp 624 8
* 2 621
+ 626 22
= 12 627
imp 628 8
all 629
imp 630 8
imp 631 8
imp 625 632
imp 633 8
= 38 52
imp 635 8
all 636
imp 637 8
+ 22 84
s 639
+ 640 2
= 641 88
imp 642 8
all 643
imp 644 8
= 326 95
imp 646 8
all 647
imp 648 8
+ 289 45
= 650 102
imp 649 651
= 105 84
imp 653 8
all 654
imp 655 8
imp 656 110
imp 657 8
imp 652 658
imp 659 8
= 116 84
imp 661 8
all 662
imp 663 8
imp 664 121
= 332 125
imp 403 295
imp 667 8
imp 668 8
imp 214 669
imp 670 8
imp 671 8
imp 666 672
imp 673 8
imp 674 8
all 675
imp 676 8
imp 677 8
all 678
imp 679 8
imp 680 8
all 681
imp 682 8
imp 683 8
all 684
imp 685 8
imp 649 686
imp 687 8
imp 665 688
imp 689 8
= 185 93
imp 691 8
all 692
imp 693 8
imp 694 324
= 94 52
imp 696 8
all 697
imp 698 8
= 124 84
imp 251 409
imp 701 8
imp 702 8
imp 368 703
imp 704 8
imp 705 8
imp 700 706
imp 707 8
imp 708 8
all 709
imp 710 8
imp 711 8
all 712
imp 713 8
imp 714 8
all 715
imp 716 8
imp 717 8
all 718
imp 719 8
imp 699 720
imp 721 8
imp 695 722
imp 723 8
v n17
= 44 725
imp 726 8
all 727
imp 728 8
imp 729 453
all 730
all 731
v n15
s 733
* 734 4
s 735
= 224 736
imp 737 8
all 738
imp 739 8
* 2 736
+ 741 45
= 12 742
imp 743 8
all 744
imp 745 8
imp 746 8
imp 740 747
imp 748 8
imp 749 8
imp 732 750
imp 751 8
imp 752 8
imp 140 753
imp 754 8
imp 755 8
all 756
imp 757 8
imp 758 8
all 759
imp 760 8
s 84
* 762 486
s 763
= 38 764
imp 765 8
all 766
imp 767 8
* 2 764
+ 769 4
= 215 770
imp 771 8
all 772
imp 773 8
imp 774 8
imp 768 775
imp 776 8
imp 777 506
imp 778 8
imp 779 8
imp 761 780
imp 781 8
imp 782 8
imp 724 783
imp 784 8
imp 785 8
imp 690 786
imp 787 8
imp 788 8
imp 660 789
imp 790 8
imp 791 8
all 792
imp 793 8
imp 794 8
all 795
imp 796 8
imp 797 8
all 798
imp 799 8
imp 800 8
all 801
imp 802 8
imp 803 8
all 804
imp 805 8
imp 645 806
imp 645 8
imp 808 538
imp 809 8
imp 807 810
imp 811 8
imp 812 562
imp 813 8
imp 814 8
imp 61 815
imp 816 8
imp 817 8
all 818
imp 819 8
imp 820 8
all 821
imp 822 8
imp 42 823
all 824
imp 825 8
imp 36 826
imp 827 8
imp 828 8
imp 21 829
imp 830 8
imp 831 8
all 832
imp 833 8
imp 834 8
all 835
imp 836 8
imp 837 562
imp 838 8
imp 839 8
imp 61 840
imp 841 8
imp 842 8
all 843
imp 844 8
imp 845 8
all 846
imp 847 8
imp 638 848
all 849
imp 850 8
imp 634 851
imp 852 8
imp 853 8
imp 21 854
imp 855 8
imp 856 8
all 857
imp 858 8
imp 859 8
all 860
imp 861 8
imp 862 538
all 863
all 864
all 865
all 866
all 867
all 868
s 223
* 870 4
s 871
= 24 872
imp 873 8
all 874
imp 875 8
* 2 872
+ 877 22
= 12 878
imp 879 8
all 880
imp 881 8
imp 882 8
imp 876 883
imp 884 8
= 38 184
imp 886 8
all 887
imp 888 8
= 24 459
imp 890 8
all 891
imp 892 8
+ 464 22
= 12 894
imp 895 8
all 896
imp 897 8
imp 898 8
imp 893 899
imp 900 8
= 38 331
imp 902 8
all 903
imp 904 8
= 87 733
imp 906 8
all 907
imp 908 8
= 94 486
imp 910 8
all 911
imp 912 8
= 101 95
imp 913 914
+ 486 2
= 916 93
imp 917 8
all 918
imp 919 8
imp 920 110
imp 921 8
imp 915 922
imp 923 8
s 486
+ 925 2
= 926 93
imp 927 8
all 928
imp 929 8
imp 930 121
v n23
= 124 932
v n28
= 44 934
imp 935 8
all 936
imp 937 8
imp 938 180
all 939
all 940
v n26
s 942
* 943 4
s 944
= 185 945
imp 946 8
all 947
imp 948 8
* 2 945
+ 950 52
= 12 951
imp 952 8
all 953
imp 954 8
imp 955 8
imp 949 956
imp 957 8
imp 958 8
imp 941 959
imp 960 8
imp 961 8
imp 140 962
imp 963 8
imp 964 8
all 965
imp 966 8
imp 967 8
all 968
imp 969 8
imp 970 298
imp 971 8
imp 972 8
imp 933 973
imp 974 8
imp 975 8
all 976
imp 977 8
imp 978 8
all 979
imp 980 8
imp 981 8
all 982
imp 983 8
imp 984 8
all 985
imp 986 8
imp 913 987
imp 988 8
imp 931 989
imp 990 8
* 4 932
s 992
+ 993 2
= 994 166
imp 995 8
all 996
imp 997 8
+ 171 992
= 45 999
imp 1000 8
all 1001
imp 1002 8
imp 1003 8
imp 998 1004
imp 1005 8
imp 160 1006
imp 437 1007
all 1008
all 1009
imp 1010 473
imp 1011 8
imp 1012 8
imp 140 1013
imp 1014 8
imp 1015 8
all 1016
imp 1017 8
imp 1018 8
all 1019
imp 1020 8
* 485 215
s 1022
= 38 1023
imp 1024 8
all 1025
imp 1026 8
* 2 1023
+ 1028 4
= 125 1029
imp 1030 8
all 1031
imp 1032 8
imp 1033 8
imp 1027 1034
imp 1035 8
imp 1036 506
imp 1037 8
imp 1038 8
imp 1021 1039
imp 1040 8
imp 1041 8
imp 433 1042
imp 1043 8
imp 1044 8
imp 991 1045
imp 1046 8
imp 1047 8
imp 924 1048
imp 1049 8
imp 1050 8
all 1051
imp 1052 8
imp 1053 8
all 1054
imp 1055 8
imp 1056 8
all 1057
imp 1058 8
imp 1059 8
all 1060
imp 1061 8
imp 1062 8
all 1063
imp 1064 8
imp 909 1065
imp 909 8
imp 1067 538
imp 1068 8
imp 1066 1069
imp 1070 8
imp 1071 562
imp 1072 8
imp 1073 8
imp 61 1074
imp 1075 8
imp 1076 8
all 1077
imp 1078 8
imp 1079 8
all 1080
imp 1081 8
imp 905 1082
all 1083
imp 1084 8
imp 901 1085
imp 1086 8
imp 1087 8
imp 21 1088
imp 1089 8
imp 1090 8
all 1091
imp 1092 8
imp 1093 8
all 1094
imp 1095 8
imp 1096 562
imp 1097 8
imp 1098 8
imp 61 1099
imp 1100 8
imp 1101 8
all 1102
imp 1103 8
imp 1104 8
all 1105
imp 1106 8
imp 889 1107
all 1108
imp 1109 8
imp 885 1110
imp 1111 8
imp 1112 8
imp 21 1113
imp 1114 8
imp 1115 8
all 1116
imp 1117 8
imp 1118 8
all 1119
imp 1120 8
= 224 262
imp 1122 8
all 1123
imp 1124 8
+ 267 45
= 12 1126
imp 1127 8
all 1128
imp 1129 8
imp 1130 8
imp 1125 1131
imp 1132 8
= 38 289
imp 1134 8
all 1135
imp 1136 8
s 100
* 1138 4
s 1139
= 24 1140
imp 1141 8
all 1142
imp 1143 8
* 2 1140
+ 1145 22
= 12 1146
imp 1147 8
all 1148
imp 1149 8
imp 1150 8
imp 1144 1151
imp 1152 8
= 38 93
imp 1154 8
all 1155
imp 1156 8
= 87 725
imp 1158 8
all 1159
imp 1160 8
= 94 125
imp 1162 8
all 1163
imp 1164 8
= 101 215
imp 1165 1166
+ 125 2
= 1168 93
imp 1169 8
all 1170
imp 1171 8
imp 1172 110
imp 1173 8
imp 1167 1174
imp 1175 8
s 125
+ 1177 2
= 1178 93
imp 1179 8
all 1180
imp 1181 8
imp 1182 121
= 124 186
v n30
= 44 1185
imp 1186 8
all 1187
imp 1188 8
imp 1189 180
all 1190
all 1191
s 934
* 1193 4
s 1194
= 185 1195
imp 1196 8
all 1197
imp 1198 8
* 2 1195
+ 1200 52
= 12 1201
imp 1202 8
all 1203
imp 1204 8
imp 1205 8
imp 1199 1206
imp 1207 8
imp 1208 8
imp 1192 1209
imp 1210 8
imp 1211 8
imp 140 1212
imp 1213 8
imp 1214 8
all 1215
imp 1216 8
imp 1217 8
all 1218
imp 1219 8
imp 1220 298
imp 1221 8
imp 1222 8
imp 1184 1223
imp 1224 8
imp 1225 8
all 1226
imp 1227 8
imp 1228 8
all 1229
imp 1230 8
imp 1231 8
all 1232
imp 1233 8
imp 1234 8
all 1235
imp 1236 8
imp 1165 1237
imp 1238 8
imp 1183 1239
imp 1240 8
* 4 186
s 1242
+ 1243 2
= 1244 166
imp 1245 8
all 1246
imp 1247 8
+ 171 1242
= 45 1249
imp 1250 8
all 1251
imp 1252 8
imp 1253 8
imp 1248 1254
imp 1255 8
imp 160 1256
imp 437 1257
all 1258
all 1259
imp 1260 473
imp 1261 8
imp 1262 8
imp 140 1263
imp 1264 8
imp 1265 8
all 1266
imp 1267 8
imp 1268 8
all 1269
imp 1270 8
* 485 932
s 1272
= 38 1273
imp 1274 8
all 1275
imp 1276 8
v n24
* 2 1273
+ 1279 4
= 1278 1280
imp 1281 8
all 1282
imp 1283 8
imp 1284 8
imp 1277 1285
imp 1286 8
imp 1287 506
imp 1288 8
imp 1289 8
imp 1271 1290
imp 1291 8
imp 1292 8
imp 433 1293
imp 1294 8
imp 1295 8
imp 1241 1296
imp 1297 8
imp 1298 8
imp 1176 1299
imp 1300 8
imp 1301 8
all 1302
imp 1303 8
imp 1304 8
all 1305
imp 1306 8
imp 1307 8
all 1308
imp 1309 8
imp 1310 8
all 1311
imp 1312 8
imp 1313 8
all 1314
imp 1315 8
imp 1161 1316
imp 1161 8
imp 1318 538
imp 1319 8
imp 1317 1320
imp 1321 8
imp 1322 562
imp 1323 8
imp 1324 8
imp 61 1325
imp 1326 8
imp 1327 8
all 1328
imp 1329 8
imp 1330 8
all 1331
imp 1332 8
imp 1157 1333
all 1334
imp 1335 8
imp 1153 1336
imp 1337 8
imp 1338 8
imp 21 1339
imp 1340 8
imp 1341 8
all 1342
imp 1343 8
imp 1344 8
all 1345
imp 1346 8
imp 1347 562
imp 1348 8
imp 1349 8
imp 61 1350
imp 1351 8
imp 1352 8
all 1353
imp 1354 8
imp 1355 8
all 1356
imp 1357 8
imp 1137 1358
all 1359
imp 1360 8
imp 1133 1361
imp 1362 8
imp 1363 8
imp 21 1364
imp 1365 8
imp 1366 8
all 1367
imp 1368 8
imp 1369 8
all 1370
imp 1371 8
s 289
* 1373 4
s 1374
= 24 1375
imp 1376 8
all 1377
imp 1378 8
* 2 1375
+ 1380 22
= 12 1381
imp 1382 8
all 1383
imp 1384 8
imp 1385 8
imp 1379 1386
imp 1387 8
= 38 84
imp 1389 8
all 1390
imp 1391 8
+ 62 22
s 1393
+ 1394 2
= 1395 100
imp 1396 8
all 1397
imp 1398 8
+ 88 2
= 1400 725
imp 1401 8
all 1402
imp 1403 8
+ 93 45
= 1405 123
imp 1404 1406
+ 725 2
= 1408 88
imp 1409 8
all 1410
imp 1411 8
imp 1412 110
imp 1413 8
imp 1407 1414
imp 1415 8
s 725
+ 1417 2
= 1418 88
imp 1419 8
all 1420
imp 1421 8
imp 1422 121
+ 725 22
= 1424 486
= 44 186
imp 1426 8
all 1427
imp 1428 8
imp 1429 180
all 1430
all 1431
s 932
* 1433 4
s 1434
= 185 1435
imp 1436 8
all 1437
imp 1438 8
* 2 1435
+ 1440 52
= 12 1441
imp 1442 8
all 1443
imp 1444 8
imp 1445 8
imp 1439 1446
imp 1447 8
imp 1448 8
imp 1432 1449
imp 1450 8
imp 1451 8
imp 140 1452
imp 1453 8
imp 1454 8
all 1455
imp 1456 8
imp 1457 8
all 1458
imp 1459 8
= 44 125
imp 1461 8
all 1462
imp 1463 8
imp 1464 180
all 1465
all 1466
* 925 4
s 1468
= 224 1469
imp 1470 8
all 1471
imp 1472 8
* 2 1469
+ 1474 45
= 12 1475
imp 1476 8
all 1477
imp 1478 8
imp 1479 8
imp 1473 1480
imp 1481 8
imp 1482 8
imp 1467 1483
imp 1484 8
imp 1485 8
imp 140 1486
imp 1487 8
imp 1488 8
all 1489
imp 1490 8
imp 1491 8
all 1492
imp 1493 8
imp 1494 295
imp 1495 8
imp 1496 8
imp 1460 1497
imp 1498 8
imp 1499 8
imp 1425 1500
imp 1501 8
imp 1502 8
all 1503
imp 1504 8
imp 1505 8
all 1506
imp 1507 8
imp 1508 8
all 1509
imp 1510 8
imp 1511 8
all 1512
imp 1513 8
imp 1404 1514
imp 1515 8
imp 1423 1516
imp 1517 8
* 4 486
s 1519
+ 1520 2
= 1521 166
imp 1522 8
all 1523
imp 1524 8
+ 171 1519
= 45 1526
imp 1527 8
all 1528
imp 1529 8
imp 1530 8
imp 1525 1531
imp 1532 8
imp 160 1533
imp 437 1534
all 1535
all 1536
imp 1537 473
imp 1538 8
imp 1539 8
imp 140 1540
imp 1541 8
imp 1542 8
all 1543
imp 1544 8
imp 1545 8
all 1546
imp 1547 8
* 376 102
s 1549
= 38 1550
imp 1551 8
all 1552
imp 1553 8
* 2 1550
+ 1555 4
= 95 1556
imp 1557 8
all 1558
imp 1559 8
imp 1560 8
imp 1554 1561
imp 1562 8
imp 1563 506
imp 1564 8
imp 1565 8
imp 1548 1566
imp 1567 8
imp 1568 8
imp 433 1569
imp 1570 8
imp 1571 8
imp 1518 1572
imp 1573 8
imp 1574 8
imp 1416 1575
imp 1576 8
imp 1577 8
all 1578
imp 1579 8
imp 1580 8
all 1581
imp 1582 8
imp 1583 8
all 1584
imp 1585 8
imp 1586 8
all 1587
imp 1588 8
imp 1589 8
all 1590
imp 1591 8
imp 1399 1592
imp 1399 8
imp 1594 538
imp 1595 8
imp 1593 1596
imp 1597 8
imp 1598 562
imp 1599 8
imp 1600 8
imp 61 1601
imp 1602 8
imp 1603 8
all 1604
imp 1605 8
imp 1606 8
all 1607
imp 1608 8
imp 1392 1609
all 1610
imp 1611 8
imp 1388 1612
imp 1613 8
imp 1614 8
imp 21 1615
imp 1616 8
imp 1617 8
all 1618
imp 1619 8
imp 1620 8
all 1621
imp 1622 8
+ 4 2
= 12 1624
imp 1625 8
imp 1623 1626
imp 1627 8
imp 1628 8
imp 1372 1629
imp 1630 8
imp 1631 8
all 1632
imp 1633 8
imp 1634 8
all 1635
imp 1636 8
imp 1121 1637
all 1638
all 1639
all 1640
all 1641
all 1642
all 1643
all 1644
= 641 733
imp 1646 8
all 1647
imp 1648 8
= 326 486
imp 1650 8
all 1651
imp 1652 8
= 650 95
imp 1653 1654
= 916 84
imp 1656 8
all 1657
imp 1658 8
imp 1659 110
imp 1660 8
imp 1655 1661
imp 1662 8
= 926 84
imp 1664 8
all 1665
imp 1666 8
imp 1667 121
= 332 932
imp 970 669
imp 1670 8
imp 1671 8
imp 1669 1672
imp 1673 8
imp 1674 8
all 1675
imp 1676 8
imp 1677 8
all 1678
imp 1679 8
imp 1680 8
all 1681
imp 1682 8
imp 1683 8
all 1684
imp 1685 8
imp 1653 1686
imp 1687 8
imp 1668 1688
imp 1689 8
imp 729 1007
all 1691
all 1692
imp 1693 750
imp 1694 8
imp 1695 8
imp 140 1696
imp 1697 8
imp 1698 8
all 1699
imp 1700 8
imp 1701 8
all 1702
imp 1703 8
* 762 215
s 1705
= 38 1706
imp 1707 8
all 1708
imp 1709 8
* 2 1706
+ 1711 4
= 125 1712
imp 1713 8
all 1714
imp 1715 8
imp 1716 8
imp 1710 1717
imp 1718 8
imp 1719 506
imp 1720 8
imp 1721 8
imp 1704 1722
imp 1723 8
imp 1724 8
imp 724 1725
imp 1726 8
imp 1727 8
imp 1690 1728
imp 1729 8
imp 1730 8
imp 1663 1731
imp 1732 8
imp 1733 8
all 1734
imp 1735 8
imp 1736 8
all 1737
imp 1738 8
imp 1739 8
all 1740
imp 1741 8
imp 1742 8
all 1743
imp 1744 8
imp 1745 8
all 1746
imp 1747 8
imp 1649 1748
imp 1649 8
imp 1750 538
imp 1751 8
imp 1749 1752
imp 1753 8
imp 1754 562
imp 1755 8
imp 1756 8
imp 61 1757
imp 1758 8
imp 1759 8
all 1760
imp 1761 8
imp 1762 8
all 1763
imp 1764 8
imp 905 1765
all 1766
imp 1767 8
imp 901 1768
imp 1769 8
imp 1770 8
imp 21 1771
imp 1772 8
imp 1773 8
all 1774
imp 1775 8
imp 1776 8
all 1777
imp 1778 8
imp 1779 562
imp 1780 8
imp 1781 8
imp 61 1782
imp 1783 8
imp 1784 8
all 1785
imp 1786 8
imp 1787 8
all 1788
imp 1789 8
imp 638 1790
all 1791
imp 1792 8
imp 634 1793
imp 1794 8
imp 1795 8
imp 21 1796
imp 1797 8
imp 1798 8
all 1799
imp 1800 8
imp 1801 8
all 1802
imp 1803 8
imp 1804 8
all 1805
imp 1806 8
all 1807
all 1808
all 1809
all 1810
all 1811
all 1812
= 185 262
imp 1814 8
all 1815
imp 1816 8
+ 267 52
= 12 1818
imp 1819 8
all 1820
imp 1821 8
imp 1822 8
imp 1817 1823
imp 1824 8
s 1138
* 1826 4
s 1827
= 24 1828
imp 1829 8
all 1830
imp 1831 8
* 2 1828
+ 1833 22
= 12 1834
imp 1835 8
all 1836
imp 1837 8
imp 1838 8
imp 1832 1839
imp 1840 8
= 38 485
imp 1842 8
all 1843
imp 1844 8
= 641 725
imp 1846 8
all 1847
imp 1848 8
= 326 125
imp 1850 8
all 1851
imp 1852 8
= 650 215
imp 1853 1854
= 1168 84
imp 1856 8
all 1857
imp 1858 8
imp 1859 110
imp 1860 8
imp 1855 1861
imp 1862 8
= 1178 84
imp 1864 8
all 1865
imp 1866 8
imp 1867 121
= 332 186
imp 1220 669
imp 1870 8
imp 1871 8
imp 1869 1872
imp 1873 8
imp 1874 8
all 1875
imp 1876 8
imp 1877 8
all 1878
imp 1879 8
imp 1880 8
all 1881
imp 1882 8
imp 1883 8
all 1884
imp 1885 8
imp 1853 1886
imp 1887 8
imp 1868 1888
imp 1889 8
imp 729 1257
all 1891
all 1892
imp 1893 750
imp 1894 8
imp 1895 8
imp 140 1896
imp 1897 8
imp 1898 8
all 1899
imp 1900 8
imp 1901 8
all 1902
imp 1903 8
* 762 932
s 1905
= 38 1906
imp 1907 8
all 1908
imp 1909 8
* 2 1906
+ 1911 4
= 1278 1912
imp 1913 8
all 1914
imp 1915 8
imp 1916 8
imp 1910 1917
imp 1918 8
imp 1919 506
imp 1920 8
imp 1921 8
imp 1904 1922
imp 1923 8
imp 1924 8
imp 724 1925
imp 1926 8
imp 1927 8
imp 1890 1928
imp 1929 8
imp 1930 8
imp 1863 1931
imp 1932 8
imp 1933 8
all 1934
imp 1935 8
imp 1936 8
all 1937
imp 1938 8
imp 1939 8
all 1940
imp 1941 8
imp 1942 8
all 1943
imp 1944 8
imp 1945 8
all 1946
imp 1947 8
imp 1849 1948
imp 1849 8
imp 1950 538
imp 1951 8
imp 1949 1952
imp 1953 8
imp 1954 562
imp 1955 8
imp 1956 8
imp 61 1957
imp 1958 8
imp 1959 8
all 1960
imp 1961 8
imp 1962 8
all 1963
imp 1964 8
imp 1845 1965
all 1966
imp 1967 8
imp 1841 1968
imp 1969 8
imp 1970 8
imp 21 1971
imp 1972 8
imp 1973 8
all 1974
imp 1975 8
imp 1976 8
all 1977
imp 1978 8
imp 1979 562
imp 1980 8
imp 1981 8
imp 61 1982
imp 1983 8
imp 1984 8
all 1985
imp 1986 8
imp 1987 8
all 1988
imp 1989 8
imp 1137 1990
all 1991
imp 1992 8
imp 1825 1993
imp 1994 8
imp 1995 8
imp 21 1996
imp 1997 8
imp 1998 8
all 1999
imp 2000 8
imp 2001 8
all 2002
imp 2003 8
imp 1157 1965
all 2005
imp 2006 8
imp 1153 2007
imp 2008 8
imp 2009 8
imp 21 2010
imp 2011 8
imp 2012 8
all 2013
imp 2014 8
imp 2015 8
all 2016
imp 2017 8
imp 2018 562
imp 2019 8
imp 2020 8
imp 61 2021
imp 2022 8
imp 2023 8
all 2024
imp 2025 8
imp 2026 8
all 2027
imp 2028 8
imp 1137 2029
all 2030
imp 2031 8
imp 1133 2032
imp 2033 8
imp 2034 8
imp 21 2035
imp 2036 8
imp 2037 8
all 2038
imp 2039 8
imp 2040 8
all 2041
imp 2042 8
+ 79 22
s 2044
+ 2045 2
= 2046 100
imp 2047 8
all 2048
imp 2049 8
+ 733 2
= 2051 725
imp 2052 8
all 2053
imp 2054 8
+ 88 45
= 2056 123
imp 2055 2057
= 1408 733
imp 2059 8
all 2060
imp 2061 8
imp 2062 110
imp 2063 8
imp 2058 2064
imp 2065 8
= 1418 733
imp 2067 8
all 2068
imp 2069 8
imp 2070 121
+ 102 22
= 2072 486
= 44 932
imp 2074 8
all 2075
imp 2076 8
imp 2077 180
all 2078
all 2079
s 215
* 2081 4
s 2082
= 224 2083
imp 2084 8
all 2085
imp 2086 8
* 2 2083
+ 2088 45
= 12 2089
imp 2090 8
all 2091
imp 2092 8
imp 2093 8
imp 2087 2094
imp 2095 8
imp 2096 8
imp 2080 2097
imp 2098 8
imp 2099 8
imp 140 2100
imp 2101 8
imp 2102 8
all 2103
imp 2104 8
imp 2105 8
all 2106
imp 2107 8
imp 2108 295
imp 2109 8
imp 2110 8
imp 1460 2111
imp 2112 8
imp 2113 8
imp 2073 2114
imp 2115 8
imp 2116 8
all 2117
imp 2118 8
imp 2119 8
all 2120
imp 2121 8
imp 2122 8
all 2123
imp 2124 8
imp 2125 8
all 2126
imp 2127 8
imp 2055 2128
imp 2129 8
imp 2071 2130
imp 2131 8
* 734 102
s 2133
= 38 2134
imp 2135 8
all 2136
imp 2137 8
* 2 2134
+ 2139 4
= 95 2140
imp 2141 8
all 2142
imp 2143 8
imp 2144 8
imp 2138 2145
imp 2146 8
imp 2147 506
imp 2148 8
imp 2149 8
imp 1548 2150
imp 2151 8
imp 2152 8
imp 433 2153
imp 2154 8
imp 2155 8
imp 2132 2156
imp 2157 8
imp 2158 8
imp 2066 2159
imp 2160 8
imp 2161 8
all 2162
imp 2163 8
imp 2164 8
all 2165
imp 2166 8
imp 2167 8
all 2168
imp 2169 8
imp 2170 8
all 2171
imp 2172 8
imp 2173 8
all 2174
imp 2175 8
imp 2050 2176
imp 2050 8
imp 2178 538
imp 2179 8
imp 2177 2180
imp 2181 8
imp 2182 562
imp 2183 8
imp 2184 8
imp 61 2185
imp 2186 8
imp 2187 8
all 2188
imp 2189 8
imp 2190 8
all 2191
imp 2192 8
imp 1137 2193
all 2194
imp 2195 8
imp 275 2196
imp 2197 8
imp 2198 8
imp 21 2199
imp 2200 8
imp 2201 8
all 2202
imp 2203 8
imp 2204 8
all 2205
imp 2206 8
imp 2207 1625
imp 2043 2208
imp 2004 2209
all 2210
all 2211
all 2212
all 2213
all 2214
all 2215
all 2216
all 2217
all 2218
* 184 4
s 2220
= 224 2221
imp 2222 8
all 2223
imp 2224 8
* 2 2221
+ 2226 45
= 12 2227
imp 2228 8
all 2229
imp 2230 8
imp 2231 8
imp 2225 2232
imp 2233 8
= 38 259
imp 2235 8
all 2236
imp 2237 8
= 24 343
imp 2239 8
all 2240
imp 2241 8
+ 348 22
= 12 2243
imp 2244 8
all 2245
imp 2246 8
imp 2247 8
imp 2242 2248
imp 2249 8
= 38 100
imp 2251 8
all 2252
imp 2253 8
= 87 123
imp 2255 8
all 2256
imp 2257 8
= 94 215
imp 2259 8
all 2260
imp 2261 8
= 101 486
imp 2262 2263
+ 215 2
= 2265 93
imp 2266 8
all 2267
imp 2268 8
imp 2269 110
imp 2270 8
imp 2264 2271
imp 2272 8
+ 2081 2
= 2274 93
imp 2275 8
all 2276
imp 2277 8
imp 2278 121
= 124 1278
v n29
= 44 2281
imp 2282 8
all 2283
imp 2284 8
imp 2285 180
all 2286
all 2287
s 141
* 2289 4
s 2290
= 185 2291
imp 2292 8
all 2293
imp 2294 8
* 2 2291
+ 2296 52
= 12 2297
imp 2298 8
all 2299
imp 2300 8
imp 2301 8
imp 2295 2302
imp 2303 8
imp 2304 8
imp 2288 2305
imp 2306 8
imp 2307 8
imp 140 2308
imp 2309 8
imp 2310 8
all 2311
imp 2312 8
imp 2313 8
all 2314
imp 2315 8
imp 2316 298
imp 2317 8
imp 2318 8
imp 2280 2319
imp 2320 8
imp 2321 8
all 2322
imp 2323 8
imp 2324 8
all 2325
imp 2326 8
imp 2327 8
all 2328
imp 2329 8
imp 2330 8
all 2331
imp 2332 8
imp 2262 2333
imp 2334 8
imp 2279 2335
imp 2336 8
* 4 1278
s 2338
+ 2339 2
= 2340 166
imp 2341 8
all 2342
imp 2343 8
+ 171 2338
= 45 2345
imp 2346 8
all 2347
imp 2348 8
imp 2349 8
imp 2344 2350
imp 2351 8
imp 160 2352
imp 437 2353
all 2354
all 2355
imp 2356 473
imp 2357 8
imp 2358 8
imp 140 2359
imp 2360 8
imp 2361 8
all 2362
imp 2363 8
imp 2364 8
all 2365
imp 2366 8
* 485 125
s 2368
= 38 2369
imp 2370 8
all 2371
imp 2372 8
* 2 2369
+ 2374 4
= 932 2375
imp 2376 8
all 2377
imp 2378 8
imp 2379 8
imp 2373 2380
imp 2381 8
imp 2382 506
imp 2383 8
imp 2384 8
imp 2367 2385
imp 2386 8
imp 2387 8
imp 433 2388
imp 2389 8
imp 2390 8
imp 2337 2391
imp 2392 8
imp 2393 8
imp 2273 2394
imp 2395 8
imp 2396 8
all 2397
imp 2398 8
imp 2399 8
all 2400
imp 2401 8
imp 2402 8
all 2403
imp 2404 8
imp 2405 8
all 2406
imp 2407 8
imp 2408 8
all 2409
imp 2410 8
imp 2258 2411
imp 2258 8
imp 2413 538
imp 2414 8
imp 2412 2415
imp 2416 8
imp 2417 562
imp 2418 8
imp 2419 8
imp 61 2420
imp 2421 8
imp 2422 8
all 2423
imp 2424 8
imp 2425 8
all 2426
imp 2427 8
imp 2254 2428
all 2429
imp 2430 8
imp 2250 2431
imp 2432 8
imp 2433 8
imp 21 2434
imp 2435 8
imp 2436 8
all 2437
imp 2438 8
imp 2439 8
all 2440
imp 2441 8
imp 2442 562
imp 2443 8
imp 2444 8
imp 61 2445
imp 2446 8
imp 2447 8
all 2448
imp 2449 8
imp 2450 8
all 2451
imp 2452 8
imp 2238 2453
all 2454
imp 2455 8
imp 2234 2456
imp 2457 8
imp 2458 8
imp 21 2459
imp 2460 8
imp 2461 8
all 2462
imp 2463 8
imp 2464 8
all 2465
imp 2466 8
= 641 123
imp 2468 8
all 2469
imp 2470 8
= 326 215
imp 2472 8
all 2473
imp 2474 8
= 650 486
imp 2475 2476
= 2265 84
imp 2478 8
all 2479
imp 2480 8
imp 2481 110
imp 2482 8
imp 2477 2483
imp 2484 8
= 2274 84
imp 2486 8
all 2487
imp 2488 8
imp 2489 121
= 332 1278
imp 2316 669
imp 2492 8
imp 2493 8
imp 2491 2494
imp 2495 8
imp 2496 8
all 2497
imp 2498 8
imp 2499 8
all 2500
imp 2501 8
imp 2502 8
all 2503
imp 2504 8
imp 2505 8
all 2506
imp 2507 8
imp 2475 2508
imp 2509 8
imp 2490 2510
imp 2511 8
imp 729 2353
all 2513
all 2514
imp 2515 750
imp 2516 8
imp 2517 8
imp 140 2518
imp 2519 8
imp 2520 8
all 2521
imp 2522 8
imp 2523 8
all 2524
imp 2525 8
* 762 125
s 2527
= 38 2528
imp 2529 8
all 2530
imp 2531 8
* 2 2528
+ 2533 4
= 932 2534
imp 2535 8
all 2536
imp 2537 8
imp 2538 8
imp 2532 2539
imp 2540 8
imp 2541 506
imp 2542 8
imp 2543 8
imp 2526 2544
imp 2545 8
imp 2546 8
imp 724 2547
imp 2548 8
imp 2549 8
imp 2512 2550
imp 2551 8
imp 2552 8
imp 2485 2553
imp 2554 8
imp 2555 8
all 2556
imp 2557 8
imp 2558 8
all 2559
imp 2560 8
imp 2561 8
all 2562
imp 2563 8
imp 2564 8
all 2565
imp 2566 8
imp 2567 8
all 2568
imp 2569 8
imp 2471 2570
imp 2471 8
imp 2572 538
imp 2573 8
imp 2571 2574
imp 2575 8
imp 2576 562
imp 2577 8
imp 2578 8
imp 61 2579
imp 2580 8
imp 2581 8
all 2582
imp 2583 8
imp 2584 8
all 2585
imp 2586 8
imp 905 2587
all 2588
imp 2589 8
imp 901 2590
imp 2591 8
imp 2592 8
imp 21 2593
imp 2594 8
imp 2595 8
all 2596
imp 2597 8
imp 2598 8
all 2599
imp 2600 8
imp 2601 562
imp 2602 8
imp 2603 8
imp 61 2604
imp 2605 8
imp 2606 8
all 2607
imp 2608 8
imp 2609 8
all 2610
imp 2611 8
imp 1137 2612
all 2613
imp 2614 8
imp 275 2615
imp 2616 8
imp 2617 8
imp 21 2618
imp 2619 8
imp 2620 8
all 2621
imp 2622 8
imp 2623 8
all 2624
imp 2625 8
= 4 2
imp 2626 2627
imp 2467 2628
all 2629
all 2630
all 2631
all 2632
all 2633
all 2634
all 2635
all 2636
imp 2219 2637
imp 1813 2638
imp 1645 2639
imp 869 2640
imp 619 2641"
noncomputable def certificate : Peanis.Proof :=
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
v n3
s 22
+ 23 2
= 24 6
imp 25 8
all 26
imp 27 8
+ 13 22
= 12 29
imp 30 8
all 31
imp 32 8
imp 33 8
imp 28 34
imp 35 8
s 4
+ 37 2
= 38 0
imp 39 8
all 40
imp 41 8
s 12
+ 43 2
v n4
* 23 45
s 46
= 44 47
imp 48 8
all 49
imp 50 8
v n5
* 2 47
+ 53 12
= 52 54
imp 55 8
all 56
imp 57 8
imp 58 8
imp 51 59
imp 60 8
v n9
s 62
* 63 4
s 64
= 24 65
imp 66 8
all 67
imp 68 8
* 2 65
+ 70 22
= 12 71
imp 72 8
all 73
imp 74 8
imp 75 8
imp 69 76
imp 77 8
v n10
= 38 79
imp 80 8
all 81
imp 82 8
v n8
+ 84 22
s 85
+ 86 2
v n14
= 87 88
imp 89 8
all 90
imp 91 8
v n13
+ 93 2
v n19
= 94 95
imp 96 8
all 97
imp 98 8
v n12
+ 100 45
v n18
= 101 102
imp 99 103
+ 95 2
= 105 93
imp 106 8
all 107
imp 108 8
= 45 0
imp 109 110
imp 111 8
imp 104 112
imp 113 8
s 95
+ 115 2
= 116 93
imp 117 8
all 118
imp 119 8
= 22 0
imp 120 121
v n16
+ 123 22
v n22
= 124 125
s 1
+ 127 2
= 128 6
imp 129 8
all 130
imp 131 8
+ 13 1
= 12 133
imp 134 8
all 135
imp 136 8
imp 137 8
imp 132 138
imp 139 8
v n27
= 44 141
imp 142 8
all 143
imp 144 8
* 43 22
s 146
= 38 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 4
= 45 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
* 43 4
s 161
+ 162 2
s 43
* 164 22
s 165
= 163 166
imp 167 8
all 168
imp 169 8
* 2 166
+ 171 161
= 45 172
imp 173 8
all 174
imp 175 8
imp 176 8
imp 170 177
imp 178 8
imp 160 179
imp 145 180
all 181
all 182
s 52
+ 184 2
v n25
s 186
* 187 4
s 188
= 185 189
imp 190 8
all 191
imp 192 8
* 2 189
+ 194 52
= 12 195
imp 196 8
all 197
imp 198 8
imp 199 8
imp 193 200
imp 201 8
imp 202 8
imp 183 203
imp 204 8
imp 205 8
imp 140 206
imp 207 8
imp 208 8
all 209
imp 210 8
imp 211 8
all 212
imp 213 8
v n21
= 44 215
imp 216 8
all 217
imp 218 8
imp 219 180
all 220
all 221
s 45
+ 223 2
* 115 4
s 225
= 224 226
imp 227 8
all 228
imp 229 8
* 2 226
+ 231 45
= 12 232
imp 233 8
all 234
imp 235 8
imp 236 8
imp 230 237
imp 238 8
imp 239 8
imp 222 240
imp 241 8
imp 242 8
imp 140 243
imp 244 8
imp 245 8
all 246
imp 247 8
imp 248 8
all 249
imp 250 8
= 44 84
imp 252 8
all 253
imp 254 8
imp 255 180
all 256
all 257
v n6
s 259
* 260 4
s 261
= 24 262
imp 263 8
all 264
imp 265 8
* 2 262
+ 267 22
= 12 268
imp 269 8
all 270
imp 271 8
imp 272 8
imp 266 273
imp 274 8
imp 275 8
imp 258 276
imp 277 8
imp 278 8
imp 140 279
imp 280 8
imp 281 8
all 282
imp 283 8
imp 284 8
all 285
imp 286 8
* 4 2
v n7
* 288 289
= 290 12
imp 291 8
imp 287 292
imp 293 8
imp 294 8
imp 251 295
imp 296 8
imp 297 8
imp 214 298
imp 299 8
imp 300 8
imp 126 301
imp 302 8
imp 303 8
all 304
imp 305 8
imp 306 8
all 307
imp 308 8
imp 309 8
all 310
imp 311 8
imp 312 8
all 313
imp 314 8
imp 99 315
imp 316 8
imp 122 317
imp 318 8
= 185 84
imp 320 8
all 321
imp 322 8
= 12 0
imp 323 324
+ 84 2
= 326 52
imp 327 8
all 328
imp 329 8
v n11
+ 331 22
= 332 84
= 44 93
imp 334 8
all 335
imp 336 8
imp 337 180
all 338
all 339
s 331
* 341 4
s 342
= 185 343
imp 344 8
all 345
imp 346 8
* 2 343
+ 348 52
= 12 349
imp 350 8
all 351
imp 352 8
imp 353 8
imp 347 354
imp 355 8
imp 356 8
imp 340 357
imp 358 8
imp 359 8
imp 140 360
imp 361 8
imp 362 8
all 363
imp 364 8
imp 365 8
all 366
imp 367 8
= 44 123
imp 369 8
all 370
imp 371 8
imp 372 180
all 373
all 374
s 88
* 376 4
s 377
= 224 378
imp 379 8
all 380
imp 381 8
* 2 378
+ 383 45
= 12 384
imp 385 8
all 386
imp 387 8
imp 388 8
imp 382 389
imp 390 8
imp 391 8
imp 375 392
imp 393 8
imp 394 8
imp 140 395
imp 396 8
imp 397 8
all 398
imp 399 8
imp 400 8
all 401
imp 402 8
* 288 259
= 404 12
imp 405 8
imp 287 406
imp 407 8
imp 408 8
imp 403 409
imp 410 8
imp 411 8
imp 368 412
imp 413 8
imp 414 8
imp 333 415
imp 416 8
imp 417 8
all 418
imp 419 8
imp 420 8
all 421
imp 422 8
imp 423 8
all 424
imp 425 8
imp 426 8
all 427
imp 428 8
imp 330 429
imp 430 8
imp 325 431
imp 432 8
= 44 100
imp 434 8
all 435
imp 436 8
* 4 125
s 438
+ 439 2
= 440 166
imp 441 8
all 442
imp 443 8
+ 171 438
= 45 445
imp 446 8
all 447
imp 448 8
imp 449 8
imp 444 450
imp 451 8
imp 160 452
imp 437 453
all 454
all 455
s 79
* 457 4
s 458
= 224 459
imp 460 8
all 461
imp 462 8
* 2 459
+ 464 45
= 12 465
imp 466 8
all 467
imp 468 8
imp 469 8
imp 463 470
imp 471 8
imp 472 8
imp 456 473
imp 474 8
imp 475 8
imp 140 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 481 8
all 482
imp 483 8
s 93
v n20
* 485 486
s 487
= 38 488
imp 489 8
all 490
imp 491 8
* 2 488
+ 493 4
= 215 494
imp 495 8
all 496
imp 497 8
imp 498 8
imp 492 499
imp 500 8
* 22 12
* 502 4
* 503 2
= 52 504
imp 505 8
imp 501 506
imp 507 8
imp 508 8
imp 484 509
imp 510 8
imp 511 8
imp 433 512
imp 513 8
imp 514 8
imp 319 515
imp 516 8
imp 517 8
imp 114 518
imp 519 8
imp 520 8
all 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 529 8
all 530
imp 531 8
imp 532 8
all 533
imp 534 8
imp 92 535
imp 92 8
= 2 0
imp 537 538
imp 539 8
imp 536 540
imp 541 8
+ 12 4
s 543
+ 544 2
s 23
* 546 45
s 547
= 545 548
imp 549 8
all 550
imp 551 8
* 2 548
+ 553 543
= 52 554
imp 555 8
all 556
imp 557 8
imp 558 8
imp 552 559
imp 560 8
imp 561 8
imp 542 562
imp 563 8
imp 564 8
imp 61 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 570 8
all 571
imp 572 8
imp 83 573
all 574
imp 575 8
imp 78 576
imp 577 8
imp 578 8
imp 21 579
imp 580 8
imp 581 8
all 582
imp 583 8
imp 584 8
all 585
imp 586 8
imp 587 562
imp 588 8
imp 589 8
imp 61 590
imp 591 8
imp 592 8
all 593
imp 594 8
imp 595 8
all 596
imp 597 8
imp 42 598
all 599
imp 600 8
imp 36 601
imp 602 8
imp 603 8
imp 21 604
imp 605 8
imp 606 8
all 607
imp 608 8
imp 609 8
all 610
imp 611 8
imp 612 538
all 613
all 614
all 615
all 616
all 617
all 618
imp 619 619
* 223 4
s 621
= 24 622
imp 623 8
all 624
imp 625 8
* 2 622
+ 627 22
= 12 628
imp 629 8
all 630
imp 631 8
imp 632 8
imp 626 633
imp 634 8
= 38 52
imp 636 8
all 637
imp 638 8
+ 22 84
s 640
+ 641 2
= 642 88
imp 643 8
all 644
imp 645 8
= 326 95
imp 647 8
all 648
imp 649 8
+ 289 45
= 651 102
imp 650 652
= 105 84
imp 654 8
all 655
imp 656 8
imp 657 110
imp 658 8
imp 653 659
imp 660 8
= 116 84
imp 662 8
all 663
imp 664 8
imp 665 121
= 332 125
imp 403 295
imp 668 8
imp 669 8
imp 214 670
imp 671 8
imp 672 8
imp 667 673
imp 674 8
imp 675 8
all 676
imp 677 8
imp 678 8
all 679
imp 680 8
imp 681 8
all 682
imp 683 8
imp 684 8
all 685
imp 686 8
imp 650 687
imp 688 8
imp 666 689
imp 690 8
= 185 93
imp 692 8
all 693
imp 694 8
imp 695 324
= 94 52
imp 697 8
all 698
imp 699 8
= 124 84
imp 251 409
imp 702 8
imp 703 8
imp 368 704
imp 705 8
imp 706 8
imp 701 707
imp 708 8
imp 709 8
all 710
imp 711 8
imp 712 8
all 713
imp 714 8
imp 715 8
all 716
imp 717 8
imp 718 8
all 719
imp 720 8
imp 700 721
imp 722 8
imp 696 723
imp 724 8
v n17
= 44 726
imp 727 8
all 728
imp 729 8
imp 730 453
all 731
all 732
v n15
s 734
* 735 4
s 736
= 224 737
imp 738 8
all 739
imp 740 8
* 2 737
+ 742 45
= 12 743
imp 744 8
all 745
imp 746 8
imp 747 8
imp 741 748
imp 749 8
imp 750 8
imp 733 751
imp 752 8
imp 753 8
imp 140 754
imp 755 8
imp 756 8
all 757
imp 758 8
imp 759 8
all 760
imp 761 8
s 84
* 763 486
s 764
= 38 765
imp 766 8
all 767
imp 768 8
* 2 765
+ 770 4
= 215 771
imp 772 8
all 773
imp 774 8
imp 775 8
imp 769 776
imp 777 8
imp 778 506
imp 779 8
imp 780 8
imp 762 781
imp 782 8
imp 783 8
imp 725 784
imp 785 8
imp 786 8
imp 691 787
imp 788 8
imp 789 8
imp 661 790
imp 791 8
imp 792 8
all 793
imp 794 8
imp 795 8
all 796
imp 797 8
imp 798 8
all 799
imp 800 8
imp 801 8
all 802
imp 803 8
imp 804 8
all 805
imp 806 8
imp 646 807
imp 646 8
imp 809 538
imp 810 8
imp 808 811
imp 812 8
imp 813 562
imp 814 8
imp 815 8
imp 61 816
imp 817 8
imp 818 8
all 819
imp 820 8
imp 821 8
all 822
imp 823 8
imp 42 824
all 825
imp 826 8
imp 36 827
imp 828 8
imp 829 8
imp 21 830
imp 831 8
imp 832 8
all 833
imp 834 8
imp 835 8
all 836
imp 837 8
imp 838 562
imp 839 8
imp 840 8
imp 61 841
imp 842 8
imp 843 8
all 844
imp 845 8
imp 846 8
all 847
imp 848 8
imp 639 849
all 850
imp 851 8
imp 635 852
imp 853 8
imp 854 8
imp 21 855
imp 856 8
imp 857 8
all 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 863 538
all 864
all 865
all 866
all 867
all 868
all 869
imp 870 870
s 223
* 872 4
s 873
= 24 874
imp 875 8
all 876
imp 877 8
* 2 874
+ 879 22
= 12 880
imp 881 8
all 882
imp 883 8
imp 884 8
imp 878 885
imp 886 8
= 38 184
imp 888 8
all 889
imp 890 8
= 24 459
imp 892 8
all 893
imp 894 8
+ 464 22
= 12 896
imp 897 8
all 898
imp 899 8
imp 900 8
imp 895 901
imp 902 8
= 38 331
imp 904 8
all 905
imp 906 8
= 87 734
imp 908 8
all 909
imp 910 8
= 94 486
imp 912 8
all 913
imp 914 8
= 101 95
imp 915 916
+ 486 2
= 918 93
imp 919 8
all 920
imp 921 8
imp 922 110
imp 923 8
imp 917 924
imp 925 8
s 486
+ 927 2
= 928 93
imp 929 8
all 930
imp 931 8
imp 932 121
v n23
= 124 934
v n28
= 44 936
imp 937 8
all 938
imp 939 8
imp 940 180
all 941
all 942
v n26
s 944
* 945 4
s 946
= 185 947
imp 948 8
all 949
imp 950 8
* 2 947
+ 952 52
= 12 953
imp 954 8
all 955
imp 956 8
imp 957 8
imp 951 958
imp 959 8
imp 960 8
imp 943 961
imp 962 8
imp 963 8
imp 140 964
imp 965 8
imp 966 8
all 967
imp 968 8
imp 969 8
all 970
imp 971 8
imp 972 298
imp 973 8
imp 974 8
imp 935 975
imp 976 8
imp 977 8
all 978
imp 979 8
imp 980 8
all 981
imp 982 8
imp 983 8
all 984
imp 985 8
imp 986 8
all 987
imp 988 8
imp 915 989
imp 990 8
imp 933 991
imp 992 8
* 4 934
s 994
+ 995 2
= 996 166
imp 997 8
all 998
imp 999 8
+ 171 994
= 45 1001
imp 1002 8
all 1003
imp 1004 8
imp 1005 8
imp 1000 1006
imp 1007 8
imp 160 1008
imp 437 1009
all 1010
all 1011
imp 1012 473
imp 1013 8
imp 1014 8
imp 140 1015
imp 1016 8
imp 1017 8
all 1018
imp 1019 8
imp 1020 8
all 1021
imp 1022 8
* 485 215
s 1024
= 38 1025
imp 1026 8
all 1027
imp 1028 8
* 2 1025
+ 1030 4
= 125 1031
imp 1032 8
all 1033
imp 1034 8
imp 1035 8
imp 1029 1036
imp 1037 8
imp 1038 506
imp 1039 8
imp 1040 8
imp 1023 1041
imp 1042 8
imp 1043 8
imp 433 1044
imp 1045 8
imp 1046 8
imp 993 1047
imp 1048 8
imp 1049 8
imp 926 1050
imp 1051 8
imp 1052 8
all 1053
imp 1054 8
imp 1055 8
all 1056
imp 1057 8
imp 1058 8
all 1059
imp 1060 8
imp 1061 8
all 1062
imp 1063 8
imp 1064 8
all 1065
imp 1066 8
imp 911 1067
imp 911 8
imp 1069 538
imp 1070 8
imp 1068 1071
imp 1072 8
imp 1073 562
imp 1074 8
imp 1075 8
imp 61 1076
imp 1077 8
imp 1078 8
all 1079
imp 1080 8
imp 1081 8
all 1082
imp 1083 8
imp 907 1084
all 1085
imp 1086 8
imp 903 1087
imp 1088 8
imp 1089 8
imp 21 1090
imp 1091 8
imp 1092 8
all 1093
imp 1094 8
imp 1095 8
all 1096
imp 1097 8
imp 1098 562
imp 1099 8
imp 1100 8
imp 61 1101
imp 1102 8
imp 1103 8
all 1104
imp 1105 8
imp 1106 8
all 1107
imp 1108 8
imp 891 1109
all 1110
imp 1111 8
imp 887 1112
imp 1113 8
imp 1114 8
imp 21 1115
imp 1116 8
imp 1117 8
all 1118
imp 1119 8
imp 1120 8
all 1121
imp 1122 8
= 224 262
imp 1124 8
all 1125
imp 1126 8
+ 267 45
= 12 1128
imp 1129 8
all 1130
imp 1131 8
imp 1132 8
imp 1127 1133
imp 1134 8
= 38 289
imp 1136 8
all 1137
imp 1138 8
s 100
* 1140 4
s 1141
= 24 1142
imp 1143 8
all 1144
imp 1145 8
* 2 1142
+ 1147 22
= 12 1148
imp 1149 8
all 1150
imp 1151 8
imp 1152 8
imp 1146 1153
imp 1154 8
= 38 93
imp 1156 8
all 1157
imp 1158 8
= 87 726
imp 1160 8
all 1161
imp 1162 8
= 94 125
imp 1164 8
all 1165
imp 1166 8
= 101 215
imp 1167 1168
+ 125 2
= 1170 93
imp 1171 8
all 1172
imp 1173 8
imp 1174 110
imp 1175 8
imp 1169 1176
imp 1177 8
s 125
+ 1179 2
= 1180 93
imp 1181 8
all 1182
imp 1183 8
imp 1184 121
= 124 186
v n30
= 44 1187
imp 1188 8
all 1189
imp 1190 8
imp 1191 180
all 1192
all 1193
s 936
* 1195 4
s 1196
= 185 1197
imp 1198 8
all 1199
imp 1200 8
* 2 1197
+ 1202 52
= 12 1203
imp 1204 8
all 1205
imp 1206 8
imp 1207 8
imp 1201 1208
imp 1209 8
imp 1210 8
imp 1194 1211
imp 1212 8
imp 1213 8
imp 140 1214
imp 1215 8
imp 1216 8
all 1217
imp 1218 8
imp 1219 8
all 1220
imp 1221 8
imp 1222 298
imp 1223 8
imp 1224 8
imp 1186 1225
imp 1226 8
imp 1227 8
all 1228
imp 1229 8
imp 1230 8
all 1231
imp 1232 8
imp 1233 8
all 1234
imp 1235 8
imp 1236 8
all 1237
imp 1238 8
imp 1167 1239
imp 1240 8
imp 1185 1241
imp 1242 8
* 4 186
s 1244
+ 1245 2
= 1246 166
imp 1247 8
all 1248
imp 1249 8
+ 171 1244
= 45 1251
imp 1252 8
all 1253
imp 1254 8
imp 1255 8
imp 1250 1256
imp 1257 8
imp 160 1258
imp 437 1259
all 1260
all 1261
imp 1262 473
imp 1263 8
imp 1264 8
imp 140 1265
imp 1266 8
imp 1267 8
all 1268
imp 1269 8
imp 1270 8
all 1271
imp 1272 8
* 485 934
s 1274
= 38 1275
imp 1276 8
all 1277
imp 1278 8
v n24
* 2 1275
+ 1281 4
= 1280 1282
imp 1283 8
all 1284
imp 1285 8
imp 1286 8
imp 1279 1287
imp 1288 8
imp 1289 506
imp 1290 8
imp 1291 8
imp 1273 1292
imp 1293 8
imp 1294 8
imp 433 1295
imp 1296 8
imp 1297 8
imp 1243 1298
imp 1299 8
imp 1300 8
imp 1178 1301
imp 1302 8
imp 1303 8
all 1304
imp 1305 8
imp 1306 8
all 1307
imp 1308 8
imp 1309 8
all 1310
imp 1311 8
imp 1312 8
all 1313
imp 1314 8
imp 1315 8
all 1316
imp 1317 8
imp 1163 1318
imp 1163 8
imp 1320 538
imp 1321 8
imp 1319 1322
imp 1323 8
imp 1324 562
imp 1325 8
imp 1326 8
imp 61 1327
imp 1328 8
imp 1329 8
all 1330
imp 1331 8
imp 1332 8
all 1333
imp 1334 8
imp 1159 1335
all 1336
imp 1337 8
imp 1155 1338
imp 1339 8
imp 1340 8
imp 21 1341
imp 1342 8
imp 1343 8
all 1344
imp 1345 8
imp 1346 8
all 1347
imp 1348 8
imp 1349 562
imp 1350 8
imp 1351 8
imp 61 1352
imp 1353 8
imp 1354 8
all 1355
imp 1356 8
imp 1357 8
all 1358
imp 1359 8
imp 1139 1360
all 1361
imp 1362 8
imp 1135 1363
imp 1364 8
imp 1365 8
imp 21 1366
imp 1367 8
imp 1368 8
all 1369
imp 1370 8
imp 1371 8
all 1372
imp 1373 8
s 289
* 1375 4
s 1376
= 24 1377
imp 1378 8
all 1379
imp 1380 8
* 2 1377
+ 1382 22
= 12 1383
imp 1384 8
all 1385
imp 1386 8
imp 1387 8
imp 1381 1388
imp 1389 8
= 38 84
imp 1391 8
all 1392
imp 1393 8
+ 62 22
s 1395
+ 1396 2
= 1397 100
imp 1398 8
all 1399
imp 1400 8
+ 88 2
= 1402 726
imp 1403 8
all 1404
imp 1405 8
+ 93 45
= 1407 123
imp 1406 1408
+ 726 2
= 1410 88
imp 1411 8
all 1412
imp 1413 8
imp 1414 110
imp 1415 8
imp 1409 1416
imp 1417 8
s 726
+ 1419 2
= 1420 88
imp 1421 8
all 1422
imp 1423 8
imp 1424 121
+ 726 22
= 1426 486
= 44 186
imp 1428 8
all 1429
imp 1430 8
imp 1431 180
all 1432
all 1433
s 934
* 1435 4
s 1436
= 185 1437
imp 1438 8
all 1439
imp 1440 8
* 2 1437
+ 1442 52
= 12 1443
imp 1444 8
all 1445
imp 1446 8
imp 1447 8
imp 1441 1448
imp 1449 8
imp 1450 8
imp 1434 1451
imp 1452 8
imp 1453 8
imp 140 1454
imp 1455 8
imp 1456 8
all 1457
imp 1458 8
imp 1459 8
all 1460
imp 1461 8
= 44 125
imp 1463 8
all 1464
imp 1465 8
imp 1466 180
all 1467
all 1468
* 927 4
s 1470
= 224 1471
imp 1472 8
all 1473
imp 1474 8
* 2 1471
+ 1476 45
= 12 1477
imp 1478 8
all 1479
imp 1480 8
imp 1481 8
imp 1475 1482
imp 1483 8
imp 1484 8
imp 1469 1485
imp 1486 8
imp 1487 8
imp 140 1488
imp 1489 8
imp 1490 8
all 1491
imp 1492 8
imp 1493 8
all 1494
imp 1495 8
imp 1496 295
imp 1497 8
imp 1498 8
imp 1462 1499
imp 1500 8
imp 1501 8
imp 1427 1502
imp 1503 8
imp 1504 8
all 1505
imp 1506 8
imp 1507 8
all 1508
imp 1509 8
imp 1510 8
all 1511
imp 1512 8
imp 1513 8
all 1514
imp 1515 8
imp 1406 1516
imp 1517 8
imp 1425 1518
imp 1519 8
* 4 486
s 1521
+ 1522 2
= 1523 166
imp 1524 8
all 1525
imp 1526 8
+ 171 1521
= 45 1528
imp 1529 8
all 1530
imp 1531 8
imp 1532 8
imp 1527 1533
imp 1534 8
imp 160 1535
imp 437 1536
all 1537
all 1538
imp 1539 473
imp 1540 8
imp 1541 8
imp 140 1542
imp 1543 8
imp 1544 8
all 1545
imp 1546 8
imp 1547 8
all 1548
imp 1549 8
* 376 102
s 1551
= 38 1552
imp 1553 8
all 1554
imp 1555 8
* 2 1552
+ 1557 4
= 95 1558
imp 1559 8
all 1560
imp 1561 8
imp 1562 8
imp 1556 1563
imp 1564 8
imp 1565 506
imp 1566 8
imp 1567 8
imp 1550 1568
imp 1569 8
imp 1570 8
imp 433 1571
imp 1572 8
imp 1573 8
imp 1520 1574
imp 1575 8
imp 1576 8
imp 1418 1577
imp 1578 8
imp 1579 8
all 1580
imp 1581 8
imp 1582 8
all 1583
imp 1584 8
imp 1585 8
all 1586
imp 1587 8
imp 1588 8
all 1589
imp 1590 8
imp 1591 8
all 1592
imp 1593 8
imp 1401 1594
imp 1401 8
imp 1596 538
imp 1597 8
imp 1595 1598
imp 1599 8
imp 1600 562
imp 1601 8
imp 1602 8
imp 61 1603
imp 1604 8
imp 1605 8
all 1606
imp 1607 8
imp 1608 8
all 1609
imp 1610 8
imp 1394 1611
all 1612
imp 1613 8
imp 1390 1614
imp 1615 8
imp 1616 8
imp 21 1617
imp 1618 8
imp 1619 8
all 1620
imp 1621 8
imp 1622 8
all 1623
imp 1624 8
+ 4 2
= 12 1626
imp 1627 8
imp 1625 1628
imp 1629 8
imp 1630 8
imp 1374 1631
imp 1632 8
imp 1633 8
all 1634
imp 1635 8
imp 1636 8
all 1637
imp 1638 8
imp 1123 1639
all 1640
all 1641
all 1642
all 1643
all 1644
all 1645
all 1646
imp 1647 1647
= 642 734
imp 1649 8
all 1650
imp 1651 8
= 326 486
imp 1653 8
all 1654
imp 1655 8
= 651 95
imp 1656 1657
= 918 84
imp 1659 8
all 1660
imp 1661 8
imp 1662 110
imp 1663 8
imp 1658 1664
imp 1665 8
= 928 84
imp 1667 8
all 1668
imp 1669 8
imp 1670 121
= 332 934
imp 972 670
imp 1673 8
imp 1674 8
imp 1672 1675
imp 1676 8
imp 1677 8
all 1678
imp 1679 8
imp 1680 8
all 1681
imp 1682 8
imp 1683 8
all 1684
imp 1685 8
imp 1686 8
all 1687
imp 1688 8
imp 1656 1689
imp 1690 8
imp 1671 1691
imp 1692 8
imp 730 1009
all 1694
all 1695
imp 1696 751
imp 1697 8
imp 1698 8
imp 140 1699
imp 1700 8
imp 1701 8
all 1702
imp 1703 8
imp 1704 8
all 1705
imp 1706 8
* 763 215
s 1708
= 38 1709
imp 1710 8
all 1711
imp 1712 8
* 2 1709
+ 1714 4
= 125 1715
imp 1716 8
all 1717
imp 1718 8
imp 1719 8
imp 1713 1720
imp 1721 8
imp 1722 506
imp 1723 8
imp 1724 8
imp 1707 1725
imp 1726 8
imp 1727 8
imp 725 1728
imp 1729 8
imp 1730 8
imp 1693 1731
imp 1732 8
imp 1733 8
imp 1666 1734
imp 1735 8
imp 1736 8
all 1737
imp 1738 8
imp 1739 8
all 1740
imp 1741 8
imp 1742 8
all 1743
imp 1744 8
imp 1745 8
all 1746
imp 1747 8
imp 1748 8
all 1749
imp 1750 8
imp 1652 1751
imp 1652 8
imp 1753 538
imp 1754 8
imp 1752 1755
imp 1756 8
imp 1757 562
imp 1758 8
imp 1759 8
imp 61 1760
imp 1761 8
imp 1762 8
all 1763
imp 1764 8
imp 1765 8
all 1766
imp 1767 8
imp 907 1768
all 1769
imp 1770 8
imp 903 1771
imp 1772 8
imp 1773 8
imp 21 1774
imp 1775 8
imp 1776 8
all 1777
imp 1778 8
imp 1779 8
all 1780
imp 1781 8
imp 1782 562
imp 1783 8
imp 1784 8
imp 61 1785
imp 1786 8
imp 1787 8
all 1788
imp 1789 8
imp 1790 8
all 1791
imp 1792 8
imp 639 1793
all 1794
imp 1795 8
imp 635 1796
imp 1797 8
imp 1798 8
imp 21 1799
imp 1800 8
imp 1801 8
all 1802
imp 1803 8
imp 1804 8
all 1805
imp 1806 8
imp 1807 8
all 1808
imp 1809 8
all 1810
all 1811
all 1812
all 1813
all 1814
all 1815
imp 1816 1816
= 185 262
imp 1818 8
all 1819
imp 1820 8
+ 267 52
= 12 1822
imp 1823 8
all 1824
imp 1825 8
imp 1826 8
imp 1821 1827
imp 1828 8
s 1140
* 1830 4
s 1831
= 24 1832
imp 1833 8
all 1834
imp 1835 8
* 2 1832
+ 1837 22
= 12 1838
imp 1839 8
all 1840
imp 1841 8
imp 1842 8
imp 1836 1843
imp 1844 8
= 38 485
imp 1846 8
all 1847
imp 1848 8
= 642 726
imp 1850 8
all 1851
imp 1852 8
= 326 125
imp 1854 8
all 1855
imp 1856 8
= 651 215
imp 1857 1858
= 1170 84
imp 1860 8
all 1861
imp 1862 8
imp 1863 110
imp 1864 8
imp 1859 1865
imp 1866 8
= 1180 84
imp 1868 8
all 1869
imp 1870 8
imp 1871 121
= 332 186
imp 1222 670
imp 1874 8
imp 1875 8
imp 1873 1876
imp 1877 8
imp 1878 8
all 1879
imp 1880 8
imp 1881 8
all 1882
imp 1883 8
imp 1884 8
all 1885
imp 1886 8
imp 1887 8
all 1888
imp 1889 8
imp 1857 1890
imp 1891 8
imp 1872 1892
imp 1893 8
imp 730 1259
all 1895
all 1896
imp 1897 751
imp 1898 8
imp 1899 8
imp 140 1900
imp 1901 8
imp 1902 8
all 1903
imp 1904 8
imp 1905 8
all 1906
imp 1907 8
* 763 934
s 1909
= 38 1910
imp 1911 8
all 1912
imp 1913 8
* 2 1910
+ 1915 4
= 1280 1916
imp 1917 8
all 1918
imp 1919 8
imp 1920 8
imp 1914 1921
imp 1922 8
imp 1923 506
imp 1924 8
imp 1925 8
imp 1908 1926
imp 1927 8
imp 1928 8
imp 725 1929
imp 1930 8
imp 1931 8
imp 1894 1932
imp 1933 8
imp 1934 8
imp 1867 1935
imp 1936 8
imp 1937 8
all 1938
imp 1939 8
imp 1940 8
all 1941
imp 1942 8
imp 1943 8
all 1944
imp 1945 8
imp 1946 8
all 1947
imp 1948 8
imp 1949 8
all 1950
imp 1951 8
imp 1853 1952
imp 1853 8
imp 1954 538
imp 1955 8
imp 1953 1956
imp 1957 8
imp 1958 562
imp 1959 8
imp 1960 8
imp 61 1961
imp 1962 8
imp 1963 8
all 1964
imp 1965 8
imp 1966 8
all 1967
imp 1968 8
imp 1849 1969
all 1970
imp 1971 8
imp 1845 1972
imp 1973 8
imp 1974 8
imp 21 1975
imp 1976 8
imp 1977 8
all 1978
imp 1979 8
imp 1980 8
all 1981
imp 1982 8
imp 1983 562
imp 1984 8
imp 1985 8
imp 61 1986
imp 1987 8
imp 1988 8
all 1989
imp 1990 8
imp 1991 8
all 1992
imp 1993 8
imp 1139 1994
all 1995
imp 1996 8
imp 1829 1997
imp 1998 8
imp 1999 8
imp 21 2000
imp 2001 8
imp 2002 8
all 2003
imp 2004 8
imp 2005 8
all 2006
imp 2007 8
imp 1159 1969
all 2009
imp 2010 8
imp 1155 2011
imp 2012 8
imp 2013 8
imp 21 2014
imp 2015 8
imp 2016 8
all 2017
imp 2018 8
imp 2019 8
all 2020
imp 2021 8
imp 2022 562
imp 2023 8
imp 2024 8
imp 61 2025
imp 2026 8
imp 2027 8
all 2028
imp 2029 8
imp 2030 8
all 2031
imp 2032 8
imp 1139 2033
all 2034
imp 2035 8
imp 1135 2036
imp 2037 8
imp 2038 8
imp 21 2039
imp 2040 8
imp 2041 8
all 2042
imp 2043 8
imp 2044 8
all 2045
imp 2046 8
+ 79 22
s 2048
+ 2049 2
= 2050 100
imp 2051 8
all 2052
imp 2053 8
+ 734 2
= 2055 726
imp 2056 8
all 2057
imp 2058 8
+ 88 45
= 2060 123
imp 2059 2061
= 1410 734
imp 2063 8
all 2064
imp 2065 8
imp 2066 110
imp 2067 8
imp 2062 2068
imp 2069 8
= 1420 734
imp 2071 8
all 2072
imp 2073 8
imp 2074 121
+ 102 22
= 2076 486
= 44 934
imp 2078 8
all 2079
imp 2080 8
imp 2081 180
all 2082
all 2083
s 215
* 2085 4
s 2086
= 224 2087
imp 2088 8
all 2089
imp 2090 8
* 2 2087
+ 2092 45
= 12 2093
imp 2094 8
all 2095
imp 2096 8
imp 2097 8
imp 2091 2098
imp 2099 8
imp 2100 8
imp 2084 2101
imp 2102 8
imp 2103 8
imp 140 2104
imp 2105 8
imp 2106 8
all 2107
imp 2108 8
imp 2109 8
all 2110
imp 2111 8
imp 2112 295
imp 2113 8
imp 2114 8
imp 1462 2115
imp 2116 8
imp 2117 8
imp 2077 2118
imp 2119 8
imp 2120 8
all 2121
imp 2122 8
imp 2123 8
all 2124
imp 2125 8
imp 2126 8
all 2127
imp 2128 8
imp 2129 8
all 2130
imp 2131 8
imp 2059 2132
imp 2133 8
imp 2075 2134
imp 2135 8
* 735 102
s 2137
= 38 2138
imp 2139 8
all 2140
imp 2141 8
* 2 2138
+ 2143 4
= 95 2144
imp 2145 8
all 2146
imp 2147 8
imp 2148 8
imp 2142 2149
imp 2150 8
imp 2151 506
imp 2152 8
imp 2153 8
imp 1550 2154
imp 2155 8
imp 2156 8
imp 433 2157
imp 2158 8
imp 2159 8
imp 2136 2160
imp 2161 8
imp 2162 8
imp 2070 2163
imp 2164 8
imp 2165 8
all 2166
imp 2167 8
imp 2168 8
all 2169
imp 2170 8
imp 2171 8
all 2172
imp 2173 8
imp 2174 8
all 2175
imp 2176 8
imp 2177 8
all 2178
imp 2179 8
imp 2054 2180
imp 2054 8
imp 2182 538
imp 2183 8
imp 2181 2184
imp 2185 8
imp 2186 562
imp 2187 8
imp 2188 8
imp 61 2189
imp 2190 8
imp 2191 8
all 2192
imp 2193 8
imp 2194 8
all 2195
imp 2196 8
imp 1139 2197
all 2198
imp 2199 8
imp 275 2200
imp 2201 8
imp 2202 8
imp 21 2203
imp 2204 8
imp 2205 8
all 2206
imp 2207 8
imp 2208 8
all 2209
imp 2210 8
imp 2211 1627
imp 2047 2212
imp 2008 2213
all 2214
all 2215
all 2216
all 2217
all 2218
all 2219
all 2220
all 2221
all 2222
imp 2223 2223
* 184 4
s 2225
= 224 2226
imp 2227 8
all 2228
imp 2229 8
* 2 2226
+ 2231 45
= 12 2232
imp 2233 8
all 2234
imp 2235 8
imp 2236 8
imp 2230 2237
imp 2238 8
= 38 259
imp 2240 8
all 2241
imp 2242 8
= 24 343
imp 2244 8
all 2245
imp 2246 8
+ 348 22
= 12 2248
imp 2249 8
all 2250
imp 2251 8
imp 2252 8
imp 2247 2253
imp 2254 8
= 38 100
imp 2256 8
all 2257
imp 2258 8
= 87 123
imp 2260 8
all 2261
imp 2262 8
= 94 215
imp 2264 8
all 2265
imp 2266 8
= 101 486
imp 2267 2268
+ 215 2
= 2270 93
imp 2271 8
all 2272
imp 2273 8
imp 2274 110
imp 2275 8
imp 2269 2276
imp 2277 8
+ 2085 2
= 2279 93
imp 2280 8
all 2281
imp 2282 8
imp 2283 121
= 124 1280
v n29
= 44 2286
imp 2287 8
all 2288
imp 2289 8
imp 2290 180
all 2291
all 2292
s 141
* 2294 4
s 2295
= 185 2296
imp 2297 8
all 2298
imp 2299 8
* 2 2296
+ 2301 52
= 12 2302
imp 2303 8
all 2304
imp 2305 8
imp 2306 8
imp 2300 2307
imp 2308 8
imp 2309 8
imp 2293 2310
imp 2311 8
imp 2312 8
imp 140 2313
imp 2314 8
imp 2315 8
all 2316
imp 2317 8
imp 2318 8
all 2319
imp 2320 8
imp 2321 298
imp 2322 8
imp 2323 8
imp 2285 2324
imp 2325 8
imp 2326 8
all 2327
imp 2328 8
imp 2329 8
all 2330
imp 2331 8
imp 2332 8
all 2333
imp 2334 8
imp 2335 8
all 2336
imp 2337 8
imp 2267 2338
imp 2339 8
imp 2284 2340
imp 2341 8
* 4 1280
s 2343
+ 2344 2
= 2345 166
imp 2346 8
all 2347
imp 2348 8
+ 171 2343
= 45 2350
imp 2351 8
all 2352
imp 2353 8
imp 2354 8
imp 2349 2355
imp 2356 8
imp 160 2357
imp 437 2358
all 2359
all 2360
imp 2361 473
imp 2362 8
imp 2363 8
imp 140 2364
imp 2365 8
imp 2366 8
all 2367
imp 2368 8
imp 2369 8
all 2370
imp 2371 8
* 485 125
s 2373
= 38 2374
imp 2375 8
all 2376
imp 2377 8
* 2 2374
+ 2379 4
= 934 2380
imp 2381 8
all 2382
imp 2383 8
imp 2384 8
imp 2378 2385
imp 2386 8
imp 2387 506
imp 2388 8
imp 2389 8
imp 2372 2390
imp 2391 8
imp 2392 8
imp 433 2393
imp 2394 8
imp 2395 8
imp 2342 2396
imp 2397 8
imp 2398 8
imp 2278 2399
imp 2400 8
imp 2401 8
all 2402
imp 2403 8
imp 2404 8
all 2405
imp 2406 8
imp 2407 8
all 2408
imp 2409 8
imp 2410 8
all 2411
imp 2412 8
imp 2413 8
all 2414
imp 2415 8
imp 2263 2416
imp 2263 8
imp 2418 538
imp 2419 8
imp 2417 2420
imp 2421 8
imp 2422 562
imp 2423 8
imp 2424 8
imp 61 2425
imp 2426 8
imp 2427 8
all 2428
imp 2429 8
imp 2430 8
all 2431
imp 2432 8
imp 2259 2433
all 2434
imp 2435 8
imp 2255 2436
imp 2437 8
imp 2438 8
imp 21 2439
imp 2440 8
imp 2441 8
all 2442
imp 2443 8
imp 2444 8
all 2445
imp 2446 8
imp 2447 562
imp 2448 8
imp 2449 8
imp 61 2450
imp 2451 8
imp 2452 8
all 2453
imp 2454 8
imp 2455 8
all 2456
imp 2457 8
imp 2243 2458
all 2459
imp 2460 8
imp 2239 2461
imp 2462 8
imp 2463 8
imp 21 2464
imp 2465 8
imp 2466 8
all 2467
imp 2468 8
imp 2469 8
all 2470
imp 2471 8
= 642 123
imp 2473 8
all 2474
imp 2475 8
= 326 215
imp 2477 8
all 2478
imp 2479 8
= 651 486
imp 2480 2481
= 2270 84
imp 2483 8
all 2484
imp 2485 8
imp 2486 110
imp 2487 8
imp 2482 2488
imp 2489 8
= 2279 84
imp 2491 8
all 2492
imp 2493 8
imp 2494 121
= 332 1280
imp 2321 670
imp 2497 8
imp 2498 8
imp 2496 2499
imp 2500 8
imp 2501 8
all 2502
imp 2503 8
imp 2504 8
all 2505
imp 2506 8
imp 2507 8
all 2508
imp 2509 8
imp 2510 8
all 2511
imp 2512 8
imp 2480 2513
imp 2514 8
imp 2495 2515
imp 2516 8
imp 730 2358
all 2518
all 2519
imp 2520 751
imp 2521 8
imp 2522 8
imp 140 2523
imp 2524 8
imp 2525 8
all 2526
imp 2527 8
imp 2528 8
all 2529
imp 2530 8
* 763 125
s 2532
= 38 2533
imp 2534 8
all 2535
imp 2536 8
* 2 2533
+ 2538 4
= 934 2539
imp 2540 8
all 2541
imp 2542 8
imp 2543 8
imp 2537 2544
imp 2545 8
imp 2546 506
imp 2547 8
imp 2548 8
imp 2531 2549
imp 2550 8
imp 2551 8
imp 725 2552
imp 2553 8
imp 2554 8
imp 2517 2555
imp 2556 8
imp 2557 8
imp 2490 2558
imp 2559 8
imp 2560 8
all 2561
imp 2562 8
imp 2563 8
all 2564
imp 2565 8
imp 2566 8
all 2567
imp 2568 8
imp 2569 8
all 2570
imp 2571 8
imp 2572 8
all 2573
imp 2574 8
imp 2476 2575
imp 2476 8
imp 2577 538
imp 2578 8
imp 2576 2579
imp 2580 8
imp 2581 562
imp 2582 8
imp 2583 8
imp 61 2584
imp 2585 8
imp 2586 8
all 2587
imp 2588 8
imp 2589 8
all 2590
imp 2591 8
imp 907 2592
all 2593
imp 2594 8
imp 903 2595
imp 2596 8
imp 2597 8
imp 21 2598
imp 2599 8
imp 2600 8
all 2601
imp 2602 8
imp 2603 8
all 2604
imp 2605 8
imp 2606 562
imp 2607 8
imp 2608 8
imp 61 2609
imp 2610 8
imp 2611 8
all 2612
imp 2613 8
imp 2614 8
all 2615
imp 2616 8
imp 1139 2617
all 2618
imp 2619 8
imp 275 2620
imp 2621 8
imp 2622 8
imp 21 2623
imp 2624 8
imp 2625 8
all 2626
imp 2627 8
imp 2628 8
all 2629
imp 2630 8
= 4 2
imp 2631 2632
imp 2472 2633
all 2634
all 2635
s 184
* 2637 4
s 2638
= 224 2639
imp 2640 8
all 2641
imp 2642 8
* 2 2639
+ 2644 45
= 12 2645
imp 2646 8
all 2647
imp 2648 8
imp 2649 8
imp 2643 2650
imp 2651 8
= 38 260
imp 2653 8
all 2654
imp 2655 8
imp 2656 2458
all 2657
imp 2658 8
imp 2652 2659
imp 2660 8
imp 2661 8
imp 21 2662
imp 2663 8
imp 2664 8
all 2665
imp 2666 8
imp 2667 8
all 2668
imp 2669 8
s 457
* 2671 4
s 2672
= 24 2673
imp 2674 8
all 2675
imp 2676 8
* 2 2673
+ 2678 22
= 12 2679
imp 2680 8
all 2681
imp 2682 8
imp 2683 8
imp 2677 2684
imp 2685 8
= 38 341
imp 2687 8
all 2688
imp 2689 8
imp 2690 2592
all 2691
imp 2692 8
imp 2686 2693
imp 2694 8
imp 2695 8
imp 21 2696
imp 2697 8
imp 2698 8
all 2699
imp 2700 8
imp 2701 8
all 2702
imp 2703 8
imp 2704 562
imp 2705 8
imp 2706 8
imp 61 2707
imp 2708 8
imp 2709 8
all 2710
imp 2711 8
imp 2712 8
all 2713
imp 2714 8
imp 1139 2715
all 2716
imp 2717 8
imp 275 2718
imp 2719 8
imp 2720 8
imp 21 2721
imp 2722 8
imp 2723 8
all 2724
imp 2725 8
imp 2726 8
all 2727
imp 2728 8
imp 2729 2632
imp 2670 2730
all 2731
all 2732
imp 2636 2733
all 2734
= 224 6
imp 2736 8
all 2737
imp 2738 8
+ 13 45
= 12 2740
imp 2741 8
all 2742
imp 2743 8
imp 2744 8
imp 2739 2745
imp 2746 8
imp 42 1109
all 2748
imp 2749 8
imp 2747 2750
imp 2751 8
imp 2752 8
imp 21 2753
imp 2754 8
imp 2755 8
all 2756
imp 2757 8
imp 2758 8
all 2759
imp 2760 8
= 24 2226
imp 2762 8
all 2763
imp 2764 8
+ 2231 22
= 12 2766
imp 2767 8
all 2768
imp 2769 8
imp 2770 8
imp 2765 2771
imp 2772 8
imp 42 1768
all 2774
imp 2775 8
imp 36 2776
imp 2777 8
imp 2778 8
imp 21 2779
imp 2780 8
imp 2781 8
all 2782
imp 2783 8
imp 2784 8
all 2785
imp 2786 8
imp 2787 562
imp 2788 8
imp 2789 8
imp 61 2790
imp 2791 8
imp 2792 8
all 2793
imp 2794 8
imp 2795 8
all 2796
imp 2797 8
imp 2243 2798
all 2799
imp 2800 8
imp 2773 2801
imp 2802 8
imp 2803 8
imp 21 2804
imp 2805 8
imp 2806 8
all 2807
imp 2808 8
imp 2809 8
all 2810
imp 2811 8
imp 2812 2632
imp 2761 2813
all 2814
all 2815
ind 2636
= 12 2
= 2 4
imp 42 2592
all 2820
imp 2821 8
imp 36 2822
imp 2823 8
imp 2824 8
imp 21 2825
imp 2826 8
imp 2827 8
all 2828
imp 2829 8
imp 2830 8
all 2831
imp 2832 8
imp 2833 562
imp 2834 8
imp 2835 8
imp 61 2836
imp 2837 8
imp 2838 8
all 2839
imp 2840 8
imp 2841 8
all 2842
imp 2843 8
imp 1139 2844
all 2845
imp 2846 8
imp 275 2847
imp 2848 8
imp 2849 8
imp 21 2850
imp 2851 8
imp 2852 8
all 2853
imp 2854 8
imp 2855 8
all 2856
imp 2857 8
imp 2858 538
imp 42 1969
all 2860
imp 2861 8
imp 36 2862
imp 2863 8
imp 2864 8
imp 21 2865
imp 2866 8
imp 2867 8
all 2868
imp 2869 8
imp 2870 8
all 2871
imp 2872 8
imp 2873 562
imp 2874 8
imp 2875 8
imp 61 2876
imp 2877 8
imp 2878 8
all 2879
imp 2880 8
imp 2881 8
all 2882
imp 2883 8
imp 639 2884
all 2885
imp 2886 8
imp 635 2887
imp 2888 8
imp 2889 8
imp 21 2890
imp 2891 8
imp 2892 8
all 2893
imp 2894 8
imp 2895 8
all 2896
imp 2897 8
imp 2898 538
all 2899
= 642 102
imp 2901 8
all 2902
imp 2903 8
= 326 934
imp 2905 8
all 2906
imp 2907 8
= 651 125
imp 2908 2909
+ 934 2
= 2911 84
imp 2912 8
all 2913
imp 2914 8
imp 2915 110
imp 2916 8
imp 2910 2917
imp 2918 8
+ 1435 2
= 2920 84
imp 2921 8
all 2922
imp 2923 8
imp 2924 121
= 332 944
v n31
= 44 2927
imp 2928 8
all 2929
imp 2930 8
imp 2931 180
all 2932
all 2933
s 2286
* 2935 4
s 2936
= 185 2937
imp 2938 8
all 2939
imp 2940 8
* 2 2937
+ 2942 52
= 12 2943
imp 2944 8
all 2945
imp 2946 8
imp 2947 8
imp 2941 2948
imp 2949 8
imp 2950 8
imp 2934 2951
imp 2952 8
imp 2953 8
imp 140 2954
imp 2955 8
imp 2956 8
all 2957
imp 2958 8
imp 2959 8
all 2960
imp 2961 8
imp 2962 670
imp 2963 8
imp 2964 8
imp 2926 2965
imp 2966 8
imp 2967 8
all 2968
imp 2969 8
imp 2970 8
all 2971
imp 2972 8
imp 2973 8
all 2974
imp 2975 8
imp 2976 8
all 2977
imp 2978 8
imp 2908 2979
imp 2980 8
imp 2925 2981
imp 2982 8
* 763 1280
s 2984
= 38 2985
imp 2986 8
all 2987
imp 2988 8
* 2 2985
+ 2990 4
= 186 2991
imp 2992 8
all 2993
imp 2994 8
imp 2995 8
imp 2989 2996
imp 2997 8
imp 2998 506
imp 2999 8
imp 3000 8
imp 762 3001
imp 3002 8
imp 3003 8
imp 725 3004
imp 3005 8
imp 3006 8
imp 2983 3007
imp 3008 8
imp 3009 8
imp 2919 3010
imp 3011 8
imp 3012 8
all 3013
imp 3014 8
imp 3015 8
all 3016
imp 3017 8
imp 3018 8
all 3019
imp 3020 8
imp 3021 8
all 3022
imp 3023 8
imp 3024 8
all 3025
imp 3026 8
imp 2904 3027
imp 2904 8
imp 3029 538
imp 3030 8
imp 3028 3031
imp 3032 8
imp 3033 562
imp 3034 8
imp 3035 8
imp 61 3036
imp 3037 8
imp 3038 8
all 3039
imp 3040 8
imp 3041 8
all 3042
imp 3043 8
imp 42 3044
all 3045
imp 3046 8
imp 36 3047
imp 3048 8
imp 3049 8
imp 21 3050
imp 3051 8
imp 3052 8
all 3053
imp 3054 8
imp 3055 8
all 3056
imp 3057 8
imp 3058 562
imp 3059 8
imp 3060 8
imp 61 3061
imp 3062 8
imp 3063 8
all 3064
imp 3065 8
imp 3066 8
all 3067
imp 3068 8
imp 639 3069
all 3070
imp 3071 8
imp 635 3072
imp 3073 8
imp 3074 8
imp 21 3075
imp 3076 8
imp 3077 8
all 3078
imp 3079 8
imp 3080 8
all 3081
imp 3082 8
imp 3083 538
all 3084
all 3085
* 763 186
s 3087
= 38 3088
imp 3089 8
all 3090
imp 3091 8
* 2 3088
+ 3093 4
= 944 3094
imp 3095 8
all 3096
imp 3097 8
imp 3098 8
imp 3092 3099
imp 3100 8
imp 3101 506
imp 3102 8
imp 3103 8
imp 762 3104
imp 3105 8
imp 3106 8
imp 725 3107
imp 3108 8
imp 3109 8
imp 691 3110
imp 3111 8
imp 3112 8
imp 661 3113
imp 3114 8
imp 3115 8
all 3116
imp 3117 8
imp 3118 8
all 3119
imp 3120 8
imp 3121 8
all 3122
imp 3123 8
imp 3124 8
all 3125
imp 3126 8
imp 3127 8
all 3128
imp 3129 8
imp 646 3130
imp 3131 811
imp 3132 8
imp 3133 562
imp 3134 8
imp 3135 8
imp 61 3136
imp 3137 8
imp 3138 8
all 3139
imp 3140 8
imp 3141 8
all 3142
imp 3143 8
imp 42 3144
all 3145
imp 3146 8
imp 36 3147
imp 3148 8
imp 3149 8
imp 21 3150
imp 3151 8
imp 3152 8
all 3153
imp 3154 8
imp 3155 8
all 3156
imp 3157 8
imp 3158 562
imp 3159 8
imp 3160 8
imp 61 3161
imp 3162 8
imp 3163 8
all 3164
imp 3165 8
imp 3166 8
all 3167
imp 3168 8
imp 639 3169
all 3170
imp 3171 8
imp 635 3172
imp 3173 8
imp 3174 8
imp 21 3175
imp 3176 8
imp 3177 8
all 3178
imp 3179 8
imp 3180 8
all 3181
imp 3182 8
imp 3183 538
all 3184
all 3185
all 3186
= 141 771
imp 3188 8
all 3189
imp 3190 8
imp 3191 8
imp 769 3192
imp 3193 8
imp 3194 506
imp 3195 8
imp 3196 8
imp 762 3197
imp 3198 8
imp 3199 8
imp 725 3200
imp 3201 8
imp 3202 8
imp 691 3203
imp 3204 8
imp 3205 8
imp 661 3206
imp 3207 8
imp 3208 8
all 3209
imp 3210 8
imp 3211 8
all 3212
imp 3213 8
imp 3214 8
all 3215
imp 3216 8
imp 3217 8
all 3218
imp 3219 8
imp 3220 8
all 3221
imp 3222 8
imp 646 3223
imp 3224 811
imp 3225 8
imp 3226 562
imp 3227 8
imp 3228 8
imp 61 3229
imp 3230 8
imp 3231 8
all 3232
imp 3233 8
imp 3234 8
all 3235
imp 3236 8
imp 42 3237
all 3238
imp 3239 8
imp 36 3240
imp 3241 8
imp 3242 8
imp 21 3243
imp 3244 8
imp 3245 8
all 3246
imp 3247 8
imp 3248 8
all 3249
imp 3250 8
imp 3251 562
imp 3252 8
imp 3253 8
imp 61 3254
imp 3255 8
imp 3256 8
all 3257
imp 3258 8
imp 3259 8
all 3260
imp 3261 8
imp 639 3262
all 3263
imp 3264 8
imp 635 3265
imp 3266 8
imp 3267 8
imp 21 3268
imp 3269 8
imp 3270 8
all 3271
imp 3272 8
imp 3273 8
all 3274
imp 3275 8
imp 3276 538
all 3277
all 3278
all 3279
all 3280
hyp
mp 870 3282 3282
spec 869 259 3283
spec 3281 52 3284
spec 3187 45 3285
spec 3086 22 3286
spec 2900 12 3287
spec 2859 2 3288
mp 2812 3289 3282
refl 2
law 3291
subst 2819 2 0 3290 3292
imp 42 2458
all 3294
imp 3295 8
imp 36 3296
imp 3297 8
imp 3298 8
imp 21 3299
imp 3300 8
imp 3301 8
all 3302
imp 3303 8
imp 3304 8
all 3305
imp 3306 8
imp 3307 538
imp 83 1335
all 3309
imp 3310 8
imp 78 3311
imp 3312 8
imp 3313 8
imp 21 3314
imp 3315 8
imp 3316 8
all 3317
imp 3318 8
imp 3319 8
all 3320
imp 3321 8
imp 3322 562
imp 3323 8
imp 3324 8
imp 61 3325
imp 3326 8
imp 3327 8
all 3328
imp 3329 8
imp 3330 8
all 3331
imp 3332 8
imp 42 3333
all 3334
imp 3335 8
imp 36 3336
imp 3337 8
imp 3338 8
imp 21 3339
imp 3340 8
imp 3341 8
all 3342
imp 3343 8
imp 3344 8
all 3345
imp 3346 8
imp 3347 538
all 3348
= 87 102
imp 3350 8
all 3351
imp 3352 8
= 94 934
imp 3354 8
all 3355
imp 3356 8
= 101 125
imp 3357 3358
= 2911 93
imp 3360 8
all 3361
imp 3362 8
imp 3363 110
imp 3364 8
imp 3359 3365
imp 3366 8
= 2920 93
imp 3368 8
all 3369
imp 3370 8
imp 3371 121
= 124 944
imp 2962 298
imp 3374 8
imp 3375 8
imp 3373 3376
imp 3377 8
imp 3378 8
all 3379
imp 3380 8
imp 3381 8
all 3382
imp 3383 8
imp 3384 8
all 3385
imp 3386 8
imp 3387 8
all 3388
imp 3389 8
imp 3357 3390
imp 3391 8
imp 3372 3392
imp 3393 8
* 485 1280
s 3395
= 38 3396
imp 3397 8
all 3398
imp 3399 8
* 2 3396
+ 3401 4
= 186 3402
imp 3403 8
all 3404
imp 3405 8
imp 3406 8
imp 3400 3407
imp 3408 8
imp 3409 506
imp 3410 8
imp 3411 8
imp 484 3412
imp 3413 8
imp 3414 8
imp 433 3415
imp 3416 8
imp 3417 8
imp 3394 3418
imp 3419 8
imp 3420 8
imp 3367 3421
imp 3422 8
imp 3423 8
all 3424
imp 3425 8
imp 3426 8
all 3427
imp 3428 8
imp 3429 8
all 3430
imp 3431 8
imp 3432 8
all 3433
imp 3434 8
imp 3435 8
all 3436
imp 3437 8
imp 3353 3438
imp 3353 8
imp 3440 538
imp 3441 8
imp 3439 3442
imp 3443 8
imp 3444 562
imp 3445 8
imp 3446 8
imp 61 3447
imp 3448 8
imp 3449 8
all 3450
imp 3451 8
imp 3452 8
all 3453
imp 3454 8
imp 83 3455
all 3456
imp 3457 8
imp 78 3458
imp 3459 8
imp 3460 8
imp 21 3461
imp 3462 8
imp 3463 8
all 3464
imp 3465 8
imp 3466 8
all 3467
imp 3468 8
imp 3469 562
imp 3470 8
imp 3471 8
imp 61 3472
imp 3473 8
imp 3474 8
all 3475
imp 3476 8
imp 3477 8
all 3478
imp 3479 8
imp 42 3480
all 3481
imp 3482 8
imp 36 3483
imp 3484 8
imp 3485 8
imp 21 3486
imp 3487 8
imp 3488 8
all 3489
imp 3490 8
imp 3491 8
all 3492
imp 3493 8
imp 3494 538
all 3495
all 3496
* 485 186
s 3498
= 38 3499
imp 3500 8
all 3501
imp 3502 8
* 2 3499
+ 3504 4
= 944 3505
imp 3506 8
all 3507
imp 3508 8
imp 3509 8
imp 3503 3510
imp 3511 8
imp 3512 506
imp 3513 8
imp 3514 8
imp 484 3515
imp 3516 8
imp 3517 8
imp 433 3518
imp 3519 8
imp 3520 8
imp 319 3521
imp 3522 8
imp 3523 8
imp 114 3524
imp 3525 8
imp 3526 8
all 3527
imp 3528 8
imp 3529 8
all 3530
imp 3531 8
imp 3532 8
all 3533
imp 3534 8
imp 3535 8
all 3536
imp 3537 8
imp 3538 8
all 3539
imp 3540 8
imp 92 3541
imp 3542 540
imp 3543 8
imp 3544 562
imp 3545 8
imp 3546 8
imp 61 3547
imp 3548 8
imp 3549 8
all 3550
imp 3551 8
imp 3552 8
all 3553
imp 3554 8
imp 83 3555
all 3556
imp 3557 8
imp 78 3558
imp 3559 8
imp 3560 8
imp 21 3561
imp 3562 8
imp 3563 8
all 3564
imp 3565 8
imp 3566 8
all 3567
imp 3568 8
imp 3569 562
imp 3570 8
imp 3571 8
imp 61 3572
imp 3573 8
imp 3574 8
all 3575
imp 3576 8
imp 3577 8
all 3578
imp 3579 8
imp 42 3580
all 3581
imp 3582 8
imp 36 3583
imp 3584 8
imp 3585 8
imp 21 3586
imp 3587 8
imp 3588 8
all 3589
imp 3590 8
imp 3591 8
all 3592
imp 3593 8
imp 3594 538
all 3595
all 3596
all 3597
= 141 494
imp 3599 8
all 3600
imp 3601 8
imp 3602 8
imp 492 3603
imp 3604 8
imp 3605 506
imp 3606 8
imp 3607 8
imp 484 3608
imp 3609 8
imp 3610 8
imp 433 3611
imp 3612 8
imp 3613 8
imp 319 3614
imp 3615 8
imp 3616 8
imp 114 3617
imp 3618 8
imp 3619 8
all 3620
imp 3621 8
imp 3622 8
all 3623
imp 3624 8
imp 3625 8
all 3626
imp 3627 8
imp 3628 8
all 3629
imp 3630 8
imp 3631 8
all 3632
imp 3633 8
imp 92 3634
imp 3635 540
imp 3636 8
imp 3637 562
imp 3638 8
imp 3639 8
imp 61 3640
imp 3641 8
imp 3642 8
all 3643
imp 3644 8
imp 3645 8
all 3646
imp 3647 8
imp 83 3648
all 3649
imp 3650 8
imp 78 3651
imp 3652 8
imp 3653 8
imp 21 3654
imp 3655 8
imp 3656 8
all 3657
imp 3658 8
imp 3659 8
all 3660
imp 3661 8
imp 3662 562
imp 3663 8
imp 3664 8
imp 61 3665
imp 3666 8
imp 3667 8
all 3668
imp 3669 8
imp 3670 8
all 3671
imp 3672 8
imp 42 3673
all 3674
imp 3675 8
imp 36 3676
imp 3677 8
imp 3678 8
imp 21 3679
imp 3680 8
imp 3681 8
all 3682
imp 3683 8
imp 3684 8
all 3685
imp 3686 8
imp 3687 538
all 3688
all 3689
all 3690
all 3691
mp 619 3282 3282
spec 618 259 3693
spec 3692 52 3694
spec 3598 45 3695
spec 3497 22 3696
spec 3349 12 3697
spec 3308 4 3698
mp 2761 3699 3282
subst 2818 0 2 3293 3700
intro 3701
intro 3702
gen 3703
gen 3704
mp 2816 2817 3705
= 224 1377
imp 3707 8
all 3708
imp 3709 8
+ 1382 45
= 12 3711
imp 3712 8
all 3713
imp 3714 8
imp 3715 8
imp 3710 3716
imp 3717 8
* 485 4
s 3719
= 24 3720
imp 3721 8
all 3722
imp 3723 8
* 2 3720
+ 3725 22
= 12 3726
imp 3727 8
all 3728
imp 3729 8
imp 3730 8
imp 3724 3731
imp 3732 8
= 38 88
imp 3734 8
all 3735
imp 3736 8
* 4 944
s 3738
+ 3739 2
= 3740 166
imp 3741 8
all 3742
imp 3743 8
+ 171 3738
= 45 3745
imp 3746 8
all 3747
imp 3748 8
imp 3749 8
imp 3744 3750
imp 3751 8
imp 160 3752
imp 437 3753
all 3754
all 3755
imp 3756 473
imp 3757 8
imp 3758 8
imp 140 3759
imp 3760 8
imp 3761 8
all 3762
imp 3763 8
imp 3764 8
all 3765
imp 3766 8
imp 3767 3412
imp 3768 8
imp 3769 8
imp 433 3770
imp 3771 8
imp 3772 8
imp 3394 3773
imp 3774 8
imp 3775 8
imp 3367 3776
imp 3777 8
imp 3778 8
all 3779
imp 3780 8
imp 3781 8
all 3782
imp 3783 8
imp 3784 8
all 3785
imp 3786 8
imp 3787 8
all 3788
imp 3789 8
imp 3790 8
all 3791
imp 3792 8
imp 3353 3793
imp 3794 3442
imp 3795 8
imp 3796 562
imp 3797 8
imp 3798 8
imp 61 3799
imp 3800 8
imp 3801 8
all 3802
imp 3803 8
imp 3804 8
all 3805
imp 3806 8
imp 3737 3807
all 3808
imp 3809 8
imp 3733 3810
imp 3811 8
imp 3812 8
imp 21 3813
imp 3814 8
imp 3815 8
all 3816
imp 3817 8
imp 3818 8
all 3819
imp 3820 8
imp 3821 562
imp 3822 8
imp 3823 8
imp 61 3824
imp 3825 8
imp 3826 8
all 3827
imp 3828 8
imp 3829 8
all 3830
imp 3831 8
imp 1394 3832
all 3833
imp 3834 8
imp 3718 3835
imp 3836 8
imp 3837 8
imp 21 3838
imp 3839 8
imp 3840 8
all 3841
imp 3842 8
imp 3843 8
all 3844
imp 3845 8
* 763 4
s 3847
= 24 3848
imp 3849 8
all 3850
imp 3851 8
* 2 3848
+ 3853 22
= 12 3854
imp 3855 8
all 3856
imp 3857 8
imp 3858 8
imp 3852 3859
imp 3860 8
= 38 62
imp 3862 8
all 3863
imp 3864 8
= 2050 93
imp 3866 8
all 3867
imp 3868 8
= 2055 102
imp 3870 8
all 3871
imp 3872 8
= 2060 726
imp 3873 3874
+ 102 2
= 3876 734
imp 3877 8
all 3878
imp 3879 8
imp 3880 110
imp 3881 8
imp 3875 3882
imp 3883 8
s 102
+ 3885 2
= 3886 734
imp 3887 8
all 3888
imp 3889 8
imp 3890 121
= 2076 215
= 44 944
imp 3893 8
all 3894
imp 3895 8
imp 3896 180
all 3897
all 3898
s 1280
* 3900 4
s 3901
= 185 3902
imp 3903 8
all 3904
imp 3905 8
* 2 3902
+ 3907 52
= 12 3908
imp 3909 8
all 3910
imp 3911 8
imp 3912 8
imp 3906 3913
imp 3914 8
imp 3915 8
imp 3899 3916
imp 3917 8
imp 3918 8
imp 140 3919
imp 3920 8
imp 3921 8
all 3922
imp 3923 8
imp 3924 8
all 3925
imp 3926 8
imp 3927 2115
imp 3928 8
imp 3929 8
imp 3892 3930
imp 3931 8
imp 3932 8
all 3933
imp 3934 8
imp 3935 8
all 3936
imp 3937 8
imp 3938 8
all 3939
imp 3940 8
imp 3941 8
all 3942
imp 3943 8
imp 3873 3944
imp 3945 8
imp 3891 3946
imp 3947 8
* 4 215
s 3949
+ 3950 2
= 3951 166
imp 3952 8
all 3953
imp 3954 8
+ 171 3949
= 45 3956
imp 3957 8
all 3958
imp 3959 8
imp 3960 8
imp 3955 3961
imp 3962 8
imp 160 3963
imp 437 3964
all 3965
all 3966
imp 3967 473
imp 3968 8
imp 3969 8
imp 140 3970
imp 3971 8
imp 3972 8
all 3973
imp 3974 8
imp 3975 8
all 3976
imp 3977 8
* 735 95
s 3979
= 38 3980
imp 3981 8
all 3982
imp 3983 8
* 2 3980
+ 3985 4
= 486 3986
imp 3987 8
all 3988
imp 3989 8
imp 3990 8
imp 3984 3991
imp 3992 8
imp 3993 506
imp 3994 8
imp 3995 8
imp 3978 3996
imp 3997 8
imp 3998 8
imp 433 3999
imp 4000 8
imp 4001 8
imp 3948 4002
imp 4003 8
imp 4004 8
imp 3884 4005
imp 4006 8
imp 4007 8
all 4008
imp 4009 8
imp 4010 8
all 4011
imp 4012 8
imp 4013 8
all 4014
imp 4015 8
imp 4016 8
all 4017
imp 4018 8
imp 4019 8
all 4020
imp 4021 8
imp 3869 4022
imp 3869 8
imp 4024 538
imp 4025 8
imp 4023 4026
imp 4027 8
imp 4028 562
imp 4029 8
imp 4030 8
imp 61 4031
imp 4032 8
imp 4033 8
all 4034
imp 4035 8
imp 4036 8
all 4037
imp 4038 8
imp 3865 4039
all 4040
imp 4041 8
imp 3861 4042
imp 4043 8
imp 4044 8
imp 21 4045
imp 4046 8
imp 4047 8
all 4048
imp 4049 8
imp 4050 8
all 4051
imp 4052 8
= 22 1626
imp 4054 8
imp 4053 4055
imp 4056 8
imp 4057 8
imp 3846 4058
imp 4059 8
imp 4060 8
all 4061
imp 4062 8
imp 4063 8
all 4064
s 260
* 4066 4
s 4067
= 24 4068
imp 4069 8
all 4070
imp 4071 8
* 2 4068
+ 4073 22
= 12 4074
imp 4075 8
all 4076
imp 4077 8
imp 4078 8
imp 4072 4079
imp 4080 8
= 38 1375
imp 4082 8
all 4083
imp 4084 8
imp 4085 1360
all 4086
imp 4087 8
imp 4081 4088
imp 4089 8
imp 4090 8
imp 21 4091
imp 4092 8
imp 4093 8
all 4094
imp 4095 8
imp 4096 8
all 4097
imp 4098 8
= 224 3848
imp 4100 8
all 4101
imp 4102 8
+ 3853 45
= 12 4104
imp 4105 8
all 4106
imp 4107 8
imp 4108 8
imp 4103 4109
imp 4110 8
= 24 378
imp 4112 8
all 4113
imp 4114 8
+ 383 22
= 12 4116
imp 4117 8
all 4118
imp 4119 8
imp 4120 8
imp 4115 4121
imp 4122 8
= 38 734
imp 4124 8
all 4125
imp 4126 8
= 87 95
imp 4128 8
all 4129
imp 4130 8
= 94 1280
imp 4132 8
all 4133
imp 4134 8
= 101 934
imp 4135 4136
+ 1280 2
= 4138 93
imp 4139 8
all 4140
imp 4141 8
imp 4142 110
imp 4143 8
imp 4137 4144
imp 4145 8
+ 3900 2
= 4147 93
imp 4148 8
all 4149
imp 4150 8
imp 4151 121
= 124 141
v n32
= 44 4154
imp 4155 8
all 4156
imp 4157 8
imp 4158 180
all 4159
all 4160
s 1187
* 4162 4
s 4163
= 185 4164
imp 4165 8
all 4166
imp 4167 8
* 2 4164
+ 4169 52
= 12 4170
imp 4171 8
all 4172
imp 4173 8
imp 4174 8
imp 4168 4175
imp 4176 8
imp 4177 8
imp 4161 4178
imp 4179 8
imp 4180 8
imp 140 4181
imp 4182 8
imp 4183 8
all 4184
imp 4185 8
imp 4186 8
all 4187
imp 4188 8
imp 4189 298
imp 4190 8
imp 4191 8
imp 4153 4192
imp 4193 8
imp 4194 8
all 4195
imp 4196 8
imp 4197 8
all 4198
imp 4199 8
imp 4200 8
all 4201
imp 4202 8
imp 4203 8
all 4204
imp 4205 8
imp 4135 4206
imp 4207 8
imp 4152 4208
imp 4209 8
* 4 141
s 4211
+ 4212 2
= 4213 166
imp 4214 8
all 4215
imp 4216 8
+ 171 4211
= 45 4218
imp 4219 8
all 4220
imp 4221 8
imp 4222 8
imp 4217 4223
imp 4224 8
imp 160 4225
imp 437 4226
all 4227
all 4228
imp 4229 473
imp 4230 8
imp 4231 8
imp 140 4232
imp 4233 8
imp 4234 8
all 4235
imp 4236 8
imp 4237 8
all 4238
imp 4239 8
imp 4240 3515
imp 4241 8
imp 4242 8
imp 433 4243
imp 4244 8
imp 4245 8
imp 4210 4246
imp 4247 8
imp 4248 8
imp 4146 4249
imp 4250 8
imp 4251 8
all 4252
imp 4253 8
imp 4254 8
all 4255
imp 4256 8
imp 4257 8
all 4258
imp 4259 8
imp 4260 8
all 4261
imp 4262 8
imp 4263 8
all 4264
imp 4265 8
imp 4131 4266
imp 4131 8
imp 4268 538
imp 4269 8
imp 4267 4270
imp 4271 8
imp 4272 562
imp 4273 8
imp 4274 8
imp 61 4275
imp 4276 8
imp 4277 8
all 4278
imp 4279 8
imp 4280 8
all 4281
imp 4282 8
imp 4127 4283
all 4284
imp 4285 8
imp 4123 4286
imp 4287 8
imp 4288 8
imp 21 4289
imp 4290 8
imp 4291 8
all 4292
imp 4293 8
imp 4294 8
all 4295
imp 4296 8
imp 4297 562
imp 4298 8
imp 4299 8
imp 61 4300
imp 4301 8
imp 4302 8
all 4303
imp 4304 8
imp 4305 8
all 4306
imp 4307 8
imp 3865 4308
all 4309
imp 4310 8
imp 4111 4311
imp 4312 8
imp 4313 8
imp 21 4314
imp 4315 8
imp 4316 8
all 4317
imp 4318 8
imp 4319 8
all 4320
imp 4321 8
s 332
+ 4323 2
= 4324 88
imp 4325 8
all 4326
imp 4327 8
+ 123 2
= 4329 95
imp 4330 8
all 4331
imp 4332 8
+ 734 45
= 4334 102
imp 4333 4335
= 105 123
imp 4337 8
all 4338
imp 4339 8
imp 4340 110
imp 4341 8
imp 4336 4342
imp 4343 8
= 116 123
imp 4345 8
all 4346
imp 4347 8
imp 4348 121
+ 95 22
= 4350 125
= 44 1280
imp 4352 8
all 4353
imp 4354 8
imp 4355 180
all 4356
all 4357
* 1179 4
s 4359
= 224 4360
imp 4361 8
all 4362
imp 4363 8
* 2 4360
+ 4365 45
= 12 4366
imp 4367 8
all 4368
imp 4369 8
imp 4370 8
imp 4364 4371
imp 4372 8
imp 4373 8
imp 4358 4374
imp 4375 8
imp 4376 8
imp 140 4377
imp 4378 8
imp 4379 8
all 4380
imp 4381 8
imp 4382 8
all 4383
imp 4384 8
imp 4385 295
imp 4386 8
imp 4387 8
imp 214 4388
imp 4389 8
imp 4390 8
imp 4351 4391
imp 4392 8
imp 4393 8
all 4394
imp 4395 8
imp 4396 8
all 4397
imp 4398 8
imp 4399 8
all 4400
imp 4401 8
imp 4402 8
all 4403
imp 4404 8
imp 4333 4405
imp 4406 8
imp 4349 4407
imp 4408 8
s 123
* 4410 486
s 4411
= 38 4412
imp 4413 8
all 4414
imp 4415 8
* 2 4412
+ 4417 4
= 215 4418
imp 4419 8
all 4420
imp 4421 8
imp 4422 8
imp 4416 4423
imp 4424 8
imp 4425 506
imp 4426 8
imp 4427 8
imp 484 4428
imp 4429 8
imp 4430 8
imp 433 4431
imp 4432 8
imp 4433 8
imp 4409 4434
imp 4435 8
imp 4436 8
imp 4344 4437
imp 4438 8
imp 4439 8
all 4440
imp 4441 8
imp 4442 8
all 4443
imp 4444 8
imp 4445 8
all 4446
imp 4447 8
imp 4448 8
all 4449
imp 4450 8
imp 4451 8
all 4452
imp 4453 8
imp 4328 4454
imp 4328 8
imp 4456 538
imp 4457 8
imp 4455 4458
imp 4459 8
imp 4460 562
imp 4461 8
imp 4462 8
imp 61 4463
imp 4464 8
imp 4465 8
all 4466
imp 4467 8
imp 4468 8
all 4469
imp 4470 8
imp 83 4471
all 4472
imp 4473 8
imp 78 4474
imp 4475 8
imp 4476 8
imp 21 4477
imp 4478 8
imp 4479 8
all 4480
imp 4481 8
imp 4482 8
all 4483
imp 4484 8
imp 4485 1628
imp 4486 8
imp 4487 8
imp 4322 4488
imp 4489 8
imp 4490 8
all 4491
imp 4492 8
imp 4493 8
all 4494
imp 4495 8
imp 4099 4496
imp 891 3832
all 4498
imp 4499 8
imp 887 4500
imp 4501 8
imp 4502 8
imp 21 4503
imp 4504 8
imp 4505 8
all 4506
imp 4507 8
imp 4508 8
all 4509
imp 4510 8
= 24 737
imp 4512 8
all 4513
imp 4514 8
+ 742 22
= 12 4516
imp 4517 8
all 4518
imp 4519 8
imp 4520 8
imp 4515 4521
imp 4522 8
= 38 123
imp 4524 8
all 4525
imp 4526 8
= 87 486
imp 4528 8
all 4529
imp 4530 8
= 94 186
imp 4532 8
all 4533
imp 4534 8
= 101 1280
imp 4535 4536
+ 186 2
= 4538 93
imp 4539 8
all 4540
imp 4541 8
imp 4542 110
imp 4543 8
imp 4537 4544
imp 4545 8
+ 187 2
= 4547 93
imp 4548 8
all 4549
imp 4550 8
imp 4551 121
= 124 936
v n33
= 44 4554
imp 4555 8
all 4556
imp 4557 8
imp 4558 180
all 4559
all 4560
s 2927
* 4562 4
s 4563
= 185 4564
imp 4565 8
all 4566
imp 4567 8
* 2 4564
+ 4569 52
= 12 4570
imp 4571 8
all 4572
imp 4573 8
imp 4574 8
imp 4568 4575
imp 4576 8
imp 4577 8
imp 4561 4578
imp 4579 8
imp 4580 8
imp 140 4581
imp 4582 8
imp 4583 8
all 4584
imp 4585 8
imp 4586 8
all 4587
imp 4588 8
imp 4589 298
imp 4590 8
imp 4591 8
imp 4553 4592
imp 4593 8
imp 4594 8
all 4595
imp 4596 8
imp 4597 8
all 4598
imp 4599 8
imp 4600 8
all 4601
imp 4602 8
imp 4603 8
all 4604
imp 4605 8
imp 4535 4606
imp 4607 8
imp 4552 4608
imp 4609 8
* 4 936
s 4611
+ 4612 2
= 4613 166
imp 4614 8
all 4615
imp 4616 8
+ 171 4611
= 45 4618
imp 4619 8
all 4620
imp 4621 8
imp 4622 8
imp 4617 4623
imp 4624 8
imp 160 4625
imp 437 4626
all 4627
all 4628
imp 4629 473
imp 4630 8
imp 4631 8
imp 140 4632
imp 4633 8
imp 4634 8
all 4635
imp 4636 8
imp 4637 8
all 4638
imp 4639 8
* 485 944
s 4641
= 38 4642
imp 4643 8
all 4644
imp 4645 8
* 2 4642
+ 4647 4
= 141 4648
imp 4649 8
all 4650
imp 4651 8
imp 4652 8
imp 4646 4653
imp 4654 8
imp 4655 506
imp 4656 8
imp 4657 8
imp 4640 4658
imp 4659 8
imp 4660 8
imp 433 4661
imp 4662 8
imp 4663 8
imp 4610 4664
imp 4665 8
imp 4666 8
imp 4546 4667
imp 4668 8
imp 4669 8
all 4670
imp 4671 8
imp 4672 8
all 4673
imp 4674 8
imp 4675 8
all 4676
imp 4677 8
imp 4678 8
all 4679
imp 4680 8
imp 4681 8
all 4682
imp 4683 8
imp 4531 4684
imp 4531 8
imp 4686 538
imp 4687 8
imp 4685 4688
imp 4689 8
imp 4690 562
imp 4691 8
imp 4692 8
imp 61 4693
imp 4694 8
imp 4695 8
all 4696
imp 4697 8
imp 4698 8
all 4699
imp 4700 8
imp 4527 4701
all 4702
imp 4703 8
imp 4523 4704
imp 4705 8
imp 4706 8
imp 21 4707
imp 4708 8
imp 4709 8
all 4710
imp 4711 8
imp 4712 8
all 4713
imp 4714 8
imp 4715 562
imp 4716 8
imp 4717 8
imp 61 4718
imp 4719 8
imp 4720 8
all 4721
imp 4722 8
imp 4723 8
all 4724
imp 4725 8
imp 1139 4726
all 4727
imp 4728 8
imp 1135 4729
imp 4730 8
imp 4731 8
imp 21 4732
imp 4733 8
imp 4734 8
all 4735
imp 4736 8
imp 4737 8
all 4738
imp 4739 8
= 1397 734
imp 4741 8
all 4742
imp 4743 8
= 1402 486
imp 4745 8
all 4746
imp 4747 8
= 1407 95
imp 4748 4749
= 918 88
imp 4751 8
all 4752
imp 4753 8
imp 4754 110
imp 4755 8
imp 4750 4756
imp 4757 8
= 928 88
imp 4759 8
all 4760
imp 4761 8
imp 4762 121
= 1426 934
imp 972 1499
imp 4765 8
imp 4766 8
imp 4764 4767
imp 4768 8
imp 4769 8
all 4770
imp 4771 8
imp 4772 8
all 4773
imp 4774 8
imp 4775 8
all 4776
imp 4777 8
imp 4778 8
all 4779
imp 4780 8
imp 4748 4781
imp 4782 8
imp 4763 4783
imp 4784 8
* 376 215
s 4786
= 38 4787
imp 4788 8
all 4789
imp 4790 8
* 2 4787
+ 4792 4
= 125 4793
imp 4794 8
all 4795
imp 4796 8
imp 4797 8
imp 4791 4798
imp 4799 8
imp 4800 506
imp 4801 8
imp 4802 8
imp 1023 4803
imp 4804 8
imp 4805 8
imp 433 4806
imp 4807 8
imp 4808 8
imp 4785 4809
imp 4810 8
imp 4811 8
imp 4758 4812
imp 4813 8
imp 4814 8
all 4815
imp 4816 8
imp 4817 8
all 4818
imp 4819 8
imp 4820 8
all 4821
imp 4822 8
imp 4823 8
all 4824
imp 4825 8
imp 4826 8
all 4827
imp 4828 8
imp 4744 4829
imp 4744 8
imp 4831 538
imp 4832 8
imp 4830 4833
imp 4834 8
imp 4835 562
imp 4836 8
imp 4837 8
imp 61 4838
imp 4839 8
imp 4840 8
all 4841
imp 4842 8
imp 4843 8
all 4844
imp 4845 8
imp 907 4846
all 4847
imp 4848 8
imp 903 4849
imp 4850 8
imp 4851 8
imp 21 4852
imp 4853 8
imp 4854 8
all 4855
imp 4856 8
imp 4857 8
all 4858
imp 4859 8
imp 4860 1628
imp 4861 8
imp 4862 8
imp 4740 4863
imp 4864 8
imp 4865 8
all 4866
imp 4867 8
imp 4868 8
all 4869
imp 4870 8
imp 4511 4871
all 4872
imp 907 4283
all 4874
imp 4875 8
imp 903 4876
imp 4877 8
imp 4878 8
imp 21 4879
imp 4880 8
imp 4881 8
all 4882
imp 4883 8
imp 4884 8
all 4885
imp 4886 8
imp 4887 562
imp 4888 8
imp 4889 8
imp 61 4890
imp 4891 8
imp 4892 8
all 4893
imp 4894 8
imp 4895 8
all 4896
imp 4897 8
imp 891 4898
all 4899
imp 4900 8
imp 887 4901
imp 4902 8
imp 4903 8
imp 21 4904
imp 4905 8
imp 4906 8
all 4907
imp 4908 8
imp 4909 8
all 4910
imp 4911 8
= 87 215
imp 4913 8
all 4914
imp 4915 8
= 94 944
imp 4917 8
all 4918
imp 4919 8
= 101 186
imp 4920 4921
+ 944 2
= 4923 93
imp 4924 8
all 4925
imp 4926 8
imp 4927 110
imp 4928 8
imp 4922 4929
imp 4930 8
+ 945 2
= 4932 93
imp 4933 8
all 4934
imp 4935 8
imp 4936 121
= 124 2286
v n34
= 44 4939
imp 4940 8
all 4941
imp 4942 8
imp 4943 180
all 4944
all 4945
s 4154
* 4947 4
s 4948
= 185 4949
imp 4950 8
all 4951
imp 4952 8
* 2 4949
+ 4954 52
= 12 4955
imp 4956 8
all 4957
imp 4958 8
imp 4959 8
imp 4953 4960
imp 4961 8
imp 4962 8
imp 4946 4963
imp 4964 8
imp 4965 8
imp 140 4966
imp 4967 8
imp 4968 8
all 4969
imp 4970 8
imp 4971 8
all 4972
imp 4973 8
imp 4974 298
imp 4975 8
imp 4976 8
imp 4938 4977
imp 4978 8
imp 4979 8
all 4980
imp 4981 8
imp 4982 8
all 4983
imp 4984 8
imp 4985 8
all 4986
imp 4987 8
imp 4988 8
all 4989
imp 4990 8
imp 4920 4991
imp 4992 8
imp 4937 4993
imp 4994 8
* 4 2286
s 4996
+ 4997 2
= 4998 166
imp 4999 8
all 5000
imp 5001 8
+ 171 4996
= 45 5003
imp 5004 8
all 5005
imp 5006 8
imp 5007 8
imp 5002 5008
imp 5009 8
imp 160 5010
imp 437 5011
all 5012
all 5013
imp 5014 473
imp 5015 8
imp 5016 8
imp 140 5017
imp 5018 8
imp 5019 8
all 5020
imp 5021 8
imp 5022 8
all 5023
imp 5024 8
* 485 141
s 5026
= 38 5027
imp 5028 8
all 5029
imp 5030 8
* 2 5027
+ 5032 4
= 936 5033
imp 5034 8
all 5035
imp 5036 8
imp 5037 8
imp 5031 5038
imp 5039 8
imp 5040 506
imp 5041 8
imp 5042 8
imp 5025 5043
imp 5044 8
imp 5045 8
imp 433 5046
imp 5047 8
imp 5048 8
imp 4995 5049
imp 5050 8
imp 5051 8
imp 4931 5052
imp 5053 8
imp 5054 8
all 5055
imp 5056 8
imp 5057 8
all 5058
imp 5059 8
imp 5060 8
all 5061
imp 5062 8
imp 5063 8
all 5064
imp 5065 8
imp 5066 8
all 5067
imp 5068 8
imp 4916 5069
imp 4916 8
imp 5071 538
imp 5072 8
imp 5070 5073
imp 5074 8
imp 5075 562
imp 5076 8
imp 5077 8
imp 61 5078
imp 5079 8
imp 5080 8
all 5081
imp 5082 8
imp 5083 8
all 5084
imp 5085 8
imp 1159 5086
all 5087
imp 5088 8
imp 1155 5089
imp 5090 8
imp 5091 8
imp 21 5092
imp 5093 8
imp 5094 8
all 5095
imp 5096 8
imp 5097 8
all 5098
imp 5099 8
imp 5100 562
imp 5101 8
imp 5102 8
imp 61 5103
imp 5104 8
imp 5105 8
all 5106
imp 5107 8
imp 5108 8
all 5109
imp 5110 8
imp 1139 5111
all 5112
imp 5113 8
imp 1135 5114
imp 5115 8
imp 5116 8
imp 21 5117
imp 5118 8
imp 5119 8
all 5120
imp 5121 8
imp 5122 8
all 5123
imp 5124 8
= 1397 123
imp 5126 8
all 5127
imp 5128 8
= 1402 215
imp 5130 8
all 5131
imp 5132 8
= 1407 486
imp 5133 5134
= 2270 88
imp 5136 8
all 5137
imp 5138 8
imp 5139 110
imp 5140 8
imp 5135 5141
imp 5142 8
= 2279 88
imp 5144 8
all 5145
imp 5146 8
imp 5147 121
= 1426 1280
imp 2321 1499
imp 5150 8
imp 5151 8
imp 5149 5152
imp 5153 8
imp 5154 8
all 5155
imp 5156 8
imp 5157 8
all 5158
imp 5159 8
imp 5160 8
all 5161
imp 5162 8
imp 5163 8
all 5164
imp 5165 8
imp 5133 5166
imp 5167 8
imp 5148 5168
imp 5169 8
* 376 125
s 5171
= 38 5172
imp 5173 8
all 5174
imp 5175 8
* 2 5172
+ 5177 4
= 934 5178
imp 5179 8
all 5180
imp 5181 8
imp 5182 8
imp 5176 5183
imp 5184 8
imp 5185 506
imp 5186 8
imp 5187 8
imp 2372 5188
imp 5189 8
imp 5190 8
imp 433 5191
imp 5192 8
imp 5193 8
imp 5170 5194
imp 5195 8
imp 5196 8
imp 5143 5197
imp 5198 8
imp 5199 8
all 5200
imp 5201 8
imp 5202 8
all 5203
imp 5204 8
imp 5205 8
all 5206
imp 5207 8
imp 5208 8
all 5209
imp 5210 8
imp 5211 8
all 5212
imp 5213 8
imp 5129 5214
imp 5129 8
imp 5216 538
imp 5217 8
imp 5215 5218
imp 5219 8
imp 5220 562
imp 5221 8
imp 5222 8
imp 61 5223
imp 5224 8
imp 5225 8
all 5226
imp 5227 8
imp 5228 8
all 5229
imp 5230 8
imp 1394 5231
all 5232
imp 5233 8
imp 1390 5234
imp 5235 8
imp 5236 8
imp 21 5237
imp 5238 8
imp 5239 8
all 5240
imp 5241 8
imp 5242 8
all 5243
imp 5244 8
imp 5245 1628
imp 5246 8
imp 5247 8
imp 5125 5248
imp 5249 8
imp 5250 8
all 5251
imp 5252 8
imp 5253 8
all 5254
imp 5255 8
imp 4912 5256
all 5257
all 5258
imp 1023 4658
imp 5260 8
imp 5261 8
imp 433 5262
imp 5263 8
imp 5264 8
imp 4610 5265
imp 5266 8
imp 5267 8
imp 4546 5268
imp 5269 8
imp 5270 8
all 5271
imp 5272 8
imp 5273 8
all 5274
imp 5275 8
imp 5276 8
all 5277
imp 5278 8
imp 5279 8
all 5280
imp 5281 8
imp 5282 8
all 5283
imp 5284 8
imp 4531 5285
imp 5286 4688
imp 5287 8
imp 5288 562
imp 5289 8
imp 5290 8
imp 61 5291
imp 5292 8
imp 5293 8
all 5294
imp 5295 8
imp 5296 8
all 5297
imp 5298 8
imp 907 5299
all 5300
imp 5301 8
imp 903 5302
imp 5303 8
imp 5304 8
imp 21 5305
imp 5306 8
imp 5307 8
all 5308
imp 5309 8
imp 5310 8
all 5311
imp 5312 8
imp 5313 562
imp 5314 8
imp 5315 8
imp 61 5316
imp 5317 8
imp 5318 8
all 5319
imp 5320 8
imp 5321 8
all 5322
imp 5323 8
imp 891 5324
all 5325
imp 5326 8
imp 887 5327
imp 5328 8
imp 5329 8
imp 21 5330
imp 5331 8
imp 5332 8
all 5333
imp 5334 8
imp 5335 8
all 5336
imp 5337 8
= 87 125
imp 5339 8
all 5340
imp 5341 8
= 94 141
imp 5343 8
all 5344
imp 5345 8
= 101 944
imp 5346 5347
+ 141 2
= 5349 93
imp 5350 8
all 5351
imp 5352 8
imp 5353 110
imp 5354 8
imp 5348 5355
imp 5356 8
+ 2294 2
= 5358 93
imp 5359 8
all 5360
imp 5361 8
imp 5362 121
= 124 1187
v n35
= 44 5365
imp 5366 8
all 5367
imp 5368 8
imp 5369 180
all 5370
all 5371
s 4554
* 5373 4
s 5374
= 185 5375
imp 5376 8
all 5377
imp 5378 8
* 2 5375
+ 5380 52
= 12 5381
imp 5382 8
all 5383
imp 5384 8
imp 5385 8
imp 5379 5386
imp 5387 8
imp 5388 8
imp 5372 5389
imp 5390 8
imp 5391 8
imp 140 5392
imp 5393 8
imp 5394 8
all 5395
imp 5396 8
imp 5397 8
all 5398
imp 5399 8
imp 5400 298
imp 5401 8
imp 5402 8
imp 5364 5403
imp 5404 8
imp 5405 8
all 5406
imp 5407 8
imp 5408 8
all 5409
imp 5410 8
imp 5411 8
all 5412
imp 5413 8
imp 5414 8
all 5415
imp 5416 8
imp 5346 5417
imp 5418 8
imp 5363 5419
imp 5420 8
* 485 936
s 5422
= 38 5423
imp 5424 8
all 5425
imp 5426 8
* 2 5423
+ 5428 4
= 2286 5429
imp 5430 8
all 5431
imp 5432 8
imp 5433 8
imp 5427 5434
imp 5435 8
imp 5436 506
imp 5437 8
imp 5438 8
imp 1273 5439
imp 5440 8
imp 5441 8
imp 433 5442
imp 5443 8
imp 5444 8
imp 5421 5445
imp 5446 8
imp 5447 8
imp 5357 5448
imp 5449 8
imp 5450 8
all 5451
imp 5452 8
imp 5453 8
all 5454
imp 5455 8
imp 5456 8
all 5457
imp 5458 8
imp 5459 8
all 5460
imp 5461 8
imp 5462 8
all 5463
imp 5464 8
imp 5342 5465
imp 5342 8
imp 5467 538
imp 5468 8
imp 5466 5469
imp 5470 8
imp 5471 562
imp 5472 8
imp 5473 8
imp 61 5474
imp 5475 8
imp 5476 8
all 5477
imp 5478 8
imp 5479 8
all 5480
imp 5481 8
imp 1159 5482
all 5483
imp 5484 8
imp 1155 5485
imp 5486 8
imp 5487 8
imp 21 5488
imp 5489 8
imp 5490 8
all 5491
imp 5492 8
imp 5493 8
all 5494
imp 5495 8
imp 5496 562
imp 5497 8
imp 5498 8
imp 61 5499
imp 5500 8
imp 5501 8
all 5502
imp 5503 8
imp 5504 8
all 5505
imp 5506 8
imp 1139 5507
all 5508
imp 5509 8
imp 1135 5510
imp 5511 8
imp 5512 8
imp 21 5513
imp 5514 8
imp 5515 8
all 5516
imp 5517 8
imp 5518 8
all 5519
imp 5520 8
= 1397 726
imp 5522 8
all 5523
imp 5524 8
= 1402 125
imp 5526 8
all 5527
imp 5528 8
= 1407 215
imp 5529 5530
= 1170 88
imp 5532 8
all 5533
imp 5534 8
imp 5535 110
imp 5536 8
imp 5531 5537
imp 5538 8
= 1180 88
imp 5540 8
all 5541
imp 5542 8
imp 5543 121
= 1426 186
imp 1222 1499
imp 5546 8
imp 5547 8
imp 5545 5548
imp 5549 8
imp 5550 8
all 5551
imp 5552 8
imp 5553 8
all 5554
imp 5555 8
imp 5556 8
all 5557
imp 5558 8
imp 5559 8
all 5560
imp 5561 8
imp 5529 5562
imp 5563 8
imp 5544 5564
imp 5565 8
* 376 934
s 5567
= 38 5568
imp 5569 8
all 5570
imp 5571 8
* 2 5568
+ 5573 4
= 1280 5574
imp 5575 8
all 5576
imp 5577 8
imp 5578 8
imp 5572 5579
imp 5580 8
imp 5581 506
imp 5582 8
imp 5583 8
imp 1550 5584
imp 5585 8
imp 5586 8
imp 433 5587
imp 5588 8
imp 5589 8
imp 5566 5590
imp 5591 8
imp 5592 8
imp 5539 5593
imp 5594 8
imp 5595 8
all 5596
imp 5597 8
imp 5598 8
all 5599
imp 5600 8
imp 5601 8
all 5602
imp 5603 8
imp 5604 8
all 5605
imp 5606 8
imp 5607 8
all 5608
imp 5609 8
imp 5525 5610
imp 5525 8
imp 5612 538
imp 5613 8
imp 5611 5614
imp 5615 8
imp 5616 562
imp 5617 8
imp 5618 8
imp 61 5619
imp 5620 8
imp 5621 8
all 5622
imp 5623 8
imp 5624 8
all 5625
imp 5626 8
imp 1394 5627
all 5628
imp 5629 8
imp 1390 5630
imp 5631 8
imp 5632 8
imp 21 5633
imp 5634 8
imp 5635 8
all 5636
imp 5637 8
imp 5638 8
all 5639
imp 5640 8
imp 5641 1628
imp 5642 8
imp 5643 8
imp 5521 5644
imp 5645 8
imp 5646 8
all 5647
imp 5648 8
imp 5649 8
all 5650
imp 5651 8
imp 5338 5652
all 5653
all 5654
all 5655
imp 1023 5043
imp 5657 8
imp 5658 8
imp 433 5659
imp 5660 8
imp 5661 8
imp 993 5662
imp 5663 8
imp 5664 8
imp 926 5665
imp 5666 8
imp 5667 8
all 5668
imp 5669 8
imp 5670 8
all 5671
imp 5672 8
imp 5673 8
all 5674
imp 5675 8
imp 5676 8
all 5677
imp 5678 8
imp 5679 8
all 5680
imp 5681 8
imp 911 5682
imp 5683 1071
imp 5684 8
imp 5685 562
imp 5686 8
imp 5687 8
imp 61 5688
imp 5689 8
imp 5690 8
all 5691
imp 5692 8
imp 5693 8
all 5694
imp 5695 8
imp 907 5696
all 5697
imp 5698 8
imp 903 5699
imp 5700 8
imp 5701 8
imp 21 5702
imp 5703 8
imp 5704 8
all 5705
imp 5706 8
imp 5707 8
all 5708
imp 5709 8
imp 5710 562
imp 5711 8
imp 5712 8
imp 61 5713
imp 5714 8
imp 5715 8
all 5716
imp 5717 8
imp 5718 8
all 5719
imp 5720 8
imp 891 5721
all 5722
imp 5723 8
imp 887 5724
imp 5725 8
imp 5726 8
imp 21 5727
imp 5728 8
imp 5729 8
all 5730
imp 5731 8
imp 5732 8
all 5733
imp 5734 8
* 485 2286
s 5736
= 38 5737
imp 5738 8
all 5739
imp 5740 8
* 2 5737
+ 5742 4
= 1187 5743
imp 5744 8
all 5745
imp 5746 8
imp 5747 8
imp 5741 5748
imp 5749 8
imp 5750 506
imp 5751 8
imp 5752 8
imp 1273 5753
imp 5754 8
imp 5755 8
imp 433 5756
imp 5757 8
imp 5758 8
imp 1243 5759
imp 5760 8
imp 5761 8
imp 1178 5762
imp 5763 8
imp 5764 8
all 5765
imp 5766 8
imp 5767 8
all 5768
imp 5769 8
imp 5770 8
all 5771
imp 5772 8
imp 5773 8
all 5774
imp 5775 8
imp 5776 8
all 5777
imp 5778 8
imp 1163 5779
imp 5780 1322
imp 5781 8
imp 5782 562
imp 5783 8
imp 5784 8
imp 61 5785
imp 5786 8
imp 5787 8
all 5788
imp 5789 8
imp 5790 8
all 5791
imp 5792 8
imp 1159 5793
all 5794
imp 5795 8
imp 1155 5796
imp 5797 8
imp 5798 8
imp 21 5799
imp 5800 8
imp 5801 8
all 5802
imp 5803 8
imp 5804 8
all 5805
imp 5806 8
imp 5807 562
imp 5808 8
imp 5809 8
imp 61 5810
imp 5811 8
imp 5812 8
all 5813
imp 5814 8
imp 5815 8
all 5816
imp 5817 8
imp 1139 5818
all 5819
imp 5820 8
imp 1135 5821
imp 5822 8
imp 5823 8
imp 21 5824
imp 5825 8
imp 5826 8
all 5827
imp 5828 8
imp 5829 8
all 5830
imp 5831 8
* 376 1280
s 5833
= 38 5834
imp 5835 8
all 5836
imp 5837 8
* 2 5834
+ 5839 4
= 186 5840
imp 5841 8
all 5842
imp 5843 8
imp 5844 8
imp 5838 5845
imp 5846 8
imp 5847 506
imp 5848 8
imp 5849 8
imp 1550 5850
imp 5851 8
imp 5852 8
imp 433 5853
imp 5854 8
imp 5855 8
imp 1520 5856
imp 5857 8
imp 5858 8
imp 1418 5859
imp 5860 8
imp 5861 8
all 5862
imp 5863 8
imp 5864 8
all 5865
imp 5866 8
imp 5867 8
all 5868
imp 5869 8
imp 5870 8
all 5871
imp 5872 8
imp 5873 8
all 5874
imp 5875 8
imp 1401 5876
imp 5877 1598
imp 5878 8
imp 5879 562
imp 5880 8
imp 5881 8
imp 61 5882
imp 5883 8
imp 5884 8
all 5885
imp 5886 8
imp 5887 8
all 5888
imp 5889 8
imp 1394 5890
all 5891
imp 5892 8
imp 1390 5893
imp 5894 8
imp 5895 8
imp 21 5896
imp 5897 8
imp 5898 8
all 5899
imp 5900 8
imp 5901 8
all 5902
imp 5903 8
imp 5904 1628
imp 5905 8
imp 5906 8
imp 5832 5907
imp 5908 8
imp 5909 8
all 5910
imp 5911 8
imp 5912 8
all 5913
imp 5914 8
imp 5735 5915
all 5916
all 5917
all 5918
all 5919
= 2286 1031
imp 5921 8
all 5922
imp 5923 8
imp 5924 8
imp 1029 5925
imp 5926 8
imp 5927 506
imp 5928 8
imp 5929 8
imp 1023 5930
imp 5931 8
imp 5932 8
imp 433 5933
imp 5934 8
imp 5935 8
imp 993 5936
imp 5937 8
imp 5938 8
imp 926 5939
imp 5940 8
imp 5941 8
all 5942
imp 5943 8
imp 5944 8
all 5945
imp 5946 8
imp 5947 8
all 5948
imp 5949 8
imp 5950 8
all 5951
imp 5952 8
imp 5953 8
all 5954
imp 5955 8
imp 911 5956
imp 5957 1071
imp 5958 8
imp 5959 562
imp 5960 8
imp 5961 8
imp 61 5962
imp 5963 8
imp 5964 8
all 5965
imp 5966 8
imp 5967 8
all 5968
imp 5969 8
imp 907 5970
all 5971
imp 5972 8
imp 903 5973
imp 5974 8
imp 5975 8
imp 21 5976
imp 5977 8
imp 5978 8
all 5979
imp 5980 8
imp 5981 8
all 5982
imp 5983 8
imp 5984 562
imp 5985 8
imp 5986 8
imp 61 5987
imp 5988 8
imp 5989 8
all 5990
imp 5991 8
imp 5992 8
all 5993
imp 5994 8
imp 891 5995
all 5996
imp 5997 8
imp 887 5998
imp 5999 8
imp 6000 8
imp 21 6001
imp 6002 8
imp 6003 8
all 6004
imp 6005 8
imp 6006 8
all 6007
imp 6008 8
= 2927 1282
imp 6010 8
all 6011
imp 6012 8
imp 6013 8
imp 1279 6014
imp 6015 8
imp 6016 506
imp 6017 8
imp 6018 8
imp 1273 6019
imp 6020 8
imp 6021 8
imp 433 6022
imp 6023 8
imp 6024 8
imp 1243 6025
imp 6026 8
imp 6027 8
imp 1178 6028
imp 6029 8
imp 6030 8
all 6031
imp 6032 8
imp 6033 8
all 6034
imp 6035 8
imp 6036 8
all 6037
imp 6038 8
imp 6039 8
all 6040
imp 6041 8
imp 6042 8
all 6043
imp 6044 8
imp 1163 6045
imp 6046 1322
imp 6047 8
imp 6048 562
imp 6049 8
imp 6050 8
imp 61 6051
imp 6052 8
imp 6053 8
all 6054
imp 6055 8
imp 6056 8
all 6057
imp 6058 8
imp 1159 6059
all 6060
imp 6061 8
imp 1155 6062
imp 6063 8
imp 6064 8
imp 21 6065
imp 6066 8
imp 6067 8
all 6068
imp 6069 8
imp 6070 8
all 6071
imp 6072 8
imp 6073 562
imp 6074 8
imp 6075 8
imp 61 6076
imp 6077 8
imp 6078 8
all 6079
imp 6080 8
imp 6081 8
all 6082
imp 6083 8
imp 1139 6084
all 6085
imp 6086 8
imp 1135 6087
imp 6088 8
imp 6089 8
imp 21 6090
imp 6091 8
imp 6092 8
all 6093
imp 6094 8
imp 6095 8
all 6096
imp 6097 8
= 944 1558
imp 6099 8
all 6100
imp 6101 8
imp 6102 8
imp 1556 6103
imp 6104 8
imp 6105 506
imp 6106 8
imp 6107 8
imp 1550 6108
imp 6109 8
imp 6110 8
imp 433 6111
imp 6112 8
imp 6113 8
imp 1520 6114
imp 6115 8
imp 6116 8
imp 1418 6117
imp 6118 8
imp 6119 8
all 6120
imp 6121 8
imp 6122 8
all 6123
imp 6124 8
imp 6125 8
all 6126
imp 6127 8
imp 6128 8
all 6129
imp 6130 8
imp 6131 8
all 6132
imp 6133 8
imp 1401 6134
imp 6135 1598
imp 6136 8
imp 6137 562
imp 6138 8
imp 6139 8
imp 61 6140
imp 6141 8
imp 6142 8
all 6143
imp 6144 8
imp 6145 8
all 6146
imp 6147 8
imp 1394 6148
all 6149
imp 6150 8
imp 1390 6151
imp 6152 8
imp 6153 8
imp 21 6154
imp 6155 8
imp 6156 8
all 6157
imp 6158 8
imp 6159 8
all 6160
imp 6161 8
imp 6162 1628
imp 6163 8
imp 6164 8
imp 6098 6165
imp 6166 8
imp 6167 8
all 6168
imp 6169 8
imp 6170 8
all 6171
imp 6172 8
imp 6009 6173
all 6174
all 6175
all 6176
all 6177
all 6178
mp 1647 3282 3282
spec 1646 289 6180
spec 6179 259 6181
spec 5920 52 6182
spec 5656 45 6183
spec 5259 22 6184
spec 4873 12 6185
spec 4497 4 6186
mp 2670 6187 3282
= 12 4
= 22 12
= 642 95
imp 6191 8
all 6192
imp 6193 8
= 326 1280
imp 6195 8
all 6196
imp 6197 8
= 651 934
imp 6198 6199
= 4138 84
imp 6201 8
all 6202
imp 6203 8
imp 6204 110
imp 6205 8
imp 6200 6206
imp 6207 8
= 4147 84
imp 6209 8
all 6210
imp 6211 8
imp 6212 121
= 332 141
imp 4189 670
imp 6215 8
imp 6216 8
imp 6214 6217
imp 6218 8
imp 6219 8
all 6220
imp 6221 8
imp 6222 8
all 6223
imp 6224 8
imp 6225 8
all 6226
imp 6227 8
imp 6228 8
all 6229
imp 6230 8
imp 6198 6231
imp 6232 8
imp 6213 6233
imp 6234 8
imp 730 4226
all 6236
all 6237
imp 6238 751
imp 6239 8
imp 6240 8
imp 140 6241
imp 6242 8
imp 6243 8
all 6244
imp 6245 8
imp 6246 8
all 6247
imp 6248 8
imp 6249 3104
imp 6250 8
imp 6251 8
imp 725 6252
imp 6253 8
imp 6254 8
imp 6235 6255
imp 6256 8
imp 6257 8
imp 6208 6258
imp 6259 8
imp 6260 8
all 6261
imp 6262 8
imp 6263 8
all 6264
imp 6265 8
imp 6266 8
all 6267
imp 6268 8
imp 6269 8
all 6270
imp 6271 8
imp 6272 8
all 6273
imp 6274 8
imp 6194 6275
imp 6194 8
imp 6277 538
imp 6278 8
imp 6276 6279
imp 6280 8
imp 6281 562
imp 6282 8
imp 6283 8
imp 61 6284
imp 6285 8
imp 6286 8
all 6287
imp 6288 8
imp 6289 8
all 6290
imp 6291 8
imp 3737 6292
all 6293
imp 6294 8
imp 3733 6295
imp 6296 8
imp 6297 8
imp 21 6298
imp 6299 8
imp 6300 8
all 6301
imp 6302 8
imp 6303 8
all 6304
imp 6305 8
imp 6306 562
imp 6307 8
imp 6308 8
imp 61 6309
imp 6310 8
imp 6311 8
all 6312
imp 6313 8
imp 6314 8
all 6315
imp 6316 8
imp 83 6317
all 6318
imp 6319 8
imp 78 6320
imp 6321 8
imp 6322 8
imp 21 6323
imp 6324 8
imp 6325 8
all 6326
imp 6327 8
imp 6328 8
all 6329
imp 6330 8
imp 6331 8
all 6332
= 642 486
imp 6334 8
all 6335
imp 6336 8
= 326 186
imp 6338 8
all 6339
imp 6340 8
= 651 1280
imp 6341 6342
= 4538 84
imp 6344 8
all 6345
imp 6346 8
imp 6347 110
imp 6348 8
imp 6343 6349
imp 6350 8
= 4547 84
imp 6352 8
all 6353
imp 6354 8
imp 6355 121
= 332 936
imp 4589 670
imp 6358 8
imp 6359 8
imp 6357 6360
imp 6361 8
imp 6362 8
all 6363
imp 6364 8
imp 6365 8
all 6366
imp 6367 8
imp 6368 8
all 6369
imp 6370 8
imp 6371 8
all 6372
imp 6373 8
imp 6341 6374
imp 6375 8
imp 6356 6376
imp 6377 8
imp 730 4626
all 6379
all 6380
imp 6381 751
imp 6382 8
imp 6383 8
imp 140 6384
imp 6385 8
imp 6386 8
all 6387
imp 6388 8
imp 6389 8
all 6390
imp 6391 8
* 763 944
s 6393
= 38 6394
imp 6395 8
all 6396
imp 6397 8
* 2 6394
+ 6399 4
= 141 6400
imp 6401 8
all 6402
imp 6403 8
imp 6404 8
imp 6398 6405
imp 6406 8
imp 6407 506
imp 6408 8
imp 6409 8
imp 6392 6410
imp 6411 8
imp 6412 8
imp 725 6413
imp 6414 8
imp 6415 8
imp 6378 6416
imp 6417 8
imp 6418 8
imp 6351 6419
imp 6420 8
imp 6421 8
all 6422
imp 6423 8
imp 6424 8
all 6425
imp 6426 8
imp 6427 8
all 6428
imp 6429 8
imp 6430 8
all 6431
imp 6432 8
imp 6433 8
all 6434
imp 6435 8
imp 6337 6436
imp 6337 8
imp 6438 538
imp 6439 8
imp 6437 6440
imp 6441 8
imp 6442 562
imp 6443 8
imp 6444 8
imp 61 6445
imp 6446 8
imp 6447 8
all 6448
imp 6449 8
imp 6450 8
all 6451
imp 6452 8
imp 4127 6453
all 6454
imp 6455 8
imp 4123 6456
imp 6457 8
imp 6458 8
imp 21 6459
imp 6460 8
imp 6461 8
all 6462
imp 6463 8
imp 6464 8
all 6465
imp 6466 8
imp 6467 562
imp 6468 8
imp 6469 8
imp 61 6470
imp 6471 8
imp 6472 8
all 6473
imp 6474 8
imp 6475 8
all 6476
imp 6477 8
imp 639 6478
all 6479
imp 6480 8
imp 635 6481
imp 6482 8
imp 6483 8
imp 21 6484
imp 6485 8
imp 6486 8
all 6487
imp 6488 8
imp 6489 8
all 6490
imp 6491 8
imp 6492 8
all 6493
imp 6494 8
= 642 215
imp 6496 8
all 6497
imp 6498 8
= 326 944
imp 6500 8
all 6501
imp 6502 8
= 651 186
imp 6503 6504
= 4923 84
imp 6506 8
all 6507
imp 6508 8
imp 6509 110
imp 6510 8
imp 6505 6511
imp 6512 8
= 4932 84
imp 6514 8
all 6515
imp 6516 8
imp 6517 121
= 332 2286
imp 4974 670
imp 6520 8
imp 6521 8
imp 6519 6522
imp 6523 8
imp 6524 8
all 6525
imp 6526 8
imp 6527 8
all 6528
imp 6529 8
imp 6530 8
all 6531
imp 6532 8
imp 6533 8
all 6534
imp 6535 8
imp 6503 6536
imp 6537 8
imp 6518 6538
imp 6539 8
imp 730 5011
all 6541
all 6542
imp 6543 751
imp 6544 8
imp 6545 8
imp 140 6546
imp 6547 8
imp 6548 8
all 6549
imp 6550 8
imp 6551 8
all 6552
imp 6553 8
* 763 141
s 6555
= 38 6556
imp 6557 8
all 6558
imp 6559 8
* 2 6556
+ 6561 4
= 936 6562
imp 6563 8
all 6564
imp 6565 8
imp 6566 8
imp 6560 6567
imp 6568 8
imp 6569 506
imp 6570 8
imp 6571 8
imp 6554 6572
imp 6573 8
imp 6574 8
imp 725 6575
imp 6576 8
imp 6577 8
imp 6540 6578
imp 6579 8
imp 6580 8
imp 6513 6581
imp 6582 8
imp 6583 8
all 6584
imp 6585 8
imp 6586 8
all 6587
imp 6588 8
imp 6589 8
all 6590
imp 6591 8
imp 6592 8
all 6593
imp 6594 8
imp 6595 8
all 6596
imp 6597 8
imp 6499 6598
imp 6499 8
imp 6600 538
imp 6601 8
imp 6599 6602
imp 6603 8
imp 6604 562
imp 6605 8
imp 6606 8
imp 61 6607
imp 6608 8
imp 6609 8
all 6610
imp 6611 8
imp 6612 8
all 6613
imp 6614 8
imp 907 6615
all 6616
imp 6617 8
imp 903 6618
imp 6619 8
imp 6620 8
imp 21 6621
imp 6622 8
imp 6623 8
all 6624
imp 6625 8
imp 6626 8
all 6627
imp 6628 8
imp 6629 562
imp 6630 8
imp 6631 8
imp 61 6632
imp 6633 8
imp 6634 8
all 6635
imp 6636 8
imp 6637 8
all 6638
imp 6639 8
imp 639 6640
all 6641
imp 6642 8
imp 635 6643
imp 6644 8
imp 6645 8
imp 21 6646
imp 6647 8
imp 6648 8
all 6649
imp 6650 8
imp 6651 8
all 6652
imp 6653 8
imp 6654 8
all 6655
imp 6656 8
all 6657
= 642 125
imp 6659 8
all 6660
imp 6661 8
= 326 141
imp 6663 8
all 6664
imp 6665 8
= 651 944
imp 6666 6667
= 5349 84
imp 6669 8
all 6670
imp 6671 8
imp 6672 110
imp 6673 8
imp 6668 6674
imp 6675 8
= 5358 84
imp 6677 8
all 6678
imp 6679 8
imp 6680 121
= 332 1187
imp 5400 670
imp 6683 8
imp 6684 8
imp 6682 6685
imp 6686 8
imp 6687 8
all 6688
imp 6689 8
imp 6690 8
all 6691
imp 6692 8
imp 6693 8
all 6694
imp 6695 8
imp 6696 8
all 6697
imp 6698 8
imp 6666 6699
imp 6700 8
imp 6681 6701
imp 6702 8
* 763 936
s 6704
= 38 6705
imp 6706 8
all 6707
imp 6708 8
* 2 6705
+ 6710 4
= 2286 6711
imp 6712 8
all 6713
imp 6714 8
imp 6715 8
imp 6709 6716
imp 6717 8
imp 6718 506
imp 6719 8
imp 6720 8
imp 1707 6721
imp 6722 8
imp 6723 8
imp 725 6724
imp 6725 8
imp 6726 8
imp 6703 6727
imp 6728 8
imp 6729 8
imp 6676 6730
imp 6731 8
imp 6732 8
all 6733
imp 6734 8
imp 6735 8
all 6736
imp 6737 8
imp 6738 8
all 6739
imp 6740 8
imp 6741 8
all 6742
imp 6743 8
imp 6744 8
all 6745
imp 6746 8
imp 6662 6747
imp 6662 8
imp 6749 538
imp 6750 8
imp 6748 6751
imp 6752 8
imp 6753 562
imp 6754 8
imp 6755 8
imp 61 6756
imp 6757 8
imp 6758 8
all 6759
imp 6760 8
imp 6761 8
all 6762
imp 6763 8
imp 907 6764
all 6765
imp 6766 8
imp 903 6767
imp 6768 8
imp 6769 8
imp 21 6770
imp 6771 8
imp 6772 8
all 6773
imp 6774 8
imp 6775 8
all 6776
imp 6777 8
imp 6778 562
imp 6779 8
imp 6780 8
imp 61 6781
imp 6782 8
imp 6783 8
all 6784
imp 6785 8
imp 6786 8
all 6787
imp 6788 8
imp 639 6789
all 6790
imp 6791 8
imp 635 6792
imp 6793 8
imp 6794 8
imp 21 6795
imp 6796 8
imp 6797 8
all 6798
imp 6799 8
imp 6800 8
all 6801
imp 6802 8
imp 6803 8
all 6804
imp 6805 8
all 6806
all 6807
* 763 2286
s 6809
= 38 6810
imp 6811 8
all 6812
imp 6813 8
* 2 6810
+ 6815 4
= 1187 6816
imp 6817 8
all 6818
imp 6819 8
imp 6820 8
imp 6814 6821
imp 6822 8
imp 6823 506
imp 6824 8
imp 6825 8
imp 1707 6826
imp 6827 8
imp 6828 8
imp 725 6829
imp 6830 8
imp 6831 8
imp 1693 6832
imp 6833 8
imp 6834 8
imp 1666 6835
imp 6836 8
imp 6837 8
all 6838
imp 6839 8
imp 6840 8
all 6841
imp 6842 8
imp 6843 8
all 6844
imp 6845 8
imp 6846 8
all 6847
imp 6848 8
imp 6849 8
all 6850
imp 6851 8
imp 1652 6852
imp 6853 1755
imp 6854 8
imp 6855 562
imp 6856 8
imp 6857 8
imp 61 6858
imp 6859 8
imp 6860 8
all 6861
imp 6862 8
imp 6863 8
all 6864
imp 6865 8
imp 907 6866
all 6867
imp 6868 8
imp 903 6869
imp 6870 8
imp 6871 8
imp 21 6872
imp 6873 8
imp 6874 8
all 6875
imp 6876 8
imp 6877 8
all 6878
imp 6879 8
imp 6880 562
imp 6881 8
imp 6882 8
imp 61 6883
imp 6884 8
imp 6885 8
all 6886
imp 6887 8
imp 6888 8
all 6889
imp 6890 8
imp 639 6891
all 6892
imp 6893 8
imp 635 6894
imp 6895 8
imp 6896 8
imp 21 6897
imp 6898 8
imp 6899 8
all 6900
imp 6901 8
imp 6902 8
all 6903
imp 6904 8
imp 6905 8
all 6906
imp 6907 8
all 6908
all 6909
all 6910
= 2927 1715
imp 6912 8
all 6913
imp 6914 8
imp 6915 8
imp 1713 6916
imp 6917 8
imp 6918 506
imp 6919 8
imp 6920 8
imp 1707 6921
imp 6922 8
imp 6923 8
imp 725 6924
imp 6925 8
imp 6926 8
imp 1693 6927
imp 6928 8
imp 6929 8
imp 1666 6930
imp 6931 8
imp 6932 8
all 6933
imp 6934 8
imp 6935 8
all 6936
imp 6937 8
imp 6938 8
all 6939
imp 6940 8
imp 6941 8
all 6942
imp 6943 8
imp 6944 8
all 6945
imp 6946 8
imp 1652 6947
imp 6948 1755
imp 6949 8
imp 6950 562
imp 6951 8
imp 6952 8
imp 61 6953
imp 6954 8
imp 6955 8
all 6956
imp 6957 8
imp 6958 8
all 6959
imp 6960 8
imp 907 6961
all 6962
imp 6963 8
imp 903 6964
imp 6965 8
imp 6966 8
imp 21 6967
imp 6968 8
imp 6969 8
all 6970
imp 6971 8
imp 6972 8
all 6973
imp 6974 8
imp 6975 562
imp 6976 8
imp 6977 8
imp 61 6978
imp 6979 8
imp 6980 8
all 6981
imp 6982 8
imp 6983 8
all 6984
imp 6985 8
imp 639 6986
all 6987
imp 6988 8
imp 635 6989
imp 6990 8
imp 6991 8
imp 21 6992
imp 6993 8
imp 6994 8
all 6995
imp 6996 8
imp 6997 8
all 6998
imp 6999 8
imp 7000 8
all 7001
imp 7002 8
all 7003
all 7004
all 7005
all 7006
mp 1816 3282 3282
spec 1815 62 7008
spec 7007 84 7009
spec 6911 289 7010
spec 6808 259 7011
spec 6658 45 7012
spec 6495 52 7013
= 45 22
= 52 2
+ 22 12
= 7017 2
+ 2 4
= 2 45
= 224 65
imp 7021 8
all 7022
imp 7023 8
+ 70 45
= 12 7025
imp 7026 8
all 7027
imp 7028 8
imp 7029 8
imp 7024 7030
imp 7031 8
imp 7032 4474
imp 7033 8
imp 7034 8
imp 21 7035
imp 7036 8
imp 7037 8
all 7038
imp 7039 8
imp 7040 8
all 7041
imp 7042 8
+ 260 2
= 7044 65
imp 7045 8
all 7046
imp 7047 8
+ 70 259
= 12 7049
imp 7050 8
all 7051
imp 7052 8
imp 7053 8
imp 7048 7054
imp 7055 8
s 485
* 7057 4
s 7058
= 24 7059
imp 7060 8
all 7061
imp 7062 8
* 2 7059
+ 7064 22
= 12 7065
imp 7066 8
all 7067
imp 7068 8
imp 7069 8
imp 7063 7070
imp 7071 8
= 38 376
imp 7073 8
all 7074
imp 7075 8
imp 7076 6292
all 7077
imp 7078 8
imp 7072 7079
imp 7080 8
imp 7081 8
imp 21 7082
imp 7083 8
imp 7084 8
all 7085
imp 7086 8
imp 7087 8
all 7088
imp 7089 8
imp 7090 562
imp 7091 8
imp 7092 8
imp 61 7093
imp 7094 8
imp 7095 8
all 7096
imp 7097 8
imp 7098 8
all 7099
imp 7100 8
imp 83 7101
all 7102
imp 7103 8
imp 7056 7104
imp 7105 8
imp 7106 8
imp 21 7107
imp 7108 8
imp 7109 8
all 7110
imp 7111 8
imp 7112 8
all 7113
imp 7114 8
+ 1375 2
= 7116 459
imp 7117 8
all 7118
imp 7119 8
+ 464 289
= 12 7121
imp 7122 8
all 7123
imp 7124 8
imp 7125 8
imp 7120 7126
imp 7127 8
s 376
* 7129 4
s 7130
= 24 7131
imp 7132 8
all 7133
imp 7134 8
* 2 7131
+ 7136 22
= 12 7137
imp 7138 8
all 7139
imp 7140 8
imp 7141 8
imp 7135 7142
imp 7143 8
= 38 735
imp 7145 8
all 7146
imp 7147 8
imp 7148 6453
all 7149
imp 7150 8
imp 7144 7151
imp 7152 8
imp 7153 8
imp 21 7154
imp 7155 8
imp 7156 8
all 7157
imp 7158 8
imp 7159 8
all 7160
imp 7161 8
imp 7162 562
imp 7163 8
imp 7164 8
imp 61 7165
imp 7166 8
imp 7167 8
all 7168
imp 7169 8
imp 7170 8
all 7171
imp 7172 8
imp 907 7173
all 7174
imp 7175 8
imp 7128 7176
imp 7177 8
imp 7178 8
imp 21 7179
imp 7180 8
imp 7181 8
all 7182
imp 7183 8
imp 7184 8
all 7185
imp 7186 8
imp 907 6478
all 7188
imp 7189 8
imp 472 7190
imp 7191 8
imp 7192 8
imp 21 7193
imp 7194 8
imp 7195 8
all 7196
imp 7197 8
imp 7198 8
all 7199
imp 7200 8
+ 100 22
s 7202
+ 7203 2
= 7204 734
imp 7205 8
all 7206
imp 7207 8
= 1410 486
imp 7209 8
all 7210
imp 7211 8
+ 123 45
= 7213 95
imp 7212 7214
= 918 726
imp 7216 8
all 7217
imp 7218 8
imp 7219 110
imp 7220 8
imp 7215 7221
imp 7222 8
= 928 726
imp 7224 8
all 7225
imp 7226 8
imp 7227 121
+ 486 22
= 7229 934
= 224 1437
imp 7231 8
all 7232
imp 7233 8
+ 1442 45
= 12 7235
imp 7236 8
all 7237
imp 7238 8
imp 7239 8
imp 7234 7240
imp 7241 8
imp 7242 8
imp 1434 7243
imp 7244 8
imp 7245 8
imp 140 7246
imp 7247 8
imp 7248 8
all 7249
imp 7250 8
imp 7251 8
all 7252
imp 7253 8
imp 7254 295
imp 7255 8
imp 7256 8
imp 972 7257
imp 7258 8
imp 7259 8
imp 7230 7260
imp 7261 8
imp 7262 8
all 7263
imp 7264 8
imp 7265 8
all 7266
imp 7267 8
imp 7268 8
all 7269
imp 7270 8
imp 7271 8
all 7272
imp 7273 8
imp 7212 7274
imp 7275 8
imp 7228 7276
imp 7277 8
* 1419 215
s 7279
= 38 7280
imp 7281 8
all 7282
imp 7283 8
* 2 7280
+ 7285 4
= 125 7286
imp 7287 8
all 7288
imp 7289 8
imp 7290 8
imp 7284 7291
imp 7292 8
imp 7293 506
imp 7294 8
imp 7295 8
imp 1023 7296
imp 7297 8
imp 7298 8
imp 433 7299
imp 7300 8
imp 7301 8
imp 7278 7302
imp 7303 8
imp 7304 8
imp 7223 7305
imp 7306 8
imp 7307 8
all 7308
imp 7309 8
imp 7310 8
all 7311
imp 7312 8
imp 7313 8
all 7314
imp 7315 8
imp 7316 8
all 7317
imp 7318 8
imp 7319 8
all 7320
imp 7321 8
imp 7208 7322
imp 7208 8
imp 7324 538
imp 7325 8
imp 7323 7326
imp 7327 8
imp 7328 562
imp 7329 8
imp 7330 8
imp 61 7331
imp 7332 8
imp 7333 8
all 7334
imp 7335 8
imp 7336 8
all 7337
imp 7338 8
imp 907 7339
all 7340
imp 7341 8
imp 903 7342
imp 7343 8
imp 7344 8
imp 21 7345
imp 7346 8
imp 7347 8
all 7348
imp 7349 8
imp 7350 8
all 7351
imp 7352 8
= 45 1626
imp 7353 7354
imp 7201 7355
imp 7187 7356
+ 763 2
= 7358 343
imp 7359 8
all 7360
imp 7361 8
+ 348 84
= 12 7363
imp 7364 8
all 7365
imp 7366 8
imp 7367 8
imp 7362 7368
imp 7369 8
s 735
* 7371 4
s 7372
= 24 7373
imp 7374 8
all 7375
imp 7376 8
* 2 7373
+ 7378 22
= 12 7379
imp 7380 8
all 7381
imp 7382 8
imp 7383 8
imp 7377 7384
imp 7385 8
= 38 4410
imp 7387 8
all 7388
imp 7389 8
imp 7390 6615
all 7391
imp 7392 8
imp 7386 7393
imp 7394 8
imp 7395 8
imp 21 7396
imp 7397 8
imp 7398 8
all 7399
imp 7400 8
imp 7401 8
all 7402
imp 7403 8
imp 7404 562
imp 7405 8
imp 7406 8
imp 61 7407
imp 7408 8
imp 7409 8
all 7410
imp 7411 8
imp 7412 8
all 7413
imp 7414 8
imp 2259 7415
all 7416
imp 7417 8
imp 7370 7418
imp 7419 8
imp 7420 8
imp 21 7421
imp 7422 8
imp 7423 8
all 7424
imp 7425 8
imp 7426 8
all 7427
imp 7428 8
= 224 343
imp 7430 8
all 7431
imp 7432 8
+ 348 45
= 12 7434
imp 7435 8
all 7436
imp 7437 8
imp 7438 8
imp 7433 7439
imp 7440 8
imp 4527 6615
all 7442
imp 7443 8
imp 4523 7444
imp 7445 8
imp 7446 8
imp 21 7447
imp 7448 8
imp 7449 8
all 7450
imp 7451 8
imp 7452 8
all 7453
imp 7454 8
imp 7455 562
imp 7456 8
imp 7457 8
imp 61 7458
imp 7459 8
imp 7460 8
all 7461
imp 7462 8
imp 7463 8
all 7464
imp 7465 8
imp 2259 7466
all 7467
imp 7468 8
imp 7441 7469
imp 7470 8
imp 7471 8
imp 21 7472
imp 7473 8
imp 7474 8
all 7475
imp 7476 8
imp 7477 8
all 7478
imp 7479 8
+ 93 22
s 7481
+ 7482 2
= 7483 123
imp 7484 8
all 7485
imp 7486 8
= 3876 215
imp 7488 8
all 7489
imp 7490 8
+ 726 45
= 7492 486
imp 7491 7493
= 2270 102
imp 7495 8
all 7496
imp 7497 8
imp 7498 110
imp 7499 8
imp 7494 7500
imp 7501 8
= 2279 102
imp 7503 8
all 7504
imp 7505 8
imp 7506 121
+ 215 22
= 7508 1280
= 224 3902
imp 7510 8
all 7511
imp 7512 8
+ 3907 45
= 12 7514
imp 7515 8
all 7516
imp 7517 8
imp 7518 8
imp 7513 7519
imp 7520 8
imp 7521 8
imp 3899 7522
imp 7523 8
imp 7524 8
imp 140 7525
imp 7526 8
imp 7527 8
all 7528
imp 7529 8
imp 7530 8
all 7531
imp 7532 8
imp 7533 295
imp 7534 8
imp 7535 8
imp 2321 7536
imp 7537 8
imp 7538 8
imp 7509 7539
imp 7540 8
imp 7541 8
all 7542
imp 7543 8
imp 7544 8
all 7545
imp 7546 8
imp 7547 8
all 7548
imp 7549 8
imp 7550 8
all 7551
imp 7552 8
imp 7491 7553
imp 7554 8
imp 7507 7555
imp 7556 8
* 3885 125
s 7558
= 38 7559
imp 7560 8
all 7561
imp 7562 8
* 2 7559
+ 7564 4
= 934 7565
imp 7566 8
all 7567
imp 7568 8
imp 7569 8
imp 7563 7570
imp 7571 8
imp 7572 506
imp 7573 8
imp 7574 8
imp 2372 7575
imp 7576 8
imp 7577 8
imp 433 7578
imp 7579 8
imp 7580 8
imp 7557 7581
imp 7582 8
imp 7583 8
imp 7502 7584
imp 7585 8
imp 7586 8
all 7587
imp 7588 8
imp 7589 8
all 7590
imp 7591 8
imp 7592 8
all 7593
imp 7594 8
imp 7595 8
all 7596
imp 7597 8
imp 7598 8
all 7599
imp 7600 8
imp 7487 7601
imp 7487 8
imp 7603 538
imp 7604 8
imp 7602 7605
imp 7606 8
imp 7607 562
imp 7608 8
imp 7609 8
imp 61 7610
imp 7611 8
imp 7612 8
all 7613
imp 7614 8
imp 7615 8
all 7616
imp 7617 8
imp 2259 7618
all 7619
imp 7620 8
imp 2255 7621
imp 7622 8
imp 7623 8
imp 21 7624
imp 7625 8
imp 7626 8
all 7627
imp 7628 8
imp 7629 8
all 7630
imp 7631 8
= 52 1626
imp 7632 7633
imp 7480 7634
imp 7429 7635
all 7636
= 185 1142
imp 7638 8
all 7639
imp 7640 8
+ 1147 52
= 12 7642
imp 7643 8
all 7644
imp 7645 8
imp 7646 8
imp 7641 7647
imp 7648 8
s 4410
* 7650 4
s 7651
= 24 7652
imp 7653 8
all 7654
imp 7655 8
* 2 7652
+ 7657 22
= 12 7658
imp 7659 8
all 7660
imp 7661 8
imp 7662 8
imp 7656 7663
imp 7664 8
= 38 1419
imp 7666 8
all 7667
imp 7668 8
* 4 1187
s 7670
+ 7671 2
= 7672 166
imp 7673 8
all 7674
imp 7675 8
+ 171 7670
= 45 7677
imp 7678 8
all 7679
imp 7680 8
imp 7681 8
imp 7676 7682
imp 7683 8
imp 160 7684
imp 730 7685
all 7686
all 7687
imp 7688 751
imp 7689 8
imp 7690 8
imp 140 7691
imp 7692 8
imp 7693 8
all 7694
imp 7695 8
imp 7696 8
all 7697
imp 7698 8
imp 7699 6721
imp 7700 8
imp 7701 8
imp 725 7702
imp 7703 8
imp 7704 8
imp 6703 7705
imp 7706 8
imp 7707 8
imp 6676 7708
imp 7709 8
imp 7710 8
all 7711
imp 7712 8
imp 7713 8
all 7714
imp 7715 8
imp 7716 8
all 7717
imp 7718 8
imp 7719 8
all 7720
imp 7721 8
imp 7722 8
all 7723
imp 7724 8
imp 6662 7725
imp 7726 6751
imp 7727 8
imp 7728 562
imp 7729 8
imp 7730 8
imp 61 7731
imp 7732 8
imp 7733 8
all 7734
imp 7735 8
imp 7736 8
all 7737
imp 7738 8
imp 7669 7739
all 7740
imp 7741 8
imp 7665 7742
imp 7743 8
imp 7744 8
imp 21 7745
imp 7746 8
imp 7747 8
all 7748
imp 7749 8
imp 7750 8
all 7751
imp 7752 8
imp 7753 562
imp 7754 8
imp 7755 8
imp 61 7756
imp 7757 8
imp 7758 8
all 7759
imp 7760 8
imp 7761 8
all 7762
imp 7763 8
imp 1159 7764
all 7765
imp 7766 8
imp 7649 7767
imp 7768 8
imp 7769 8
imp 21 7770
imp 7771 8
imp 7772 8
all 7773
imp 7774 8
imp 7775 8
all 7776
imp 7777 8
= 224 1142
imp 7779 8
all 7780
imp 7781 8
+ 1147 45
= 12 7783
imp 7784 8
all 7785
imp 7786 8
imp 7787 8
imp 7782 7788
imp 7789 8
* 4410 4
s 7791
= 24 7792
imp 7793 8
all 7794
imp 7795 8
* 2 7792
+ 7797 22
= 12 7798
imp 7799 8
all 7800
imp 7801 8
imp 7802 8
imp 7796 7803
imp 7804 8
= 38 726
imp 7806 8
all 7807
imp 7808 8
imp 7809 7739
all 7810
imp 7811 8
imp 7805 7812
imp 7813 8
imp 7814 8
imp 21 7815
imp 7816 8
imp 7817 8
all 7818
imp 7819 8
imp 7820 8
all 7821
imp 7822 8
imp 7823 562
imp 7824 8
imp 7825 8
imp 61 7826
imp 7827 8
imp 7828 8
all 7829
imp 7830 8
imp 7831 8
all 7832
imp 7833 8
imp 1159 7834
all 7835
imp 7836 8
imp 7790 7837
imp 7838 8
imp 7839 8
imp 21 7840
imp 7841 8
imp 7842 8
all 7843
imp 7844 8
imp 7845 8
all 7846
imp 7847 8
+ 88 22
s 7849
+ 7850 2
= 7851 726
imp 7852 8
all 7853
imp 7854 8
= 105 125
imp 7856 8
all 7857
imp 7858 8
+ 102 45
= 7860 215
imp 7859 7861
= 1170 95
imp 7863 8
all 7864
imp 7865 8
imp 7866 110
imp 7867 8
imp 7862 7868
imp 7869 8
= 1180 95
imp 7871 8
all 7872
imp 7873 8
imp 7874 121
+ 125 22
= 7876 186
= 224 189
imp 7878 8
all 7879
imp 7880 8
+ 194 45
= 12 7882
imp 7883 8
all 7884
imp 7885 8
imp 7886 8
imp 7881 7887
imp 7888 8
imp 7889 8
imp 183 7890
imp 7891 8
imp 7892 8
imp 140 7893
imp 7894 8
imp 7895 8
all 7896
imp 7897 8
imp 7898 8
all 7899
imp 7900 8
imp 7901 295
imp 7902 8
imp 7903 8
imp 1222 7904
imp 7905 8
imp 7906 8
imp 7877 7907
imp 7908 8
imp 7909 8
all 7910
imp 7911 8
imp 7912 8
all 7913
imp 7914 8
imp 7915 8
all 7916
imp 7917 8
imp 7918 8
all 7919
imp 7920 8
imp 7859 7921
imp 7922 8
imp 7875 7923
imp 7924 8
* 115 934
s 7926
= 38 7927
imp 7928 8
all 7929
imp 7930 8
* 2 7927
+ 7932 4
= 1280 7933
imp 7934 8
all 7935
imp 7936 8
imp 7937 8
imp 7931 7938
imp 7939 8
imp 7940 506
imp 7941 8
imp 7942 8
imp 1273 7943
imp 7944 8
imp 7945 8
imp 433 7946
imp 7947 8
imp 7948 8
imp 7925 7949
imp 7950 8
imp 7951 8
imp 7870 7952
imp 7953 8
imp 7954 8
all 7955
imp 7956 8
imp 7957 8
all 7958
imp 7959 8
imp 7960 8
all 7961
imp 7962 8
imp 7963 8
all 7964
imp 7965 8
imp 7966 8
all 7967
imp 7968 8
imp 7855 7969
imp 7855 8
imp 7971 538
imp 7972 8
imp 7970 7973
imp 7974 8
imp 7975 562
imp 7976 8
imp 7977 8
imp 61 7978
imp 7979 8
imp 7980 8
all 7981
imp 7982 8
imp 7983 8
all 7984
imp 7985 8
imp 1159 7986
all 7987
imp 7988 8
imp 1155 7989
imp 7990 8
imp 7991 8
imp 21 7992
imp 7993 8
imp 7994 8
all 7995
imp 7996 8
imp 7997 8
all 7998
imp 7999 8
imp 8000 1627
imp 7848 8001
imp 7778 8002
all 8003
all 8004
s 1419
* 8006 4
s 8007
= 24 8008
imp 8009 8
all 8010
imp 8011 8
* 2 8008
+ 8013 22
= 12 8014
imp 8015 8
all 8016
imp 8017 8
imp 8018 8
imp 8012 8019
imp 8020 8
= 38 3885
imp 8022 8
all 8023
imp 8024 8
= 642 934
imp 8026 8
all 8027
imp 8028 8
= 326 936
imp 8030 8
all 8031
imp 8032 8
= 651 141
imp 8033 8034
+ 936 2
= 8036 84
imp 8037 8
all 8038
imp 8039 8
imp 8040 110
imp 8041 8
imp 8035 8042
imp 8043 8
+ 1195 2
= 8045 84
imp 8046 8
all 8047
imp 8048 8
imp 8049 121
= 332 2927
v n36
= 44 8052
imp 8053 8
all 8054
imp 8055 8
imp 8056 180
all 8057
all 8058
s 4939
* 8060 4
s 8061
= 185 8062
imp 8063 8
all 8064
imp 8065 8
* 2 8062
+ 8067 52
= 12 8068
imp 8069 8
all 8070
imp 8071 8
imp 8072 8
imp 8066 8073
imp 8074 8
imp 8075 8
imp 8059 8076
imp 8077 8
imp 8078 8
imp 140 8079
imp 8080 8
imp 8081 8
all 8082
imp 8083 8
imp 8084 8
all 8085
imp 8086 8
imp 8087 670
imp 8088 8
imp 8089 8
imp 8051 8090
imp 8091 8
imp 8092 8
all 8093
imp 8094 8
imp 8095 8
all 8096
imp 8097 8
imp 8098 8
all 8099
imp 8100 8
imp 8101 8
all 8102
imp 8103 8
imp 8033 8104
imp 8105 8
imp 8050 8106
imp 8107 8
* 4 2927
s 8109
+ 8110 2
= 8111 166
imp 8112 8
all 8113
imp 8114 8
+ 171 8109
= 45 8116
imp 8117 8
all 8118
imp 8119 8
imp 8120 8
imp 8115 8121
imp 8122 8
imp 160 8123
imp 730 8124
all 8125
all 8126
imp 8127 751
imp 8128 8
imp 8129 8
imp 140 8130
imp 8131 8
imp 8132 8
all 8133
imp 8134 8
imp 8135 8
all 8136
imp 8137 8
imp 8138 6826
imp 8139 8
imp 8140 8
imp 725 8141
imp 8142 8
imp 8143 8
imp 8108 8144
imp 8145 8
imp 8146 8
imp 8044 8147
imp 8148 8
imp 8149 8
all 8150
imp 8151 8
imp 8152 8
all 8153
imp 8154 8
imp 8155 8
all 8156
imp 8157 8
imp 8158 8
all 8159
imp 8160 8
imp 8161 8
all 8162
imp 8163 8
imp 8029 8164
imp 8029 8
imp 8166 538
imp 8167 8
imp 8165 8168
imp 8169 8
imp 8170 562
imp 8171 8
imp 8172 8
imp 61 8173
imp 8174 8
imp 8175 8
all 8176
imp 8177 8
imp 8178 8
all 8179
imp 8180 8
imp 8025 8181
all 8182
imp 8183 8
imp 8021 8184
imp 8185 8
imp 8186 8
imp 21 8187
imp 8188 8
imp 8189 8
all 8190
imp 8191 8
imp 8192 8
all 8193
imp 8194 8
imp 8195 562
imp 8196 8
imp 8197 8
imp 61 8198
imp 8199 8
imp 8200 8
all 8201
imp 8202 8
imp 8203 8
all 8204
imp 8205 8
imp 1139 8206
all 8207
imp 8208 8
imp 1829 8209
imp 8210 8
imp 8211 8
imp 21 8212
imp 8213 8
imp 8214 8
all 8215
imp 8216 8
imp 8217 8
all 8218
imp 8219 8
* 1419 4
s 8221
= 24 8222
imp 8223 8
all 8224
imp 8225 8
* 2 8222
+ 8227 22
= 12 8228
imp 8229 8
all 8230
imp 8231 8
imp 8232 8
imp 8226 8233
imp 8234 8
= 38 102
imp 8236 8
all 8237
imp 8238 8
imp 8239 8181
all 8240
imp 8241 8
imp 8235 8242
imp 8243 8
imp 8244 8
imp 21 8245
imp 8246 8
imp 8247 8
all 8248
imp 8249 8
imp 8250 8
all 8251
imp 8252 8
imp 8253 562
imp 8254 8
imp 8255 8
imp 61 8256
imp 8257 8
imp 8258 8
all 8259
imp 8260 8
imp 8261 8
all 8262
imp 8263 8
imp 1139 8264
all 8265
imp 8266 8
imp 1135 8267
imp 8268 8
imp 8269 8
imp 21 8270
imp 8271 8
imp 8272 8
all 8273
imp 8274 8
imp 8275 8
all 8276
imp 8277 8
+ 734 22
s 8279
+ 8280 2
= 8281 102
imp 8282 8
all 8283
imp 8284 8
= 918 934
imp 8286 8
all 8287
imp 8288 8
+ 95 45
= 8290 125
imp 8289 8291
= 2911 486
imp 8293 8
all 8294
imp 8295 8
imp 8296 110
imp 8297 8
imp 8292 8298
imp 8299 8
= 2920 486
imp 8301 8
all 8302
imp 8303 8
imp 8304 121
+ 934 22
= 8306 944
= 224 947
imp 8308 8
all 8309
imp 8310 8
+ 952 45
= 12 8312
imp 8313 8
all 8314
imp 8315 8
imp 8316 8
imp 8311 8317
imp 8318 8
imp 8319 8
imp 943 8320
imp 8321 8
imp 8322 8
imp 140 8323
imp 8324 8
imp 8325 8
all 8326
imp 8327 8
imp 8328 8
all 8329
imp 8330 8
imp 8331 295
imp 8332 8
imp 8333 8
imp 2962 8334
imp 8335 8
imp 8336 8
imp 8307 8337
imp 8338 8
imp 8339 8
all 8340
imp 8341 8
imp 8342 8
all 8343
imp 8344 8
imp 8345 8
all 8346
imp 8347 8
imp 8348 8
all 8349
imp 8350 8
imp 8289 8351
imp 8352 8
imp 8305 8353
imp 8354 8
* 927 1280
s 8356
= 38 8357
imp 8358 8
all 8359
imp 8360 8
* 2 8357
+ 8362 4
= 186 8363
imp 8364 8
all 8365
imp 8366 8
imp 8367 8
imp 8361 8368
imp 8369 8
imp 8370 506
imp 8371 8
imp 8372 8
imp 3767 8373
imp 8374 8
imp 8375 8
imp 433 8376
imp 8377 8
imp 8378 8
imp 8355 8379
imp 8380 8
imp 8381 8
imp 8300 8382
imp 8383 8
imp 8384 8
all 8385
imp 8386 8
imp 8387 8
all 8388
imp 8389 8
imp 8390 8
all 8391
imp 8392 8
imp 8393 8
all 8394
imp 8395 8
imp 8396 8
all 8397
imp 8398 8
imp 8285 8399
imp 8285 8
imp 8401 538
imp 8402 8
imp 8400 8403
imp 8404 8
imp 8405 562
imp 8406 8
imp 8407 8
imp 61 8408
imp 8409 8
imp 8410 8
all 8411
imp 8412 8
imp 8413 8
all 8414
imp 8415 8
imp 1139 8416
all 8417
imp 8418 8
imp 275 8419
imp 8420 8
imp 8421 8
imp 21 8422
imp 8423 8
imp 8424 8
all 8425
imp 8426 8
imp 8427 8
all 8428
imp 8429 8
imp 8430 1627
imp 8278 8431
imp 8220 8432
all 8433
all 8434
all 8435
= 642 1280
imp 8437 8
all 8438
imp 8439 8
= 326 2286
imp 8441 8
all 8442
imp 8443 8
= 651 936
imp 8444 8445
+ 2286 2
= 8447 84
imp 8448 8
all 8449
imp 8450 8
imp 8451 110
imp 8452 8
imp 8446 8453
imp 8454 8
+ 2935 2
= 8456 84
imp 8457 8
all 8458
imp 8459 8
imp 8460 121
= 332 4154
v n37
= 44 8463
imp 8464 8
all 8465
imp 8466 8
imp 8467 180
all 8468
all 8469
s 5365
* 8471 4
s 8472
= 185 8473
imp 8474 8
all 8475
imp 8476 8
* 2 8473
+ 8478 52
= 12 8479
imp 8480 8
all 8481
imp 8482 8
imp 8483 8
imp 8477 8484
imp 8485 8
imp 8486 8
imp 8470 8487
imp 8488 8
imp 8489 8
imp 140 8490
imp 8491 8
imp 8492 8
all 8493
imp 8494 8
imp 8495 8
all 8496
imp 8497 8
imp 8498 670
imp 8499 8
imp 8500 8
imp 8462 8501
imp 8502 8
imp 8503 8
all 8504
imp 8505 8
imp 8506 8
all 8507
imp 8508 8
imp 8509 8
all 8510
imp 8511 8
imp 8512 8
all 8513
imp 8514 8
imp 8444 8515
imp 8516 8
imp 8461 8517
imp 8518 8
* 4 4154
s 8520
+ 8521 2
= 8522 166
imp 8523 8
all 8524
imp 8525 8
+ 171 8520
= 45 8527
imp 8528 8
all 8529
imp 8530 8
imp 8531 8
imp 8526 8532
imp 8533 8
imp 160 8534
imp 730 8535
all 8536
all 8537
imp 8538 751
imp 8539 8
imp 8540 8
imp 140 8541
imp 8542 8
imp 8543 8
all 8544
imp 8545 8
imp 8546 8
all 8547
imp 8548 8
* 763 1187
s 8550
= 38 8551
imp 8552 8
all 8553
imp 8554 8
* 2 8551
+ 8556 4
= 2927 8557
imp 8558 8
all 8559
imp 8560 8
imp 8561 8
imp 8555 8562
imp 8563 8
imp 8564 506
imp 8565 8
imp 8566 8
imp 8549 8567
imp 8568 8
imp 8569 8
imp 725 8570
imp 8571 8
imp 8572 8
imp 8519 8573
imp 8574 8
imp 8575 8
imp 8455 8576
imp 8577 8
imp 8578 8
all 8579
imp 8580 8
imp 8581 8
all 8582
imp 8583 8
imp 8584 8
all 8585
imp 8586 8
imp 8587 8
all 8588
imp 8589 8
imp 8590 8
all 8591
imp 8592 8
imp 8440 8593
imp 8440 8
imp 8595 538
imp 8596 8
imp 8594 8597
imp 8598 8
imp 8599 562
imp 8600 8
imp 8601 8
imp 61 8602
imp 8603 8
imp 8604 8
all 8605
imp 8606 8
imp 8607 8
all 8608
imp 8609 8
imp 1849 8610
all 8611
imp 8612 8
imp 1845 8613
imp 8614 8
imp 8615 8
imp 21 8616
imp 8617 8
imp 8618 8
all 8619
imp 8620 8
imp 8621 8
all 8622
imp 8623 8
imp 8624 562
imp 8625 8
imp 8626 8
imp 61 8627
imp 8628 8
imp 8629 8
all 8630
imp 8631 8
imp 8632 8
all 8633
imp 8634 8
imp 1139 8635
all 8636
imp 8637 8
imp 1829 8638
imp 8639 8
imp 8640 8
imp 21 8641
imp 8642 8
imp 8643 8
all 8644
imp 8645 8
imp 8646 8
all 8647
imp 8648 8
imp 1159 8610
all 8650
imp 8651 8
imp 1155 8652
imp 8653 8
imp 8654 8
imp 21 8655
imp 8656 8
imp 8657 8
all 8658
imp 8659 8
imp 8660 8
all 8661
imp 8662 8
imp 8663 562
imp 8664 8
imp 8665 8
imp 61 8666
imp 8667 8
imp 8668 8
all 8669
imp 8670 8
imp 8671 8
all 8672
imp 8673 8
imp 1139 8674
all 8675
imp 8676 8
imp 1135 8677
imp 8678 8
imp 8679 8
imp 21 8680
imp 8681 8
imp 8682 8
all 8683
imp 8684 8
imp 8685 8
all 8686
imp 8687 8
= 2050 95
imp 8689 8
all 8690
imp 8691 8
= 2055 1280
imp 8693 8
all 8694
imp 8695 8
= 2060 934
imp 8696 8697
= 4138 734
imp 8699 8
all 8700
imp 8701 8
imp 8702 110
imp 8703 8
imp 8698 8704
imp 8705 8
= 4147 734
imp 8707 8
all 8708
imp 8709 8
imp 8710 121
= 2076 141
imp 4189 2115
imp 8713 8
imp 8714 8
imp 8712 8715
imp 8716 8
imp 8717 8
all 8718
imp 8719 8
imp 8720 8
all 8721
imp 8722 8
imp 8723 8
all 8724
imp 8725 8
imp 8726 8
all 8727
imp 8728 8
imp 8696 8729
imp 8730 8
imp 8711 8731
imp 8732 8
* 735 186
s 8734
= 38 8735
imp 8736 8
all 8737
imp 8738 8
* 2 8735
+ 8740 4
= 944 8741
imp 8742 8
all 8743
imp 8744 8
imp 8745 8
imp 8739 8746
imp 8747 8
imp 8748 506
imp 8749 8
imp 8750 8
imp 4240 8751
imp 8752 8
imp 8753 8
imp 433 8754
imp 8755 8
imp 8756 8
imp 8733 8757
imp 8758 8
imp 8759 8
imp 8706 8760
imp 8761 8
imp 8762 8
all 8763
imp 8764 8
imp 8765 8
all 8766
imp 8767 8
imp 8768 8
all 8769
imp 8770 8
imp 8771 8
all 8772
imp 8773 8
imp 8774 8
all 8775
imp 8776 8
imp 8692 8777
imp 8692 8
imp 8779 538
imp 8780 8
imp 8778 8781
imp 8782 8
imp 8783 562
imp 8784 8
imp 8785 8
imp 61 8786
imp 8787 8
imp 8788 8
all 8789
imp 8790 8
imp 8791 8
all 8792
imp 8793 8
imp 1139 8794
all 8795
imp 8796 8
imp 275 8797
imp 8798 8
imp 8799 8
imp 21 8800
imp 8801 8
imp 8802 8
all 8803
imp 8804 8
imp 8805 8
all 8806
imp 8807 8
imp 8808 1627
imp 8688 8809
imp 8649 8810
all 8811
all 8812
all 8813
all 8814
= 642 186
imp 8816 8
all 8817
imp 8818 8
= 326 1187
imp 8820 8
all 8821
imp 8822 8
= 651 2286
imp 8823 8824
+ 1187 2
= 8826 84
imp 8827 8
all 8828
imp 8829 8
imp 8830 110
imp 8831 8
imp 8825 8832
imp 8833 8
+ 4162 2
= 8835 84
imp 8836 8
all 8837
imp 8838 8
imp 8839 121
= 332 4554
v n38
= 44 8842
imp 8843 8
all 8844
imp 8845 8
imp 8846 180
all 8847
all 8848
s 8052
* 8850 4
s 8851
= 185 8852
imp 8853 8
all 8854
imp 8855 8
* 2 8852
+ 8857 52
= 12 8858
imp 8859 8
all 8860
imp 8861 8
imp 8862 8
imp 8856 8863
imp 8864 8
imp 8865 8
imp 8849 8866
imp 8867 8
imp 8868 8
imp 140 8869
imp 8870 8
imp 8871 8
all 8872
imp 8873 8
imp 8874 8
all 8875
imp 8876 8
imp 8877 670
imp 8878 8
imp 8879 8
imp 8841 8880
imp 8881 8
imp 8882 8
all 8883
imp 8884 8
imp 8885 8
all 8886
imp 8887 8
imp 8888 8
all 8889
imp 8890 8
imp 8891 8
all 8892
imp 8893 8
imp 8823 8894
imp 8895 8
imp 8840 8896
imp 8897 8
* 763 2927
s 8899
= 38 8900
imp 8901 8
all 8902
imp 8903 8
* 2 8900
+ 8905 4
= 4154 8906
imp 8907 8
all 8908
imp 8909 8
imp 8910 8
imp 8904 8911
imp 8912 8
imp 8913 506
imp 8914 8
imp 8915 8
imp 1908 8916
imp 8917 8
imp 8918 8
imp 725 8919
imp 8920 8
imp 8921 8
imp 8898 8922
imp 8923 8
imp 8924 8
imp 8834 8925
imp 8926 8
imp 8927 8
all 8928
imp 8929 8
imp 8930 8
all 8931
imp 8932 8
imp 8933 8
all 8934
imp 8935 8
imp 8936 8
all 8937
imp 8938 8
imp 8939 8
all 8940
imp 8941 8
imp 8819 8942
imp 8819 8
imp 8944 538
imp 8945 8
imp 8943 8946
imp 8947 8
imp 8948 562
imp 8949 8
imp 8950 8
imp 61 8951
imp 8952 8
imp 8953 8
all 8954
imp 8955 8
imp 8956 8
all 8957
imp 8958 8
imp 1849 8959
all 8960
imp 8961 8
imp 1845 8962
imp 8963 8
imp 8964 8
imp 21 8965
imp 8966 8
imp 8967 8
all 8968
imp 8969 8
imp 8970 8
all 8971
imp 8972 8
imp 8973 562
imp 8974 8
imp 8975 8
imp 61 8976
imp 8977 8
imp 8978 8
all 8979
imp 8980 8
imp 8981 8
all 8982
imp 8983 8
imp 1139 8984
all 8985
imp 8986 8
imp 1829 8987
imp 8988 8
imp 8989 8
imp 21 8990
imp 8991 8
imp 8992 8
all 8993
imp 8994 8
imp 8995 8
all 8996
imp 8997 8
imp 1159 8959
all 8999
imp 9000 8
imp 1155 9001
imp 9002 8
imp 9003 8
imp 21 9004
imp 9005 8
imp 9006 8
all 9007
imp 9008 8
imp 9009 8
all 9010
imp 9011 8
imp 9012 562
imp 9013 8
imp 9014 8
imp 61 9015
imp 9016 8
imp 9017 8
all 9018
imp 9019 8
imp 9020 8
all 9021
imp 9022 8
imp 1139 9023
all 9024
imp 9025 8
imp 1135 9026
imp 9027 8
imp 9028 8
imp 21 9029
imp 9030 8
imp 9031 8
all 9032
imp 9033 8
imp 9034 8
all 9035
imp 9036 8
= 2050 486
imp 9038 8
all 9039
imp 9040 8
= 2055 186
imp 9042 8
all 9043
imp 9044 8
= 2060 1280
imp 9045 9046
= 4538 734
imp 9048 8
all 9049
imp 9050 8
imp 9051 110
imp 9052 8
imp 9047 9053
imp 9054 8
= 4547 734
imp 9056 8
all 9057
imp 9058 8
imp 9059 121
= 2076 936
imp 4589 2115
imp 9062 8
imp 9063 8
imp 9061 9064
imp 9065 8
imp 9066 8
all 9067
imp 9068 8
imp 9069 8
all 9070
imp 9071 8
imp 9072 8
all 9073
imp 9074 8
imp 9075 8
all 9076
imp 9077 8
imp 9045 9078
imp 9079 8
imp 9060 9080
imp 9081 8
* 735 944
s 9083
= 38 9084
imp 9085 8
all 9086
imp 9087 8
* 2 9084
+ 9089 4
= 141 9090
imp 9091 8
all 9092
imp 9093 8
imp 9094 8
imp 9088 9095
imp 9096 8
imp 9097 506
imp 9098 8
imp 9099 8
imp 1550 9100
imp 9101 8
imp 9102 8
imp 433 9103
imp 9104 8
imp 9105 8
imp 9082 9106
imp 9107 8
imp 9108 8
imp 9055 9109
imp 9110 8
imp 9111 8
all 9112
imp 9113 8
imp 9114 8
all 9115
imp 9116 8
imp 9117 8
all 9118
imp 9119 8
imp 9120 8
all 9121
imp 9122 8
imp 9123 8
all 9124
imp 9125 8
imp 9041 9126
imp 9041 8
imp 9128 538
imp 9129 8
imp 9127 9130
imp 9131 8
imp 9132 562
imp 9133 8
imp 9134 8
imp 61 9135
imp 9136 8
imp 9137 8
all 9138
imp 9139 8
imp 9140 8
all 9141
imp 9142 8
imp 1139 9143
all 9144
imp 9145 8
imp 275 9146
imp 9147 8
imp 9148 8
imp 21 9149
imp 9150 8
imp 9151 8
all 9152
imp 9153 8
imp 9154 8
all 9155
imp 9156 8
imp 9157 1627
imp 9037 9158
imp 8998 9159
all 9160
all 9161
all 9162
all 9163
all 9164
* 763 4154
s 9166
= 38 9167
imp 9168 8
all 9169
imp 9170 8
* 2 9167
+ 9172 4
= 4554 9173
imp 9174 8
all 9175
imp 9176 8
imp 9177 8
imp 9171 9178
imp 9179 8
imp 9180 506
imp 9181 8
imp 9182 8
imp 1908 9183
imp 9184 8
imp 9185 8
imp 725 9186
imp 9187 8
imp 9188 8
imp 1894 9189
imp 9190 8
imp 9191 8
imp 1867 9192
imp 9193 8
imp 9194 8
all 9195
imp 9196 8
imp 9197 8
all 9198
imp 9199 8
imp 9200 8
all 9201
imp 9202 8
imp 9203 8
all 9204
imp 9205 8
imp 9206 8
all 9207
imp 9208 8
imp 1853 9209
imp 9210 1956
imp 9211 8
imp 9212 562
imp 9213 8
imp 9214 8
imp 61 9215
imp 9216 8
imp 9217 8
all 9218
imp 9219 8
imp 9220 8
all 9221
imp 9222 8
imp 1849 9223
all 9224
imp 9225 8
imp 1845 9226
imp 9227 8
imp 9228 8
imp 21 9229
imp 9230 8
imp 9231 8
all 9232
imp 9233 8
imp 9234 8
all 9235
imp 9236 8
imp 9237 562
imp 9238 8
imp 9239 8
imp 61 9240
imp 9241 8
imp 9242 8
all 9243
imp 9244 8
imp 9245 8
all 9246
imp 9247 8
imp 1139 9248
all 9249
imp 9250 8
imp 1829 9251
imp 9252 8
imp 9253 8
imp 21 9254
imp 9255 8
imp 9256 8
all 9257
imp 9258 8
imp 9259 8
all 9260
imp 9261 8
imp 1159 9223
all 9263
imp 9264 8
imp 1155 9265
imp 9266 8
imp 9267 8
imp 21 9268
imp 9269 8
imp 9270 8
all 9271
imp 9272 8
imp 9273 8
all 9274
imp 9275 8
imp 9276 562
imp 9277 8
imp 9278 8
imp 61 9279
imp 9280 8
imp 9281 8
all 9282
imp 9283 8
imp 9284 8
all 9285
imp 9286 8
imp 1139 9287
all 9288
imp 9289 8
imp 1135 9290
imp 9291 8
imp 9292 8
imp 21 9293
imp 9294 8
imp 9295 8
all 9296
imp 9297 8
imp 9298 8
all 9299
imp 9300 8
* 735 141
s 9302
= 38 9303
imp 9304 8
all 9305
imp 9306 8
* 2 9303
+ 9308 4
= 936 9309
imp 9310 8
all 9311
imp 9312 8
imp 9313 8
imp 9307 9314
imp 9315 8
imp 9316 506
imp 9317 8
imp 9318 8
imp 1550 9319
imp 9320 8
imp 9321 8
imp 433 9322
imp 9323 8
imp 9324 8
imp 2136 9325
imp 9326 8
imp 9327 8
imp 2070 9328
imp 9329 8
imp 9330 8
all 9331
imp 9332 8
imp 9333 8
all 9334
imp 9335 8
imp 9336 8
all 9337
imp 9338 8
imp 9339 8
all 9340
imp 9341 8
imp 9342 8
all 9343
imp 9344 8
imp 2054 9345
imp 9346 2184
imp 9347 8
imp 9348 562
imp 9349 8
imp 9350 8
imp 61 9351
imp 9352 8
imp 9353 8
all 9354
imp 9355 8
imp 9356 8
all 9357
imp 9358 8
imp 1139 9359
all 9360
imp 9361 8
imp 275 9362
imp 9363 8
imp 9364 8
imp 21 9365
imp 9366 8
imp 9367 8
all 9368
imp 9369 8
imp 9370 8
all 9371
imp 9372 8
imp 9373 1627
imp 9301 9374
imp 9262 9375
all 9376
all 9377
all 9378
all 9379
all 9380
all 9381
= 4939 1916
imp 9383 8
all 9384
imp 9385 8
imp 9386 8
imp 1914 9387
imp 9388 8
imp 9389 506
imp 9390 8
imp 9391 8
imp 1908 9392
imp 9393 8
imp 9394 8
imp 725 9395
imp 9396 8
imp 9397 8
imp 1894 9398
imp 9399 8
imp 9400 8
imp 1867 9401
imp 9402 8
imp 9403 8
all 9404
imp 9405 8
imp 9406 8
all 9407
imp 9408 8
imp 9409 8
all 9410
imp 9411 8
imp 9412 8
all 9413
imp 9414 8
imp 9415 8
all 9416
imp 9417 8
imp 1853 9418
imp 9419 1956
imp 9420 8
imp 9421 562
imp 9422 8
imp 9423 8
imp 61 9424
imp 9425 8
imp 9426 8
all 9427
imp 9428 8
imp 9429 8
all 9430
imp 9431 8
imp 1849 9432
all 9433
imp 9434 8
imp 1845 9435
imp 9436 8
imp 9437 8
imp 21 9438
imp 9439 8
imp 9440 8
all 9441
imp 9442 8
imp 9443 8
all 9444
imp 9445 8
imp 9446 562
imp 9447 8
imp 9448 8
imp 61 9449
imp 9450 8
imp 9451 8
all 9452
imp 9453 8
imp 9454 8
all 9455
imp 9456 8
imp 1139 9457
all 9458
imp 9459 8
imp 1829 9460
imp 9461 8
imp 9462 8
imp 21 9463
imp 9464 8
imp 9465 8
all 9466
imp 9467 8
imp 9468 8
all 9469
imp 9470 8
imp 1159 9432
all 9472
imp 9473 8
imp 1155 9474
imp 9475 8
imp 9476 8
imp 21 9477
imp 9478 8
imp 9479 8
all 9480
imp 9481 8
imp 9482 8
all 9483
imp 9484 8
imp 9485 562
imp 9486 8
imp 9487 8
imp 61 9488
imp 9489 8
imp 9490 8
all 9491
imp 9492 8
imp 9493 8
all 9494
imp 9495 8
imp 1139 9496
all 9497
imp 9498 8
imp 1135 9499
imp 9500 8
imp 9501 8
imp 21 9502
imp 9503 8
imp 9504 8
all 9505
imp 9506 8
imp 9507 8
all 9508
imp 9509 8
= 2286 2144
imp 9511 8
all 9512
imp 9513 8
imp 9514 8
imp 2142 9515
imp 9516 8
imp 9517 506
imp 9518 8
imp 9519 8
imp 1550 9520
imp 9521 8
imp 9522 8
imp 433 9523
imp 9524 8
imp 9525 8
imp 2136 9526
imp 9527 8
imp 9528 8
imp 2070 9529
imp 9530 8
imp 9531 8
all 9532
imp 9533 8
imp 9534 8
all 9535
imp 9536 8
imp 9537 8
all 9538
imp 9539 8
imp 9540 8
all 9541
imp 9542 8
imp 9543 8
all 9544
imp 9545 8
imp 2054 9546
imp 9547 2184
imp 9548 8
imp 9549 562
imp 9550 8
imp 9551 8
imp 61 9552
imp 9553 8
imp 9554 8
all 9555
imp 9556 8
imp 9557 8
all 9558
imp 9559 8
imp 1139 9560
all 9561
imp 9562 8
imp 275 9563
imp 9564 8
imp 9565 8
imp 21 9566
imp 9567 8
imp 9568 8
all 9569
imp 9570 8
imp 9571 8
all 9572
imp 9573 8
imp 9574 1627
imp 9510 9575
imp 9471 9576
all 9577
all 9578
all 9579
all 9580
all 9581
all 9582
all 9583
mp 2223 3282 3282
spec 2222 79 9585
spec 9584 62 9586
spec 9382 84 9587
spec 9165 289 9588
spec 8815 52 9589
spec 8436 259 9590
spec 8005 22 9591
spec 7637 2 9592
spec 7357 4 9593
mp 7115 9594 3282
mp 6331 9595 3282
mp 7043 9596 3282
refl 22
law 9598
subst 7020 22 7019 9597 9599
+ 2 12
+ 4 12
= 9601 9602
= 2 22
= 185 3848
imp 9605 8
all 9606
imp 9607 8
+ 3853 52
= 12 9609
imp 9610 8
all 9611
imp 9612 8
imp 9613 8
imp 9608 9614
imp 9615 8
imp 9616 4311
imp 9617 8
imp 9618 8
imp 21 9619
imp 9620 8
imp 9621 8
all 9622
imp 9623 8
imp 9624 8
all 9625
imp 9626 8
imp 83 4726
all 9628
imp 9629 8
imp 7056 9630
imp 9631 8
imp 9632 8
imp 21 9633
imp 9634 8
imp 9635 8
all 9636
imp 9637 8
imp 9638 8
all 9639
imp 9640 8
imp 903 7190
imp 9642 8
imp 9643 8
imp 21 9644
imp 9645 8
imp 9646 8
all 9647
imp 9648 8
imp 9649 8
all 9650
imp 9651 8
= 22 2
imp 9652 9653
imp 9641 9654
imp 7809 5086
all 9656
imp 9657 8
imp 7805 9658
imp 9659 8
imp 9660 8
imp 21 9661
imp 9662 8
imp 9663 8
all 9664
imp 9665 8
imp 9666 8
all 9667
imp 9668 8
imp 9669 562
imp 9670 8
imp 9671 8
imp 61 9672
imp 9673 8
imp 9674 8
all 9675
imp 9676 8
imp 9677 8
all 9678
imp 9679 8
imp 907 9680
all 9681
imp 9682 8
imp 472 9683
imp 9684 8
imp 9685 8
imp 21 9686
imp 9687 8
imp 9688 8
all 9689
imp 9690 8
imp 9691 8
all 9692
imp 9693 8
imp 2255 7469
imp 9695 8
imp 9696 8
imp 21 9697
imp 9698 8
imp 9699 8
all 9700
imp 9701 8
imp 9702 8
all 9703
imp 9704 8
imp 9705 2632
imp 9694 9706
all 9707
spec 9708 12 3282
spec 9655 2 9709
mp 9627 9710 3282
mp 6331 9711 3282
refl 12
law 9713
subst 9604 12 2 9712 9714
refl 7019
law 9716
subst 9603 2 12 9715 9717
subst 7018 7019 22 9600 9718
subst 7016 543 22 9719 3282
mp 7015 3282 9720
intro 9721
gen 9722
mp 6333 7014 9723
intro 9724
dne 9725
intro 9726
mp 4054 3282 3282
intro 9728
intro 9729
mp 4056 3282 9730
intro 9731
dne 9732
mp 4054 9727 9733
intro 9734
mp 4053 3282 3282
intro 9736
intro 9737
mp 4056 3282 9738
intro 9739
dne 9740
mp 4053 9735 9741
intro 9742
mp 4057 3282 3282
intro 9744
intro 9745
mp 4059 3282 9746
intro 9747
dne 9748
mp 4057 9743 9749
intro 9750
mp 3846 3282 3282
intro 9752
intro 9753
mp 4059 3282 9754
intro 9755
dne 9756
mp 3846 9751 9757
intro 9758
mp 4060 9759 3282
mp 6190 3282 9760
intro 9761
gen 9762
mp 4062 3282 9763
intro 9764
dne 9765
mp 6189 3282 9766
intro 9767
gen 9768
mp 4065 6188 9769
intro 9770
dne 9771
intro 9772
intro 9773
gen 9774
gen 9775
intro 9776
gen 9777
mp 2735 3706 9778
gen 9779
gen 9780
gen 9781
gen 9782
gen 9783
intro 9784
intro 9785
intro 9786
intro 9787
intro 9788
intro 9789
intro 3282
mp 2224 9790 9791
intro 9792
mp 1817 9793 9791
intro 9794
mp 1648 9795 9791
intro 9796
mp 871 9797 9791
intro 9798
mp 620 9799 9791"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
