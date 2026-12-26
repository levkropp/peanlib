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
+ 48 0
s 71
+ 72 7
v n11
= 73 74
imp 75 13
all 76
imp 77 13
v n14
+ 79 7
v n16
= 80 81
imp 82 13
all 83
imp 84 13
v n13
+ 86 26
v n15
= 87 88
imp 85 89
+ 81 7
= 91 79
imp 92 13
all 93
imp 94 13
= 26 5
imp 95 96
imp 97 13
imp 90 98
imp 99 13
s 81
+ 101 7
= 102 79
imp 103 13
all 104
imp 105 13
= 0 5
imp 106 107
v n17
+ 109 0
v n19
= 110 111
s 6
+ 113 7
= 114 11
imp 115 13
all 116
imp 117 13
+ 17 6
= 1 119
imp 120 13
all 121
imp 122 13
imp 123 13
imp 118 124
imp 125 13
v n24
= 54 127
imp 128 13
all 129
imp 130 13
* 53 0
s 132
= 47 133
imp 134 13
all 135
imp 136 13
* 7 133
+ 138 9
= 26 139
imp 140 13
all 141
imp 142 13
imp 143 13
imp 137 144
imp 145 13
* 53 9
s 147
+ 148 7
s 53
* 150 0
s 151
= 149 152
imp 153 13
all 154
imp 155 13
* 7 152
+ 157 147
= 26 158
imp 159 13
all 160
imp 161 13
imp 162 13
imp 156 163
imp 164 13
imp 146 165
imp 131 166
all 167
all 168
s 3
+ 170 7
v n22
s 172
* 173 9
s 174
= 171 175
imp 176 13
all 177
imp 178 13
* 7 175
+ 180 3
= 1 181
imp 182 13
all 183
imp 184 13
imp 185 13
imp 179 186
imp 187 13
imp 188 13
imp 169 189
imp 190 13
imp 191 13
imp 126 192
imp 193 13
imp 194 13
all 195
imp 196 13
imp 197 13
all 198
imp 199 13
= 54 172
imp 201 13
all 202
imp 203 13
imp 204 166
all 205
all 206
v n20
s 208
* 209 9
s 210
= 28 211
imp 212 13
all 213
imp 214 13
* 7 211
+ 216 26
= 1 217
imp 218 13
all 219
imp 220 13
imp 221 13
imp 215 222
imp 223 13
imp 224 13
imp 207 225
imp 226 13
imp 227 13
imp 126 228
imp 229 13
imp 230 13
all 231
imp 232 13
imp 233 13
all 234
imp 235 13
= 54 29
imp 237 13
all 238
imp 239 13
imp 240 166
all 241
all 242
+ 55 7
v n6
s 245
* 246 9
s 247
= 244 248
imp 249 13
all 250
imp 251 13
* 7 248
+ 253 0
= 1 254
imp 255 13
all 256
imp 257 13
imp 258 13
imp 252 259
imp 260 13
imp 261 13
imp 243 262
imp 263 13
imp 264 13
imp 126 265
imp 266 13
imp 267 13
all 268
imp 269 13
imp 270 13
all 271
imp 272 13
* 9 7
v n7
* 274 275
= 276 1
imp 277 13
imp 273 278
imp 279 13
imp 280 13
imp 236 281
imp 282 13
imp 283 13
imp 200 284
imp 285 13
imp 286 13
imp 112 287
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
imp 298 13
all 299
imp 300 13
imp 85 301
imp 302 13
imp 108 303
imp 304 13
= 171 29
imp 306 13
all 307
imp 308 13
= 1 5
imp 309 310
+ 29 7
= 312 3
imp 313 13
all 314
imp 315 13
+ 74 0
= 317 29
= 54 86
imp 319 13
all 320
imp 321 13
imp 322 166
all 323
all 324
s 74
* 326 9
s 327
= 171 328
imp 329 13
all 330
imp 331 13
* 7 328
+ 333 3
= 1 334
imp 335 13
all 336
imp 337 13
imp 338 13
imp 332 339
imp 340 13
imp 341 13
imp 325 342
imp 343 13
imp 344 13
imp 126 345
imp 346 13
imp 347 13
all 348
imp 349 13
imp 350 13
all 351
imp 352 13
= 54 81
imp 354 13
all 355
imp 356 13
imp 357 166
all 358
all 359
s 79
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
imp 360 377
imp 378 13
imp 379 13
imp 126 380
imp 381 13
imp 382 13
all 383
imp 384 13
imp 385 13
all 386
imp 387 13
* 274 245
= 389 1
imp 390 13
imp 273 391
imp 392 13
imp 393 13
imp 388 394
imp 395 13
imp 396 13
imp 353 397
imp 398 13
imp 399 13
imp 318 400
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
imp 316 414
imp 415 13
imp 311 416
imp 417 13
v n12
= 54 419
imp 420 13
all 421
imp 422 13
* 9 111
s 424
+ 425 7
= 426 152
imp 427 13
all 428
imp 429 13
+ 157 424
= 26 431
imp 432 13
all 433
imp 434 13
imp 435 13
imp 430 436
imp 437 13
imp 146 438
imp 423 439
all 440
all 441
v n10
s 443
* 444 9
s 445
= 28 446
imp 447 13
all 448
imp 449 13
* 7 446
+ 451 26
= 1 452
imp 453 13
all 454
imp 455 13
imp 456 13
imp 450 457
imp 458 13
imp 459 13
imp 442 460
imp 461 13
imp 462 13
imp 126 463
imp 464 13
imp 465 13
all 466
imp 467 13
imp 468 13
all 469
imp 470 13
* 361 109
s 472
= 47 473
imp 474 13
all 475
imp 476 13
v n18
* 7 473
+ 479 9
= 478 480
imp 481 13
all 482
imp 483 13
imp 484 13
imp 477 485
imp 486 13
* 0 1
* 488 9
* 489 7
= 3 490
imp 491 13
imp 487 492
imp 493 13
imp 494 13
imp 471 495
imp 496 13
imp 497 13
imp 418 498
imp 499 13
imp 500 13
imp 305 501
imp 502 13
imp 503 13
imp 100 504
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
imp 518 13
all 519
imp 520 13
imp 78 521
imp 78 13
= 7 5
imp 523 524
imp 525 13
imp 522 526
imp 527 13
+ 1 9
s 529
+ 530 7
s 55
* 532 26
s 533
= 531 534
imp 535 13
all 536
imp 537 13
* 7 534
+ 539 529
= 3 540
imp 541 13
all 542
imp 543 13
imp 544 13
imp 538 545
imp 546 13
imp 547 13
imp 528 548
imp 549 13
imp 550 13
imp 70 551
imp 552 13
imp 553 13
all 554
imp 555 13
imp 556 13
all 557
imp 558 13
imp 52 559
all 560
imp 561 13
imp 45 562
imp 563 13
imp 564 13
imp 25 565
imp 566 13
imp 567 13
all 568
imp 569 13
imp 570 13
all 571
imp 572 13
* 170 9
s 574
= 244 575
imp 576 13
all 577
imp 578 13
* 7 575
+ 580 0
= 1 581
imp 582 13
all 583
imp 584 13
imp 585 13
imp 579 586
imp 587 13
= 47 245
imp 589 13
all 590
imp 591 13
imp 592 559
all 593
imp 594 13
imp 588 595
imp 596 13
imp 597 13
imp 25 598
imp 599 13
imp 600 13
all 601
imp 602 13
imp 603 13
all 604
imp 605 13
= 9 7
imp 606 607
imp 573 608
imp 4 609
all 610
all 611
all 612
all 613
all 614
all 615
all 616
all 617"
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
+ 389 112
s 390
+ 391 1
v n9
= 392 393
imp 394 89
all 395
imp 396 89
v n12
+ 398 1
v n14
= 399 400
imp 401 89
all 402
imp 403 89
v n11
+ 405 127
v n13
= 406 407
imp 404 408
+ 400 1
= 410 398
imp 411 89
all 412
imp 413 89
= 127 0
imp 414 415
imp 416 89
imp 409 417
imp 418 89
s 400
+ 420 1
= 421 398
imp 422 89
all 423
imp 424 89
= 112 0
imp 425 426
v n15
+ 428 112
v n17
= 429 430
s 51
+ 432 1
= 433 358
imp 434 89
all 435
imp 436 89
+ 363 51
= 17 438
imp 439 89
all 440
imp 441 89
imp 442 89
imp 437 443
imp 444 89
v n22
= 169 446
imp 447 89
all 448
imp 449 89
* 168 5
s 451
+ 452 1
s 168
* 454 112
s 455
= 453 456
imp 457 89
all 458
imp 459 89
* 1 456
+ 461 451
= 127 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
imp 307 469
imp 450 470
all 471
all 472
+ 241 1
v n20
s 475
* 476 5
s 477
= 474 478
imp 479 89
all 480
imp 481 89
* 1 478
+ 483 240
= 17 484
imp 485 89
all 486
imp 487 89
imp 488 89
imp 482 489
imp 490 89
imp 491 89
imp 473 492
imp 493 89
imp 494 89
imp 445 495
imp 496 89
imp 497 89
all 498
imp 499 89
imp 500 89
all 501
imp 502 89
= 169 475
imp 504 89
all 505
imp 506 89
imp 507 470
all 508
all 509
v n18
s 511
* 512 5
s 513
= 239 514
imp 515 89
all 516
imp 517 89
* 1 514
+ 519 127
= 17 520
imp 521 89
all 522
imp 523 89
imp 524 89
imp 518 525
imp 526 89
imp 527 89
imp 510 528
imp 529 89
imp 530 89
imp 445 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
v n8
= 169 540
imp 541 89
all 542
imp 543 89
imp 544 470
all 545
all 546
v n6
s 548
* 549 5
s 550
= 372 551
imp 552 89
all 553
imp 554 89
* 1 551
+ 556 112
= 17 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 555 562
imp 563 89
imp 564 89
imp 547 565
imp 566 89
imp 567 89
imp 445 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
* 59 389
= 577 17
imp 578 89
imp 576 579
imp 580 89
imp 581 89
imp 539 582
imp 583 89
imp 584 89
imp 503 585
imp 586 89
imp 587 89
imp 431 588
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
imp 599 89
all 600
imp 601 89
imp 404 602
imp 603 89
imp 427 604
imp 605 89
= 474 540
imp 607 89
all 608
imp 609 89
= 17 0
imp 610 611
+ 540 1
= 613 240
imp 614 89
all 615
imp 616 89
+ 405 112
= 618 540
= 169 407
imp 620 89
all 621
imp 622 89
imp 623 470
all 624
all 625
s 405
* 627 5
s 628
= 474 629
imp 630 89
all 631
imp 632 89
* 1 629
+ 634 240
= 17 635
imp 636 89
all 637
imp 638 89
imp 639 89
imp 633 640
imp 641 89
imp 642 89
imp 626 643
imp 644 89
imp 645 89
imp 445 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 651 89
all 652
imp 653 89
v n16
= 169 655
imp 656 89
all 657
imp 658 89
imp 659 470
all 660
all 661
* 420 5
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
imp 662 678
imp 679 89
imp 680 89
imp 445 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 686 89
all 687
imp 688 89
* 59 548
= 690 17
imp 691 89
imp 576 692
imp 693 89
imp 694 89
imp 689 695
imp 696 89
imp 697 89
imp 654 698
imp 699 89
imp 700 89
imp 619 701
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
imp 617 715
imp 716 89
imp 612 717
imp 718 89
= 169 398
imp 720 89
all 721
imp 722 89
* 5 430
s 724
+ 725 1
= 726 456
imp 727 89
all 728
imp 729 89
+ 461 724
= 127 731
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 737 89
imp 307 738
imp 723 739
all 740
all 741
v n10
s 743
* 744 5
s 745
= 239 746
imp 747 89
all 748
imp 749 89
* 1 746
+ 751 127
= 17 752
imp 753 89
all 754
imp 755 89
imp 756 89
imp 750 757
imp 758 89
imp 759 89
imp 742 760
imp 761 89
imp 762 89
imp 445 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 768 89
all 769
imp 770 89
s 398
* 772 428
s 773
= 7 774
imp 775 89
all 776
imp 777 89
* 1 774
+ 779 5
= 655 780
imp 781 89
all 782
imp 783 89
imp 784 89
imp 778 785
imp 786 89
* 112 17
* 788 5
* 789 1
= 240 790
imp 791 89
imp 787 792
imp 793 89
imp 794 89
imp 771 795
imp 796 89
imp 797 89
imp 719 798
imp 799 89
imp 800 89
imp 606 801
imp 802 89
imp 803 89
imp 419 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 397 821
imp 397 89
imp 823 191
imp 824 89
imp 822 825
imp 826 89
s 18
+ 828 1
s 261
* 830 127
s 831
= 829 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 18
= 240 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
imp 845 89
imp 827 846
imp 847 89
imp 848 89
imp 336 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 388 857
all 858
imp 859 89
imp 384 860
imp 861 89
imp 862 89
imp 371 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 871 191
all 872
all 873
all 874
all 875
all 876
all 877
s 238
* 879 5
s 880
= 372 881
imp 882 89
all 883
imp 884 89
* 1 881
+ 886 112
= 17 887
imp 888 89
all 889
imp 890 89
imp 891 89
imp 885 892
imp 893 89
= 7 241
imp 895 89
all 896
imp 897 89
+ 540 112
s 899
+ 900 1
= 901 743
imp 902 89
all 903
imp 904 89
+ 407 1
= 906 428
imp 907 89
all 908
imp 909 89
+ 398 127
= 911 400
imp 910 912
+ 428 1
= 914 407
imp 915 89
all 916
imp 917 89
imp 918 415
imp 919 89
imp 913 920
imp 921 89
s 428
+ 923 1
= 924 407
imp 925 89
all 926
imp 927 89
imp 928 426
+ 655 112
= 930 511
v n23
= 169 932
imp 933 89
all 934
imp 935 89
imp 936 470
all 937
all 938
v n21
s 940
* 941 5
s 942
= 474 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 240
= 17 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
imp 956 89
imp 939 957
imp 958 89
imp 959 89
imp 445 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
= 169 940
imp 969 89
all 970
imp 971 89
imp 972 470
all 973
all 974
v n19
s 976
* 977 5
s 978
= 239 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 127
= 17 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
imp 992 89
imp 975 993
imp 994 89
imp 995 89
imp 445 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 582
imp 1005 89
imp 1006 89
imp 968 1007
imp 1008 89
imp 1009 89
imp 931 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 910 1024
imp 1025 89
imp 929 1026
imp 1027 89
* 5 511
s 1029
+ 1030 1
= 1031 456
imp 1032 89
all 1033
imp 1034 89
+ 461 1029
= 127 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1035 1041
imp 1042 89
imp 307 1043
imp 723 1044
all 1045
all 1046
imp 1047 760
imp 1048 89
imp 1049 89
imp 445 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
s 407
* 1059 655
s 1060
= 7 1061
imp 1062 89
all 1063
imp 1064 89
* 1 1061
+ 1066 5
= 430 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1065 1072
imp 1073 89
imp 1074 792
imp 1075 89
imp 1076 89
imp 1058 1077
imp 1078 89
imp 1079 89
imp 719 1080
imp 1081 89
imp 1082 89
imp 1028 1083
imp 1084 89
imp 1085 89
imp 922 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 905 1103
imp 905 89
imp 1105 191
imp 1106 89
imp 1104 1107
imp 1108 89
imp 1109 846
imp 1110 89
imp 1111 89
imp 336 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 898 1120
all 1121
imp 1122 89
imp 894 1123
imp 1124 89
imp 1125 89
imp 371 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 239 551
imp 1135 89
all 1136
imp 1137 89
+ 556 127
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
= 7 389
imp 1147 89
all 1148
imp 1149 89
+ 743 112
s 1151
+ 1152 1
= 1153 398
imp 1154 89
all 1155
imp 1156 89
= 914 430
imp 1158 89
all 1159
imp 1160 89
+ 400 127
= 1162 655
imp 1161 1163
+ 430 1
= 1165 428
imp 1166 89
all 1167
imp 1168 89
imp 1169 415
imp 1170 89
imp 1164 1171
imp 1172 89
s 430
+ 1174 1
= 1175 428
imp 1176 89
all 1177
imp 1178 89
imp 1179 426
+ 511 112
= 1181 475
v n25
= 169 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 470
all 1188
all 1189
s 932
* 1191 5
s 1192
= 474 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 240
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1190 1207
imp 1208 89
imp 1209 89
imp 445 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
= 239 943
imp 1219 89
all 1220
imp 1221 89
+ 948 127
= 17 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1222 1228
imp 1229 89
imp 1230 89
imp 939 1231
imp 1232 89
imp 1233 89
imp 445 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 582
imp 1243 89
imp 1244 89
imp 1218 1245
imp 1246 89
imp 1247 89
imp 1182 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1161 1262
imp 1263 89
imp 1180 1264
imp 1265 89
* 5 475
s 1267
+ 1268 1
= 1269 456
imp 1270 89
all 1271
imp 1272 89
+ 461 1267
= 127 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1273 1279
imp 1280 89
imp 307 1281
imp 723 1282
all 1283
all 1284
imp 1285 760
imp 1286 89
imp 1287 89
imp 445 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
* 923 511
s 1297
= 7 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 5
= 976 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 792
imp 1312 89
imp 1313 89
imp 1296 1314
imp 1315 89
imp 1316 89
imp 719 1317
imp 1318 89
imp 1319 89
imp 1266 1320
imp 1321 89
imp 1322 89
imp 1173 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1157 1340
imp 1157 89
imp 1342 191
imp 1343 89
imp 1341 1344
imp 1345 89
imp 1346 846
imp 1347 89
imp 1348 89
imp 336 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1150 1357
all 1358
imp 1359 89
imp 1146 1360
imp 1361 89
imp 1362 89
imp 371 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
+ 240 127
s 1372
+ 1373 1
= 1374 389
imp 1375 89
all 1376
imp 1377 89
+ 743 1
= 1379 398
imp 1380 89
all 1381
imp 1382 89
+ 393 127
= 1384 405
imp 1383 1385
= 399 743
imp 1387 89
all 1388
imp 1389 89
imp 1390 415
imp 1391 89
imp 1386 1392
imp 1393 89
+ 772 1
= 1395 743
imp 1396 89
all 1397
imp 1398 89
imp 1399 426
+ 407 112
= 1401 428
= 474 514
imp 1403 89
all 1404
imp 1405 89
+ 519 240
= 17 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1406 1412
imp 1413 89
imp 1414 89
imp 510 1415
imp 1416 89
imp 1417 89
imp 445 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
= 169 511
imp 1427 89
all 1428
imp 1429 89
imp 1430 470
all 1431
all 1432
s 655
* 1434 5
s 1435
= 239 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 127
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1449 89
imp 1433 1450
imp 1451 89
imp 1452 89
imp 445 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 582
imp 1462 89
imp 1463 89
imp 1426 1464
imp 1465 89
imp 1466 89
imp 1402 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1383 1481
imp 1482 89
imp 1400 1483
imp 1484 89
= 474 393
imp 1486 89
all 1487
imp 1488 89
imp 1489 611
+ 393 1
= 1491 240
imp 1492 89
all 1493
imp 1494 89
+ 398 112
= 1496 540
= 169 430
imp 1498 89
all 1499
imp 1500 89
imp 1501 470
all 1502
all 1503
* 923 5
s 1505
= 239 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 127
= 17 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
imp 1519 89
imp 1504 1520
imp 1521 89
imp 1522 89
imp 445 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 695
imp 1532 89
imp 1533 89
imp 654 1534
imp 1535 89
imp 1536 89
imp 1497 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1495 1551
imp 1552 89
imp 1490 1553
imp 1554 89
* 5 428
s 1556
+ 1557 1
= 1558 456
imp 1559 89
all 1560
imp 1561 89
+ 461 1556
= 127 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1562 1568
imp 1569 89
imp 307 1570
imp 623 1571
all 1572
all 1573
= 239 629
imp 1575 89
all 1576
imp 1577 89
+ 634 127
= 17 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1585 89
imp 1586 89
imp 1574 1587
imp 1588 89
imp 1589 89
imp 445 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
* 744 407
s 1599
= 7 1600
imp 1601 89
all 1602
imp 1603 89
* 1 1600
+ 1605 5
= 400 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1604 1611
imp 1612 89
imp 1613 792
imp 1614 89
imp 1615 89
imp 1598 1616
imp 1617 89
imp 1618 89
imp 1555 1619
imp 1620 89
imp 1621 89
imp 1485 1622
imp 1623 89
imp 1624 89
imp 1394 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1378 1642
imp 1378 89
imp 1644 191
imp 1645 89
imp 1643 1646
imp 1647 89
= 17 8
imp 1649 89
imp 1648 1650
imp 1651 89
imp 1652 89
imp 1371 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1134 1661
all 1662
all 1663
all 1664
all 1665
all 1666
all 1667
all 1668
imp 186 89
imp 1670 204
all 1671
all 1672
= 169 0
imp 1674 89
all 1675
imp 1676 89
imp 1677 470
all 1678
all 1679
imp 445 89
imp 1680 1681
imp 1682 89
imp 1683 89
imp 445 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
= 356 6
imp 1693 89
all 1694
imp 1695 89
all 1696
= 356 17
imp 1698 89
all 1699
imp 1700 89
= 356 5
imp 1702 89
all 1703
imp 1704 89
= 356 69
imp 1706 89
all 1707
imp 1708 89
imp 1705 1709
imp 1701 1710
all 1711
all 1712
* 112 1
= 1714 17
imp 1715 89
all 1716
imp 1717 89
= 1714 69
imp 1719 89
all 1720
imp 1721 89
imp 1718 1722
all 1723
all 1724
all 1725
imp 173 108
all 1727
all 1728
= 25 69
imp 1730 89
all 1731
imp 1732 89
imp 1705 1733
all 1734
all 1735
= 8 112
imp 1737 89
all 1738
imp 1739 89
= 59 17
imp 1741 89
all 1742
imp 1743 89
imp 1740 1744
imp 1705 1745
all 1746
imp 121 89
imp 1747 1748
imp 1749 89
imp 1750 89
imp 1705 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
all 1756
all 1757
= 279 17
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 278 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
all 1768
all 1769
imp 316 307
all 1771
all 1772
all 1773
all 1774
imp 307 89
all 1776
imp 1777 89
all 1778
all 1779
all 1780
imp 1705 197
all 1782
* 5 5
* 5 1784
s 1785
= 58 1786
imp 1787 89
all 1788
imp 1789 89
imp 1705 1790
all 1791
* 788 59
* 148 70
= 1793 1794
all 1795
all 1796
all 1797
all 1798
= 356 127
imp 1800 89
all 1801
imp 1802 89
= 8 127
imp 1804 89
all 1805
imp 1806 89
= 59 240
imp 1808 89
all 1809
imp 1810 89
imp 1807 1811
imp 1705 1812
all 1813
= 25 112
imp 1815 89
all 1816
imp 1817 89
* 168 240
s 1819
* 1820 5
* 261 240
s 1822
* 1823 1
s 1824
= 1821 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 234 1832
imp 1818 1833
imp 1814 1834
imp 1803 1835
all 1836
all 1837
all 1838
all 1839
s 70
* 5 1841
+ 1842 1
* 17 1843
s 1844
s 69
* 1846 1841
= 1845 1847
all 1848
all 1849
all 1850
= 59 112
imp 1852 89
all 1853
imp 1854 89
imp 204 1855
imp 1705 1856
all 1857
= 7 112
imp 1859 89
all 1860
imp 1861 89
* 6 127
s 1863
* 1864 1
* 323 17
s 1866
= 1865 1867
imp 1868 89
all 1869
imp 1870 89
imp 1862 1871
all 1872
imp 1873 89
all 1874
imp 1875 89
imp 1858 1876
imp 1701 1877
all 1878
all 1879
s 266
+ 788 5
* 1881 1882
+ 17 1883
* 1 1882
+ 1885 17
* 1886 261
+ 1887 5
= 1884 1888
all 1889
all 1890
all 1891
all 1892
* 323 1
= 1894 5
imp 1895 89
all 1896
imp 1897 89
+ 240 5
= 1899 329
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 327 1904
imp 1905 89
imp 1898 1906
imp 336 1907
all 1908
all 1909
all 1910
all 1911
all 1912
= 356 112
imp 1914 89
all 1915
imp 1916 89
= 59 127
imp 1918 89
all 1919
imp 1920 89
imp 1740 1921
imp 1705 1922
all 1923
= 5 329
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 327 1929
imp 1930 89
= 169 240
imp 1932 89
all 1933
imp 1934 89
* 168 548
s 1936
= 7 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 5
= 389 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
= 112 1943
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1941 1955
imp 1956 89
imp 1950 1957
imp 1935 1958
all 1959
all 1960
imp 1961 89
imp 1931 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1740 1967
imp 1924 1968
imp 1917 1969
all 1970
all 1971
all 1972
all 1973
imp 307 1807
all 1975
all 1976
all 1977
all 1978
= 128 5
imp 1980 89
all 1981
imp 1982 89
* 168 127
s 1984
= 7 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 5
= 112 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
imp 1950 1998
imp 1935 1999
all 2000
all 2001
imp 2002 89
all 2003
imp 2004 89
imp 1983 2005
imp 1747 2006
imp 1705 2007
all 2008
all 2009
all 2010
all 2011
s 246
= 372 2013
imp 2014 89
all 2015
imp 2016 89
* 1 2013
+ 2018 112
= 17 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2017 2024
imp 2025 89
= 169 548
imp 2027 89
all 2028
imp 2029 89
* 168 389
s 2031
= 7 2032
imp 2033 89
all 2034
imp 2035 89
* 1 2032
+ 2037 5
= 540 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2036 2043
imp 2044 89
imp 2045 307
imp 2030 2046
all 2047
all 2048
imp 2049 89
imp 2026 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
all 2058
all 2059
all 2060
all 2061
* 168 540
s 2063
= 7 2064
imp 2065 89
all 2066
imp 2067 89
* 1 2064
+ 2069 5
= 393 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2068 2075
imp 2076 89
imp 2077 1950
imp 1935 2078
all 2079
all 2080
= 169 112
imp 2082 89
all 2083
imp 2084 89
= 240 1991
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 1989 2090
imp 2091 89
imp 2092 1950
imp 2085 2093
imp 2081 2094
all 2095
all 2096
all 2097
all 2098
all 2099
all 2100
all 2101
imp 2030 470
all 2103
all 2104
imp 2026 89
imp 2105 2106
imp 2107 89
imp 2108 89
imp 445 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
= 169 549
imp 2118 89
all 2119
imp 2120 89
imp 2121 470
all 2122
all 2123
* 238 112
s 2125
+ 2126 1
= 2127 881
imp 2128 89
all 2129
imp 2130 89
+ 886 2125
= 17 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 2139 89
imp 2124 2140
imp 2141 89
imp 2142 89
imp 445 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2117 2151
all 2152
all 2153
imp 2117 89
all 2155
imp 2156 89
all 2157
imp 384 89
imp 1680 2159
imp 2160 89
imp 2161 89
imp 445 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
= 1 51
imp 2170 2171
all 2172
imp 894 89
imp 2124 2174
imp 2175 89
imp 2176 89
imp 445 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
= 169 389
imp 2186 89
all 2187
imp 2188 89
imp 2189 470
all 2190
all 2191
* 241 5
s 2193
= 372 2194
imp 2195 89
all 2196
imp 2197 89
* 1 2194
+ 2199 112
= 17 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2198 2205
imp 2206 89
imp 2207 89
imp 2192 2208
imp 2209 89
imp 2210 89
imp 445 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
* 168 1
= 5 2220
imp 2221 89
imp 2219 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2185 2227
all 2228
all 2229
imp 2117 1705
all 2231
all 2232
= 239 2194
imp 2234 89
all 2235
imp 2236 89
+ 2199 127
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2237 2243
imp 2244 89
imp 2245 89
imp 2192 2246
imp 2247 89
imp 2248 89
imp 445 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2219 104
imp 2257 2258
all 2259
all 2260
all 2261
s 389
+ 2263 1
= 2264 548
imp 2265 89
all 2266
imp 2267 89
imp 2268 415
+ 548 1
= 2270 389
imp 2271 89
all 2272
imp 2273 89
+ 393 112
= 2275 743
= 169 428
imp 2277 89
all 2278
imp 2279 89
imp 2280 470
all 2281
all 2282
* 1059 5
s 2284
= 474 2285
imp 2286 89
all 2287
imp 2288 89
* 1 2285
+ 2290 240
= 17 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2289 2296
imp 2297 89
imp 2298 89
imp 2283 2299
imp 2300 89
imp 2301 89
imp 445 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
= 169 400
imp 2311 89
all 2312
imp 2313 89
imp 2314 470
all 2315
all 2316
* 772 5
s 2318
= 239 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 127
= 17 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
imp 2332 89
imp 2317 2333
imp 2334 89
imp 2335 89
imp 445 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
* 59 540
= 2345 17
imp 2346 89
imp 576 2347
imp 2348 89
imp 2349 89
imp 2344 2350
imp 2351 89
imp 2352 89
imp 2310 2353
imp 2354 89
imp 2355 89
imp 2276 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2274 2370
imp 2371 89
imp 2269 2372
imp 2373 89
+ 240 112
= 2375 548
= 169 405
imp 2377 89
all 2378
imp 2379 89
imp 2380 470
all 2381
all 2382
s 393
* 2384 5
s 2385
= 474 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 240
= 17 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
imp 2399 89
imp 2383 2400
imp 2401 89
imp 2402 89
imp 445 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
= 169 743
imp 2412 89
all 2413
imp 2414 89
imp 2415 470
all 2416
all 2417
s 540
* 2419 5
s 2420
= 239 2421
imp 2422 89
all 2423
imp 2424 89
* 1 2421
+ 2426 127
= 17 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2425 2432
imp 2433 89
imp 2434 89
imp 2418 2435
imp 2436 89
imp 2437 89
imp 445 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
* 59 127
= 2447 17
imp 576 2448
imp 2446 2449
imp 2411 2450
imp 2376 2451
imp 2374 2452
all 2453
all 2454
all 2455
all 2456
all 2457
all 2458
all 2459
= 372 17
imp 2461 89
all 2462
imp 2463 89
imp 2464 191
imp 2448 89
imp 576 2466
imp 2467 89
imp 2468 89
imp 2446 2469
imp 2470 89
imp 2471 89
imp 2411 2472
imp 2473 89
imp 2474 89
imp 2376 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 1818 2489
imp 2490 89
imp 2465 2491
imp 2492 89
imp 2493 191
imp 2464 2494
all 2495
all 2496
all 2497
= 239 112
imp 2499 89
all 2500
imp 2501 89
= 5 0
imp 2502 2503
= 113 127
imp 2505 89
all 2506
imp 2507 89
+ 548 112
= 2509 389
imp 723 470
all 2511
all 2512
= 474 746
imp 2514 89
all 2515
imp 2516 89
+ 751 240
= 17 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2517 2523
imp 2524 89
imp 2525 89
imp 2513 2526
imp 2527 89
imp 2528 89
imp 445 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
= 239 2386
imp 2538 89
all 2539
imp 2540 89
+ 2391 127
= 17 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2541 2547
imp 2548 89
imp 2549 89
imp 2383 2550
imp 2551 89
imp 2552 89
imp 445 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
* 59 240
= 2562 17
imp 2563 89
imp 576 2564
imp 2565 89
imp 2566 89
imp 2561 2567
imp 2568 89
imp 2569 89
imp 2537 2570
imp 2571 89
imp 2572 89
imp 2510 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2508 2587
imp 2588 89
imp 2504 2589
imp 2590 89
imp 2502 191
imp 2561 2469
imp 2593 89
imp 2594 89
imp 2537 2595
imp 2596 89
imp 2597 89
imp 2510 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2508 2612
imp 2613 89
imp 2592 2614
imp 2615 89
imp 2616 104
imp 2591 2617
all 2618
all 2619
all 2620
all 2621
= 18 112
imp 2508 2623
imp 132 2503
imp 2625 89
imp 2624 2626
imp 2627 89
imp 2508 1815
imp 132 191
imp 2630 89
imp 2629 2631
imp 2632 89
imp 2633 104
imp 2628 2634
all 2635
all 2636
all 2637
all 2638
* 5 548
s 2640
+ 2641 1
= 2642 456
imp 2643 89
all 2644
imp 2645 89
+ 461 2640
= 127 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2646 2652
imp 2653 89
imp 307 2654
imp 1677 2655
all 2656
all 2657
imp 2658 2159
imp 2659 89
imp 2660 89
imp 445 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 2171
all 2670
all 2671
* 5 389
s 2673
+ 2674 1
= 2675 456
imp 2676 89
all 2677
imp 2678 89
+ 461 2673
= 127 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2679 2685
imp 2686 89
imp 307 2687
imp 2121 2688
all 2689
all 2690
imp 2691 2174
imp 2692 89
imp 2693 89
imp 445 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
* 5 540
s 2703
+ 2704 1
= 2705 456
imp 2706 89
all 2707
imp 2708 89
+ 461 2703
= 127 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2709 2715
imp 2716 89
imp 307 2717
imp 2189 2718
all 2719
all 2720
imp 2721 2208
imp 2722 89
imp 2723 89
imp 445 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
* 1 112
= 5 2733
imp 2734 89
imp 2732 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2702 2740
all 2741
all 2742
all 2743
imp 2721 2246
imp 2745 89
imp 2746 89
imp 445 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2732 104
imp 2755 2756
all 2757
all 2758
all 2759
all 2760
+ 127 112
s 2762
+ 2763 1
= 2764 548
imp 2765 89
all 2766
imp 2767 89
= 1491 405
imp 2769 89
all 2770
imp 2771 89
+ 540 127
= 2773 743
imp 2772 2774
+ 405 1
= 2776 393
imp 2777 89
all 2778
imp 2779 89
imp 2780 415
imp 2781 89
imp 2775 2782
imp 2783 89
+ 627 1
= 2785 393
imp 2786 89
all 2787
imp 2788 89
imp 2789 426
= 1496 400
= 169 976
imp 2792 89
all 2793
imp 2794 89
imp 2795 470
all 2796
all 2797
* 1174 5
s 2799
= 474 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 240
= 17 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
imp 2813 89
imp 2798 2814
imp 2815 89
imp 2816 89
imp 445 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 1531 582
imp 2826 89
imp 2827 89
imp 2825 2828
imp 2829 89
imp 2830 89
imp 2791 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2772 2845
imp 2846 89
imp 2790 2847
imp 2848 89
* 5 400
s 2850
+ 2851 1
= 2852 456
imp 2853 89
all 2854
imp 2855 89
+ 461 2850
= 127 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2856 2862
imp 2863 89
imp 307 2864
imp 723 2865
all 2866
all 2867
imp 2868 760
imp 2869 89
imp 2870 89
imp 445 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
* 2384 398
s 2880
= 7 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 5
= 407 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
= 548 790
imp 2895 89
imp 2894 2896
imp 2897 89
imp 2898 89
imp 2879 2899
imp 2900 89
imp 2901 89
imp 719 2902
imp 2903 89
imp 2904 89
imp 2849 2905
imp 2906 89
imp 2907 89
imp 2784 2908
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
imp 2922 89
all 2923
imp 2924 89
imp 2768 2925
imp 2768 89
imp 2927 2503
imp 2928 89
imp 2926 2929
imp 2930 89
imp 2894 792
imp 2932 89
imp 2933 89
imp 2879 2934
imp 2935 89
imp 2936 89
imp 719 2937
imp 2938 89
imp 2939 89
imp 2849 2940
imp 2941 89
imp 2942 89
imp 2784 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2768 2960
imp 2927 191
imp 2962 89
imp 2961 2963
imp 2964 89
imp 2965 104
imp 2931 2966
all 2967
all 2968
all 2969
all 2970
all 2971
all 2972
all 2973
all 2974
= 7 548
imp 2976 89
all 2977
imp 2978 89
s 2275
+ 2980 1
= 2981 405
imp 2982 89
all 2983
imp 2984 89
= 410 655
imp 2986 89
all 2987
imp 2988 89
+ 407 127
= 2990 428
imp 2989 2991
+ 655 1
= 2993 400
imp 2994 89
all 2995
imp 2996 89
imp 2997 415
imp 2998 89
imp 2992 2999
imp 3000 89
+ 1434 1
= 3002 400
imp 3003 89
all 3004
imp 3005 89
imp 3006 426
+ 430 112
= 3008 976
v n24
= 169 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 470
all 3015
all 3016
s 446
* 3018 5
s 3019
= 474 3020
imp 3021 89
all 3022
imp 3023 89
* 1 3020
+ 3025 240
= 17 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3024 3031
imp 3032 89
imp 3033 89
imp 3017 3034
imp 3035 89
imp 3036 89
imp 445 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
= 239 478
imp 3046 89
all 3047
imp 3048 89
+ 483 127
= 17 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3049 3055
imp 3056 89
imp 3057 89
imp 473 3058
imp 3059 89
imp 3060 89
imp 445 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 582
imp 3070 89
imp 3071 89
imp 3045 3072
imp 3073 89
imp 3074 89
imp 3009 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 2989 3089
imp 3090 89
imp 3007 3091
imp 3092 89
* 5 976
s 3094
+ 3095 1
= 3096 456
imp 3097 89
all 3098
imp 3099 89
+ 461 3094
= 127 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3100 3106
imp 3107 89
imp 307 3108
imp 723 3109
all 3110
all 3111
imp 3112 760
imp 3113 89
imp 3114 89
imp 445 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
* 420 430
s 3124
= 7 3125
imp 3126 89
all 3127
imp 3128 89
* 1 3125
+ 3130 5
= 511 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3129 3136
imp 3137 89
imp 3138 792
imp 3139 89
imp 3140 89
imp 3123 3141
imp 3142 89
imp 3143 89
imp 719 3144
imp 3145 89
imp 3146 89
imp 3093 3147
imp 3148 89
imp 3149 89
imp 3001 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 2985 3167
imp 2985 89
imp 3169 191
imp 3170 89
imp 3168 3171
imp 3172 89
imp 3173 846
imp 3174 89
imp 3175 89
imp 336 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 2979 3184
all 3185
imp 3186 89
imp 2245 3187
imp 3188 89
imp 3189 89
imp 371 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 2207 3187
imp 3199 89
imp 3200 89
imp 371 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 104
imp 3198 3210
all 3211
all 3212
all 3213
all 3214
all 3215
all 3216
all 3217
all 3218
+ 112 17
+ 127 3220
s 3221
+ 3222 1
= 3223 548
imp 3224 89
all 3225
imp 3226 89
+ 540 389
= 474 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 611
+ 3228 1
= 3234 240
imp 3235 89
all 3236
imp 3237 89
+ 405 743
+ 3239 112
= 3240 540
+ 655 428
= 169 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 470
all 3247
all 3248
+ 400 407
s 3250
* 3251 5
s 3252
= 239 3253
imp 3254 89
all 3255
imp 3256 89
* 1 3253
+ 3258 127
= 17 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3257 3264
imp 3265 89
imp 3266 89
imp 3249 3267
imp 3268 89
imp 3269 89
imp 445 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 695
imp 3279 89
imp 3280 89
imp 654 3281
imp 3282 89
imp 3283 89
imp 3241 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3238 3298
imp 3299 89
imp 3233 3300
imp 3301 89
+ 398 405
= 169 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 2865
all 3308
all 3309
+ 743 393
s 3311
* 3312 5
s 3313
= 239 3314
imp 3315 89
all 3316
imp 3317 89
* 1 3314
+ 3319 127
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3318 3325
imp 3326 89
imp 3327 89
imp 3310 3328
imp 3329 89
imp 3330 89
imp 445 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 2934
imp 3340 89
imp 3341 89
imp 3302 3342
imp 3343 89
imp 3344 89
imp 2849 3345
imp 3346 89
imp 3347 89
imp 2784 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3227 3365
imp 3227 89
imp 3367 191
imp 3368 89
imp 3366 3369
imp 3370 89
imp 3371 191
all 3372
all 3373
+ 548 240
s 3375
* 3376 5
s 3377
= 239 3378
imp 3379 89
all 3380
imp 3381 89
* 1 3378
+ 3383 127
= 17 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3382 3389
imp 3390 89
+ 389 548
= 7 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 1357
all 3397
imp 3398 89
imp 3391 3399
imp 3400 89
imp 3401 89
imp 371 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 564 1360
imp 3411 89
imp 3412 89
imp 371 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 104
imp 3410 3422
all 3423
all 3424
all 3425
imp 3374 3426
all 3427
all 3428
all 3429
all 3430
all 3431
all 3432
= 3220 240
imp 3434 3372
all 3435
all 3436
all 3437
all 3438
all 3439
all 3440
all 3441
all 3442
= 113 548
imp 3444 89
all 3445
+ 17 112
= 3447 240
hyp
spec 3445 112 3449
+ 112 127
= 3451 1
= 1 2762
+ 1 127
= 128 3454
spec 15 112 3449
spec 3455 17 3456
refl 3220
law 3458
subst 3453 3220 3447 3457 3459
subst 3452 3220 240 3449 3460
mp 3448 3450 3461
intro 3462
s 2509
* 3464 5
s 3465
= 474 3466
imp 3467 89
all 3468
imp 3469 89
* 1 3466
+ 3471 240
= 17 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3470 3477
imp 3478 89
+ 389 127
= 7 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 1357
all 3485
imp 3486 89
imp 3479 3487
imp 3488 89
imp 3489 89
imp 371 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
+ 549 1
s 3480
* 3500 5
s 3501
= 3499 3502
imp 3503 89
all 3504
imp 3505 89
* 1 3502
+ 3507 548
= 17 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3506 3513
imp 3514 89
+ 540 240
= 7 3516
imp 3517 89
all 3518
imp 3519 89
s 618
+ 3521 1
= 3522 407
imp 3523 89
all 3524
imp 3525 89
= 2993 511
imp 3527 89
all 3528
imp 3529 89
+ 428 127
= 3531 430
imp 3530 3532
+ 511 1
= 3534 655
imp 3535 89
all 3536
imp 3537 89
imp 3538 415
imp 3539 89
imp 3533 3540
imp 3541 89
+ 512 1
= 3543 655
imp 3544 89
all 3545
imp 3546 89
imp 3547 426
+ 976 112
= 3549 940
v n26
= 169 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 470
all 3556
all 3557
s 3010
* 3559 5
s 3560
= 474 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 240
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
imp 3574 89
imp 3558 3575
imp 3576 89
imp 3577 89
imp 445 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
= 239 3020
imp 3587 89
all 3588
imp 3589 89
+ 3025 127
= 17 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3590 3596
imp 3597 89
imp 3598 89
imp 3017 3599
imp 3600 89
imp 3601 89
imp 445 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 582
imp 3611 89
imp 3612 89
imp 3586 3613
imp 3614 89
imp 3615 89
imp 3550 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3530 3630
imp 3631 89
imp 3548 3632
imp 3633 89
* 5 940
s 3635
+ 3636 1
= 3637 456
imp 3638 89
all 3639
imp 3640 89
+ 461 3635
= 127 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 3641 3647
imp 3648 89
imp 307 3649
imp 723 3650
all 3651
all 3652
imp 3653 760
imp 3654 89
imp 3655 89
imp 445 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
* 1434 976
s 3665
= 7 3666
imp 3667 89
all 3668
imp 3669 89
* 1 3666
+ 3671 5
= 475 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3670 3677
imp 3678 89
imp 3679 792
imp 3680 89
imp 3681 89
imp 3664 3682
imp 3683 89
imp 3684 89
imp 719 3685
imp 3686 89
imp 3687 89
imp 3634 3688
imp 3689 89
imp 3690 89
imp 3542 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3526 3708
imp 3526 89
imp 3710 191
imp 3711 89
imp 3709 3712
imp 3713 89
imp 3714 846
imp 3715 89
imp 3716 89
imp 336 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3520 3725
all 3726
imp 3727 89
imp 3515 3728
imp 3729 89
imp 3730 89
imp 371 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
* 2263 5
s 3740
= 372 3741
imp 3742 89
all 3743
imp 3744 89
* 1 3741
+ 3746 112
= 17 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
= 7 540
imp 3755 89
all 3756
imp 3757 89
imp 3758 3725
all 3759
imp 3760 89
imp 3754 3761
imp 3762 89
imp 3763 89
imp 371 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
= 112 1
imp 3772 3773
imp 3739 3774
s 3516
* 3776 5
s 3777
= 239 3778
imp 3779 89
all 3780
imp 3781 89
* 1 3778
+ 3783 127
= 17 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3782 3789
imp 3790 89
+ 393 548
= 7 3792
imp 3793 89
all 3794
imp 3795 89
s 1496
+ 3797 1
= 3798 400
imp 3799 89
all 3800
imp 3801 89
= 1165 976
imp 3803 89
all 3804
imp 3805 89
+ 655 127
= 3807 511
imp 3806 3808
+ 976 1
= 3810 430
imp 3811 89
all 3812
imp 3813 89
imp 3814 415
imp 3815 89
imp 3809 3816
imp 3817 89
+ 977 1
= 3819 430
imp 3820 89
all 3821
imp 3822 89
imp 3823 426
+ 475 112
= 3825 446
v n27
= 169 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 470
all 3832
all 3833
s 1183
* 3835 5
s 3836
= 474 3837
imp 3838 89
all 3839
imp 3840 89
* 1 3837
+ 3842 240
= 17 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3841 3848
imp 3849 89
imp 3850 89
imp 3834 3851
imp 3852 89
imp 3853 89
imp 445 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
= 239 1193
imp 3863 89
all 3864
imp 3865 89
+ 1198 127
= 17 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3866 3872
imp 3873 89
imp 3874 89
imp 1190 3875
imp 3876 89
imp 3877 89
imp 445 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 582
imp 3887 89
imp 3888 89
imp 3862 3889
imp 3890 89
imp 3891 89
imp 3826 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3806 3906
imp 3907 89
imp 3824 3908
imp 3909 89
* 5 446
s 3911
+ 3912 1
= 3913 456
imp 3914 89
all 3915
imp 3916 89
+ 461 3911
= 127 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3917 3923
imp 3924 89
imp 307 3925
imp 723 3926
all 3927
all 3928
imp 3929 760
imp 3930 89
imp 3931 89
imp 445 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
* 1174 475
s 3941
= 7 3942
imp 3943 89
all 3944
imp 3945 89
* 1 3942
+ 3947 5
= 940 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3946 3953
imp 3954 89
imp 3955 792
imp 3956 89
imp 3957 89
imp 3940 3958
imp 3959 89
imp 3960 89
imp 719 3961
imp 3962 89
imp 3963 89
imp 3910 3964
imp 3965 89
imp 3966 89
imp 3818 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3802 3984
imp 3802 89
imp 3986 191
imp 3987 89
imp 3985 3988
imp 3989 89
imp 3990 846
imp 3991 89
imp 3992 89
imp 336 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 3796 4001
all 4002
imp 4003 89
imp 3791 4004
imp 4005 89
imp 4006 89
imp 371 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
= 372 2421
imp 4016 89
all 4017
imp 4018 89
+ 2426 112
= 17 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 4019 4025
imp 4026 89
= 7 393
imp 4028 89
all 4029
imp 4030 89
imp 4031 4001
all 4032
imp 4033 89
imp 4027 4034
imp 4035 89
imp 4036 89
imp 371 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 104
imp 4015 4046
all 4047
+ 393 240
s 4049
* 4050 5
s 4051
= 239 4052
imp 4053 89
all 4054
imp 4055 89
* 1 4052
+ 4057 127
= 17 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4056 4063
imp 4064 89
+ 743 548
= 7 4066
imp 4067 89
all 4068
imp 4069 89
s 1401
+ 4071 1
= 4072 428
imp 4073 89
all 4074
imp 4075 89
= 3534 475
imp 4077 89
all 4078
imp 4079 89
+ 430 127
= 4081 976
imp 4080 4082
+ 475 1
= 4084 511
imp 4085 89
all 4086
imp 4087 89
imp 4088 415
imp 4089 89
imp 4083 4090
imp 4091 89
+ 476 1
= 4093 511
imp 4094 89
all 4095
imp 4096 89
imp 4097 426
+ 940 112
= 4099 932
v n28
= 169 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 470
all 4106
all 4107
s 3551
* 4109 5
s 4110
= 474 4111
imp 4112 89
all 4113
imp 4114 89
* 1 4111
+ 4116 240
= 17 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4115 4122
imp 4123 89
imp 4124 89
imp 4108 4125
imp 4126 89
imp 4127 89
imp 445 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
= 239 3561
imp 4137 89
all 4138
imp 4139 89
+ 3566 127
= 17 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4140 4146
imp 4147 89
imp 4148 89
imp 3558 4149
imp 4150 89
imp 4151 89
imp 445 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 582
imp 4161 89
imp 4162 89
imp 4136 4163
imp 4164 89
imp 4165 89
imp 4100 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4080 4180
imp 4181 89
imp 4098 4182
imp 4183 89
* 5 932
s 4185
+ 4186 1
= 4187 456
imp 4188 89
all 4189
imp 4190 89
+ 461 4185
= 127 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4191 4197
imp 4198 89
imp 307 4199
imp 723 4200
all 4201
all 4202
imp 4203 760
imp 4204 89
imp 4205 89
imp 445 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
* 512 940
s 4215
= 7 4216
imp 4217 89
all 4218
imp 4219 89
* 1 4216
+ 4221 5
= 446 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4220 4227
imp 4228 89
imp 4229 792
imp 4230 89
imp 4231 89
imp 4214 4232
imp 4233 89
imp 4234 89
imp 719 4235
imp 4236 89
imp 4237 89
imp 4184 4238
imp 4239 89
imp 4240 89
imp 4092 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4076 4258
imp 4076 89
imp 4260 191
imp 4261 89
imp 4259 4262
imp 4263 89
imp 4264 846
imp 4265 89
imp 4266 89
imp 336 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4070 4275
all 4276
imp 4277 89
imp 4065 4278
imp 4279 89
imp 4280 89
imp 371 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
= 372 2386
imp 4290 89
all 4291
imp 4292 89
+ 2391 112
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4293 4299
imp 4300 89
= 7 743
imp 4302 89
all 4303
imp 4304 89
imp 4305 4275
all 4306
imp 4307 89
imp 4301 4308
imp 4309 89
imp 4310 89
imp 371 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 104
imp 4289 4320
all 4321
all 4322
+ 548 17
+ 389 4324
s 4325
+ 4326 1
= 4327 393
imp 4328 89
all 4329
imp 4330 89
+ 405 389
= 474 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 611
+ 4332 1
= 4338 240
imp 4339 89
all 4340
imp 4341 89
+ 400 743
+ 4343 112
= 4344 540
+ 976 428
= 169 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 470
all 4351
all 4352
+ 430 407
s 4354
* 4355 5
s 4356
= 239 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 127
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
imp 4370 89
imp 4353 4371
imp 4372 89
imp 4373 89
imp 445 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 695
imp 4383 89
imp 4384 89
imp 654 4385
imp 4386 89
imp 4387 89
imp 4345 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4342 4402
imp 4403 89
imp 4337 4404
imp 4405 89
+ 428 405
= 169 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 739
all 4412
all 4413
+ 407 393
s 4415
* 4416 5
s 4417
= 239 4418
imp 4419 89
all 4420
imp 4421 89
* 1 4418
+ 4423 127
= 17 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4422 4429
imp 4430 89
imp 4431 89
imp 4414 4432
imp 4433 89
imp 4434 89
imp 445 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 795
imp 4444 89
imp 4445 89
imp 4406 4446
imp 4447 89
imp 4448 89
imp 606 4449
imp 4450 89
imp 4451 89
imp 419 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4331 4469
imp 4331 89
imp 4471 191
imp 4472 89
imp 4470 4473
imp 4474 89
imp 4475 191
all 4476
all 4477
+ 540 3220
s 4479
+ 4480 1
= 4481 743
imp 4482 89
all 4483
imp 4484 89
imp 3307 1044
all 4486
all 4487
imp 4488 3328
imp 4489 89
imp 4490 89
imp 445 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 1077
imp 4500 89
imp 4501 89
imp 3302 4502
imp 4503 89
imp 4504 89
imp 1028 4505
imp 4506 89
imp 4507 89
imp 922 4508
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
imp 4485 4525
imp 4485 89
imp 4527 191
imp 4528 89
imp 4526 4529
imp 4530 89
imp 4531 191
all 4532
all 4533
+ 400 112
s 4535
+ 4536 1
= 4537 655
imp 4538 89
all 4539
imp 4540 89
= 3810 940
imp 4542 89
all 4543
imp 4544 89
+ 511 127
= 4546 475
imp 4545 4547
+ 940 1
= 4549 976
imp 4550 89
all 4551
imp 4552 89
imp 4553 415
imp 4554 89
imp 4548 4555
imp 4556 89
+ 941 1
= 4558 976
imp 4559 89
all 4560
imp 4561 89
imp 4562 426
+ 446 112
= 4564 3010
v n29
= 169 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 470
all 4571
all 4572
s 3827
* 4574 5
s 4575
= 474 4576
imp 4577 89
all 4578
imp 4579 89
* 1 4576
+ 4581 240
= 17 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4580 4587
imp 4588 89
imp 4589 89
imp 4573 4590
imp 4591 89
imp 4592 89
imp 445 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
= 239 3837
imp 4602 89
all 4603
imp 4604 89
+ 3842 127
= 17 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
imp 4613 89
imp 3834 4614
imp 4615 89
imp 4616 89
imp 445 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 582
imp 4626 89
imp 4627 89
imp 4601 4628
imp 4629 89
imp 4630 89
imp 4565 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4545 4645
imp 4646 89
imp 4563 4647
imp 4648 89
* 5 3010
s 4650
+ 4651 1
= 4652 456
imp 4653 89
all 4654
imp 4655 89
+ 461 4650
= 127 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
imp 307 4664
imp 723 4665
all 4666
all 4667
imp 4668 760
imp 4669 89
imp 4670 89
imp 445 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
* 977 446
s 4680
= 7 4681
imp 4682 89
all 4683
imp 4684 89
* 1 4681
+ 4686 5
= 932 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4685 4692
imp 4693 89
imp 4694 792
imp 4695 89
imp 4696 89
imp 4679 4697
imp 4698 89
imp 4699 89
imp 719 4700
imp 4701 89
imp 4702 89
imp 4649 4703
imp 4704 89
imp 4705 89
imp 4557 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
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
imp 4541 4723
imp 4541 89
imp 4725 191
imp 4726 89
imp 4724 4727
imp 4728 89
imp 4729 846
imp 4730 89
imp 4731 89
imp 336 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 3396 4740
all 4741
imp 4742 89
imp 3391 4743
imp 4744 89
imp 4745 89
imp 371 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 1150 4740
all 4755
imp 4756 89
imp 564 4757
imp 4758 89
imp 4759 89
imp 371 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 104
imp 4754 4769
all 4770
all 4771
all 4772
imp 4534 4773
= 3223 405
imp 4775 89
all 4776
imp 4777 89
= 1491 655
imp 4779 89
all 4780
imp 4781 89
= 2773 428
imp 4782 4783
= 2993 393
imp 4785 89
all 4786
imp 4787 89
imp 4788 415
imp 4789 89
imp 4784 4790
imp 4791 89
= 3002 393
imp 4793 89
all 4794
imp 4795 89
imp 4796 426
= 1496 976
imp 3045 2828
imp 4799 89
imp 4800 89
imp 4798 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4782 4815
imp 4816 89
imp 4797 4817
imp 4818 89
imp 3307 3109
all 4820
all 4821
imp 4822 3328
imp 4823 89
imp 4824 89
imp 445 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
* 2384 430
s 4834
= 7 4835
imp 4836 89
all 4837
imp 4838 89
* 1 4835
+ 4840 5
= 511 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4839 4846
imp 4847 89
imp 4848 792
imp 4849 89
imp 4850 89
imp 4833 4851
imp 4852 89
imp 4853 89
imp 3302 4854
imp 4855 89
imp 4856 89
imp 4819 4857
imp 4858 89
imp 4859 89
imp 4792 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4778 4877
imp 4778 89
imp 4879 191
imp 4880 89
imp 4878 4881
imp 4882 89
imp 4883 191
all 4884
all 4885
= 1153 430
imp 4887 89
all 4888
imp 4889 89
= 914 446
imp 4891 89
all 4892
imp 4893 89
= 1162 940
imp 4894 4895
+ 446 1
= 4897 428
imp 4898 89
all 4899
imp 4900 89
imp 4901 415
imp 4902 89
imp 4896 4903
imp 4904 89
+ 3018 1
= 4906 428
imp 4907 89
all 4908
imp 4909 89
imp 4910 426
= 1181 1183
v n30
= 169 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 470
all 4918
all 4919
s 4101
* 4921 5
s 4922
= 474 4923
imp 4924 89
all 4925
imp 4926 89
* 1 4923
+ 4928 240
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4927 4934
imp 4935 89
imp 4936 89
imp 4920 4937
imp 4938 89
imp 4939 89
imp 445 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 1245
imp 4949 89
imp 4950 89
imp 4912 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4894 4965
imp 4966 89
imp 4911 4967
imp 4968 89
* 5 1183
s 4970
+ 4971 1
= 4972 456
imp 4973 89
all 4974
imp 4975 89
+ 461 4970
= 127 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
imp 307 4984
imp 723 4985
all 4986
all 4987
imp 4988 760
imp 4989 89
imp 4990 89
imp 445 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
* 923 932
s 5000
= 7 5001
imp 5002 89
all 5003
imp 5004 89
* 1 5001
+ 5006 5
= 3010 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5005 5012
imp 5013 89
imp 5014 792
imp 5015 89
imp 5016 89
imp 4999 5017
imp 5018 89
imp 5019 89
imp 719 5020
imp 5021 89
imp 5022 89
imp 4969 5023
imp 5024 89
imp 5025 89
imp 4905 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 4890 5043
imp 4890 89
imp 5045 191
imp 5046 89
imp 5044 5047
imp 5048 89
imp 5049 846
imp 5050 89
imp 5051 89
imp 336 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 3396 5060
all 5061
imp 5062 89
imp 3391 5063
imp 5064 89
imp 5065 89
imp 371 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 1150 5060
all 5075
imp 5076 89
imp 564 5077
imp 5078 89
imp 5079 89
imp 371 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 104
imp 5074 5089
all 5090
all 5091
all 5092
imp 4886 5093
all 5094
= 3223 398
imp 5096 89
all 5097
imp 5098 89
= 1491 430
imp 5100 89
all 5101
imp 5102 89
= 2773 655
imp 5103 5104
= 1165 393
imp 5106 89
all 5107
imp 5108 89
imp 5109 415
imp 5110 89
imp 5105 5111
imp 5112 89
= 1175 393
imp 5114 89
all 5115
imp 5116 89
imp 5117 426
= 1496 475
imp 1218 2828
imp 5120 89
imp 5121 89
imp 5119 5122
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
imp 5103 5136
imp 5137 89
imp 5118 5138
imp 5139 89
* 2384 511
s 5141
= 7 5142
imp 5143 89
all 5144
imp 5145 89
* 1 5142
+ 5147 5
= 976 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5146 5153
imp 5154 89
imp 5155 792
imp 5156 89
imp 5157 89
imp 3339 5158
imp 5159 89
imp 5160 89
imp 3302 5161
imp 5162 89
imp 5163 89
imp 5140 5164
imp 5165 89
imp 5166 89
imp 5113 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5099 5184
imp 5099 89
imp 5186 191
imp 5187 89
imp 5185 5188
imp 5189 89
imp 5190 191
all 5191
all 5192
= 1153 511
imp 5194 89
all 5195
imp 5196 89
= 914 932
imp 5198 89
all 5199
imp 5200 89
= 1162 446
imp 5201 5202
+ 932 1
= 5204 428
imp 5205 89
all 5206
imp 5207 89
imp 5208 415
imp 5209 89
imp 5203 5210
imp 5211 89
+ 1191 1
= 5213 428
imp 5214 89
all 5215
imp 5216 89
imp 5217 426
= 1181 3551
v n31
= 169 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 470
all 5225
all 5226
s 4566
* 5228 5
s 5229
= 474 5230
imp 5231 89
all 5232
imp 5233 89
* 1 5230
+ 5235 240
= 17 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5234 5241
imp 5242 89
imp 5243 89
imp 5227 5244
imp 5245 89
imp 5246 89
imp 445 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 1245
imp 5256 89
imp 5257 89
imp 5219 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5201 5272
imp 5273 89
imp 5218 5274
imp 5275 89
* 923 3010
s 5277
= 7 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 5
= 1183 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
imp 5291 792
imp 5292 89
imp 5293 89
imp 1296 5294
imp 5295 89
imp 5296 89
imp 719 5297
imp 5298 89
imp 5299 89
imp 5276 5300
imp 5301 89
imp 5302 89
imp 5212 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5197 5320
imp 5197 89
imp 5322 191
imp 5323 89
imp 5321 5324
imp 5325 89
imp 5326 846
imp 5327 89
imp 5328 89
imp 336 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 3396 5337
all 5338
imp 5339 89
imp 3391 5340
imp 5341 89
imp 5342 89
imp 371 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 1150 5337
all 5352
imp 5353 89
imp 564 5354
imp 5355 89
imp 5356 89
imp 371 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 104
imp 5351 5366
all 5367
all 5368
all 5369
imp 5193 5370
all 5371
all 5372
* 2384 976
s 5374
= 7 5375
imp 5376 89
all 5377
imp 5378 89
* 1 5375
+ 5380 5
= 475 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5379 5386
imp 5387 89
imp 5388 792
imp 5389 89
imp 5390 89
imp 3339 5391
imp 5392 89
imp 5393 89
imp 3302 5394
imp 5395 89
imp 5396 89
imp 2849 5397
imp 5398 89
imp 5399 89
imp 2784 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 3227 5417
imp 5418 3369
imp 5419 89
imp 5420 191
all 5421
all 5422
* 923 1183
s 5424
= 7 5425
imp 5426 89
all 5427
imp 5428 89
* 1 5425
+ 5430 5
= 3551 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5429 5436
imp 5437 89
imp 5438 792
imp 5439 89
imp 5440 89
imp 1296 5441
imp 5442 89
imp 5443 89
imp 719 5444
imp 5445 89
imp 5446 89
imp 1266 5447
imp 5448 89
imp 5449 89
imp 1173 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 1157 5467
imp 5468 1344
imp 5469 89
imp 5470 846
imp 5471 89
imp 5472 89
imp 336 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 3396 5481
all 5482
imp 5483 89
imp 3391 5484
imp 5485 89
imp 5486 89
imp 371 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 1150 5481
all 5496
imp 5497 89
imp 564 5498
imp 5499 89
imp 5500 89
imp 371 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 104
imp 5495 5510
all 5511
all 5512
all 5513
imp 5423 5514
all 5515
all 5516
all 5517
= 940 2887
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 2885 5523
imp 5524 89
imp 5525 792
imp 5526 89
imp 5527 89
imp 3339 5528
imp 5529 89
imp 5530 89
imp 3302 5531
imp 5532 89
imp 5533 89
imp 2849 5534
imp 5535 89
imp 5536 89
imp 2784 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 3227 5554
imp 5555 3369
imp 5556 89
imp 5557 191
all 5558
all 5559
= 3827 1304
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 1302 5565
imp 5566 89
imp 5567 792
imp 5568 89
imp 5569 89
imp 1296 5570
imp 5571 89
imp 5572 89
imp 719 5573
imp 5574 89
imp 5575 89
imp 1266 5576
imp 5577 89
imp 5578 89
imp 1173 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 1157 5596
imp 5597 1344
imp 5598 89
imp 5599 846
imp 5600 89
imp 5601 89
imp 336 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 3396 5610
all 5611
imp 5612 89
imp 3391 5613
imp 5614 89
imp 5615 89
imp 371 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 1150 5610
all 5625
imp 5626 89
imp 564 5627
imp 5628 89
imp 5629 89
imp 371 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 104
imp 5624 5639
all 5640
all 5641
all 5642
imp 5560 5643
all 5644
all 5645
all 5646
all 5647
spec 3432 540 3449
spec 5648 389 5649
spec 5518 548 5650
spec 5373 240 5651
spec 5095 127 5652
spec 4774 112 5653
= 3375 540
= 3392 393
+ 540 390
s 5657
+ 5658 1
= 5659 743
imp 5660 89
all 5661
imp 5662 89
+ 398 540
= 474 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 611
+ 5664 1
= 5670 240
imp 5671 89
all 5672
imp 5673 89
+ 4407 112
= 5675 540
+ 475 655
= 169 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 470
all 5682
all 5683
+ 511 400
s 5685
* 5686 5
s 5687
= 239 5688
imp 5689 89
all 5690
imp 5691 89
* 1 5688
+ 5693 127
= 17 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5692 5699
imp 5700 89
imp 5701 89
imp 5684 5702
imp 5703 89
imp 5704 89
imp 445 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 695
imp 5714 89
imp 5715 89
imp 654 5716
imp 5717 89
imp 5718 89
imp 5676 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5674 5733
imp 5734 89
imp 5669 5735
imp 5736 89
+ 655 398
= 169 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 1044
all 5743
all 5744
s 4343
* 5746 5
s 5747
= 239 5748
imp 5749 89
all 5750
imp 5751 89
* 1 5748
+ 5753 127
= 17 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
imp 5761 89
imp 5745 5762
imp 5763 89
imp 5764 89
imp 445 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 1077
imp 5774 89
imp 5775 89
imp 5737 5776
imp 5777 89
imp 5778 89
imp 1028 5779
imp 5780 89
imp 5781 89
imp 922 5782
imp 5783 89
imp 5784 89
all 5785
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
imp 5663 5799
imp 5663 89
imp 5801 191
imp 5802 89
imp 5800 5803
imp 5804 89
imp 5805 191
imp 5656 5806
= 3228 743
+ 540 17
+ 393 5809
s 5810
+ 5811 1
= 5812 405
imp 5813 89
all 5814
imp 5815 89
+ 407 389
= 474 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 611
+ 5817 1
= 5823 240
imp 5824 89
all 5825
imp 5826 89
+ 655 743
+ 5828 112
= 5829 540
+ 940 428
= 169 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 470
all 5836
all 5837
+ 976 407
s 5839
* 5840 5
s 5841
= 239 5842
imp 5843 89
all 5844
imp 5845 89
* 1 5842
+ 5847 127
= 17 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5846 5853
imp 5854 89
imp 5855 89
imp 5838 5856
imp 5857 89
imp 5858 89
imp 445 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 695
imp 5868 89
imp 5869 89
imp 654 5870
imp 5871 89
imp 5872 89
imp 5830 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5827 5887
imp 5888 89
imp 5822 5889
imp 5890 89
+ 430 405
= 169 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 3109
all 5897
all 5898
+ 428 393
s 5900
* 5901 5
s 5902
= 239 5903
imp 5904 89
all 5905
imp 5906 89
* 1 5903
+ 5908 127
= 17 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 5907 5914
imp 5915 89
imp 5916 89
imp 5899 5917
imp 5918 89
imp 5919 89
imp 445 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 3141
imp 5929 89
imp 5930 89
imp 5891 5931
imp 5932 89
imp 5933 89
imp 3093 5934
imp 5935 89
imp 5936 89
imp 3001 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5816 5954
imp 5816 89
imp 5956 191
imp 5957 89
imp 5955 5958
imp 5959 89
imp 5960 191
imp 5808 5961
all 5962
+ 393 17
= 5964 405
+ 743 3220
s 5966
+ 5967 1
= 5968 398
imp 5969 89
all 5970
imp 5971 89
imp 3307 1282
all 5973
all 5974
imp 5975 3328
imp 5976 89
imp 5977 89
imp 445 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 1314
imp 5987 89
imp 5988 89
imp 3302 5989
imp 5990 89
imp 5991 89
imp 1266 5992
imp 5993 89
imp 5994 89
imp 1173 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 5972 6012
imp 5972 89
imp 6014 191
imp 6015 89
imp 6013 6016
imp 6017 89
imp 6018 191
imp 5965 6019
all 6020
all 6021
= 3220 398
= 3223 407
imp 6024 89
all 6025
imp 6026 89
= 1491 511
imp 6028 89
all 6029
imp 6030 89
= 2773 430
imp 6031 6032
= 3534 393
imp 6034 89
all 6035
imp 6036 89
imp 6037 415
imp 6038 89
imp 6033 6039
imp 6040 89
= 3543 393
imp 6042 89
all 6043
imp 6044 89
imp 6045 426
= 1496 940
imp 3586 2828
imp 6048 89
imp 6049 89
imp 6047 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6031 6064
imp 6065 89
imp 6046 6066
imp 6067 89
imp 3307 3650
all 6069
all 6070
imp 6071 3328
imp 6072 89
imp 6073 89
imp 445 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 5391
imp 6083 89
imp 6084 89
imp 3302 6085
imp 6086 89
imp 6087 89
imp 6068 6088
imp 6089 89
imp 6090 89
imp 6041 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6027 6108
imp 6027 89
imp 6110 191
imp 6111 89
imp 6109 6112
imp 6113 89
imp 6114 191
imp 6023 6115
all 6116
all 6117
all 6118
= 3220 407
= 3223 400
imp 6121 89
all 6122
imp 6123 89
= 1491 976
imp 6125 89
all 6126
imp 6127 89
= 2773 511
imp 6128 6129
= 3810 393
imp 6131 89
all 6132
imp 6133 89
imp 6134 415
imp 6135 89
imp 6130 6136
imp 6137 89
= 3819 393
imp 6139 89
all 6140
imp 6141 89
imp 6142 426
= 1496 446
imp 3862 2828
imp 6145 89
imp 6146 89
imp 6144 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6128 6161
imp 6162 89
imp 6143 6163
imp 6164 89
* 2384 475
s 6166
= 7 6167
imp 6168 89
all 6169
imp 6170 89
* 1 6167
+ 6172 5
= 940 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6171 6178
imp 6179 89
imp 6180 792
imp 6181 89
imp 6182 89
imp 3339 6183
imp 6184 89
imp 6185 89
imp 3302 6186
imp 6187 89
imp 6188 89
imp 6165 6189
imp 6190 89
imp 6191 89
imp 6138 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6124 6209
imp 6124 89
imp 6211 191
imp 6212 89
imp 6210 6213
imp 6214 89
imp 6215 191
imp 6120 6216
all 6217
all 6218
all 6219
all 6220
* 2384 940
s 6222
= 7 6223
imp 6224 89
all 6225
imp 6226 89
* 1 6223
+ 6228 5
= 446 6229
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 6227 6234
imp 6235 89
imp 6236 792
imp 6237 89
imp 6238 89
imp 3339 6239
imp 6240 89
imp 6241 89
imp 3302 6242
imp 6243 89
imp 6244 89
imp 2849 6245
imp 6246 89
imp 6247 89
imp 2784 6248
imp 6249 89
imp 6250 89
all 6251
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
imp 3227 6265
imp 6266 3369
imp 6267 89
imp 6268 191
imp 3434 6269
all 6270
all 6271
all 6272
all 6273
all 6274
= 932 2887
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 2885 6280
imp 6281 89
imp 6282 792
imp 6283 89
imp 6284 89
imp 3339 6285
imp 6286 89
imp 6287 89
imp 3302 6288
imp 6289 89
imp 6290 89
imp 2849 6291
imp 6292 89
imp 6293 89
imp 2784 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 3227 6311
imp 6312 3369
imp 6313 89
imp 6314 191
imp 3434 6315
all 6316
all 6317
all 6318
all 6319
all 6320
all 6321
spec 3442 743 3449
spec 6322 393 6323
spec 6275 540 6324
spec 6221 389 6325
spec 6119 548 6326
spec 6022 240 6327
spec 5963 5 6328
spec 5807 1 6329
mp 5655 6330 3449
mp 4475 6331 3449
intro 6332
gen 6333
gen 6334
mp 4478 5654 6335
spec 4323 1 6336
spec 4048 17 6337
spec 3775 5 6338
* 261 5
s 6340
= 3499 6341
imp 6342 89
all 6343
imp 6344 89
* 1 6341
+ 6346 548
= 17 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6345 6352
imp 6353 89
= 7 127
imp 6355 89
all 6356
imp 6357 89
imp 6358 3725
all 6359
imp 6360 89
imp 6354 6361
imp 6362 89
imp 6363 89
imp 371 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
+ 127 5
= 1 6373
refl 113
law 6375
subst 6374 113 548 3449 6376
subst 6372 548 113 6377 3449
mp 3498 6339 6378
mp 1371 6379 3449
mp 37 3449 6380
intro 6381
gen 6382
mp 3446 3463 6383
intro 6384
dne 6385
intro 6386
intro 6387
intro 6388
gen 6389
gen 6390
gen 6391
gen 6392
gen 6393
gen 6394
gen 6395
gen 6396
intro 6397
mp 3368 3449 3449
intro 6399
intro 6400
mp 3370 3449 6401
intro 6402
dne 6403
= 3223 3221
imp 6405 89
all 6406
imp 6407 89
+ 112 18
spec 181 6409 3449
= 2270 3221
imp 6411 89
all 6412
imp 6413 89
+ 240 2762
s 6415
+ 6416 1
= 6417 389
imp 6418 89
all 6419
imp 6420 89
+ 389 1
= 6422 5
imp 6423 89
all 6424
imp 6425 89
= 6417 5
imp 6427 89
all 6428
imp 6429 89
imp 6426 6430
imp 6421 6431
+ 548 1372
s 6433
+ 6434 1
= 6435 17
imp 6436 89
all 6437
imp 6438 89
= 6435 5
imp 6440 89
all 6441
imp 6442 89
imp 108 6443
imp 6439 6444
all 6445
s 6409
spec 125 6447 3449
spec 6446 240 6448
spec 6432 6409 6449
mp 3227 6450 3449
+ 2762 1
= 6452 3221
imp 6453 89
all 6454
imp 6455 89
= 2270 2762
imp 6457 89
all 6458
imp 6459 89
= 6422 1372
imp 6461 89
all 6462
imp 6463 89
+ 1372 1
= 6465 5
imp 6466 89
all 6467
imp 6468 89
imp 6469 6426
imp 6464 6470
= 613 17
imp 6472 89
all 6473
imp 6474 89
= 613 5
imp 6476 89
all 6477
imp 6478 89
imp 108 6479
imp 6475 6480
all 6481
spec 125 240 3449
spec 6482 3220 6483
spec 6471 6409 6484
= 240 3220
= 548 1
imp 6487 6426
spec 110 240 3449
spec 6488 3220 6489
subst 3453 3220 240 3449 3459
mp 6486 6490 6491
mp 6460 6485 6492
+ 2762 17
+ 6494 1
= 6495 3221
imp 6496 89
all 6497
imp 6498 89
= 6452 6494
imp 6500 89
all 6501
imp 6502 89
+ 1372 112
= 6465 6504
imp 6505 89
all 6506
imp 6507 89
+ 6504 1
= 6509 5
imp 6510 89
all 6511
imp 6512 89
imp 6513 6469
imp 6508 6514
+ 3375 1
= 6516 17
imp 6517 89
all 6518
imp 6519 89
= 6516 5
imp 6521 89
all 6522
imp 6523 89
imp 108 6524
imp 6520 6525
all 6526
+ 3220 5
spec 125 3220 3449
spec 6527 6528 6529
spec 6515 6409 6530
= 6528 6528
spec 6501 5 3449
refl 6528
law 6534
mp 6532 6533 6535
intro 6536
mp 6503 6531 6537
= 6528 6409
= 6494 1
imp 6540 6513
spec 110 6528 3449
spec 6541 6409 6542
+ 5 3447
= 1 3221
= 3221 1
+ 5 17
+ 112 6547
+ 127 3447
= 6549 1
+ 5 3220
+ 17 2762
= 6552 25
refl 6551
law 6554
subst 6553 3220 3447 3457 6555
+ 127 25
+ 17 128
= 6557 6558
+ 240 8
+ 240 1
+ 5 6561
= 6560 6562
all 6563
spec 34 112 3449
spec 6564 5 6565
spec 6559 17 6566
subst 6550 6551 6544 6556 6567
= 3221 128
+ 1 112
= 113 6570
spec 15 17 3449
spec 6571 5 6572
refl 6409
law 6574
subst 6569 18 6547 6573 6575
subst 6546 6548 6544 6568 6576
subst 6545 6409 6544 6577 6575
+ 3447 5
+ 3451 17
= 6580 1
+ 5 112
+ 17 6582
+ 112 25
+ 17 113
= 6584 6585
+ 127 8
+ 5 128
= 6587 6588
all 6589
spec 34 17 3449
spec 6590 5 6591
spec 6586 112 6592
+ 17 135
+ 112 133
= 6595 113
spec 3455 5 3456
refl 6594
law 6598
subst 6596 135 6582 6597 6599
+ 3451 1
+ 112 128
= 6601 6602
+ 6373 1
= 6604 6587
all 6605
spec 23 17 3449
spec 6606 112 6607
spec 6603 5 6608
subst 6581 6594 6583 6600 6609
subst 6581 6583 6544 6593 6610
= 6494 42
subst 6612 3220 3447 3457 6535
subst 6540 6579 6544 6611 6613
subst 6540 6544 6409 6578 6614
mp 6539 6543 6615
mp 6499 6538 6616
mp 6456 6493 6617
mp 6414 6451 6618
mp 6408 6410 6619
intro 6620
dne 6621
intro 6622
mp 3367 6404 6623
intro 6624
intro 6625
gen 6626
gen 6627
gen 6628
gen 6629
gen 6630
gen 6631
gen 6632
gen 6633
mp 3443 6398 6634
intro 6635
+ 548 241
s 6637
* 6638 5
s 6639
= 239 6640
imp 6641 89
all 6642
imp 6643 89
* 1 6640
+ 6645 127
= 17 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6644 6651
imp 6652 89
+ 389 549
= 7 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 1357
all 6659
imp 6660 89
imp 6653 6661
imp 6662 89
imp 6663 89
imp 371 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 3422
all 6673
all 6674
imp 3425 6675
all 6676
+ 240 0
s 6678
* 6679 5
s 6680
= 239 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 127
= 17 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
+ 548 0
= 7 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 3184
all 6700
imp 6701 89
imp 6694 6702
imp 6703 89
imp 6704 89
imp 371 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 3210
all 6714
all 6715
ind 3425
= 474 551
imp 6718 89
all 6719
imp 6720 89
+ 556 240
= 17 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6721 6727
imp 6728 89
imp 6729 1360
imp 6730 89
imp 6731 89
imp 371 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
= 17 1
imp 3421 6741
imp 6740 6742
= 239 3741
imp 6744 89
all 6745
imp 6746 89
+ 3746 127
= 17 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6747 6753
imp 6754 89
imp 6755 3761
imp 6756 89
imp 6757 89
imp 371 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 3772 104
imp 6766 6767
all 6768
imp 2979 4001
all 6770
imp 6771 89
imp 2245 6772
imp 6773 89
imp 6774 89
imp 371 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 2207 6772
imp 6784 89
imp 6785 89
imp 371 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 104
imp 6783 6795
all 6796
all 6797
= 2981 428
imp 6799 89
all 6800
imp 6801 89
= 410 475
imp 6803 89
all 6804
imp 6805 89
= 2990 976
imp 6806 6807
= 4084 400
imp 6809 89
all 6810
imp 6811 89
imp 6812 415
imp 6813 89
imp 6808 6814
imp 6815 89
= 4093 400
imp 6817 89
all 6818
imp 6819 89
imp 6820 426
= 3008 932
imp 4136 3072
imp 6823 89
imp 6824 89
imp 6822 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6806 6839
imp 6840 89
imp 6821 6841
imp 6842 89
* 420 940
s 6844
= 7 6845
imp 6846 89
all 6847
imp 6848 89
* 1 6845
+ 6850 5
= 446 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6849 6856
imp 6857 89
imp 6858 792
imp 6859 89
imp 6860 89
imp 4214 6861
imp 6862 89
imp 6863 89
imp 719 6864
imp 6865 89
imp 6866 89
imp 6843 6867
imp 6868 89
imp 6869 89
imp 6816 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6802 6887
imp 6802 89
imp 6889 191
imp 6890 89
imp 6888 6891
imp 6892 89
imp 6893 846
imp 6894 89
imp 6895 89
imp 336 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 2979 6904
all 6905
imp 6906 89
imp 2245 6907
imp 6908 89
imp 6909 89
imp 371 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 2207 6907
imp 6919 89
imp 6920 89
imp 371 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 104
imp 6918 6930
all 6931
all 6932
all 6933
= 2981 655
imp 6935 89
all 6936
imp 6937 89
= 410 940
imp 6939 89
all 6940
imp 6941 89
= 2990 475
imp 6942 6943
= 4549 400
imp 6945 89
all 6946
imp 6947 89
imp 6948 415
imp 6949 89
imp 6944 6950
imp 6951 89
= 4558 400
imp 6953 89
all 6954
imp 6955 89
imp 6956 426
= 3008 3010
imp 4601 3072
imp 6959 89
imp 6960 89
imp 6958 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6942 6975
imp 6976 89
imp 6957 6977
imp 6978 89
* 420 446
s 6980
= 7 6981
imp 6982 89
all 6983
imp 6984 89
* 1 6981
+ 6986 5
= 932 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6985 6992
imp 6993 89
imp 6994 792
imp 6995 89
imp 6996 89
imp 3123 6997
imp 6998 89
imp 6999 89
imp 719 7000
imp 7001 89
imp 7002 89
imp 6979 7003
imp 7004 89
imp 7005 89
imp 6952 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 6938 7023
imp 6938 89
imp 7025 191
imp 7026 89
imp 7024 7027
imp 7028 89
imp 7029 846
imp 7030 89
imp 7031 89
imp 336 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 2979 7040
all 7041
imp 7042 89
imp 2245 7043
imp 7044 89
imp 7045 89
imp 371 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 2207 7043
imp 7055 89
imp 7056 89
imp 371 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 104
imp 7054 7066
all 7067
all 7068
all 7069
all 7070
* 420 932
s 7072
= 7 7073
imp 7074 89
all 7075
imp 7076 89
* 1 7073
+ 7078 5
= 3010 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7077 7084
imp 7085 89
imp 7086 792
imp 7087 89
imp 7088 89
imp 3123 7089
imp 7090 89
imp 7091 89
imp 719 7092
imp 7093 89
imp 7094 89
imp 3093 7095
imp 7096 89
imp 7097 89
imp 3001 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 2985 7115
imp 7116 3171
imp 7117 89
imp 7118 846
imp 7119 89
imp 7120 89
imp 336 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 2979 7129
all 7130
imp 7131 89
imp 2245 7132
imp 7133 89
imp 7134 89
imp 371 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 2207 7132
imp 7144 89
imp 7145 89
imp 371 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 104
imp 7143 7155
all 7156
all 7157
all 7158
all 7159
all 7160
= 1183 3131
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
imp 3129 7166
imp 7167 89
imp 7168 792
imp 7169 89
imp 7170 89
imp 3123 7171
imp 7172 89
imp 7173 89
imp 719 7174
imp 7175 89
imp 7176 89
imp 3093 7177
imp 7178 89
imp 7179 89
imp 3001 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 2985 7197
imp 7198 3171
imp 7199 89
imp 7200 846
imp 7201 89
imp 7202 89
imp 336 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 2979 7211
all 7212
imp 7213 89
imp 2245 7214
imp 7215 89
imp 7216 89
imp 371 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 2207 7214
imp 7226 89
imp 7227 89
imp 371 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 104
imp 7225 7237
all 7238
all 7239
all 7240
all 7241
all 7242
all 7243
spec 3218 389 3449
spec 7244 548 7245
spec 7161 240 7246
spec 7071 127 7247
spec 6934 112 7248
spec 6798 17 7249
spec 6769 5 7250
spec 6743 1 7251
= 474 6341
imp 7253 89
all 7254
imp 7255 89
+ 6346 240
= 17 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 7256 7262
imp 7263 89
imp 6358 1357
all 7265
imp 7266 89
imp 7264 7267
imp 7268 89
imp 7269 89
imp 371 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
+ 17 0
add0 17
law 7280
subst 7278 7279 17 7281 3449
mp 3198 7252 7282
mp 3209 7283 3449
intro 7284
intro 7285
gen 7286
gen 7287
mp 6716 6717 7288
s 3228
* 7290 5
s 7291
= 239 7292
imp 7293 89
all 7294
imp 7295 89
* 1 7292
+ 7297 127
= 17 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7296 7303
imp 7304 89
+ 393 540
= 7 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 4001
all 7311
imp 7312 89
imp 7305 7313
imp 7314 89
imp 7315 89
imp 371 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
+ 389 3375
s 7325
+ 7326 1
= 7327 393
imp 7328 89
all 7329
imp 7330 89
= 474 3239
imp 7332 89
all 7333
imp 7334 89
imp 7335 611
+ 3239 1
= 7337 240
imp 7338 89
all 7339
imp 7340 89
+ 3250 112
= 7342 540
+ 976 511
= 169 7344
imp 7345 89
all 7346
imp 7347 89
imp 7348 470
all 7349
all 7350
+ 430 655
s 7352
* 7353 5
s 7354
= 239 7355
imp 7356 89
all 7357
imp 7358 89
* 1 7355
+ 7360 127
= 17 7361
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 7359 7366
imp 7367 89
imp 7368 89
imp 7351 7369
imp 7370 89
imp 7371 89
imp 445 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 695
imp 7381 89
imp 7382 89
imp 654 7383
imp 7384 89
imp 7385 89
imp 7343 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7341 7400
imp 7401 89
imp 7336 7402
imp 7403 89
+ 428 400
= 169 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 739
all 7410
all 7411
+ 407 398
s 7413
* 7414 5
s 7415
= 239 7416
imp 7417 89
all 7418
imp 7419 89
* 1 7416
+ 7421 127
= 17 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7420 7427
imp 7428 89
imp 7429 89
imp 7412 7430
imp 7431 89
imp 7432 89
imp 445 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7441 795
imp 7442 89
imp 7443 89
imp 7404 7444
imp 7445 89
imp 7446 89
imp 606 7447
imp 7448 89
imp 7449 89
imp 419 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7331 7467
imp 7331 89
imp 7469 191
imp 7470 89
imp 7468 7471
imp 7472 89
= 112 8
imp 7474 89
imp 7473 7475
imp 7476 89
imp 7477 89
imp 7324 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
s 3376
* 7486 5
s 7487
= 239 7488
imp 7489 89
all 7490
imp 7491 89
* 1 7488
+ 7493 127
= 17 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7492 7499
imp 7500 89
s 3392
= 7 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 1357
all 7507
imp 7508 89
imp 7501 7509
imp 7510 89
imp 7511 89
imp 371 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
s 7502
* 7521 5
s 7522
= 372 7523
imp 7524 89
all 7525
imp 7526 89
* 1 7523
+ 7528 112
= 17 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7527 7534
imp 7535 89
= 7 7290
imp 7537 89
all 7538
imp 7539 89
imp 7540 3725
all 7541
imp 7542 89
imp 7536 7543
imp 7544 89
imp 7545 89
imp 371 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
s 7306
* 7555 5
s 7556
= 239 7557
imp 7558 89
all 7559
imp 7560 89
* 1 7557
+ 7562 127
= 17 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 7561 7568
imp 7569 89
= 7 3311
imp 7571 89
all 7572
imp 7573 89
imp 7574 4275
all 7575
imp 7576 89
imp 7570 7577
imp 7578 89
imp 7579 89
imp 371 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
+ 540 3392
s 7589
+ 7590 1
= 7591 743
imp 7592 89
all 7593
imp 7594 89
= 474 3303
imp 7596 89
all 7597
imp 7598 89
imp 7599 611
+ 3303 1
= 7601 240
imp 7602 89
all 7603
imp 7604 89
+ 7405 112
= 7606 540
+ 475 976
= 169 7608
imp 7609 89
all 7610
imp 7611 89
imp 7612 470
all 7613
all 7614
+ 511 430
s 7616
* 7617 5
s 7618
= 239 7619
imp 7620 89
all 7621
imp 7622 89
* 1 7619
+ 7624 127
= 17 7625
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 7623 7630
imp 7631 89
imp 7632 89
imp 7615 7633
imp 7634 89
imp 7635 89
imp 445 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 695
imp 7645 89
imp 7646 89
imp 654 7647
imp 7648 89
imp 7649 89
imp 7607 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7605 7664
imp 7665 89
imp 7600 7666
imp 7667 89
imp 3246 1044
all 7669
all 7670
imp 7671 3267
imp 7672 89
imp 7673 89
imp 445 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 1077
imp 7683 89
imp 7684 89
imp 7668 7685
imp 7686 89
imp 7687 89
imp 1028 7688
imp 7689 89
imp 7690 89
imp 922 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7595 7708
imp 7595 89
imp 7710 191
imp 7711 89
imp 7709 7712
imp 7713 89
imp 7714 1650
imp 7715 89
imp 7716 89
imp 7588 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7554 7725
imp 898 4001
all 7727
imp 7728 89
imp 894 7729
imp 7730 89
imp 7731 89
imp 371 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 1146 4757
imp 7741 89
imp 7742 89
imp 371 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
s 1384
+ 7752 1
= 7753 405
imp 7754 89
all 7755
imp 7756 89
imp 623 3109
all 7758
all 7759
imp 7760 1587
imp 7761 89
imp 7762 89
imp 445 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 3141
imp 7772 89
imp 7773 89
imp 1555 7774
imp 7775 89
imp 7776 89
imp 3093 7777
imp 7778 89
imp 7779 89
imp 3001 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7757 7797
imp 7757 89
imp 7799 191
imp 7800 89
imp 7798 7801
imp 7802 89
imp 7803 1650
imp 7804 89
imp 7805 89
imp 7751 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7740 7814
all 7815
= 901 428
imp 7817 89
all 7818
imp 7819 89
= 906 475
imp 7821 89
all 7822
imp 7823 89
= 911 976
imp 7824 7825
= 4084 407
imp 7827 89
all 7828
imp 7829 89
imp 7830 415
imp 7831 89
imp 7826 7832
imp 7833 89
= 4093 407
imp 7835 89
all 7836
imp 7837 89
imp 7838 426
= 930 932
imp 4136 1007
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
imp 7824 7857
imp 7858 89
imp 7839 7859
imp 7860 89
* 1059 940
s 7862
= 7 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 5
= 446 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
imp 7876 792
imp 7877 89
imp 7878 89
imp 4214 7879
imp 7880 89
imp 7881 89
imp 719 7882
imp 7883 89
imp 7884 89
imp 7861 7885
imp 7886 89
imp 7887 89
imp 7834 7888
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
imp 7902 89
all 7903
imp 7904 89
imp 7820 7905
imp 7820 89
imp 7907 191
imp 7908 89
imp 7906 7909
imp 7910 89
imp 7911 846
imp 7912 89
imp 7913 89
imp 336 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 898 7922
all 7923
imp 7924 89
imp 894 7925
imp 7926 89
imp 7927 89
imp 371 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 1146 5077
imp 7937 89
imp 7938 89
imp 371 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
= 1374 398
imp 7948 89
all 7949
imp 7950 89
= 1379 430
imp 7952 89
all 7953
imp 7954 89
= 1384 655
imp 7955 7956
= 1165 743
imp 7958 89
all 7959
imp 7960 89
imp 7961 415
imp 7962 89
imp 7957 7963
imp 7964 89
= 1175 743
imp 7966 89
all 7967
imp 7968 89
imp 7969 426
= 1401 475
imp 1218 1464
imp 7972 89
imp 7973 89
imp 7971 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7955 7988
imp 7989 89
imp 7970 7990
imp 7991 89
imp 623 1282
all 7993
all 7994
imp 7995 1587
imp 7996 89
imp 7997 89
imp 445 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
* 744 511
s 8007
= 7 8008
imp 8009 89
all 8010
imp 8011 89
* 1 8008
+ 8013 5
= 976 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8012 8019
imp 8020 89
imp 8021 792
imp 8022 89
imp 8023 89
imp 8006 8024
imp 8025 89
imp 8026 89
imp 1555 8027
imp 8028 89
imp 8029 89
imp 7992 8030
imp 8031 89
imp 8032 89
imp 7965 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 7951 8050
imp 7951 89
imp 8052 191
imp 8053 89
imp 8051 8054
imp 8055 89
imp 8056 1650
imp 8057 89
imp 8058 89
imp 7947 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 7936 8067
all 8068
all 8069
= 901 655
imp 8071 89
all 8072
imp 8073 89
= 906 940
imp 8075 89
all 8076
imp 8077 89
= 911 475
imp 8078 8079
= 4549 407
imp 8081 89
all 8082
imp 8083 89
imp 8084 415
imp 8085 89
imp 8080 8086
imp 8087 89
= 4558 407
imp 8089 89
all 8090
imp 8091 89
imp 8092 426
= 930 3010
imp 4601 1007
imp 8095 89
imp 8096 89
imp 8094 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8078 8111
imp 8112 89
imp 8093 8113
imp 8114 89
* 1059 446
s 8116
= 7 8117
imp 8118 89
all 8119
imp 8120 89
* 1 8117
+ 8122 5
= 932 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8121 8128
imp 8129 89
imp 8130 792
imp 8131 89
imp 8132 89
imp 1058 8133
imp 8134 89
imp 8135 89
imp 719 8136
imp 8137 89
imp 8138 89
imp 8115 8139
imp 8140 89
imp 8141 89
imp 8088 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8074 8159
imp 8074 89
imp 8161 191
imp 8162 89
imp 8160 8163
imp 8164 89
imp 8165 846
imp 8166 89
imp 8167 89
imp 336 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 898 8176
all 8177
imp 8178 89
imp 894 8179
imp 8180 89
imp 8181 89
imp 371 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 1146 5354
imp 8191 89
imp 8192 89
imp 371 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
= 1374 407
imp 8202 89
all 8203
imp 8204 89
= 1379 511
imp 8206 89
all 8207
imp 8208 89
= 1384 430
imp 8209 8210
= 3534 743
imp 8212 89
all 8213
imp 8214 89
imp 8215 415
imp 8216 89
imp 8211 8217
imp 8218 89
= 3543 743
imp 8220 89
all 8221
imp 8222 89
imp 8223 426
= 1401 940
imp 3586 1464
imp 8226 89
imp 8227 89
imp 8225 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8209 8242
imp 8243 89
imp 8224 8244
imp 8245 89
* 744 976
s 8247
= 7 8248
imp 8249 89
all 8250
imp 8251 89
* 1 8248
+ 8253 5
= 475 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8252 8259
imp 8260 89
imp 8261 792
imp 8262 89
imp 8263 89
imp 1598 8264
imp 8265 89
imp 8266 89
imp 1555 8267
imp 8268 89
imp 8269 89
imp 8246 8270
imp 8271 89
imp 8272 89
imp 8219 8273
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
imp 8205 8290
imp 8205 89
imp 8292 191
imp 8293 89
imp 8291 8294
imp 8295 89
imp 8296 1650
imp 8297 89
imp 8298 89
imp 8201 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8190 8307
all 8308
all 8309
all 8310
* 1059 932
s 8312
= 7 8313
imp 8314 89
all 8315
imp 8316 89
* 1 8313
+ 8318 5
= 3010 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8317 8324
imp 8325 89
imp 8326 792
imp 8327 89
imp 8328 89
imp 1058 8329
imp 8330 89
imp 8331 89
imp 719 8332
imp 8333 89
imp 8334 89
imp 1028 8335
imp 8336 89
imp 8337 89
imp 922 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 905 8355
imp 8356 1107
imp 8357 89
imp 8358 846
imp 8359 89
imp 8360 89
imp 336 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 898 8369
all 8370
imp 8371 89
imp 894 8372
imp 8373 89
imp 8374 89
imp 371 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 1146 5498
imp 8384 89
imp 8385 89
imp 371 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
* 744 475
s 8395
= 7 8396
imp 8397 89
all 8398
imp 8399 89
* 1 8396
+ 8401 5
= 940 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8400 8407
imp 8408 89
imp 8409 792
imp 8410 89
imp 8411 89
imp 1598 8412
imp 8413 89
imp 8414 89
imp 1555 8415
imp 8416 89
imp 8417 89
imp 1485 8418
imp 8419 89
imp 8420 89
imp 1394 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 1378 8438
imp 8439 1646
imp 8440 89
imp 8441 1650
imp 8442 89
imp 8443 89
imp 8394 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8383 8452
all 8453
all 8454
all 8455
all 8456
= 1183 1067
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 1065 8462
imp 8463 89
imp 8464 792
imp 8465 89
imp 8466 89
imp 1058 8467
imp 8468 89
imp 8469 89
imp 719 8470
imp 8471 89
imp 8472 89
imp 1028 8473
imp 8474 89
imp 8475 89
imp 922 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 905 8493
imp 8494 1107
imp 8495 89
imp 8496 846
imp 8497 89
imp 8498 89
imp 336 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 898 8507
all 8508
imp 8509 89
imp 894 8510
imp 8511 89
imp 8512 89
imp 371 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 1146 5627
imp 8522 89
imp 8523 89
imp 371 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
= 446 1606
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 1604 8537
imp 8538 89
imp 8539 792
imp 8540 89
imp 8541 89
imp 1598 8542
imp 8543 89
imp 8544 89
imp 1555 8545
imp 8546 89
imp 8547 89
imp 1485 8548
imp 8549 89
imp 8550 89
imp 1394 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 1378 8568
imp 8569 1646
imp 8570 89
imp 8571 1650
imp 8572 89
imp 8573 89
imp 8532 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8521 8582
all 8583
all 8584
all 8585
all 8586
all 8587
spec 1668 540 3449
spec 8588 389 8589
spec 8457 548 8590
spec 8311 240 8591
spec 8070 127 8592
spec 7816 3220 8593
spec 7726 5 8594
imp 7264 6361
imp 8596 89
imp 8597 89
imp 371 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
+ 112 168
s 3220
+ 127 261
= 8609 1
+ 51 3447
= 1 2763
= 2763 1
+ 3447 51
+ 3451 51
= 8615 1
+ 51 112
+ 17 8617
+ 112 356
+ 51 113
= 8619 8620
spec 6590 51 6591
spec 8621 112 8622
+ 112 51
+ 17 8624
+ 127 51
+ 112 8626
= 8627 113
spec 3455 51 3456
refl 8625
law 8630
subst 8628 8624 8617 8629 8631
spec 6603 51 6608
subst 8616 8625 8618 8632 8633
subst 8616 8618 8611 8623 8634
s 3447
= 1 8615
+ 3447 0
s 8638
+ 3451 0
s 8640
= 8641 193
add0 3447
law 8643
refl 8639
law 8645
subst 8642 8638 3447 8644 8646
addS 3447 0
law 8648
subst 8616 8639 8636 8647 8649
refl 8614
law 8651
subst 8637 8614 8636 8650 8652
= 2763 193
refl 8608
law 8655
subst 8654 3220 3447 3457 8656
subst 8613 8636 8614 8653 8657
subst 8613 8614 8611 8635 8658
subst 8612 8608 8611 8659 8656
+ 51 17
+ 112 8661
+ 127 8617
= 8663 1
+ 51 3220
+ 51 2762
= 8666 356
refl 8665
law 8668
subst 8667 3220 3447 3457 8669
+ 127 356
+ 51 128
= 8671 8672
spec 6564 51 6565
spec 8673 17 8674
subst 8664 8665 8611 8670 8675
= 8609 128
= 261 1
+ 17 51
spec 6571 51 6572
= 1 8624
= 8624 1
s 7279
+ 112 0
s 8684
= 8685 193
refl 8683
law 8687
subst 8686 7279 17 7281 8688
addS 17 0
law 8690
subst 8682 8683 168 8689 8691
refl 8679
law 8693
subst 8681 8679 168 8692 8694
subst 8678 8679 8661 8680 8695
refl 8607
law 8697
subst 8677 168 8661 8696 8698
subst 8610 8662 8611 8676 8699
subst 8610 8611 8608 8660 8700
subst 8606 8607 8608 8701 3449
mp 7520 8595 8702
= 112 17
= 127 1
= 13 112
= 1 17
= 474 2421
imp 8708 89
all 8709
imp 8710 89
+ 2426 240
= 17 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
imp 8719 4034
imp 8720 89
imp 8721 89
imp 371 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
= 474 7557
imp 8731 89
all 8732
imp 8733 89
+ 7562 240
= 17 8735
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 8734 8740
imp 8741 89
imp 8742 7577
imp 8743 89
imp 8744 89
imp 371 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 4319 6741
imp 8753 8754
= 7 3239
imp 8756 89
all 8757
imp 8758 89
imp 8759 4740
all 8760
imp 8761 89
imp 3327 8762
imp 8763 89
imp 8764 89
imp 371 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
= 372 746
imp 8774 89
all 8775
imp 8776 89
+ 751 112
= 17 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8777 8783
imp 8784 89
= 7 405
imp 8786 89
all 8787
imp 8788 89
imp 8789 4740
all 8790
imp 8791 89
imp 8785 8792
imp 8793 89
imp 8794 89
imp 371 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 104
imp 8773 8804
all 8805
spec 8806 5 3449
spec 8755 17 8807
mp 7324 8808 3449
mp 8730 8809 3449
refl 5
law 8811
subst 8707 5 17 8810 8812
= 113 112
= 1 5
imp 7714 191
all 5961
spec 8817 127 3449
spec 8816 1 8818
mp 7473 8819 3449
refl 1
law 8821
subst 8815 1 0 8820 8822
subst 8814 0 1 8823 7281
subst 8706 17 5 8813 8824
subst 8705 8 17 8825 3449
intro 8826
mp 7474 3449 3449
intro 8828
intro 8829
mp 7476 3449 8830
intro 8831
dne 8832
mp 7474 8827 8833
intro 8834
mp 7473 3449 3449
intro 8836
intro 8837
mp 7476 3449 8838
intro 8839
dne 8840
mp 7473 8835 8841
intro 8842
mp 7477 3449 3449
intro 8844
intro 8845
mp 7479 3449 8846
intro 8847
dne 8848
mp 7477 8843 8849
intro 8850
mp 7324 3449 3449
intro 8852
intro 8853
mp 7479 3449 8854
intro 8855
dne 8856
mp 7324 8851 8857
intro 8858
mp 7480 8859 3449
mp 8704 3449 8860
intro 8861
gen 8862
mp 7482 3449 8863
intro 8864
dne 8865
mp 37 3449 8866
intro 8867
gen 8868
mp 7485 8703 8869
intro 8870
dne 8871
intro 8872
intro 8873
gen 8874
gen 8875
intro 8876
gen 8877
mp 6677 7289 8878
intro 8879
gen 8880
gen 8881
gen 8882
gen 8883
gen 8884
gen 8885
mp 3433 6636 8886
intro 8887
s 241
* 8889 5
s 8890
= 239 8891
imp 8892 89
all 8893
imp 8894 89
* 1 8891
+ 8896 127
= 17 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8895 8902
imp 8903 89
= 7 549
imp 8905 89
all 8906
imp 8907 89
imp 8908 3184
all 8909
imp 8910 89
imp 8904 8911
imp 8912 89
imp 8913 89
imp 371 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
= 372 8891
imp 8923 89
all 8924
imp 8925 89
+ 8896 112
= 17 8927
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8926 8932
imp 8933 89
imp 8934 8911
imp 8935 89
imp 8936 89
imp 371 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 104
imp 8922 8946
all 8947
all 8948
imp 3213 8949
all 8950
= 239 358
imp 8952 89
all 8953
imp 8954 89
+ 363 127
= 17 8956
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 8955 8961
imp 8962 89
imp 388 1120
all 8964
imp 8965 89
imp 8963 8966
imp 8967 89
imp 8968 89
imp 371 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 384 8966
imp 8978 89
imp 8979 89
imp 371 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 104
imp 8977 8989
all 8990
all 8991
ind 3213
imp 388 3184
all 8994
imp 8995 89
imp 384 8996
imp 8997 89
imp 8998 89
imp 371 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 191
= 392 398
imp 9009 89
all 9010
imp 9011 89
= 399 430
imp 9013 89
all 9014
imp 9015 89
= 406 655
imp 9016 9017
= 1165 398
imp 9019 89
all 9020
imp 9021 89
imp 9022 415
imp 9023 89
imp 9018 9024
imp 9025 89
= 1175 398
imp 9027 89
all 9028
imp 9029 89
imp 9030 426
= 429 475
imp 1218 585
imp 9033 89
imp 9034 89
imp 9032 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 9016 9049
imp 9050 89
imp 9031 9051
imp 9052 89
* 772 511
s 9054
= 7 9055
imp 9056 89
all 9057
imp 9058 89
* 1 9055
+ 9060 5
= 976 9061
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 9059 9066
imp 9067 89
imp 9068 792
imp 9069 89
imp 9070 89
imp 1296 9071
imp 9072 89
imp 9073 89
imp 719 9074
imp 9075 89
imp 9076 89
imp 9053 9077
imp 9078 89
imp 9079 89
imp 9026 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9012 9097
imp 9012 89
imp 9099 191
imp 9100 89
imp 9098 9101
imp 9102 89
imp 9103 846
imp 9104 89
imp 9105 89
imp 336 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 388 9114
all 9115
imp 9116 89
imp 384 9117
imp 9118 89
imp 9119 89
imp 371 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9128 191
all 9129
= 392 407
imp 9131 89
all 9132
imp 9133 89
= 399 511
imp 9135 89
all 9136
imp 9137 89
= 406 430
imp 9138 9139
= 3534 398
imp 9141 89
all 9142
imp 9143 89
imp 9144 415
imp 9145 89
imp 9140 9146
imp 9147 89
= 3543 398
imp 9149 89
all 9150
imp 9151 89
imp 9152 426
= 429 940
imp 3586 585
imp 9155 89
imp 9156 89
imp 9154 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9138 9171
imp 9172 89
imp 9153 9173
imp 9174 89
* 772 976
s 9176
= 7 9177
imp 9178 89
all 9179
imp 9180 89
* 1 9177
+ 9182 5
= 475 9183
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9181 9188
imp 9189 89
imp 9190 792
imp 9191 89
imp 9192 89
imp 771 9193
imp 9194 89
imp 9195 89
imp 719 9196
imp 9197 89
imp 9198 89
imp 9175 9199
imp 9200 89
imp 9201 89
imp 9148 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9134 9219
imp 9134 89
imp 9221 191
imp 9222 89
imp 9220 9223
imp 9224 89
imp 9225 846
imp 9226 89
imp 9227 89
imp 336 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 388 9236
all 9237
imp 9238 89
imp 384 9239
imp 9240 89
imp 9241 89
imp 371 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9250 191
all 9251
all 9252
* 772 475
s 9254
= 7 9255
imp 9256 89
all 9257
imp 9258 89
* 1 9255
+ 9260 5
= 940 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9259 9266
imp 9267 89
imp 9268 792
imp 9269 89
imp 9270 89
imp 771 9271
imp 9272 89
imp 9273 89
imp 719 9274
imp 9275 89
imp 9276 89
imp 606 9277
imp 9278 89
imp 9279 89
imp 419 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 397 9297
imp 9298 825
imp 9299 89
imp 9300 846
imp 9301 89
imp 9302 89
imp 336 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 388 9311
all 9312
imp 9313 89
imp 384 9314
imp 9315 89
imp 9316 89
imp 371 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 191
all 9326
all 9327
all 9328
= 446 780
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 778 9334
imp 9335 89
imp 9336 792
imp 9337 89
imp 9338 89
imp 771 9339
imp 9340 89
imp 9341 89
imp 719 9342
imp 9343 89
imp 9344 89
imp 606 9345
imp 9346 89
imp 9347 89
imp 419 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 397 9365
imp 9366 825
imp 9367 89
imp 9368 846
imp 9369 89
imp 9370 89
imp 336 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 388 9379
all 9380
imp 9381 89
imp 384 9382
imp 9383 89
imp 9384 89
imp 371 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 191
all 9394
all 9395
all 9396
all 9397
spec 877 548 3449
spec 9398 240 9399
spec 9329 127 9400
spec 9253 112 9401
spec 9130 17 9402
spec 9008 1 9403
mp 8988 9404 3449
subst 8815 1 0 9405 8822
spec 9008 5 9403
mp 8977 9407 3449
subst 6741 0 1 9406 9408
intro 9409
intro 9410
gen 9411
gen 9412
mp 8992 8993 9413
+ 3376 1
= 9415 540
imp 9416 89
all 9417
imp 9418 89
= 2776 407
imp 9420 89
all 9421
imp 9422 89
+ 743 127
= 9424 398
imp 9423 9425
= 906 405
imp 9427 89
all 9428
imp 9429 89
imp 9430 415
imp 9431 89
imp 9426 9432
imp 9433 89
+ 1059 1
= 9435 405
imp 9436 89
all 9437
imp 9438 89
imp 9439 426
= 4535 655
= 474 979
imp 9442 89
all 9443
imp 9444 89
+ 984 240
= 17 9446
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 9445 9451
imp 9452 89
imp 9453 89
imp 975 9454
imp 9455 89
imp 9456 89
imp 445 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
= 239 2800
imp 9466 89
all 9467
imp 9468 89
+ 2805 127
= 17 9470
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 9469 9475
imp 9476 89
imp 9477 89
imp 2798 9478
imp 9479 89
imp 9480 89
imp 445 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 582
imp 9490 89
imp 9491 89
imp 9465 9492
imp 9493 89
imp 9494 89
imp 9441 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9423 9509
imp 9510 89
imp 9440 9511
imp 9512 89
= 474 743
imp 9514 89
all 9515
imp 9516 89
imp 9517 611
= 1379 240
imp 9519 89
all 9520
imp 9521 89
= 1401 540
imp 1461 695
imp 9524 89
imp 9525 89
imp 654 9526
imp 9527 89
imp 9528 89
imp 9523 9529
imp 9530 89
imp 9531 89
all 9532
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
imp 9522 9543
imp 9544 89
imp 9518 9545
imp 9546 89
* 5 655
s 9548
+ 9549 1
= 9550 456
imp 9551 89
all 9552
imp 9553 89
+ 461 9548
= 127 9555
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9554 9560
imp 9561 89
imp 307 9562
imp 2314 9563
all 9564
all 9565
imp 9566 2333
imp 9567 89
imp 9568 89
imp 445 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
* 627 400
s 9578
= 7 9579
imp 9580 89
all 9581
imp 9582 89
* 1 9579
+ 9584 5
= 428 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9583 9590
imp 9591 89
imp 9592 792
imp 9593 89
imp 9594 89
imp 9577 9595
imp 9596 89
imp 9597 89
imp 9547 9598
imp 9599 89
imp 9600 89
imp 9513 9601
imp 9602 89
imp 9603 89
imp 9434 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9419 9621
imp 9419 89
imp 9623 191
imp 9624 89
imp 9622 9625
imp 9626 89
imp 9627 7475
imp 9628 89
imp 9629 89
imp 6766 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
s 549
* 9638 5
s 9639
= 372 9640
imp 9641 89
all 9642
imp 9643 89
* 1 9640
+ 9645 112
= 17 9646
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 9644 9651
imp 9652 89
= 7 2263
imp 9654 89
all 9655
imp 9656 89
imp 9657 1357
all 9658
imp 9659 89
imp 9653 9660
imp 9661 89
imp 9662 89
imp 371 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 2434 4034
imp 9672 89
imp 9673 89
imp 371 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
+ 7502 1
= 9683 393
imp 9684 89
all 9685
imp 9686 89
= 474 405
imp 9688 89
all 9689
imp 9690 89
imp 9691 611
= 2776 240
imp 9693 89
all 9694
imp 9695 89
= 4535 540
imp 9489 695
imp 9698 89
imp 9699 89
imp 654 9700
imp 9701 89
imp 9702 89
imp 9697 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9696 9717
imp 9718 89
imp 9692 9719
imp 9720 89
imp 2280 739
all 9722
all 9723
= 239 2285
imp 9725 89
all 9726
imp 9727 89
+ 2290 127
= 17 9729
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 9728 9734
imp 9735 89
imp 9736 89
imp 9724 9737
imp 9738 89
imp 9739 89
imp 445 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9748 795
imp 9749 89
imp 9750 89
imp 9721 9751
imp 9752 89
imp 9753 89
imp 606 9754
imp 9755 89
imp 9756 89
imp 419 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9687 9774
imp 9687 89
imp 9776 191
imp 9777 89
imp 9775 9778
imp 9779 89
imp 9780 1650
imp 9781 89
imp 9782 89
imp 9682 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9671 9791
imp 898 3725
all 9793
imp 9794 89
imp 894 9795
imp 9796 89
imp 9797 89
imp 371 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 1150 4275
all 9807
imp 9808 89
imp 1146 9809
imp 9810 89
imp 9811 89
imp 371 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
s 2773
+ 9821 1
= 9822 743
imp 9823 89
all 9824
imp 9825 89
imp 623 1044
all 9827
all 9828
imp 9829 1587
imp 9830 89
imp 9831 89
imp 445 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 1077
imp 9841 89
imp 9842 89
imp 1555 9843
imp 9844 89
imp 9845 89
imp 1028 9846
imp 9847 89
imp 9848 89
imp 922 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9826 9866
imp 9826 89
imp 9868 191
imp 9869 89
imp 9867 9870
imp 9871 89
imp 9872 1650
imp 9873 89
imp 9874 89
imp 9820 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9806 9883
all 9884
= 901 400
imp 9886 89
all 9887
imp 9888 89
= 906 976
imp 9890 89
all 9891
imp 9892 89
= 911 511
imp 9893 9894
= 3810 407
imp 9896 89
all 9897
imp 9898 89
imp 9899 415
imp 9900 89
imp 9895 9901
imp 9902 89
= 3819 407
imp 9904 89
all 9905
imp 9906 89
imp 9907 426
= 930 446
imp 3862 1007
imp 9910 89
imp 9911 89
imp 9909 9912
imp 9913 89
imp 9914 89
all 9915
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
imp 9893 9926
imp 9927 89
imp 9908 9928
imp 9929 89
* 1059 475
s 9931
= 7 9932
imp 9933 89
all 9934
imp 9935 89
* 1 9932
+ 9937 5
= 940 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 9936 9943
imp 9944 89
imp 9945 792
imp 9946 89
imp 9947 89
imp 3940 9948
imp 9949 89
imp 9950 89
imp 719 9951
imp 9952 89
imp 9953 89
imp 9930 9954
imp 9955 89
imp 9956 89
imp 9903 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9889 9974
imp 9889 89
imp 9976 191
imp 9977 89
imp 9975 9978
imp 9979 89
imp 9980 846
imp 9981 89
imp 9982 89
imp 336 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 898 9991
all 9992
imp 9993 89
imp 894 9994
imp 9995 89
imp 9996 89
imp 371 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
= 1153 655
imp 10006 89
all 10007
imp 10008 89
= 914 940
imp 10010 89
all 10011
imp 10012 89
= 1162 475
imp 10013 10014
= 4549 428
imp 10016 89
all 10017
imp 10018 89
imp 10019 415
imp 10020 89
imp 10015 10021
imp 10022 89
= 4558 428
imp 10024 89
all 10025
imp 10026 89
imp 10027 426
= 1181 3010
imp 4601 1245
imp 10030 89
imp 10031 89
imp 10029 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10013 10046
imp 10047 89
imp 10028 10048
imp 10049 89
* 923 446
s 10051
= 7 10052
imp 10053 89
all 10054
imp 10055 89
* 1 10052
+ 10057 5
= 932 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10056 10063
imp 10064 89
imp 10065 792
imp 10066 89
imp 10067 89
imp 4679 10068
imp 10069 89
imp 10070 89
imp 719 10071
imp 10072 89
imp 10073 89
imp 10050 10074
imp 10075 89
imp 10076 89
imp 10023 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10009 10094
imp 10009 89
imp 10096 191
imp 10097 89
imp 10095 10098
imp 10099 89
imp 10100 846
imp 10101 89
imp 10102 89
imp 336 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 1150 10111
all 10112
imp 10113 89
imp 1146 10114
imp 10115 89
imp 10116 89
imp 371 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
= 1374 405
imp 10126 89
all 10127
imp 10128 89
= 1379 655
imp 10130 89
all 10131
imp 10132 89
= 1384 428
imp 10133 10134
= 2993 743
imp 10136 89
all 10137
imp 10138 89
imp 10139 415
imp 10140 89
imp 10135 10141
imp 10142 89
= 3002 743
imp 10144 89
all 10145
imp 10146 89
imp 10147 426
= 1401 976
imp 3045 1464
imp 10150 89
imp 10151 89
imp 10149 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10133 10166
imp 10167 89
imp 10148 10168
imp 10169 89
* 744 430
s 10171
= 7 10172
imp 10173 89
all 10174
imp 10175 89
* 1 10172
+ 10177 5
= 511 10178
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 10176 10183
imp 10184 89
imp 10185 792
imp 10186 89
imp 10187 89
imp 7771 10188
imp 10189 89
imp 10190 89
imp 1555 10191
imp 10192 89
imp 10193 89
imp 10170 10194
imp 10195 89
imp 10196 89
imp 10143 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10129 10214
imp 10129 89
imp 10216 191
imp 10217 89
imp 10215 10218
imp 10219 89
imp 10220 1650
imp 10221 89
imp 10222 89
imp 10125 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10005 10231
all 10232
all 10233
imp 1058 7879
imp 10235 89
imp 10236 89
imp 719 10237
imp 10238 89
imp 10239 89
imp 7861 10240
imp 10241 89
imp 10242 89
imp 7834 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 7820 10260
imp 10261 7909
imp 10262 89
imp 10263 846
imp 10264 89
imp 10265 89
imp 336 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 898 10274
all 10275
imp 10276 89
imp 894 10277
imp 10278 89
imp 10279 89
imp 371 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 1296 5017
imp 10289 89
imp 10290 89
imp 719 10291
imp 10292 89
imp 10293 89
imp 4969 10294
imp 10295 89
imp 10296 89
imp 4905 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 4890 10314
imp 10315 5047
imp 10316 89
imp 10317 846
imp 10318 89
imp 10319 89
imp 336 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 1150 10328
all 10329
imp 10330 89
imp 1146 10331
imp 10332 89
imp 10333 89
imp 371 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 1598 8024
imp 10343 89
imp 10344 89
imp 1555 10345
imp 10346 89
imp 10347 89
imp 7992 10348
imp 10349 89
imp 10350 89
imp 7965 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 7951 10368
imp 10369 8054
imp 10370 89
imp 10371 1650
imp 10372 89
imp 10373 89
imp 10342 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10288 10382
all 10383
all 10384
all 10385
imp 1028 8139
imp 10387 89
imp 10388 89
imp 922 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 905 10406
imp 10407 1107
imp 10408 89
imp 10409 846
imp 10410 89
imp 10411 89
imp 336 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 898 10420
all 10421
imp 10422 89
imp 894 10423
imp 10424 89
imp 10425 89
imp 371 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 1266 5300
imp 10435 89
imp 10436 89
imp 1173 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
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
imp 1157 10454
imp 10455 1344
imp 10456 89
imp 10457 846
imp 10458 89
imp 10459 89
imp 336 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 1150 10468
all 10469
imp 10470 89
imp 1146 10471
imp 10472 89
imp 10473 89
imp 371 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 1485 8270
imp 10483 89
imp 10484 89
imp 1394 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 1378 10502
imp 10503 1646
imp 10504 89
imp 10505 1650
imp 10506 89
imp 10507 89
imp 10482 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10434 10516
all 10517
all 10518
all 10519
all 10520
= 3010 1067
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 1065 10526
imp 10527 89
imp 10528 792
imp 10529 89
imp 10530 89
imp 1058 10531
imp 10532 89
imp 10533 89
imp 719 10534
imp 10535 89
imp 10536 89
imp 1028 10537
imp 10538 89
imp 10539 89
imp 922 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 905 10557
imp 10558 1107
imp 10559 89
imp 10560 846
imp 10561 89
imp 10562 89
imp 336 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 898 10571
all 10572
imp 10573 89
imp 894 10574
imp 10575 89
imp 10576 89
imp 371 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
= 3551 1304
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 1302 10590
imp 10591 89
imp 10592 792
imp 10593 89
imp 10594 89
imp 1296 10595
imp 10596 89
imp 10597 89
imp 719 10598
imp 10599 89
imp 10600 89
imp 1266 10601
imp 10602 89
imp 10603 89
imp 1173 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 1157 10621
imp 10622 1344
imp 10623 89
imp 10624 846
imp 10625 89
imp 10626 89
imp 336 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 1150 10635
all 10636
imp 10637 89
imp 1146 10638
imp 10639 89
imp 10640 89
imp 371 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
= 940 1606
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 1604 10654
imp 10655 89
imp 10656 792
imp 10657 89
imp 10658 89
imp 1598 10659
imp 10660 89
imp 10661 89
imp 1555 10662
imp 10663 89
imp 10664 89
imp 1485 10665
imp 10666 89
imp 10667 89
imp 1394 10668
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
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 1378 10685
imp 10686 1646
imp 10687 89
imp 10688 1650
imp 10689 89
imp 10690 89
imp 10649 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10585 10699
all 10700
all 10701
all 10702
all 10703
all 10704
spec 1668 389 3449
spec 10705 548 10706
spec 10521 240 10707
spec 10386 127 10708
spec 10234 112 10709
spec 9885 17 10710
spec 9792 5 10711
mp 8922 10712 3449
imp 2549 4308
imp 10714 89
imp 10715 89
imp 371 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
+ 7290 1
= 10725 743
imp 10726 89
all 10727
imp 10728 89
= 474 398
imp 10730 89
all 10731
imp 10732 89
imp 10733 611
= 399 240
imp 10735 89
all 10736
imp 10737 89
= 429 540
imp 539 695
imp 10740 89
imp 10741 89
imp 654 10742
imp 10743 89
imp 10744 89
imp 10739 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10738 10759
imp 10760 89
imp 10734 10761
imp 10762 89
imp 659 1044
all 10764
all 10765
imp 10766 678
imp 10767 89
imp 10768 89
imp 445 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 1077
imp 10778 89
imp 10779 89
imp 10763 10780
imp 10781 89
imp 10782 89
imp 1028 10783
imp 10784 89
imp 10785 89
imp 922 10786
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
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10729 10803
imp 10729 89
imp 10805 191
imp 10806 89
imp 10804 10807
imp 10808 89
= 127 8
imp 10810 89
imp 10809 10811
imp 10812 89
imp 10813 89
imp 10724 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
all 10820
s 2263
* 10822 5
s 10823
= 474 10824
imp 10825 89
all 10826
imp 10827 89
* 1 10824
+ 10829 240
= 17 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 10828 10835
imp 10836 89
= 7 2419
imp 10838 89
all 10839
imp 10840 89
imp 10841 3725
all 10842
imp 10843 89
imp 10837 10844
imp 10845 89
imp 10846 89
imp 371 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
s 2419
* 10856 5
s 10857
= 372 10858
imp 10859 89
all 10860
imp 10861 89
* 1 10858
+ 10863 112
= 17 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10862 10869
imp 10870 89
= 7 2384
imp 10872 89
all 10873
imp 10874 89
imp 10875 4001
all 10876
imp 10877 89
imp 10871 10878
imp 10879 89
imp 10880 89
imp 371 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 759 8792
imp 10890 89
imp 10891 89
imp 371 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
+ 7555 1
= 10901 405
imp 10902 89
all 10903
imp 10904 89
= 474 407
imp 10906 89
all 10907
imp 10908 89
imp 10909 611
= 906 240
imp 10911 89
all 10912
imp 10913 89
= 930 540
imp 1004 695
imp 10916 89
imp 10917 89
imp 654 10918
imp 10919 89
imp 10920 89
imp 10915 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10914 10935
imp 10936 89
imp 10910 10937
imp 10938 89
imp 1501 3109
all 10940
all 10941
imp 10942 1520
imp 10943 89
imp 10944 89
imp 445 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 10953 3141
imp 10954 89
imp 10955 89
imp 10939 10956
imp 10957 89
imp 10958 89
imp 3093 10959
imp 10960 89
imp 10961 89
imp 3001 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10905 10979
imp 10905 89
imp 10981 191
imp 10982 89
imp 10980 10983
imp 10984 89
imp 10985 1650
imp 10986 89
imp 10987 89
imp 10900 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10889 10996
imp 898 4275
all 10998
imp 10999 89
imp 894 11000
imp 11001 89
imp 11002 89
imp 371 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
s 429
+ 11012 1
= 11013 430
imp 11014 89
all 11015
imp 11016 89
= 4084 446
imp 11018 89
all 11019
imp 11020 89
+ 976 127
= 11022 940
imp 11021 11023
= 4897 475
imp 11025 89
all 11026
imp 11027 89
imp 11028 415
imp 11029 89
imp 11024 11030
imp 11031 89
= 4906 475
imp 11033 89
all 11034
imp 11035 89
imp 11036 426
+ 932 112
= 11038 1183
= 239 4111
imp 11040 89
all 11041
imp 11042 89
+ 4116 127
= 17 11044
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 11043 11049
imp 11050 89
imp 11051 89
imp 4108 11052
imp 11053 89
imp 11054 89
imp 445 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11063 582
imp 11064 89
imp 11065 89
imp 4948 11066
imp 11067 89
imp 11068 89
imp 11039 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11021 11083
imp 11084 89
imp 11037 11085
imp 11086 89
* 476 932
s 11088
= 7 11089
imp 11090 89
all 11091
imp 11092 89
* 1 11089
+ 11094 5
= 3010 11095
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 11093 11100
imp 11101 89
imp 11102 792
imp 11103 89
imp 11104 89
imp 4999 11105
imp 11106 89
imp 11107 89
imp 719 11108
imp 11109 89
imp 11110 89
imp 11087 11111
imp 11112 89
imp 11113 89
imp 11032 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11017 11131
imp 11017 89
imp 11133 191
imp 11134 89
imp 11132 11135
imp 11136 89
imp 11137 846
imp 11138 89
imp 11139 89
imp 336 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 1150 11148
all 11149
imp 11150 89
imp 1146 11151
imp 11152 89
imp 11153 89
imp 371 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
s 9424
+ 11163 1
= 11164 398
imp 11165 89
all 11166
imp 11167 89
imp 8006 1314
imp 11169 89
imp 11170 89
imp 1555 11171
imp 11172 89
imp 11173 89
imp 1266 11174
imp 11175 89
imp 11176 89
imp 1173 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11168 11194
imp 11168 89
imp 11196 191
imp 11197 89
imp 11195 11198
imp 11199 89
imp 11200 1650
imp 11201 89
imp 11202 89
imp 11162 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11011 11211
all 11212
imp 4679 8133
imp 11214 89
imp 11215 89
imp 719 11216
imp 11217 89
imp 11218 89
imp 8115 11219
imp 11220 89
imp 11221 89
imp 8088 11222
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
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 8074 11239
imp 11240 8163
imp 11241 89
imp 11242 846
imp 11243 89
imp 11244 89
imp 336 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 898 11253
all 11254
imp 11255 89
imp 894 11256
imp 11257 89
imp 11258 89
imp 371 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
* 5 3551
s 11268
+ 11269 1
= 11270 456
imp 11271 89
all 11272
imp 11273 89
+ 461 11268
= 127 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 11274 11280
imp 11281 89
imp 307 11282
imp 723 11283
all 11284
all 11285
imp 11286 760
imp 11287 89
imp 11288 89
imp 445 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 5294
imp 11298 89
imp 11299 89
imp 719 11300
imp 11301 89
imp 11302 89
imp 5276 11303
imp 11304 89
imp 11305 89
imp 5212 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 5197 11323
imp 11324 5324
imp 11325 89
imp 11326 846
imp 11327 89
imp 11328 89
imp 336 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 1150 11337
all 11338
imp 11339 89
imp 1146 11340
imp 11341 89
imp 11342 89
imp 371 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 623 3650
all 11352
all 11353
imp 11354 1587
imp 11355 89
imp 11356 89
imp 445 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 8264
imp 11366 89
imp 11367 89
imp 1555 11368
imp 11369 89
imp 11370 89
imp 8246 11371
imp 11372 89
imp 11373 89
imp 8219 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 8205 11391
imp 11392 8294
imp 11393 89
imp 11394 1650
imp 11395 89
imp 11396 89
imp 11351 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 11267 11405
all 11406
all 11407
= 901 430
imp 11409 89
all 11410
imp 11411 89
= 906 446
imp 11413 89
all 11414
imp 11415 89
= 911 940
imp 11416 11417
= 4897 407
imp 11419 89
all 11420
imp 11421 89
imp 11422 415
imp 11423 89
imp 11418 11424
imp 11425 89
= 4906 407
imp 11427 89
all 11428
imp 11429 89
imp 11430 426
= 930 1183
imp 4948 1007
imp 11433 89
imp 11434 89
imp 11432 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11416 11449
imp 11450 89
imp 11431 11451
imp 11452 89
imp 11453 8335
imp 11454 89
imp 11455 89
imp 11426 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11412 11473
imp 11412 89
imp 11475 191
imp 11476 89
imp 11474 11477
imp 11478 89
imp 11479 846
imp 11480 89
imp 11481 89
imp 336 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 898 11490
all 11491
imp 11492 89
imp 894 11493
imp 11494 89
imp 11495 89
imp 371 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
= 1153 976
imp 11505 89
all 11506
imp 11507 89
= 914 3010
imp 11509 89
all 11510
imp 11511 89
= 1162 932
imp 11512 11513
+ 3010 1
= 11515 428
imp 11516 89
all 11517
imp 11518 89
imp 11519 415
imp 11520 89
imp 11514 11521
imp 11522 89
+ 3559 1
= 11524 428
imp 11525 89
all 11526
imp 11527 89
imp 11528 426
= 1181 3827
v n32
= 169 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 470
all 11536
all 11537
s 4913
* 11539 5
s 11540
= 474 11541
imp 11542 89
all 11543
imp 11544 89
* 1 11541
+ 11546 240
= 17 11547
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 11545 11552
imp 11553 89
imp 11554 89
imp 11538 11555
imp 11556 89
imp 11557 89
imp 445 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 1245
imp 11567 89
imp 11568 89
imp 11530 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11512 11583
imp 11584 89
imp 11529 11585
imp 11586 89
imp 11587 5447
imp 11588 89
imp 11589 89
imp 11523 11590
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
imp 11604 89
all 11605
imp 11606 89
imp 11508 11607
imp 11508 89
imp 11609 191
imp 11610 89
imp 11608 11611
imp 11612 89
imp 11613 846
imp 11614 89
imp 11615 89
imp 336 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 1150 11624
all 11625
imp 11626 89
imp 1146 11627
imp 11628 89
imp 11629 89
imp 371 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
= 1374 400
imp 11639 89
all 11640
imp 11641 89
= 1379 976
imp 11643 89
all 11644
imp 11645 89
= 1384 511
imp 11646 11647
= 3810 743
imp 11649 89
all 11650
imp 11651 89
imp 11652 415
imp 11653 89
imp 11648 11654
imp 11655 89
= 3819 743
imp 11657 89
all 11658
imp 11659 89
imp 11660 426
= 1401 446
imp 3862 1464
imp 11663 89
imp 11664 89
imp 11662 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11646 11679
imp 11680 89
imp 11661 11681
imp 11682 89
imp 11683 8418
imp 11684 89
imp 11685 89
imp 11656 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11642 11703
imp 11642 89
imp 11705 191
imp 11706 89
imp 11704 11707
imp 11708 89
imp 11709 1650
imp 11710 89
imp 11711 89
imp 11638 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11504 11720
all 11721
all 11722
all 11723
* 1059 3010
s 11725
= 7 11726
imp 11727 89
all 11728
imp 11729 89
* 1 11726
+ 11731 5
= 1183 11732
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 11730 11737
imp 11738 89
imp 11739 792
imp 11740 89
imp 11741 89
imp 1058 11742
imp 11743 89
imp 11744 89
imp 719 11745
imp 11746 89
imp 11747 89
imp 1028 11748
imp 11749 89
imp 11750 89
imp 922 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 905 11768
imp 11769 1107
imp 11770 89
imp 11771 846
imp 11772 89
imp 11773 89
imp 336 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 898 11782
all 11783
imp 11784 89
imp 894 11785
imp 11786 89
imp 11787 89
imp 371 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
* 923 3551
s 11797
= 7 11798
imp 11799 89
all 11800
imp 11801 89
* 1 11798
+ 11803 5
= 3827 11804
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
imp 11802 11809
imp 11810 89
imp 11811 792
imp 11812 89
imp 11813 89
imp 1296 11814
imp 11815 89
imp 11816 89
imp 719 11817
imp 11818 89
imp 11819 89
imp 1266 11820
imp 11821 89
imp 11822 89
imp 1173 11823
imp 11824 89
imp 11825 89
all 11826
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
imp 1157 11840
imp 11841 1344
imp 11842 89
imp 11843 846
imp 11844 89
imp 11845 89
imp 336 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
imp 1150 11854
all 11855
imp 11856 89
imp 1146 11857
imp 11858 89
imp 11859 89
imp 371 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
* 744 940
s 11869
= 7 11870
imp 11871 89
all 11872
imp 11873 89
* 1 11870
+ 11875 5
= 446 11876
imp 11877 89
all 11878
imp 11879 89
imp 11880 89
imp 11874 11881
imp 11882 89
imp 11883 792
imp 11884 89
imp 11885 89
imp 1598 11886
imp 11887 89
imp 11888 89
imp 1555 11889
imp 11890 89
imp 11891 89
imp 1485 11892
imp 11893 89
imp 11894 89
imp 1394 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 1378 11912
imp 11913 1646
imp 11914 89
imp 11915 1650
imp 11916 89
imp 11917 89
imp 11868 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11796 11926
all 11927
all 11928
all 11929
all 11930
= 3551 1067
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 1065 11936
imp 11937 89
imp 11938 792
imp 11939 89
imp 11940 89
imp 1058 11941
imp 11942 89
imp 11943 89
imp 719 11944
imp 11945 89
imp 11946 89
imp 1028 11947
imp 11948 89
imp 11949 89
imp 922 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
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
imp 905 11967
imp 11968 1107
imp 11969 89
imp 11970 846
imp 11971 89
imp 11972 89
imp 336 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 898 11981
all 11982
imp 11983 89
imp 894 11984
imp 11985 89
imp 11986 89
imp 371 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
= 4101 1304
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 1302 12000
imp 12001 89
imp 12002 792
imp 12003 89
imp 12004 89
imp 1296 12005
imp 12006 89
imp 12007 89
imp 719 12008
imp 12009 89
imp 12010 89
imp 1266 12011
imp 12012 89
imp 12013 89
imp 1173 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 1157 12031
imp 12032 1344
imp 12033 89
imp 12034 846
imp 12035 89
imp 12036 89
imp 336 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 1150 12045
all 12046
imp 12047 89
imp 1146 12048
imp 12049 89
imp 12050 89
imp 371 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
= 932 1606
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 1604 12064
imp 12065 89
imp 12066 792
imp 12067 89
imp 12068 89
imp 1598 12069
imp 12070 89
imp 12071 89
imp 1555 12072
imp 12073 89
imp 12074 89
imp 1485 12075
imp 12076 89
imp 12077 89
imp 1394 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 1378 12095
imp 12096 1646
imp 12097 89
imp 12098 1650
imp 12099 89
imp 12100 89
imp 12059 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 11995 12109
all 12110
all 12111
all 12112
all 12113
all 12114
spec 1668 393 3449
spec 12115 540 12116
spec 11931 389 12117
spec 11724 548 12118
spec 11408 240 12119
spec 11213 127 12120
spec 10997 17 12121
mp 10855 12122 3449
= 127 112
= 240 127
= 2762 1
= 1 240
refl 127
law 12128
subst 12127 127 8 3449 12129
= 6570 18
= 1 127
= 3499 2386
imp 12133 89
all 12134
imp 12135 89
+ 2391 548
= 17 12137
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
imp 12136 12142
imp 12143 89
imp 12144 4308
imp 12145 89
imp 12146 89
imp 371 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
= 2264 746
imp 12156 89
all 12157
imp 12158 89
+ 751 389
= 17 12160
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 12159 12165
imp 12166 89
imp 12167 8792
imp 12168 89
imp 12169 89
imp 371 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 8803 8705
imp 12178 12179
= 7 398
imp 12181 89
all 12182
imp 12183 89
imp 12184 11148
all 12185
imp 12186 89
imp 1586 12187
imp 12188 89
imp 12189 89
imp 371 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
= 372 629
imp 12199 89
all 12200
imp 12201 89
+ 634 112
= 17 12203
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 12202 12208
imp 12209 89
imp 12210 12187
imp 12211 89
imp 12212 89
imp 371 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 104
imp 12198 12222
all 12223
spec 12224 112 3449
spec 12180 5 12225
mp 12155 12226 3449
mp 10724 12227 3449
refl 112
law 12229
subst 12132 112 5 12228 12230
= 25 18
= 1 112
= 389 790
imp 12234 89
imp 1074 12235
imp 12236 89
imp 12237 89
imp 10777 12238
imp 12239 89
imp 12240 89
imp 10763 12241
imp 12242 89
imp 12243 89
imp 1028 12244
imp 12245 89
imp 12246 89
imp 922 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
imp 10729 12264
imp 10805 611
imp 12266 89
imp 12265 12267
imp 12268 89
= 540 790
imp 12270 89
imp 3138 12271
imp 12272 89
imp 12273 89
imp 10953 12274
imp 12275 89
imp 12276 89
imp 10939 12277
imp 12278 89
imp 12279 89
imp 3093 12280
imp 12281 89
imp 12282 89
imp 3001 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 10905 12300
imp 10981 426
imp 12302 89
imp 12301 12303
imp 12304 89
imp 10985 3773
imp 12305 12306
+ 3312 1
= 12308 398
imp 12309 89
all 12310
imp 12311 89
= 474 400
imp 12313 89
all 12314
imp 12315 89
imp 12316 611
= 410 240
imp 12318 89
all 12319
imp 12320 89
= 3008 540
imp 3069 695
imp 12323 89
imp 12324 89
imp 654 12325
imp 12326 89
imp 12327 89
imp 12322 12328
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
imp 12321 12342
imp 12343 89
imp 12317 12344
imp 12345 89
imp 1430 1282
all 12347
all 12348
imp 12349 1450
imp 12350 89
imp 12351 89
imp 445 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 1311 2896
imp 12361 89
imp 12362 89
imp 12360 12363
imp 12364 89
imp 12365 89
imp 12346 12366
imp 12367 89
imp 12368 89
imp 1266 12369
imp 12370 89
imp 12371 89
imp 1173 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12312 12389
imp 12312 89
imp 12391 2503
imp 12392 89
imp 12390 12393
imp 12394 89
imp 12360 1314
imp 12396 89
imp 12397 89
imp 12346 12398
imp 12399 89
imp 12400 89
imp 1266 12401
imp 12402 89
imp 12403 89
imp 1173 12404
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
imp 12418 89
all 12419
imp 12420 89
imp 12312 12421
imp 12391 191
imp 12423 89
imp 12422 12424
imp 12425 89
imp 12426 104
imp 12395 12427
all 12428
imp 3679 2896
imp 12430 89
imp 12431 89
imp 3664 12432
imp 12433 89
imp 12434 89
imp 719 12435
imp 12436 89
imp 12437 89
imp 3634 12438
imp 12439 89
imp 12440 89
imp 3542 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 3526 12458
imp 3710 2503
imp 12460 89
imp 12459 12461
imp 12462 89
imp 3714 104
imp 12463 12464
all 12465
all 12466
= 2764 400
imp 12468 89
all 12469
imp 12470 89
imp 6180 2896
imp 12472 89
imp 12473 89
imp 3940 12474
imp 12475 89
imp 12476 89
imp 719 12477
imp 12478 89
imp 12479 89
imp 6165 12480
imp 12481 89
imp 12482 89
imp 6138 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12471 12500
imp 12471 89
imp 12502 2503
imp 12503 89
imp 12501 12504
imp 12505 89
imp 3940 6183
imp 12507 89
imp 12508 89
imp 719 12509
imp 12510 89
imp 12511 89
imp 6165 12512
imp 12513 89
imp 12514 89
imp 6138 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
all 12530
imp 12531 89
imp 12471 12532
imp 12502 191
imp 12534 89
imp 12533 12535
imp 12536 89
imp 12537 104
imp 12506 12538
all 12539
all 12540
all 12541
= 2764 428
imp 12543 89
all 12544
imp 12545 89
= 1491 475
imp 12547 89
all 12548
imp 12549 89
= 2773 976
imp 12550 12551
= 4084 393
imp 12553 89
all 12554
imp 12555 89
imp 12556 415
imp 12557 89
imp 12552 12558
imp 12559 89
= 4093 393
imp 12561 89
all 12562
imp 12563 89
imp 12564 426
= 1496 932
imp 4136 2828
imp 12567 89
imp 12568 89
imp 12566 12569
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
imp 12550 12583
imp 12584 89
imp 12565 12585
imp 12586 89
imp 6236 2896
imp 12588 89
imp 12589 89
imp 2879 12590
imp 12591 89
imp 12592 89
imp 719 12593
imp 12594 89
imp 12595 89
imp 12587 12596
imp 12597 89
imp 12598 89
imp 12560 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12546 12616
imp 12546 89
imp 12618 2503
imp 12619 89
imp 12617 12620
imp 12621 89
imp 2879 6239
imp 12623 89
imp 12624 89
imp 719 12625
imp 12626 89
imp 12627 89
imp 12587 12628
imp 12629 89
imp 12630 89
imp 12560 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 12546 12648
imp 12618 191
imp 12650 89
imp 12649 12651
imp 12652 89
imp 12653 104
imp 12622 12654
all 12655
all 12656
all 12657
all 12658
* 2384 446
s 12660
= 7 12661
imp 12662 89
all 12663
imp 12664 89
* 1 12661
+ 12666 5
= 932 12667
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 12665 12672
imp 12673 89
imp 12674 2896
imp 12675 89
imp 12676 89
imp 2879 12677
imp 12678 89
imp 12679 89
imp 719 12680
imp 12681 89
imp 12682 89
imp 2849 12683
imp 12684 89
imp 12685 89
imp 2784 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 2768 12703
imp 12704 2929
imp 12705 89
imp 12674 792
imp 12707 89
imp 12708 89
imp 2879 12709
imp 12710 89
imp 12711 89
imp 719 12712
imp 12713 89
imp 12714 89
imp 2849 12715
imp 12716 89
imp 12717 89
imp 2784 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 2768 12735
imp 12736 2963
imp 12737 89
imp 12738 104
imp 12706 12739
all 12740
all 12741
all 12742
all 12743
all 12744
= 3010 2887
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
imp 2885 12750
imp 12751 89
imp 12752 2896
imp 12753 89
imp 12754 89
imp 2879 12755
imp 12756 89
imp 12757 89
imp 719 12758
imp 12759 89
imp 12760 89
imp 2849 12761
imp 12762 89
imp 12763 89
imp 2784 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 2768 12781
imp 12782 2929
imp 12783 89
imp 12752 792
imp 12785 89
imp 12786 89
imp 2879 12787
imp 12788 89
imp 12789 89
imp 719 12790
imp 12791 89
imp 12792 89
imp 2849 12793
imp 12794 89
imp 12795 89
imp 2784 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
all 12811
imp 12812 89
imp 2768 12813
imp 12814 2963
imp 12815 89
imp 12816 104
imp 12784 12817
all 12818
all 12819
all 12820
all 12821
all 12822
all 12823
spec 2974 405 3449
spec 12824 743 12825
spec 12745 393 12826
spec 12659 540 12827
spec 12542 389 12828
spec 12467 548 12829
spec 12429 17 12830
spec 12307 1 12831
mp 12269 12832 3449
mp 10809 12833 3449
refl 17
law 12835
subst 12233 17 1 12834 12836
refl 8
law 12838
subst 12232 1 17 12837 12839
subst 12131 5 112 12231 12840
subst 12126 8 127 12130 12841
subst 6487 3220 127 12842 3449
intro 12843
mp 10810 3449 3449
intro 12845
intro 12846
mp 10812 3449 12847
intro 12848
dne 12849
mp 10810 12844 12850
intro 12851
mp 10809 3449 3449
intro 12853
intro 12854
mp 10812 3449 12855
intro 12856
dne 12857
mp 10809 12852 12858
intro 12859
mp 10813 3449 3449
intro 12861
intro 12862
mp 10815 3449 12863
intro 12864
dne 12865
mp 10813 12860 12866
intro 12867
mp 10724 3449 3449
intro 12869
intro 12870
mp 10815 3449 12871
intro 12872
dne 12873
mp 10724 12868 12874
intro 12875
mp 10816 12876 3449
mp 12125 3449 12877
intro 12878
gen 12879
mp 10818 3449 12880
intro 12881
dne 12882
mp 12124 3449 12883
intro 12884
gen 12885
mp 10821 12123 12886
intro 12887
dne 12888
intro 12889
mp 9628 3449 8830
intro 12891
dne 12892
mp 7474 12890 12893
intro 12894
mp 9627 3449 3449
intro 12896
intro 12897
mp 9628 3449 12898
intro 12899
dne 12900
mp 9627 12895 12901
intro 12902
mp 9629 3449 3449
intro 12904
intro 12905
mp 9631 3449 12906
intro 12907
dne 12908
mp 9629 12903 12909
intro 12910
mp 6766 3449 3449
intro 12912
intro 12913
mp 9631 3449 12914
intro 12915
dne 12916
mp 6766 12911 12917
intro 12918
mp 9632 12919 3449
mp 8704 3449 12920
intro 12921
gen 12922
mp 9634 3449 12923
intro 12924
dne 12925
mp 37 3449 12926
intro 12927
gen 12928
mp 9637 10713 12929
intro 12930
dne 12931
intro 12932
intro 12933
gen 12934
gen 12935
intro 12936
gen 12937
mp 8951 9414 12938
gen 12939
gen 12940
gen 12941
gen 12942
gen 12943
mp 3219 8888 12944
intro 12945
mp 2962 3449 3449
intro 12947
intro 12948
mp 2964 3449 12949
intro 12950
dne 12951
mp 2927 12952 3449
subst 8815 1 0 12953 8822
mp 2928 3449 3449
intro 12955
intro 12956
mp 2930 3449 12957
intro 12958
dne 12959
mp 2927 12960 3449
subst 6741 0 1 12954 12961
mp 104 3449 12962
intro 12963
mp 2926 3449 3449
intro 12965
intro 12966
mp 2930 3449 12967
intro 12968
dne 12969
mp 2768 12970 3449
= 548 240
= 743 790
imp 12973 89
imp 3138 12974
imp 12975 89
imp 12976 89
imp 10953 12977
imp 12978 89
imp 12979 89
imp 10939 12980
imp 12981 89
imp 12982 89
imp 3093 12983
imp 12984 89
imp 12985 89
imp 3001 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 10905 13003
= 240 0
imp 10981 13005
imp 13006 89
imp 13004 13007
mp 13004 3449 3449
intro 13009
intro 13010
mp 13008 3449 13011
intro 13012
dne 13013
mp 10905 13014 3449
= 389 548
= 540 389
= 393 540
= 743 393
= 405 743
= 398 1
* 540 389
* 13022 548
* 13023 240
* 393 540
* 13025 389
* 13026 548
= 13027 1
= 1 405
refl 743
law 13030
subst 13029 743 790 3449 13031
* 1 540
* 13033 389
* 13034 548
* 127 112
* 13036 17
* 13037 5
= 13035 13038
= 1 393
= 540 0
imp 3006 13041
* 59 398
= 13043 17
imp 13044 89
imp 576 13045
imp 13046 89
imp 13047 89
imp 3069 13048
imp 13049 89
imp 13050 89
imp 3045 13051
imp 13052 89
imp 13053 89
imp 3009 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 2989 13068
imp 13069 89
imp 13042 13070
imp 13071 89
= 393 0
imp 1179 13073
* 59 407
= 13075 17
imp 13076 89
imp 576 13077
imp 13078 89
imp 13079 89
imp 1242 13080
imp 13081 89
imp 13082 89
imp 1218 13083
imp 13084 89
imp 13085 89
imp 1182 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 1161 13100
imp 13101 89
imp 13074 13102
imp 13103 89
imp 1179 191
imp 1242 2469
imp 13106 89
imp 13107 89
imp 1218 13108
imp 13109 89
imp 13110 89
imp 1182 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 1161 13125
imp 13126 89
imp 13105 13127
imp 13128 89
= 393 1
imp 13129 13130
imp 13104 13131
imp 3547 2503
imp 3610 2567
imp 13134 89
imp 13135 89
imp 3586 13136
imp 13137 89
imp 13138 89
imp 3550 13139
imp 13140 89
imp 13141 89
all 13142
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
imp 3530 13153
imp 13154 89
imp 13133 13155
imp 13156 89
imp 3547 191
imp 3610 2469
imp 13159 89
imp 13160 89
imp 3586 13161
imp 13162 89
imp 13163 89
imp 3550 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
imp 3530 13178
imp 13179 89
imp 13158 13180
imp 13181 89
imp 13182 104
imp 13157 13183
all 13184
= 3819 112
imp 13186 89
all 13187
imp 13188 89
imp 13189 2503
= 113 976
imp 13191 89
all 13192
imp 13193 89
= 2509 446
imp 3862 2570
imp 13196 89
imp 13197 89
imp 13195 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 13194 13212
imp 13213 89
imp 13190 13214
imp 13215 89
imp 13189 191
imp 3862 2595
imp 13218 89
imp 13219 89
imp 13195 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13194 13234
imp 13235 89
imp 13217 13236
imp 13237 89
imp 13238 104
imp 13216 13239
all 13240
all 13241
spec 2621 428 3449
spec 13242 407 13243
spec 13185 540 13244
spec 13132 112 13245
mp 13072 13246 3449
mp 3093 13247 3449
refl 540
law 13249
subst 13040 540 112 13248 13250
* 127 1
* 13252 389
* 13253 548
= 13254 13038
= 1 540
+ 744 1
= 13257 407
imp 13258 89
all 13259
imp 13260 89
imp 13261 611
= 906 743
imp 13263 89
all 13264
imp 13265 89
= 930 407
= 474 1436
imp 13268 89
all 13269
imp 13270 89
+ 1441 240
= 17 13272
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 13271 13277
imp 13278 89
imp 13279 89
imp 1433 13280
imp 13281 89
imp 13282 89
imp 445 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 10918
imp 13292 89
imp 13293 89
imp 13267 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 13266 13308
imp 13309 89
imp 13262 13310
imp 13311 89
= 389 0
imp 13261 13313
* 59 405
= 13315 17
imp 13316 89
imp 576 13317
imp 13318 89
imp 13319 89
imp 1004 13320
imp 13321 89
imp 13322 89
imp 13291 13323
imp 13324 89
imp 13325 89
imp 13267 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13266 13340
imp 13341 89
imp 13314 13342
imp 13343 89
= 2785 400
imp 13345 89
all 13346
imp 13347 89
imp 13348 13041
= 410 405
imp 13350 89
all 13351
imp 13352 89
= 3008 400
imp 2825 13051
imp 13355 89
imp 13356 89
imp 13354 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13353 13371
imp 13372 89
imp 13349 13373
imp 13374 89
imp 13348 191
imp 3069 2469
imp 13377 89
imp 13378 89
imp 2825 13379
imp 13380 89
imp 13381 89
imp 13354 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13353 13396
imp 13397 89
imp 13376 13398
imp 13399 89
= 540 1
imp 13400 13401
imp 13375 13402
= 1395 428
imp 13404 89
all 13405
imp 13406 89
imp 13407 2503
= 914 398
imp 13409 89
all 13410
imp 13411 89
= 1181 428
imp 1242 2567
imp 13414 89
imp 13415 89
imp 1426 13416
imp 13417 89
imp 13418 89
imp 13413 13419
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13412 13433
imp 13434 89
imp 13408 13435
imp 13436 89
imp 13407 191
imp 1426 13108
imp 13439 89
imp 13440 89
imp 13413 13441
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
imp 13452 89
all 13453
imp 13454 89
imp 13412 13455
imp 13456 89
imp 13438 13457
imp 13458 89
imp 13459 104
imp 13437 13460
all 13461
= 9435 112
imp 13463 89
all 13464
imp 13465 89
imp 13466 2503
= 113 407
imp 13468 89
all 13469
imp 13470 89
= 2509 655
imp 9465 2570
imp 13473 89
imp 13474 89
imp 13472 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
imp 13471 13489
imp 13490 89
imp 13467 13491
imp 13492 89
imp 13466 191
imp 9465 2595
imp 13495 89
imp 13496 89
imp 13472 13497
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
imp 13471 13511
imp 13512 89
imp 13494 13513
imp 13514 89
imp 13515 104
imp 13493 13516
all 13517
all 13518
spec 2621 393 3449
spec 13519 398 13520
spec 13462 389 13521
spec 13403 17 13522
mp 13344 13523 3449
= 7 400
imp 13525 89
all 13526
imp 13527 89
imp 13528 426
= 410 5
imp 13530 89
all 13531
imp 13532 89
= 3008 127
= 169 393
imp 13535 89
all 13536
imp 13537 89
imp 13538 470
all 13539
all 13540
= 474 3741
imp 13542 89
all 13543
imp 13544 89
+ 3746 240
= 17 13546
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
imp 13545 13551
imp 13552 89
imp 13553 89
imp 13541 13554
imp 13555 89
imp 13556 89
imp 445 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 13565 3072
imp 13566 89
imp 13567 89
imp 13534 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13533 13582
imp 13583 89
imp 13529 13584
imp 13585 89
= 1 743
= 4415 428
imp 2989 13588
imp 2997 13073
imp 13590 89
imp 13589 13591
imp 13592 89
= 4343 655
imp 1161 13594
= 743 0
imp 1169 13596
imp 13597 89
imp 13595 13598
imp 13599 89
imp 1161 2986
imp 1169 191
imp 13602 89
imp 13601 13603
imp 13604 89
= 743 1
imp 13605 13606
imp 13600 13607
+ 428 5
= 13609 430
imp 3530 13610
imp 3538 2503
imp 13612 89
imp 13611 13613
imp 13614 89
imp 3530 1158
imp 3538 191
imp 13617 89
imp 13616 13618
imp 13619 89
imp 13620 104
imp 13615 13621
all 13622
= 18 511
imp 13194 13624
= 3810 112
imp 13626 89
all 13627
imp 13628 89
imp 13629 2503
imp 13630 89
imp 13625 13631
imp 13632 89
= 25 511
imp 13194 13634
imp 13629 191
imp 13636 89
imp 13635 13637
imp 13638 89
imp 13639 104
imp 13633 13640
all 13641
all 13642
spec 2638 428 3449
spec 13643 407 13644
spec 13623 393 13645
spec 13608 127 13646
mp 13593 13647 3449
mp 3001 13648 3449
refl 393
law 13650
subst 13587 393 127 13649 13651
subst 13586 127 393 13652 3449
mp 13312 13524 13653
refl 389
law 13655
subst 13256 389 17 13654 13656
* 13036 1
* 13658 548
= 13659 13038
= 1 389
+ 2384 1
= 13662 1506
imp 13663 89
all 13664
imp 13665 89
+ 1511 393
= 17 13667
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
imp 13666 13672
imp 13673 89
imp 13674 89
imp 10942 13675
imp 13676 89
imp 13677 89
imp 445 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
= 13257 1436
imp 13687 89
all 13688
imp 13689 89
+ 1441 743
= 17 13691
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 13690 13696
imp 13697 89
imp 13698 89
imp 12349 13699
imp 13700 89
imp 13701 89
imp 445 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
= 372 1436
imp 13711 89
all 13712
imp 13713 89
+ 1441 112
= 17 13715
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 13714 13720
imp 13721 89
imp 13722 89
imp 12349 13723
imp 13724 89
imp 13725 89
imp 445 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
= 389 1
imp 13734 13735
imp 13710 13736
imp 2795 3650
all 13738
all 13739
imp 13740 9478
imp 13741 89
imp 13742 89
imp 445 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
= 372 2800
imp 13752 89
all 13753
imp 13754 89
+ 2805 112
= 17 13756
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
imp 13755 13761
imp 13762 89
imp 13763 89
imp 13740 13764
imp 13765 89
imp 13766 89
imp 445 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13775 104
imp 13751 13776
all 13777
imp 2189 3926
all 13779
all 13780
imp 13781 2246
imp 13782 89
imp 13783 89
imp 445 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 13781 2208
imp 13793 89
imp 13794 89
imp 445 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13803 104
imp 13792 13804
all 13805
all 13806
spec 2760 400 3449
spec 13807 398 13808
spec 13778 548 13809
spec 13737 5 13810
mp 13686 13811 3449
mp 10953 13812 3449
refl 548
law 13814
subst 13661 548 5 13813 13815
* 13037 1
= 13817 13038
= 1 548
= 3499 3125
imp 13820 89
all 13821
imp 13822 89
+ 3130 548
= 511 13824
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 13823 13829
imp 13830 89
= 2264 1298
imp 13832 89
all 13833
imp 13834 89
+ 1303 389
= 976 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13835 13841
imp 13842 89
imp 1311 6487
imp 13843 13844
= 169 3666
imp 13846 89
all 13847
imp 13848 89
+ 3671 17
= 475 13850
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 13849 13855
imp 13856 89
imp 3679 104
imp 13857 13858
all 13859
* 261 475
s 13861
= 169 13862
imp 13863 89
all 13864
imp 13865 89
* 1 13862
+ 13867 17
= 940 13868
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 13866 13873
imp 13874 89
= 7 13862
imp 13876 89
all 13877
imp 13878 89
+ 13867 5
= 940 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13879 13885
imp 13886 89
imp 13887 104
imp 13875 13888
all 13889
all 13890
= 446 329
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 327 13896
imp 13897 89
= 446 341
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
imp 340 13903
imp 13904 89
imp 13905 104
imp 13898 13906
all 13907
all 13908
all 13909
spec 354 430 3449
spec 13910 655 13911
spec 13891 407 13912
spec 13860 240 13913
spec 13845 1 13914
mp 13831 13915 3449
mp 3138 13916 3449
refl 240
law 13918
subst 13819 240 1 13917 13919
refl 790
law 13921
subst 13818 1 240 13920 13922
subst 13660 5 548 13816 13923
subst 13255 17 389 13657 13924
subst 13039 112 540 13251 13925
subst 13028 790 743 13032 13926
subst 13021 13024 743 13927 3449
intro 13928
mp 12973 3449 3449
intro 13930
intro 13931
mp 12975 3449 13932
intro 13933
dne 13934
mp 12973 13929 13935
intro 13936
mp 3138 3449 3449
intro 13938
intro 13939
mp 12975 3449 13940
intro 13941
dne 13942
mp 3138 13937 13943
intro 13944
mp 12976 3449 3449
intro 13946
intro 13947
mp 12978 3449 13948
intro 13949
dne 13950
mp 12976 13945 13951
intro 13952
mp 10953 3449 3449
intro 13954
intro 13955
mp 12978 3449 13956
intro 13957
dne 13958
mp 10953 13953 13959
intro 13960
mp 12979 3449 3449
intro 13962
intro 13963
mp 12981 3449 13964
intro 13965
dne 13966
mp 12979 13961 13967
intro 13968
mp 10939 3449 3449
intro 13970
intro 13971
mp 12981 3449 13972
intro 13973
dne 13974
mp 10939 13969 13975
intro 13976
mp 12982 3449 3449
intro 13978
intro 13979
mp 12984 3449 13980
intro 13981
dne 13982
mp 12982 13977 13983
intro 13984
mp 3093 3449 3449
intro 13986
intro 13987
mp 12984 3449 13988
intro 13989
dne 13990
mp 3093 13985 13991
intro 13992
mp 12985 3449 3449
intro 13994
intro 13995
mp 12987 3449 13996
intro 13997
dne 13998
mp 12985 13993 13999
intro 14000
mp 3001 3449 3449
intro 14002
intro 14003
mp 12987 3449 14004
intro 14005
dne 14006
mp 3001 14001 14007
intro 14008
mp 12988 14009 3449
mp 13020 3449 14010
intro 14011
gen 14012
mp 12990 3449 14013
intro 14014
dne 14015
mp 13019 3449 14016
intro 14017
gen 14018
mp 12993 3449 14019
intro 14020
dne 14021
mp 13018 3449 14022
intro 14023
gen 14024
mp 12996 3449 14025
intro 14026
dne 14027
mp 13017 3449 14028
intro 14029
gen 14030
mp 12999 3449 14031
intro 14032
dne 14033
mp 13016 3449 14034
intro 14035
gen 14036
mp 13002 13015 14037
intro 14038
dne 14039
intro 14040
mp 2895 3449 3449
intro 14042
intro 14043
mp 2897 3449 14044
intro 14045
dne 14046
mp 2895 14041 14047
intro 14048
mp 2894 3449 3449
intro 14050
intro 14051
mp 2897 3449 14052
intro 14053
dne 14054
mp 2894 14049 14055
intro 14056
mp 2898 3449 3449
intro 14058
intro 14059
mp 2900 3449 14060
intro 14061
dne 14062
mp 2898 14057 14063
intro 14064
mp 2879 3449 3449
intro 14066
intro 14067
mp 2900 3449 14068
intro 14069
dne 14070
mp 2879 14065 14071
intro 14072
mp 2901 3449 3449
intro 14074
intro 14075
mp 2903 3449 14076
intro 14077
dne 14078
mp 2901 14073 14079
intro 14080
mp 719 3449 3449
intro 14082
intro 14083
mp 2903 3449 14084
intro 14085
dne 14086
mp 719 14081 14087
intro 14088
mp 2904 3449 3449
intro 14090
intro 14091
mp 2906 3449 14092
intro 14093
dne 14094
mp 2904 14089 14095
intro 14096
mp 2849 3449 3449
intro 14098
intro 14099
mp 2906 3449 14100
intro 14101
dne 14102
mp 2849 14097 14103
intro 14104
mp 2907 3449 3449
intro 14106
intro 14107
mp 2909 3449 14108
intro 14109
dne 14110
mp 2907 14105 14111
intro 14112
mp 2784 3449 3449
intro 14114
intro 14115
mp 2909 3449 14116
intro 14117
dne 14118
mp 2784 14113 14119
intro 14120
mp 2910 14121 3449
mp 12972 3449 14122
intro 14123
gen 14124
mp 2912 3449 14125
intro 14126
dne 14127
mp 12125 3449 14128
intro 14129
gen 14130
mp 2915 3449 14131
intro 14132
dne 14133
mp 12124 3449 14134
intro 14135
gen 14136
mp 2918 3449 14137
intro 14138
dne 14139
mp 8704 3449 14140
intro 14141
gen 14142
mp 2921 3449 14143
intro 14144
dne 14145
mp 37 3449 14146
intro 14147
gen 14148
mp 2924 12971 14149
intro 14150
dne 14151
mp 104 3449 14152
intro 14153
mp 2927 12964 14154
intro 14155
dne 14156
intro 14157
intro 14158
gen 14159
gen 14160
gen 14161
gen 14162
gen 14163
gen 14164
gen 14165
gen 14166
mp 2975 12946 14167
intro 14168
= 169 2263
imp 14170 89
all 14171
imp 14172 89
imp 14173 2718
all 14174
all 14175
imp 8904 89
imp 14176 14177
imp 14178 89
imp 14179 89
imp 445 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 8934 89
imp 14176 14189
imp 14190 89
imp 14191 89
imp 445 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14200 104
imp 14188 14201
all 14202
all 14203
imp 2759 14204
all 14205
imp 1677 2688
all 14207
all 14208
imp 8963 89
imp 14209 14210
imp 14211 89
imp 14212 89
imp 445 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14209 2159
imp 14222 89
imp 14223 89
imp 445 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 14232 104
imp 14221 14233
all 14234
all 14235
ind 2759
imp 1677 2718
all 14238
all 14239
imp 14240 2159
imp 14241 89
imp 14242 89
imp 445 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 14251 2171
spec 2671 17 3449
spec 14252 1 14253
mp 14232 14254 3449
subst 8815 1 51 14255 8822
spec 14252 5 14253
mp 14221 14257 3449
subst 6741 51 1 14256 14258
intro 14259
intro 14260
gen 14261
gen 14262
mp 14236 14237 14263
* 5 393
s 14265
+ 14266 1
= 14267 456
imp 14268 89
all 14269
imp 14270 89
+ 461 14265
= 127 14272
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14271 14277
imp 14278 89
imp 307 14279
imp 544 14280
all 14281
all 14282
imp 14283 565
imp 14284 89
imp 14285 89
imp 445 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
* 1 127
= 17 14295
imp 14296 89
imp 14294 14297
imp 14298 89
imp 14299 89
all 14300
= 169 2419
imp 14302 89
all 14303
imp 14304 89
imp 14305 14280
all 14306
all 14307
imp 9653 89
imp 14308 14309
imp 14310 89
imp 14311 89
imp 445 14312
imp 14313 89
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
* 5 743
s 14321
+ 14322 1
= 14323 456
imp 14324 89
all 14325
imp 14326 89
+ 461 14321
= 127 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14327 14333
imp 14334 89
imp 307 14335
imp 13538 14336
all 14337
all 14338
imp 3754 89
imp 14339 14340
imp 14341 89
imp 14342 89
imp 445 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
* 1 240
= 5 14352
imp 14353 89
imp 14351 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14320 14359
imp 2121 14336
all 14361
all 14362
imp 14363 2174
imp 14364 89
imp 14365 89
imp 445 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
* 5 405
s 14375
+ 14376 1
= 14377 456
imp 14378 89
all 14379
imp 14380 89
+ 461 14375
= 127 14382
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 14381 14387
imp 14388 89
imp 307 14389
imp 2189 14390
all 14391
all 14392
imp 14393 2208
imp 14394 89
imp 14395 89
imp 445 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
* 1 548
= 5 14405
imp 14406 89
imp 14404 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14374 14412
all 14413
spec 2743 112 3449
spec 14414 17 14415
spec 14360 5 14416
mp 14188 14417 3449
= 17 14352
imp 14419 89
imp 14351 14420
imp 14421 89
imp 14422 89
all 14423
= 239 9640
imp 14425 89
all 14426
imp 14427 89
+ 9645 127
= 17 14429
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
imp 14428 14434
imp 14435 89
imp 14436 89
imp 14308 14437
imp 14438 89
imp 14439 89
imp 445 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
= 169 2384
imp 14449 89
all 14450
imp 14451 89
imp 14452 14336
all 14453
all 14454
= 372 10824
imp 14456 89
all 14457
imp 14458 89
+ 10829 112
= 17 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 14459 14465
imp 14466 89
imp 14467 89
imp 14455 14468
imp 14469 89
imp 14470 89
imp 445 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 2415 14390
all 14480
all 14481
imp 4027 89
imp 14482 14483
imp 14484 89
imp 14485 89
imp 445 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
imp 14494 14407
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
imp 14479 14499
imp 2121 14390
all 14501
all 14502
imp 14503 2174
imp 14504 89
imp 14505 89
imp 445 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
* 5 398
s 14515
+ 14516 1
= 14517 456
imp 14518 89
all 14519
imp 14520 89
+ 461 14515
= 127 14522
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 14521 14527
imp 14528 89
imp 307 14529
imp 2189 14530
all 14531
all 14532
imp 14533 2208
imp 14534 89
imp 14535 89
imp 445 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
* 1 389
= 5 14545
imp 14546 89
imp 14544 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
imp 14514 14552
all 14553
spec 2743 127 3449
spec 14554 112 14555
spec 14500 5 14556
mp 14448 14557 3449
* 5 240
* 17 548
= 14560 1
mp 14419 3449 3449
intro 14562
intro 14563
mp 14421 3449 14564
intro 14565
dne 14566
subst 12233 17 14352 14567 12836
= 14560 14405
imp 6755 89
imp 14339 14570
imp 14571 89
imp 14572 89
imp 445 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 8719 89
imp 14482 14582
imp 14583 89
imp 14584 89
imp 445 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14494 6741
imp 14593 14594
imp 2380 14530
all 14596
all 14597
imp 14598 2550
imp 14599 89
imp 14600 89
imp 445 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 4301 89
imp 14598 14610
imp 14611 89
imp 14612 89
imp 445 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 104
imp 14609 14622
all 14623
spec 14624 5 3449
spec 14595 1 14625
= 112 14559
imp 14627 89
imp 14581 14628
mp 14581 3449 3449
intro 14630
intro 14631
mp 14629 3449 14632
intro 14633
dne 14634
mp 14581 14626 14635
mp 14351 3449 3449
intro 14637
intro 14638
mp 14421 3449 14639
intro 14640
dne 14641
mp 14351 14636 14642
refl 14559
law 14644
subst 14569 5 1 14643 14645
subst 14561 14352 17 14568 14646
mp 14627 3449 3449
intro 14648
intro 14649
mp 14629 3449 14650
intro 14651
dne 14652
subst 8705 14559 17 14647 14653
mp 8704 3449 14654
intro 14655
gen 14656
mp 14424 14558 14657
intro 14658
dne 14659
mp 37 3449 14660
intro 14661
gen 14662
mp 14301 14418 14663
intro 14664
dne 14665
intro 14666
intro 14667
gen 14668
gen 14669
intro 14670
gen 14671
mp 14206 14264 14672
gen 14673
mp 2761 14169 14674
intro 14675
imp 14301 89
= 112 14352
imp 14678 89
imp 14351 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
* 241 17
s 14685
= 7 14686
imp 14687 89
all 14688
imp 14689 89
* 1 14686
+ 14691 5
= 112 14692
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 14690 14697
imp 14698 89
imp 14699 89
all 14700
= 240 300
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
imp 298 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
all 14711
spec 1780 5 3449
spec 14712 1 14713
spec 1778 112 14714
= 127 14405
imp 14716 89
imp 14494 14717
imp 14718 89
imp 14719 89
all 14720
imp 14721 89
spec 14720 1 3449
= 127 438
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 437 14728
imp 14729 89
= 548 300
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
imp 298 14735
imp 14736 89
= 548 14272
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
imp 14271 14742
imp 14743 89
imp 14737 14744
imp 544 14745
all 14746
all 14747
= 169 551
imp 14749 89
all 14750
imp 14751 89
+ 556 17
= 127 14753
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
imp 14752 14758
imp 14759 89
imp 14760 89
imp 14748 14761
imp 14762 89
imp 14763 89
imp 14730 14764
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
spec 14349 17 3449
* 51 17
s 14771
= 433 14772
imp 14773 89
all 14774
imp 14775 89
* 1 14772
+ 14777 51
= 112 14778
imp 14779 89
all 14780
imp 14781 89
imp 14782 89
imp 14776 14783
imp 14784 89
* 454 127
s 14786
= 2705 14787
imp 14788 89
all 14789
imp 14790 89
* 1 14787
+ 14792 2703
= 240 14793
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
imp 14791 14798
imp 14799 89
imp 2092 14800
imp 2189 14801
all 14802
all 14803
imp 14804 14700
imp 14805 89
imp 14806 89
imp 14785 14807
imp 14808 89
spec 14767 5 3449
mp 14785 3449 3449
= 372 2419
imp 14812 89
all 14813
imp 14814 89
= 7 1823
imp 14816 89
all 14817
imp 14818 89
* 1 1823
+ 14820 5
= 548 14821
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
imp 14819 14826
imp 14827 89
* 830 240
s 14829
= 14267 14830
imp 14831 89
all 14832
imp 14833 89
* 1 14830
+ 14835 14265
= 548 14836
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
imp 14834 14841
imp 14842 89
imp 14828 14843
imp 14815 14844
* 454 548
s 14846
= 14323 14847
imp 14848 89
all 14849
imp 14850 89
* 1 14847
+ 14852 14321
= 389 14853
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
imp 14851 14858
imp 14859 89
imp 1950 14860
imp 14452 14861
all 14862
spec 14863 5 3449
spec 14845 1 14864
= 6422 2263
imp 14866 89
all 14867
imp 14868 89
= 372 540
imp 14870 89
all 14871
imp 14872 89
= 372 5
imp 14874 89
all 14875
imp 14876 89
imp 6479 14877
imp 14873 14878
= 239 17
imp 14880 89
all 14881
imp 14882 89
= 239 5
imp 14884 89
all 14885
imp 14886 89
imp 108 14887
imp 14883 14888
all 14889
spec 125 6 3449
spec 14890 548 14891
spec 14879 549 14892
mp 2189 14893 3449
spec 102 548 3449
mp 14869 14894 14895
mp 14173 14865 14896
mp 2092 14897 3449
intro 14898
intro 14899
gen 14900
gen 14901
mp 14804 3449 14902
mp 14699 14903 3449
intro 14904
mp 14806 14811 14905
intro 14906
mp 14809 14810 14907
intro 14908
mp 14769 14770 14909
intro 14910
mp 14351 3449 14911
* 8889 17
s 14913
= 2642 14914
imp 14915 89
all 14916
imp 14917 89
* 1 14914
+ 14919 2640
= 112 14920
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
imp 14918 14925
imp 14926 89
= 239 14914
imp 14928 89
all 14929
imp 14930 89
+ 14919 127
= 112 14932
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 14931 14937
imp 14938 89
* 9638 112
s 14940
= 474 14941
imp 14942 89
all 14943
imp 14944 89
* 1 14941
+ 14946 240
= 127 14947
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
imp 14945 14952
imp 14953 89
= 7 14941
imp 14955 89
all 14956
imp 14957 89
+ 14946 5
= 127 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 14958 14964
imp 14965 89
imp 14966 8705
imp 14954 14967
* 10822 127
s 14969
= 169 14970
imp 14971 89
all 14972
imp 14973 89
* 1 14970
+ 14975 17
= 240 14976
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 14974 14981
imp 14982 89
= 7 14970
imp 14984 89
all 14985
imp 14986 89
+ 14975 5
= 240 14988
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
imp 14987 14993
imp 14994 89
imp 14995 104
imp 14983 14996
all 14997
= 169 1823
imp 14999 89
all 15000
imp 15001 89
+ 14820 17
= 548 15003
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 15002 15008
imp 15009 89
imp 14828 104
imp 15010 15011
all 15012
all 15013
= 389 329
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 327 15019
imp 15020 89
= 389 341
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 340 15026
imp 15027 89
imp 15028 104
imp 15021 15029
all 15030
all 15031
all 15032
spec 354 17 3449
spec 15033 5 15034
spec 15014 238 15035
spec 14998 112 15036
spec 14968 14352 15037
mp 14939 15038 3449
= 474 241
imp 15040 89
all 15041
imp 15042 89
= 3499 549
imp 15044 89
all 15045
imp 15046 89
* 549 112
s 15048
= 7 15049
imp 15050 89
all 15051
imp 15052 89
* 1 15049
+ 15054 5
= 127 15055
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 15053 15060
imp 15061 89
= 2675 14941
imp 15063 89
all 15064
imp 15065 89
+ 14946 2673
= 127 15067
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 15066 15072
imp 15073 89
imp 15062 15074
imp 15047 15075
imp 14173 14801
all 15077
spec 15078 127 3449
spec 15076 1 15079
spec 92 238 3449
mp 15043 15080 15081
mp 14699 15082 3449
mp 14927 15039 15083
mp 14678 14912 15084
intro 15085
mp 14681 14723 15086
intro 15087
mp 14722 3449 15088
intro 15089
gen 15090
mp 14701 14715 15091
intro 15092
dne 15093
intro 15094
mp 894 3449 3449
intro 15096
intro 15097
mp 2692 3449 15098
intro 15099
dne 15100
mp 894 15095 15101
intro 15102
mp 2691 3449 3449
intro 15104
intro 15105
mp 2692 3449 15106
intro 15107
dne 15108
mp 2691 15103 15109
intro 15110
mp 2693 3449 3449
intro 15112
intro 15113
mp 2695 3449 15114
intro 15115
dne 15116
mp 2693 15111 15117
intro 15118
mp 445 3449 3449
intro 15120
intro 15121
mp 2695 3449 15122
intro 15123
dne 15124
mp 445 15119 15125
intro 15126
mp 2696 15127 3449
mp 14684 3449 15128
intro 15129
gen 15130
mp 2698 3449 15131
intro 15132
dne 15133
mp 14677 3449 15134
intro 15135
gen 15136
mp 2701 3449 15137
intro 15138
dne 15139
intro 15140
gen 15141
gen 15142
gen 15143
mp 2744 14676 15144
intro 15145
= 5 51
= 17 51
= 239 14772
imp 15149 89
all 15150
imp 15151 89
+ 14777 127
= 112 15153
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 15152 15158
imp 15159 89
= 7 14772
imp 15161 89
all 15162
imp 15163 89
+ 14777 5
= 112 15165
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
imp 15164 15170
imp 15171 89
imp 15172 3773
imp 15160 15173
* 51 112
s 15175
= 169 15176
imp 15177 89
all 15178
imp 15179 89
* 1 15176
+ 15181 17
= 127 15182
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 15180 15187
imp 15188 89
= 7 15176
imp 15190 89
all 15191
imp 15192 89
+ 15181 5
= 127 15194
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 15193 15199
imp 15200 89
imp 15201 104
imp 15189 15202
all 15203
= 548 329
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
imp 327 15209
imp 15210 89
= 548 341
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 340 15216
imp 15217 89
imp 15218 104
imp 15211 15219
all 15220
all 15221
all 15222
spec 354 5 3449
spec 15223 1 15224
spec 352 0 15225
spec 15204 17 15226
spec 15174 51 15227
mp 384 15228 3449
mp 445 15229 3449
intro 15230
mp 384 3449 3449
intro 15232
intro 15233
mp 2659 3449 15234
intro 15235
dne 15236
mp 384 15231 15237
intro 15238
mp 2658 3449 3449
intro 15240
intro 15241
mp 2659 3449 15242
intro 15243
dne 15244
mp 2658 15239 15245
intro 15246
mp 2660 3449 3449
intro 15248
intro 15249
mp 2662 3449 15250
intro 15251
dne 15252
mp 2660 15247 15253
intro 15254
mp 2662 3449 15122
intro 15256
dne 15257
mp 445 15255 15258
intro 15259
mp 2663 15260 3449
mp 15148 3449 15261
intro 15262
gen 15263
mp 2665 3449 15264
intro 15265
dne 15266
mp 15147 3449 15267
intro 15268
gen 15269
mp 2668 3449 15270
intro 15271
dne 15272
intro 15273
gen 15274
gen 15275
mp 2672 15146 15276
intro 15277
imp 132 89
= 18 25
= 6570 13
= 112 5
imp 15281 15282
all 15283
spec 46 5 3449
spec 15284 1 15285
spec 44 17 15286
= 3220 1
= 1 135
mp 2629 3449 3449
intro 15290
intro 15291
mp 2632 3449 15292
intro 15293
dne 15294
= 6561 5
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
= 8 240
imp 15301 89
all 15302
imp 15303 89
imp 15300 15304
spec 206 112 3449
spec 15305 17 15306
mp 15279 15307 3449
mp 2508 15295 15308
refl 25
law 15310
subst 15289 25 112 15309 15311
mp 2624 3449 3449
intro 15313
intro 15314
mp 2627 3449 15315
intro 15316
dne 15317
mp 2508 15318 15308
subst 15288 112 25 15312 15319
mp 15280 15287 15320
mp 104 3449 15321
intro 15322
mp 2630 3449 3449
intro 15324
intro 15325
mp 2632 3449 15326
intro 15327
dne 15328
mp 132 15329 3449
subst 8815 1 0 15330 8822
mp 2625 3449 3449
intro 15332
intro 15333
mp 2627 3449 15334
intro 15335
dne 15336
mp 132 15337 3449
subst 6741 0 1 15331 15338
mp 104 3449 15339
intro 15340
mp 15279 15323 15341
intro 15342
dne 15343
intro 15344
intro 15345
gen 15346
gen 15347
gen 15348
gen 15349
mp 2639 15278 15350
intro 15351
imp 2502 89
= 474 5
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
imp 15358 15304
spec 1672 112 3449
spec 15359 17 15360
mp 15353 15361 3449
imp 2418 14483
imp 15363 89
imp 15364 89
imp 445 15365
imp 15366 89
imp 15367 89
all 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
all 15374
spec 2157 127 3449
imp 576 89
all 15377
spec 2157 17 3449
= 69 193
imp 15380 89
all 15381
= 59 0
imp 15383 89
spec 198 59 3449
= 0 59
= 0 1
imp 15387 89
imp 1705 15388
spec 189 0 3449
spec 15389 59 15390
= 356 148
imp 15392 89
all 15393
imp 15394 89
imp 1705 15395
imp 1917 15396
spec 1712 5 3449
spec 15397 1 15398
imp 8785 89
imp 2513 15400
imp 15401 89
imp 15402 89
imp 445 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 15411 1705
spec 2232 548 3449
spec 15412 5 15413
mp 2561 15414 3449
mp 1701 15399 15415
imp 13541 14340
imp 15417 89
imp 15418 89
imp 445 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 15427 1705
spec 2232 112 3449
spec 15428 1 15429
mp 576 15430 3449
mp 1705 15416 15431
mp 1709 15391 15432
= 1 69
refl 59
law 15435
subst 15434 59 0 3449 15436
mp 15386 15433 15437
intro 15438
mp 15384 15385 15439
* 548 193
* 240 193
= 15441 15442
* 389 193
= 15444 15441
imp 15445 13016
* 540 193
= 15447 221
= 540 5
imp 15448 15449
all 15450
spec 229 548 3449
spec 15451 240 15452
spec 15446 1 15453
* 389 1
* 548 1
= 15455 15456
* 389 788
= 15458 1
* 69 548
* 240 69
* 788 389
= 15462 1
* 69 240
* 788 548
= 15465 1
* 17 240
* 5 15467
* 548 788
= 1 15469
= 15469 1
* 5 17
* 240 15472
* 17 112
* 548 15474
= 15475 1
* 240 17
* 5 15477
* 548 112
* 17 15479
= 15480 70
= 15456 14405
spec 66 240 3449
spec 15482 17 15483
refl 15478
law 15485
subst 15481 15477 15467 15484 15486
* 14559 17
* 14560 1
* 17 15456
= 15489 15490
* 148 1
* 112 59
= 15492 15493
all 15494
spec 86 5 3449
spec 15495 240 15496
spec 15491 17 15497
* 240 5
* 15499 17
* 548 17
* 15501 112
= 15502 2733
spec 15482 5 15483
refl 15500
law 15505
subst 15503 15499 14559 15504 15506
= 1 15502
* 15501 1
* 548 70
= 15509 15510
* 389 5
* 15512 1
* 389 59
= 15513 15514
all 15515
spec 86 240 3449
spec 15516 5 15517
spec 15511 17 15518
subst 15508 15500 15473 15519 15506
subst 15476 15500 15488 15507 15520
subst 15476 15488 15478 15498 15521
subst 15476 15478 15468 15487 15522
= 15469 15456
= 1714 2733
spec 66 17 3449
spec 15525 5 15526
refl 15461
law 15528
subst 15524 69 15472 15527 15529
subst 15471 15473 15468 15523 15530
subst 15470 15461 15468 15531 15529
* 15472 240
* 15474 1
* 17 1714
= 15534 15535
spec 15495 17 15496
spec 15536 240 15537
= 15465 14405
refl 15464
law 15540
subst 15539 69 15472 15527 15541
subst 15466 15533 15468 15538 15542
subst 15466 15468 15461 15532 15543
= 1 15465
imp 13541 14570
imp 15546 89
imp 15547 89
imp 445 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
= 3499 629
imp 15557 89
all 15558
imp 15559 89
+ 634 548
= 17 15561
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
imp 15560 15566
imp 15567 89
imp 15568 89
imp 626 15569
imp 15570 89
imp 15571 89
imp 445 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
all 15578
imp 15579 89
= 3480 540
= 13662 540
imp 15582 89
all 15583
imp 15584 89
imp 15585 13005
= 613 393
imp 15587 89
all 15588
imp 15589 89
= 618 398
= 474 1506
imp 15592 89
all 15593
imp 15594 89
+ 1511 240
= 17 15596
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
imp 15595 15601
imp 15602 89
imp 15603 89
imp 1504 15604
imp 15605 89
imp 15606 89
imp 445 15607
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
all 15613
imp 15614 89
* 59 393
= 15616 17
imp 15617 89
imp 576 15618
imp 15619 89
imp 15620 89
imp 689 15621
imp 15622 89
imp 15623 89
imp 15615 15624
imp 15625 89
imp 15626 89
imp 15591 15627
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
imp 15590 15641
imp 15642 89
imp 15586 15643
imp 15644 89
= 13257 393
imp 15646 89
all 15647
imp 15648 89
= 548 0
imp 15649 15650
= 1491 743
imp 15652 89
all 15653
imp 15654 89
= 1496 407
* 59 743
= 15657 17
imp 15658 89
imp 576 15659
imp 15660 89
imp 15661 89
imp 1531 15662
imp 15663 89
imp 15664 89
imp 13291 15665
imp 15666 89
imp 15667 89
imp 15656 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
all 15680
imp 15681 89
imp 15655 15682
imp 15683 89
imp 15651 15684
imp 15685 89
= 3516 393
= 2264 2319
imp 15688 89
all 15689
imp 15690 89
+ 2324 389
= 17 15692
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
imp 15691 15697
imp 15698 89
imp 15699 89
imp 2317 15700
imp 15701 89
imp 15702 89
imp 445 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
* 1714 548
= 15712 127
imp 15373 15713
imp 15580 15714
imp 15711 15715
imp 15687 15716
imp 15686 15717
= 2785 743
imp 15719 89
all 15720
imp 15721 89
imp 15722 13313
= 1379 405
imp 15724 89
all 15725
imp 15726 89
= 1401 400
imp 1461 13320
imp 15729 89
imp 15730 89
imp 2825 15731
imp 15732 89
imp 15733 89
imp 15728 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 15727 15748
imp 15749 89
imp 15723 15750
imp 15751 89
= 3792 743
+ 2419 1
= 15754 2285
imp 15755 89
all 15756
imp 15757 89
+ 2290 540
= 17 15759
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
imp 15758 15764
imp 15765 89
imp 15766 89
imp 2283 15767
imp 15768 89
imp 15769 89
imp 445 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 2383 14610
imp 15779 89
imp 15780 89
imp 445 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
= 577 240
imp 15789 15790
imp 2344 15791
imp 15778 15792
imp 15753 15793
imp 15752 15794
all 15795
= 1395 405
imp 15797 89
all 15798
imp 15799 89
imp 15800 13041
= 2776 398
imp 15802 89
all 15803
imp 15804 89
= 4535 428
imp 9489 13048
imp 15807 89
imp 15808 89
imp 1426 15809
imp 15810 89
imp 15811 89
imp 15806 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
all 15824
imp 15825 89
imp 15805 15826
imp 15827 89
imp 15801 15828
imp 15829 89
+ 743 389
= 15831 405
= 474 664
imp 15833 89
all 15834
imp 15835 89
+ 669 240
= 17 15837
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15836 15842
imp 15843 89
imp 15844 89
imp 662 15845
imp 15846 89
imp 15847 89
imp 445 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 2283 9737
imp 15857 89
imp 15858 89
imp 445 15859
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 15411 2346
imp 15867 15868
imp 15856 15869
imp 15832 15870
imp 15830 15871
all 15872
all 15873
= 9435 398
imp 15875 89
all 15876
imp 15877 89
imp 15878 13073
= 399 407
imp 15880 89
all 15881
imp 15882 89
= 429 655
imp 539 13080
imp 15885 89
imp 15886 89
imp 9465 15887
imp 15888 89
imp 15889 89
imp 15884 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 15883 15904
imp 15905 89
imp 15879 15906
imp 15907 89
imp 576 15617
imp 689 15909
imp 15615 15910
imp 15591 15911
imp 15908 15912
all 15913
all 15914
all 15915
= 421 407
imp 15917 89
all 15918
imp 15919 89
imp 15920 415
= 906 400
imp 15922 89
all 15923
imp 15924 89
= 930 430
imp 1004 2350
imp 15927 89
imp 15928 89
imp 503 15929
imp 15930 89
imp 15931 89
imp 15926 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 15925 15946
imp 15947 89
imp 15921 15948
imp 15949 89
imp 1531 2449
imp 13291 15951
imp 15656 15952
imp 15950 15953
all 15954
all 15955
all 15956
all 15957
= 924 548
imp 15959 89
all 15960
imp 15961 89
imp 15962 415
= 2270 428
imp 15964 89
all 15965
imp 15966 89
= 2275 511
imp 968 2353
imp 15969 89
imp 15970 89
imp 15968 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
all 15983
imp 15984 89
imp 15967 15985
imp 15986 89
imp 15963 15987
imp 15988 89
= 2375 400
imp 2825 2450
imp 15990 15991
imp 15989 15992
all 15993
all 15994
all 15995
all 15996
all 15997
spec 2459 540 3449
spec 15998 389 15999
spec 15958 240 16000
spec 15916 127 16001
spec 15874 112 16002
spec 15796 17 16003
spec 15718 5 16004
mp 15645 16005 3449
mp 15581 16006 3449
mp 15580 16007 3449
mp 2537 16008 3449
mp 15556 16009 3449
subst 15545 15464 112 16010 15541
subst 8705 15464 15461 15544 16011
imp 15585 15650
imp 689 15662
imp 16014 89
imp 16015 89
imp 15615 16016
imp 16017 89
imp 16018 89
imp 15591 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
all 16031
imp 16032 89
imp 15590 16033
imp 16034 89
imp 16013 16035
imp 16036 89
imp 15649 13313
imp 1531 13320
imp 16039 89
imp 16040 89
imp 13291 16041
imp 16042 89
imp 16043 89
imp 15656 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 15655 16058
imp 16059 89
imp 16038 16060
imp 16061 89
* 1714 389
= 16063 127
imp 15373 16064
imp 15580 16065
imp 15711 16066
imp 15687 16067
imp 16062 16068
imp 15722 13041
imp 1461 13048
imp 16071 89
imp 16072 89
imp 2825 16073
imp 16074 89
imp 16075 89
imp 15728 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
all 16088
imp 16089 89
imp 15727 16090
imp 16091 89
imp 16070 16092
imp 16093 89
= 2345 240
imp 15789 16095
imp 2344 16096
imp 15778 16097
imp 15753 16098
imp 16094 16099
all 16100
imp 15800 13073
imp 9489 13080
imp 16103 89
imp 16104 89
imp 1426 16105
imp 16106 89
imp 16107 89
imp 15806 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
imp 15805 16122
imp 16123 89
imp 16102 16124
imp 16125 89
imp 15411 15617
imp 15867 16127
imp 15856 16128
imp 15832 16129
imp 16126 16130
all 16131
all 16132
imp 15878 13596
* 59 400
= 16135 17
imp 16136 89
imp 576 16137
imp 16138 89
imp 16139 89
imp 539 16140
imp 16141 89
imp 16142 89
imp 9465 16143
imp 16144 89
imp 16145 89
imp 15884 16146
imp 16147 89
imp 16148 89
all 16149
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
imp 15883 16160
imp 16161 89
imp 16134 16162
imp 16163 89
imp 576 15658
imp 689 16165
imp 15615 16166
imp 15591 16167
imp 16164 16168
all 16169
all 16170
all 16171
spec 15958 548 16000
spec 16172 127 16173
spec 16133 112 16174
spec 16101 17 16175
spec 16069 5 16176
mp 16037 16177 3449
mp 15581 16178 3449
mp 15580 16179 3449
mp 2537 16180 3449
mp 15556 16181 3449
subst 15463 112 15461 16012 16182
* 5 14560
= 1 15462
* 15472 548
spec 15536 548 15537
= 15462 14545
refl 15460
law 16189
subst 16188 69 15472 15527 16190
subst 15463 16186 16184 16187 16191
subst 16185 15460 16184 16192 16190
* 548 15472
* 389 15474
= 16195 1
* 5 15501
* 389 112
* 17 16198
= 16199 70
= 15455 14545
spec 66 548 3449
spec 16201 17 16202
refl 16197
law 16204
subst 16200 15501 14560 16203 16205
* 2640 17
* 17 389
* 16208 1
* 17 15455
= 16209 16210
spec 15495 548 15496
spec 16211 17 16212
* 548 5
* 16214 17
* 389 17
* 16216 112
= 16217 2733
spec 16201 5 16202
refl 16215
law 16220
subst 16218 16214 2640 16219 16221
= 1 16217
* 16216 1
* 389 70
= 16224 16225
* 540 5
* 16227 1
* 540 59
= 16228 16229
all 16230
spec 86 548 3449
spec 16231 5 16232
spec 16226 17 16233
subst 16223 16215 16194 16234 16221
subst 16196 16215 16207 16222 16235
subst 16196 16207 16197 16213 16236
subst 16196 16197 16184 16206 16237
= 15458 15455
* 548 69
refl 16240
law 16241
subst 16239 69 15472 15527 16242
subst 15459 16194 16184 16238 16243
subst 15459 16184 15460 16193 16244
subst 15459 15460 15461 16183 16245
subst 15457 69 193 3449 16246
mp 15443 15454 16247
mp 12972 3449 16248
intro 16249
gen 16250
mp 15382 15440 16251
intro 16252
dne 16253
mp 12125 3449 16254
intro 16255
gen 16256
mp 15378 15379 16257
intro 16258
dne 16259
mp 12124 3449 16260
intro 16261
gen 16262
mp 15375 15376 16263
intro 16264
dne 16265
mp 8704 3449 16266
intro 16267
gen 16268
mp 15375 15376 16269
intro 16270
dne 16271
mp 37 3449 16272
intro 16273
gen 16274
mp 2507 15362 16275
intro 16276
dne 16277
mp 104 3449 16278
intro 16279
= 474 127
imp 16281 89
all 16282
imp 16283 89
imp 16284 191
= 128 240
imp 16286 89
all 16287
imp 16288 89
= 390 540
imp 2513 760
imp 16291 89
imp 16292 89
imp 445 16293
imp 16294 89
imp 16295 89
all 16296
imp 16297 89
imp 16298 89
all 16299
imp 16300 89
imp 16301 2469
imp 16302 89
imp 16303 89
imp 654 16304
imp 16305 89
imp 16306 89
imp 16290 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16289 16321
imp 16322 89
imp 16285 16323
imp 16324 89
imp 16325 191
imp 16284 16326
= 3499 17
imp 16328 89
all 16329
imp 16330 89
imp 16331 191
= 25 548
imp 16333 89
all 16334
imp 16335 89
= 2375 393
= 474 2319
imp 16338 89
all 16339
imp 16340 89
+ 2324 240
= 17 16342
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
imp 16341 16347
imp 16348 89
imp 16349 89
imp 2317 16350
imp 16351 89
imp 16352 89
imp 445 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
imp 16361 2472
imp 16362 89
imp 16363 89
imp 16337 16364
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
imp 16336 16378
imp 16379 89
imp 16332 16380
imp 16381 89
imp 16382 191
imp 16331 16383
all 16384
spec 2497 112 3449
spec 16385 17 16386
spec 16327 1 16387
mp 2502 16388 3449
mp 2616 16389 3449
subst 8815 1 0 16390 8822
spec 16327 5 16387
mp 2502 16392 3449
mp 2591 16393 3449
subst 6741 0 1 16391 16394
mp 104 3449 16395
intro 16396
mp 15353 16280 16397
intro 16398
dne 16399
intro 16400
intro 16401
gen 16402
gen 16403
gen 16404
gen 16405
mp 2622 15352 16406
intro 16407
mp 2465 3449 3449
intro 16409
intro 16410
mp 2492 3449 16411
intro 16412
dne 16413
mp 2464 16414 3449
intro 16415
intro 16416
gen 16417
gen 16418
gen 16419
mp 2498 16408 16420
intro 16421
mp 2371 3449 3449
intro 16423
intro 16424
mp 2373 3449 16425
intro 16426
dne 16427
spec 2272 112 3449
mp 2376 16429 3449
intro 16430
mp 2274 16428 16431
= 15464 112
= 15465 127
* 13036 389
= 16435 240
* 240 127
* 16437 540
= 16438 548
* 548 240
* 16440 393
= 16441 1
= 13662 2285
imp 16443 89
all 16444
imp 16445 89
+ 2290 393
= 17 16447
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 16446 16452
imp 16453 89
imp 16454 89
imp 2283 16455
imp 16456 89
imp 16457 89
imp 445 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
= 13257 664
imp 16467 89
all 16468
imp 16469 89
+ 669 743
= 17 16471
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
imp 16470 16476
imp 16477 89
imp 16478 89
imp 662 16479
imp 16480 89
imp 16481 89
imp 445 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
= 372 664
imp 16491 89
all 16492
imp 16493 89
+ 669 112
= 17 16495
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
imp 16494 16500
imp 16501 89
imp 16502 89
imp 662 16503
imp 16504 89
imp 16505 89
imp 445 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
all 16512
imp 16513 89
imp 16514 13735
imp 16490 16515
= 372 1506
imp 16517 89
all 16518
imp 16519 89
+ 1511 112
= 17 16521
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 16520 16526
imp 16527 89
imp 16528 89
imp 1504 16529
imp 16530 89
imp 16531 89
imp 445 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 16540 104
imp 1531 16541
all 16542
spec 2261 743 3449
spec 16543 548 16544
spec 16516 17 16545
mp 16466 16546 3449
mp 2310 16547 3449
subst 13661 548 17 16548 13815
* 14352 393
= 16550 112
= 15754 2319
imp 16552 89
all 16553
imp 16554 89
+ 2324 540
= 17 16556
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 16555 16561
imp 16562 89
imp 16563 89
imp 2317 16564
imp 16565 89
imp 16566 89
imp 445 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
= 372 2285
imp 16576 89
all 16577
imp 16578 89
+ 2290 112
= 17 16580
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 16579 16585
imp 16586 89
imp 16587 89
imp 2283 16588
imp 16589 89
imp 16590 89
imp 445 16591
imp 16592 89
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
all 16597
imp 16598 89
imp 16599 6487
imp 16466 16600
imp 16514 104
imp 689 16602
all 16603
spec 2261 393 3449
spec 16604 240 16605
spec 16601 5 16606
mp 16575 16607 3449
mp 2344 16608 3449
subst 13819 240 5 16609 13919
* 70 393
= 16611 112
imp 12167 89
imp 2513 16613
imp 16614 89
imp 16615 89
imp 445 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
= 15754 629
imp 16625 89
all 16626
imp 16627 89
+ 634 540
= 17 16629
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 16628 16634
imp 16635 89
imp 16636 89
imp 626 16637
imp 16638 89
imp 16639 89
imp 445 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 12210 89
imp 626 16649
imp 16650 89
imp 16651 89
imp 445 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
= 240 1
imp 16660 16661
imp 16648 16662
= 372 2319
imp 16664 89
all 16665
imp 16666 89
+ 2324 112
= 17 16668
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 16667 16673
imp 16674 89
imp 16675 89
imp 2317 16676
imp 16677 89
imp 16678 89
imp 445 16679
imp 16680 89
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 16687 104
imp 2344 16688
all 16689
spec 2261 389 3449
spec 16690 127 16691
spec 16663 1 16692
mp 16624 16693 3449
imp 1935 470
all 16695
all 16696
= 239 6341
imp 16698 89
all 16699
imp 16700 89
+ 6346 127
= 17 16702
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
imp 16701 16707
imp 16708 89
imp 16709 89
imp 16697 16710
imp 16711 89
imp 16712 89
imp 445 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
+ 393 389
= 2275 16722
+ 1 540
= 3454 16724
= 127 540
imp 16725 16726
+ 1 240
= 16728 13
= 240 5
imp 16729 16730
all 16731
spec 46 112 3449
spec 16732 389 16733
spec 16727 393 16734
= 9424 1
+ 743 540
= 1 16737
refl 16722
law 16739
subst 16738 16722 743 3449 16740
subst 16736 743 16722 16741 3449
mp 16723 16735 16742
subst 16721 112 389 16743 3449
mp 15411 16694 16744
subst 12127 127 1 16745 12129
subst 16612 1 127 16746 3449
subst 16551 5 240 16610 16747
subst 16442 17 548 16549 16748
intro 16749
mp 2346 3449 3449
intro 16751
intro 16752
mp 2348 3449 16753
intro 16754
dne 16755
mp 2346 16750 16756
intro 16757
mp 576 3449 3449
intro 16759
intro 16760
mp 2348 3449 16761
intro 16762
dne 16763
mp 576 16758 16764
intro 16765
mp 2349 3449 3449
intro 16767
intro 16768
mp 2351 3449 16769
intro 16770
dne 16771
mp 2349 16766 16772
intro 16773
mp 2344 3449 3449
intro 16775
intro 16776
mp 2351 3449 16777
intro 16778
dne 16779
mp 2344 16774 16780
intro 16781
mp 2352 3449 3449
intro 16783
intro 16784
mp 2354 3449 16785
intro 16786
dne 16787
mp 2352 16782 16788
intro 16789
mp 2310 3449 3449
intro 16791
intro 16792
mp 2354 3449 16793
intro 16794
dne 16795
mp 2310 16790 16796
intro 16797
mp 2355 3449 3449
intro 16799
intro 16800
mp 2357 3449 16801
intro 16802
dne 16803
mp 2355 16798 16804
intro 16805
mp 2276 3449 3449
intro 16807
intro 16808
mp 2357 3449 16809
intro 16810
dne 16811
mp 2276 16806 16812
intro 16813
mp 2358 16814 3449
mp 16439 3449 16815
intro 16816
gen 16817
mp 2360 3449 16818
intro 16819
dne 16820
mp 16436 3449 16821
intro 16822
gen 16823
mp 2363 3449 16824
intro 16825
dne 16826
mp 16434 3449 16827
intro 16828
gen 16829
mp 2366 3449 16830
intro 16831
dne 16832
mp 16433 3449 16833
intro 16834
gen 16835
mp 2369 16432 16836
intro 16837
dne 16838
intro 16839
intro 16840
intro 16841
intro 16842
intro 16843
gen 16844
gen 16845
gen 16846
gen 16847
gen 16848
gen 16849
gen 16850
mp 2460 16422 16851
intro 16852
imp 14173 470
all 16854
all 16855
imp 16856 14177
imp 16857 89
imp 16858 89
imp 445 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16856 14189
imp 16868 89
imp 16869 89
imp 445 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 16878 104
imp 16867 16879
all 16880
all 16881
imp 2261 16882
all 16883
imp 1680 14210
imp 16885 89
imp 16886 89
imp 445 16887
imp 16888 89
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
imp 2170 104
imp 16895 16896
all 16897
all 16898
ind 2261
spec 2172 1 3449
mp 2170 16901 3449
subst 8815 1 51 16902 8822
spec 2172 5 3449
mp 16895 16904 3449
subst 6741 51 1 16903 16905
intro 16906
intro 16907
gen 16908
gen 16909
mp 16899 16900 16910
= 17 266
imp 16912 89
imp 576 16913
imp 16914 89
imp 16915 89
all 16916
imp 14305 470
all 16918
all 16919
imp 16920 14309
imp 16921 89
imp 16922 89
imp 445 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
all 16929
imp 16930 89
= 5 249
imp 16932 89
imp 15427 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 16931 16938
spec 2229 17 3449
spec 16939 5 16940
mp 16867 16941 3449
= 17 249
imp 16943 89
imp 15427 16944
imp 16945 89
imp 16946 89
all 16947
imp 16920 14437
imp 16949 89
imp 16950 89
imp 445 16951
imp 16952 89
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
all 16957
imp 16958 89
imp 14452 470
all 16960
all 16961
imp 16962 14468
imp 16963 89
imp 16964 89
imp 445 16965
imp 16966 89
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
* 241 1
= 5 16974
imp 16975 89
imp 15373 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 16973 16981
spec 2229 112 3449
spec 16982 5 16983
mp 16959 16984 3449
= 14685 1
mp 16943 3449 3449
intro 16987
intro 16988
mp 16945 3449 16989
intro 16990
dne 16991
subst 12233 17 249 16992 12836
= 14685 16974
imp 2418 14582
imp 16995 89
imp 16996 89
imp 445 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
imp 15373 6741
imp 17005 17006
imp 15789 104
imp 2561 17008
all 17009
spec 17010 5 3449
spec 17007 1 17011
= 112 246
imp 17013 89
imp 15556 17014
mp 15556 3449 3449
intro 17016
intro 17017
mp 17015 3449 17018
intro 17019
dne 17020
mp 15556 17012 17021
mp 15427 3449 3449
intro 17023
intro 17024
mp 16945 3449 17025
intro 17026
dne 17027
mp 15427 17022 17028
refl 246
law 17030
subst 16994 5 1 17029 17031
subst 16986 249 17 16993 17032
mp 17013 3449 3449
intro 17034
intro 17035
mp 17015 3449 17036
intro 17037
dne 17038
subst 8705 246 17 17033 17039
mp 8704 3449 17040
intro 17041
gen 17042
mp 16948 16985 17043
intro 17044
dne 17045
mp 37 3449 17046
intro 17047
gen 17048
mp 16917 16942 17049
intro 17050
dne 17051
intro 17052
intro 17053
gen 17054
gen 17055
intro 17056
gen 17057
mp 16884 16911 17058
mp 2262 16853 17059
intro 17060
imp 2185 1705
all 17062
imp 2232 17063
all 17064
imp 2170 1705
all 17066
ind 2232
spec 1696 0 3449
subst 1705 51 1 16903 17069
intro 17070
gen 17071
mp 17067 17068 17072
= 5 266
imp 17074 89
imp 576 17075
imp 17076 89
imp 17077 89
all 17078
imp 17079 89
imp 16878 17080
spec 2229 5 3449
spec 17081 1 17082
mp 2185 17083 3449
subst 8707 5 2220 3449 8812
= 356 261
imp 17086 89
all 17087
imp 17088 89
= 356 238
imp 17090 89
all 17091
imp 17092 89
= 356 246
imp 17094 89
all 17095
imp 17096 89
imp 1705 17097
imp 17093 17098
spec 1712 168 3449
spec 17099 1 17100
spec 1696 17 3449
mp 17089 17101 17102
imp 576 1705
spec 17104 1 3449
mp 2219 17105 3449
mp 1705 17103 17106
subst 1705 2220 5 17085 17107
intro 17108
mp 2221 3449 3449
intro 17110
intro 17111
mp 2223 3449 17112
intro 17113
dne 17114
mp 2221 17109 17115
intro 17116
mp 2219 3449 3449
intro 17118
intro 17119
mp 2223 3449 17120
intro 17121
dne 17122
mp 2219 17117 17123
intro 17124
mp 2224 17125 3449
mp 1701 3449 17126
intro 17127
gen 17128
mp 2226 17084 17129
intro 17130
dne 17131
intro 17132
gen 17133
intro 17134
gen 17135
mp 17065 17073 17136
mp 2233 17061 17137
intro 17138
imp 16917 89
= 112 249
imp 17141 89
imp 15427 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
= 127 16974
imp 17148 89
imp 15373 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
spec 17152 1 3449
= 548 462
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
imp 460 17160
imp 17161 89
imp 14737 17162
imp 544 17163
all 17164
all 17165
imp 17166 14761
imp 17167 89
imp 17168 89
imp 14730 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
spec 15425 17 3449
= 453 14787
imp 17176 89
all 17177
imp 17178 89
+ 14792 451
= 240 17180
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 17179 17185
imp 17186 89
imp 2092 17187
imp 2189 17188
all 17189
all 17190
imp 17191 14700
imp 17192 89
imp 17193 89
imp 14785 17194
imp 17195 89
spec 17172 5 3449
+ 6341 1
= 17198 14830
imp 17199 89
all 17200
imp 17201 89
+ 14835 6340
= 548 17203
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
imp 17202 17208
imp 17209 89
imp 14828 17210
imp 14815 17211
= 453 14847
imp 17213 89
all 17214
imp 17215 89
+ 14852 451
= 389 17217
imp 17218 89
all 17219
imp 17220 89
imp 17221 89
imp 17216 17222
imp 17223 89
imp 1950 17224
imp 14452 17225
all 17226
spec 17227 5 3449
spec 17212 1 17228
mp 14173 17229 14896
mp 2092 17230 3449
intro 17231
intro 17232
gen 17233
gen 17234
mp 17191 3449 17235
mp 14699 17236 3449
intro 17237
mp 17193 14811 17238
intro 17239
mp 17196 17197 17240
intro 17241
mp 17174 17175 17242
intro 17243
mp 15427 3449 17244
+ 2194 1
= 17246 14914
imp 17247 89
all 17248
imp 17249 89
+ 14919 2193
= 112 17251
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
imp 17250 17256
imp 17257 89
spec 14968 249 15037
mp 14939 17259 3449
+ 551 1
= 17261 14941
imp 17262 89
all 17263
imp 17264 89
+ 14946 550
= 127 17266
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
imp 17265 17271
imp 17272 89
imp 15062 17273
imp 15047 17274
imp 14173 17188
all 17276
spec 17277 127 3449
spec 17275 1 17278
mp 15043 17279 15081
mp 14699 17280 3449
mp 17258 17260 17281
mp 17141 17245 17282
intro 17283
mp 17144 17155 17284
intro 17285
mp 17154 3449 17286
intro 17287
gen 17288
mp 14701 14715 17289
intro 17290
dne 17291
intro 17292
mp 2175 3449 15098
intro 17294
dne 17295
mp 894 17293 17296
intro 17297
mp 2124 3449 3449
intro 17299
intro 17300
mp 2175 3449 17301
intro 17302
dne 17303
mp 2124 17298 17304
intro 17305
mp 2176 3449 3449
intro 17307
intro 17308
mp 2178 3449 17309
intro 17310
dne 17311
mp 2176 17306 17312
intro 17313
mp 2178 3449 15122
intro 17315
dne 17316
mp 445 17314 17317
intro 17318
mp 2179 17319 3449
mp 17147 3449 17320
intro 17321
gen 17322
mp 2181 3449 17323
intro 17324
dne 17325
mp 17140 3449 17326
intro 17327
gen 17328
mp 2184 3449 17329
intro 17330
dne 17331
intro 17332
gen 17333
gen 17334
mp 2230 17139 17335
intro 17336
mp 2160 3449 15234
intro 17338
dne 17339
mp 384 15231 17340
intro 17341
mp 1680 3449 3449
intro 17343
intro 17344
mp 2160 3449 17345
intro 17346
dne 17347
mp 1680 17342 17348
intro 17349
mp 2161 3449 3449
intro 17351
intro 17352
mp 2163 3449 17353
intro 17354
dne 17355
mp 2161 17350 17356
intro 17357
mp 2163 3449 15122
intro 17359
dne 17360
mp 445 17358 17361
intro 17362
mp 2164 17363 3449
mp 15148 3449 17364
intro 17365
gen 17366
mp 2166 3449 17367
intro 17368
dne 17369
mp 15147 3449 17370
intro 17371
gen 17372
mp 2169 3449 17373
intro 17374
dne 17375
intro 17376
gen 17377
mp 2173 17337 17378
intro 17379
imp 2185 89
all 17381
imp 17382 89
imp 2157 17383
all 17384
imp 2170 89
all 17386
imp 17387 89
ind 2157
spec 17386 51 3449
mp 1692 17390 3449
intro 17391
mp 17388 17389 17392
imp 16878 89
all 17394
imp 17395 89
spec 17394 58 3449
* 241 112
s 17398
+ 17399 1
= 17400 8891
imp 17401 89
all 17402
imp 17403 89
+ 8896 17398
= 17 17405
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
imp 17404 17410
imp 17411 89
imp 17412 89
imp 16856 17413
imp 17414 89
imp 17415 89
imp 445 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
imp 2219 17424
spec 2153 5 3449
spec 17425 1 17426
mp 2117 17427 3449
mp 2151 17397 17428
intro 17429
mp 17396 3449 17430
intro 17431
gen 17432
mp 2156 3449 17433
intro 17434
dne 17435
intro 17436
gen 17437
mp 17385 17393 17438
mp 2158 17380 17439
intro 17440
* 241 127
s 17442
+ 17443 1
= 17444 8891
imp 17445 89
all 17446
imp 17447 89
+ 8896 17442
= 17 17449
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
imp 17448 17454
imp 17455 89
imp 17456 89
imp 16856 17457
imp 17458 89
imp 17459 89
imp 445 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
all 17466
imp 17467 89
* 549 240
s 17469
+ 17470 1
= 17471 9640
imp 17472 89
all 17473
imp 17474 89
+ 9645 17469
= 17 17476
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
imp 17475 17481
imp 17482 89
imp 17483 89
imp 16920 17484
imp 17485 89
imp 17486 89
imp 445 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
= 7 1820
imp 17496 89
all 17497
imp 17498 89
* 1 1820
+ 17500 5
= 548 17501
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
imp 17499 17506
imp 17507 89
imp 17508 307
imp 14305 17509
all 17510
all 17511
imp 17512 89
imp 17483 17513
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
all 17519
imp 1950 307
imp 14452 17521
all 17522
all 17523
imp 17524 89
imp 14467 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 17530 89
all 17531
imp 17532 89
* 261 17
= 393 2038
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
imp 2036 17539
imp 17540 89
imp 17541 307
imp 2030 17542
all 17543
all 17544
imp 17545 89
imp 2026 17546
imp 17547 89
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
all 17552
imp 17553 89
all 17554
all 17555
spec 2061 5 3449
spec 17556 1 17557
spec 2059 261 17558
spec 17533 17534 17559
* 2263 548
s 17561
+ 17562 1
= 17563 10824
imp 17564 89
all 17565
imp 17566 89
+ 10829 17561
= 17 17568
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 17567 17573
imp 17574 89
imp 17575 89
imp 16962 17576
imp 17577 89
imp 17578 89
imp 445 17579
imp 17580 89
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
all 17585
imp 17586 89
= 169 744
imp 17588 89
all 17589
imp 17590 89
imp 17591 470
all 17592
all 17593
* 2419 389
s 17595
+ 17596 1
= 17597 10858
imp 17598 89
all 17599
imp 17600 89
+ 10863 17595
= 17 17602
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
imp 17601 17607
imp 17608 89
imp 17609 89
imp 17594 17610
imp 17611 89
imp 17612 89
imp 445 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
= 112 438
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
imp 437 17626
imp 17627 89
= 240 462
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
imp 460 17633
imp 17634 89
imp 14708 17635
imp 14452 17636
all 17637
all 17638
= 112 17568
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
imp 17567 17644
imp 17645 89
imp 17646 89
imp 17639 17647
imp 17648 89
imp 17649 89
imp 17628 17650
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
spec 17619 5 3449
spec 17653 1 3449
= 433 15176
imp 17658 89
all 17659
imp 17660 89
+ 15181 51
= 127 17662
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 17661 17667
imp 17668 89
= 356 549
imp 17670 89
all 17671
imp 17672 89
= 356 2263
imp 17674 89
all 17675
imp 17676 89
* 51 127
s 17678
= 7 17679
imp 17680 89
all 17681
imp 17682 89
* 1 17679
+ 17684 5
= 240 17685
imp 17686 89
all 17687
imp 17688 89
imp 17689 89
imp 17683 17690
imp 17691 89
imp 17692 15172
imp 17677 17693
spec 17511 0 3449
spec 17694 51 17695
spec 1696 240 3449
mp 17673 17696 17697
mp 17669 17698 3449
mp 445 3449 17699
= 5 389
imp 17701 89
* 454 240
s 17703
= 453 17704
imp 17705 89
all 17706
imp 17707 89
* 1 17704
+ 17709 451
= 548 17710
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
imp 17708 17715
imp 17716 89
+ 454 1
= 17718 2419
imp 17719 89
all 17720
imp 17721 89
+ 830 1
= 17723 2384
imp 17724 89
all 17725
imp 17726 89
* 830 548
s 17728
= 7 17729
imp 17730 89
all 17731
imp 17732 89
* 1 17729
+ 17734 5
= 389 17735
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
imp 17733 17740
imp 17741 89
= 7 832
imp 17743 89
all 17744
imp 17745 89
+ 837 5
= 240 17747
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
imp 17746 17752
imp 17753 89
imp 17742 17754
imp 17727 17755
imp 2045 17508
imp 17591 17757
all 17758
spec 17759 6 3449
spec 17756 58 17760
= 17723 6
imp 17762 89
all 17763
imp 17764 89
imp 14877 17765
spec 175 6 3449
spec 17766 389 17767
mp 544 17768 3449
mp 17722 17761 17769
= 372 393
imp 17771 89
all 17772
imp 17773 89
* 261 548
s 17775
= 7 17776
imp 17777 89
all 17778
imp 17779 89
* 1 17776
+ 17781 5
= 389 17782
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
imp 17780 17787
imp 17788 89
= 17198 17729
imp 17790 89
all 17791
imp 17792 89
+ 17734 6340
= 389 17794
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
imp 17793 17799
imp 17800 89
imp 17789 17801
imp 17774 17802
* 454 389
s 17804
= 453 17805
imp 17806 89
all 17807
imp 17808 89
* 1 17805
+ 17810 451
= 540 17811
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
imp 17809 17816
imp 17817 89
imp 2045 17818
imp 2415 17819
all 17820
spec 17821 5 3449
spec 17803 1 17822
mp 544 17823 3449
all 17759
= 169 627
imp 17826 89
all 17827
imp 17828 89
imp 17829 2078
all 17830
all 17831
= 372 2384
imp 17833 89
all 17834
imp 17835 89
imp 348 17789
imp 17836 17837
imp 17832 17838
= 169 772
imp 17840 89
all 17841
imp 17842 89
* 168 393
s 17844
= 7 17845
imp 17846 89
all 17847
imp 17848 89
* 1 17845
+ 17850 5
= 743 17851
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
imp 17849 17856
imp 17857 89
imp 17858 2045
imp 17843 17859
all 17860
all 17861
imp 17508 2045
imp 17591 17863
imp 17862 17864
all 17865
* 168 743
s 17867
= 7 17868
imp 17869 89
all 17870
imp 17871 89
* 1 17868
+ 17873 5
= 405 17874
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
imp 17872 17879
imp 17880 89
imp 17881 2077
imp 1935 17882
all 17883
all 17884
imp 1950 2077
imp 2085 17886
imp 17885 17887
all 17888
all 17889
* 168 405
s 17891
= 7 17892
imp 17893 89
all 17894
imp 17895 89
* 1 17892
+ 17897 5
= 398 17898
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
imp 17896 17903
imp 17904 89
= 743 1943
imp 17906 89
all 17907
imp 17908 89
imp 17909 89
imp 1941 17910
imp 17911 89
imp 17905 17912
imp 1935 17913
all 17914
all 17915
= 540 1991
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
imp 1989 17921
imp 17922 89
imp 17923 17858
imp 2085 17924
imp 17916 17925
all 17926
all 17927
all 17928
* 168 398
s 17930
= 7 17931
imp 17932 89
all 17933
imp 17934 89
* 1 17931
+ 17936 5
= 407 17937
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
imp 17935 17942
imp 17943 89
imp 17944 1950
imp 1935 17945
all 17946
all 17947
imp 2092 17881
imp 2085 17949
imp 17948 17950
all 17951
all 17952
all 17953
all 17954
= 400 2070
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
imp 2068 17960
imp 17961 89
imp 17962 1950
imp 1935 17963
all 17964
all 17965
= 398 1943
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
imp 1941 17971
imp 17972 89
imp 2092 17973
imp 2085 17974
imp 17966 17975
all 17976
all 17977
all 17978
all 17979
all 17980
spec 2101 240 3449
spec 17981 127 17982
spec 17955 112 17983
spec 17929 17 17984
spec 17890 2263 17985
spec 17866 5 17986
spec 17839 1 17987
mp 17825 17988 3449
mp 14305 17989 3449
mp 307 17990 3449
mp 17508 17824 17991
mp 17717 17770 17992
intro 17993
= 25 540
imp 17995 89
all 17996
imp 17997 89
imp 6741 89
imp 17999 14877
imp 121 18000
spec 210 5 3449
spec 18001 389 18002
= 372 6
imp 18004 89
all 18005
imp 18006 89
imp 18007 121
spec 1728 5 3449
spec 18008 389 18009
mp 14305 18010 3449
mp 17998 18003 18011
mp 17702 18012 3449
mp 544 17994 18013
mp 469 3449 18014
intro 18015
* 6 17
s 18017
+ 18018 1
s 6
* 18020 127
s 18021
= 18019 18022
imp 18023 89
all 18024
imp 18025 89
* 1 18022
+ 18027 18017
= 240 18028
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
imp 18026 18033
imp 18034 89
subst 8707 5 389 3449 8812
+ 2386 1
s 2384
* 18038 127
s 18039
= 18037 18040
imp 18041 89
all 18042
imp 18043 89
* 1 18040
+ 18045 2385
= 240 18046
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
imp 18044 18051
imp 18052 89
* 2419 112
s 18054
= 7 18055
imp 18056 89
all 18057
imp 18058 89
* 1 18055
+ 18060 5
= 127 18061
imp 18062 89
all 18063
imp 18064 89
imp 18065 89
imp 18059 18066
imp 18067 89
= 2264 18055
imp 18069 89
all 18070
imp 18071 89
+ 18060 389
= 127 18073
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
imp 18072 18078
imp 18079 89
* 2384 127
s 18081
= 15754 18082
imp 18083 89
all 18084
imp 18085 89
* 1 18082
+ 18087 540
= 240 18088
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
imp 18086 18093
imp 18094 89
= 7 18082
imp 18096 89
all 18097
imp 18098 89
+ 18087 5
= 240 18100
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
imp 18099 18105
imp 18106 89
imp 18107 13735
imp 18095 18108
* 744 240
s 18110
= 169 18111
imp 18112 89
all 18113
imp 18114 89
* 1 18111
+ 18116 17
= 548 18117
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 18115 18122
imp 18123 89
= 7 18111
imp 18125 89
all 18126
imp 18127 89
+ 18116 5
= 548 18129
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
imp 18128 18134
imp 18135 89
imp 18136 104
imp 18124 18137
all 18138
= 169 17776
imp 18140 89
all 18141
imp 18142 89
+ 17781 17
= 389 18144
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
imp 18143 18149
imp 18150 89
imp 17789 104
imp 18151 18152
all 18153
all 18154
= 540 329
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
imp 327 18160
imp 18161 89
= 540 341
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
imp 340 18167
imp 18168 89
imp 18169 104
imp 18162 18170
all 18171
all 18172
all 18173
spec 354 112 3449
spec 18174 17 18175
spec 18155 389 18176
spec 18139 548 18177
spec 18109 1 18178
* 2419 240
s 18180
= 2264 18181
imp 18182 89
all 18183
imp 18184 89
* 1 18181
+ 18186 389
= 548 18187
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 18185 18192
imp 18193 89
= 15754 2419
imp 18195 89
all 18196
imp 18197 89
= 13662 2384
imp 18199 89
all 18200
imp 18201 89
* 2384 548
s 18203
= 7 18204
imp 18205 89
all 18206
imp 18207 89
* 1 18204
+ 18209 5
= 389 18210
imp 18211 89
all 18212
imp 18213 89
imp 18214 89
imp 18208 18215
imp 18216 89
imp 18217 18107
imp 18202 18218
spec 17759 389 3449
spec 18219 548 18220
spec 92 2263 3449
mp 18198 18221 18222
mp 18194 18223 3449
mp 18080 18179 18224
= 169 1864
imp 18226 89
all 18227
imp 18228 89
* 1 1864
+ 18230 17
= 240 18231
imp 18232 89
all 18233
imp 18234 89
imp 18235 89
imp 18229 18236
imp 18237 89
subst 18238 5 389 3449 3449
mp 18068 18225 18239
subst 18053 548 1 18240 3449
subst 18035 389 5 18036 18241
mp 469 3449 18242
intro 18243
mp 17702 18016 18244
intro 18245
dne 18246
intro 18247
intro 18248
gen 18249
gen 18250
mp 16920 3449 18251
mp 17483 18252 3449
intro 18253
mp 17486 17700 18254
intro 18255
mp 17489 17657 18256
intro 18257
mp 17655 17656 18258
intro 18259
intro 18260
mp 17512 3449 3449
intro 18262
intro 18263
mp 17514 3449 18264
intro 18265
dne 18266
mp 17512 18261 18267
intro 18268
mp 17483 3449 3449
intro 18270
intro 18271
mp 17514 3449 18272
intro 18273
dne 18274
mp 17483 18269 18275
intro 18276
mp 17515 18277 3449
mp 17621 3449 18278
intro 18279
gen 18280
mp 17517 3449 18281
intro 18282
dne 18283
mp 17587 3449 18284
intro 18285
gen 18286
mp 17520 17560 18287
intro 18288
dne 18289
intro 18290
mp 2026 3449 3449
intro 18292
intro 18293
mp 2107 3449 18294
intro 18295
dne 18296
mp 2026 18291 18297
intro 18298
mp 2105 3449 3449
intro 18300
intro 18301
mp 2107 3449 18302
intro 18303
dne 18304
mp 2105 18299 18305
intro 18306
mp 2108 3449 3449
intro 18308
intro 18309
mp 2110 3449 18310
intro 18311
dne 18312
mp 2108 18307 18313
intro 18314
mp 2110 3449 15122
intro 18316
dne 18317
mp 445 18315 18318
intro 18319
mp 2111 18320 3449
mp 17495 3449 18321
intro 18322
gen 18323
mp 2113 3449 18324
intro 18325
dne 18326
mp 17468 3449 18327
intro 18328
gen 18329
mp 2116 3449 18330
intro 18331
dne 18332
intro 18333
gen 18334
gen 18335
mp 2154 17441 18336
intro 18337
* 261 389
s 18339
= 7 18340
imp 18341 89
all 18342
imp 18343 89
* 1 18340
+ 18345 5
= 540 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18344 18351
imp 18352 89
imp 18353 89
all 18354
imp 2077 89
all 18356
imp 18357 89
= 743 300
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
imp 298 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
all 18368
spec 1780 548 3449
spec 18369 240 18370
spec 18358 5 18371
= 169 18340
imp 18373 89
all 18374
imp 18375 89
+ 18345 17
= 540 18377
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
imp 18376 18382
imp 18383 89
* 238 540
s 18385
= 7 18386
imp 18387 89
all 18388
imp 18389 89
* 1 18386
+ 18391 5
= 393 18392
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
imp 18390 18397
imp 18398 89
* 238 548
s 18400
= 169 18401
imp 18402 89
all 18403
imp 18404 89
* 1 18401
+ 18406 17
= 389 18407
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
imp 18405 18412
imp 18413 89
= 7 18401
imp 18415 89
all 18416
imp 18417 89
+ 18406 5
= 389 18419
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
imp 18418 18424
imp 18425 89
imp 18426 104
imp 18414 18427
* 241 389
s 18429
= 169 18430
imp 18431 89
all 18432
imp 18433 89
* 1 18430
+ 18435 17
= 540 18436
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
imp 18434 18441
imp 18442 89
= 7 18430
imp 18444 89
all 18445
imp 18446 89
+ 18435 5
= 540 18448
imp 18449 89
all 18450
imp 18451 89
imp 18452 89
imp 18447 18453
imp 18454 89
imp 18455 104
imp 18443 18456
all 18457
* 261 540
s 18459
= 169 18460
imp 18461 89
all 18462
imp 18463 89
* 1 18460
+ 18465 17
= 393 18466
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
imp 18464 18471
imp 18472 89
= 7 18460
imp 18474 89
all 18475
imp 18476 89
+ 18465 5
= 393 18478
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
imp 18477 18483
imp 18484 89
imp 18485 104
imp 18473 18486
all 18487
all 18488
= 743 329
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
imp 327 18494
imp 18495 89
= 743 341
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
imp 340 18501
imp 18502 89
imp 18503 104
imp 18496 18504
all 18505
all 18506
all 18507
spec 354 240 3449
spec 18508 127 18509
spec 18489 17 18510
spec 18458 1 18511
spec 18428 5 18512
= 372 127
imp 18514 89
all 18515
imp 18516 89
= 239 240
imp 18518 89
all 18519
imp 18520 89
imp 18399 18426
imp 18521 18522
imp 2030 17859
all 18524
spec 18525 17 3449
spec 18523 1 18526
mp 18517 18527 3449
mp 18353 18528 3449
mp 14828 18513 18529
mp 15010 18530 3449
subst 18399 1 5 18531 3449
mp 18384 3449 18532
intro 18533
gen 18534
mp 18355 18372 18535
intro 18536
dne 18537
intro 18538
intro 18539
intro 18540
gen 18541
gen 18542
gen 18543
gen 18544
gen 18545
gen 18546
gen 18547
mp 2102 18338 18548
intro 18549
imp 1807 1744
imp 1705 18551
all 18552
+ 240 17
+ 18554 1
= 18555 5
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
imp 18553 18560
imp 18561 89
imp 18562 89
imp 1705 18563
imp 18564 89
imp 18565 89
all 18566
+ 2509 1
= 18568 5
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
imp 1747 18573
imp 18574 89
imp 18575 89
imp 1705 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
spec 1757 113 3449
spec 18581 5 18582
imp 2077 307
imp 2189 18584
all 18585
all 18586
imp 18587 89
imp 2245 18588
imp 18589 89
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
all 18594
imp 18595 89
imp 2045 1998
imp 2030 18597
all 18598
all 18599
imp 18600 89
all 18601
imp 15304 1744
imp 1705 18603
all 18604
= 2270 5
imp 18606 89
all 18607
imp 18608 89
imp 2077 1998
imp 2189 18610
all 18611
all 18612
imp 18613 89
all 18614
imp 18615 89
imp 18609 18616
imp 18605 18617
imp 1705 18618
imp 17858 1998
imp 1935 18620
all 18621
all 18622
imp 18623 89
all 18624
imp 18625 89
imp 6426 18626
imp 1747 18627
imp 1705 18628
all 18629
= 405 1943
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
imp 1941 18635
imp 18636 89
imp 18637 1998
imp 1935 18638
all 18639
all 18640
imp 18641 89
all 18642
imp 18643 89
imp 6479 18644
imp 1747 18645
imp 1705 18646
all 18647
all 18648
spec 2011 127 3449
spec 18649 112 18650
spec 18630 17 18651
spec 18619 1 18652
mp 1705 18653 3449
mp 18553 18654 3449
= 6561 18554
imp 18656 89
all 18657
imp 18658 89
= 2270 2509
imp 18660 89
all 18661
imp 18662 89
imp 18572 18609
imp 18663 18664
= 6422 17
imp 18666 89
all 18667
imp 18668 89
imp 108 6426
imp 18669 18670
all 18671
spec 125 127 3449
spec 18672 6373 18673
spec 18665 1 18674
= 6373 6373
spec 18657 5 3449
refl 6373
law 18678
mp 18676 18677 18679
intro 18680
mp 18659 18675 18681
mp 18559 18682 3449
mp 15299 18655 18683
imp 17858 307
imp 544 18685
all 18686
all 18687
imp 18688 89
imp 6729 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
all 18695
imp 18696 89
= 239 17399
imp 18698 89
all 18699
imp 18700 89
* 1 17399
+ 18702 127
= 5 18703
imp 18704 89
all 18705
imp 18706 89
imp 18707 89
imp 18701 18708
imp 18709 89
= 127 17501
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
imp 17499 18715
imp 18716 89
= 112 17501
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
imp 17499 18722
imp 18723 89
imp 18717 18724
imp 2189 18725
all 18726
all 18727
imp 18728 89
imp 18710 18729
imp 18730 89
imp 18731 89
all 18732
imp 15304 1855
imp 1705 18734
all 18735
= 8 548
imp 18737 89
all 18738
imp 18739 89
imp 18740 1921
imp 1705 18741
all 18742
* 549 127
s 18744
= 169 18745
imp 18746 89
all 18747
imp 18748 89
* 1 18745
+ 18750 17
= 5 18751
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
imp 18749 18756
imp 18757 89
= 240 1943
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
imp 1941 18763
imp 18764 89
imp 18765 1957
imp 544 18766
all 18767
all 18768
imp 18769 89
imp 18758 18770
imp 18771 89
imp 18772 89
all 18773
imp 18774 89
imp 1740 18775
imp 18743 18776
imp 1917 18777
imp 1740 1811
imp 1705 18779
all 18780
= 5 15003
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
imp 15002 18786
imp 18787 89
= 548 2038
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
imp 2036 18793
imp 18794 89
= 112 2038
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
imp 2036 18800
imp 18801 89
imp 18795 18802
imp 1935 18803
all 18804
all 18805
imp 18806 89
imp 18788 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 1807 18812
imp 18781 18813
imp 1803 18814
all 18815
spec 1973 1 3449
spec 1972 5 18817
spec 18816 112 18818
spec 18778 17 18819
mp 1701 18820 3449
mp 18736 18821 3449
= 18568 17
imp 18823 89
all 18824
imp 18825 89
= 113 2509
imp 18827 89
all 18828
imp 18829 89
= 128 3480
imp 18831 89
all 18832
imp 18833 89
+ 3480 1
= 18835 5
imp 18836 89
all 18837
imp 18838 89
imp 18839 1983
imp 18834 18840
= 6561 17
imp 18842 89
all 18843
imp 18844 89
imp 108 15299
imp 18845 18846
all 18847
spec 125 17 3449
spec 18848 18554 18849
spec 18841 5 18850
+ 17 240
= 18852 18554
spec 18828 240 3449
spec 6571 240 6572
mp 18853 18854 18855
intro 18856
mp 18830 18851 18857
mp 18826 18858 3449
mp 117 18822 18859
= 3499 3741
imp 18861 89
all 18862
imp 18863 89
+ 3746 548
= 17 18865
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
imp 18864 18870
imp 18871 89
imp 17881 307
imp 13538 18873
all 18874
all 18875
imp 18876 89
imp 18872 18877
imp 18878 89
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
all 18883
imp 18884 89
spec 18883 1 3449
imp 2077 18724
imp 2189 18887
all 18888
all 18889
imp 18890 89
imp 18710 18891
imp 18892 89
spec 18692 17 3449
mp 18710 3449 3449
= 240 17782
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
imp 17780 18900
imp 18901 89
= 127 17782
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
imp 17780 18907
imp 18908 89
imp 18902 18909
imp 14873 18910
= 240 2038
imp 18912 89
all 18913
imp 18914 89
imp 18915 89
imp 2036 18916
imp 18917 89
imp 18795 18918
imp 13538 18919
all 18920
spec 18921 5 3449
spec 18911 1 18922
mp 2189 18923 3449
* 261 393
s 18925
= 7 18926
imp 18927 89
all 18928
imp 18929 89
* 1 18926
+ 18931 5
= 743 18932
imp 18933 89
all 18934
imp 18935 89
imp 18936 89
imp 18930 18937
imp 18938 89
imp 18939 18902
imp 14873 18940
imp 17881 18795
imp 13538 18942
all 18943
spec 18944 5 3449
spec 18941 1 18945
mp 2189 18946 3449
mp 2077 18947 3449
mp 18717 18924 18948
intro 18949
intro 18950
gen 18951
gen 18952
mp 18890 18895 18953
intro 18954
mp 18893 18894 18955
intro 18956
mp 18694 18886 18957
intro 18958
intro 18959
mp 18728 3449 3449
intro 18961
intro 18962
mp 18730 3449 18963
intro 18964
dne 18965
mp 18728 18960 18966
intro 18967
intro 18895
intro 18969
mp 18730 3449 18970
intro 18971
dne 18972
mp 18710 18968 18973
intro 18974
mp 18731 18975 3449
mp 18885 3449 18976
intro 18977
gen 18978
mp 18733 18860 18979
intro 18980
dne 18981
mp 18697 3449 18982
intro 18983
gen 18984
mp 18602 18684 18985
intro 18986
dne 18987
intro 18988
mp 18559 3449 3449
intro 18990
intro 18991
mp 18561 3449 18992
intro 18993
dne 18994
mp 18559 18989 18995
intro 18996
mp 18553 3449 3449
intro 18998
intro 18999
mp 18561 3449 19000
intro 19001
dne 19002
mp 18553 18997 19003
intro 19004
mp 18562 3449 3449
intro 19006
intro 19007
mp 18564 3449 19008
intro 19009
dne 19010
mp 18562 19005 19011
intro 19012
mp 1705 3449 3449
intro 19014
intro 19015
mp 18564 3449 19016
intro 19017
dne 19018
mp 1705 19013 19019
intro 19020
mp 18565 19021 3449
mp 18596 3449 19022
intro 19023
gen 19024
mp 18567 18583 19025
intro 19026
dne 19027
gen 19028
gen 19029
gen 19030
gen 19031
mp 2062 18550 19032
intro 19033
= 169 127
imp 19035 89
all 19036
imp 19037 89
imp 2045 18724
imp 19038 19039
all 19040
all 19041
imp 19042 89
all 19043
imp 19044 89
imp 1740 19045
all 19046
= 25 17
imp 19048 89
all 19049
imp 19050 89
spec 19046 5 3449
spec 92 5 3449
mp 19051 19052 19053
intro 19054
= 169 238
imp 19056 89
all 19057
imp 19058 89
imp 19059 19039
all 19060
all 19061
imp 19062 89
all 19063
imp 19064 89
imp 1862 19065
imp 19046 19066
all 19067
= 2 17
imp 19069 89
all 19070
imp 19071 89
imp 1677 1999
all 19073
all 19074
imp 19075 89
all 19076
imp 19077 89
imp 19072 19078
ind 19046
= 0 300
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
imp 298 19085
imp 19086 89
imp 17508 19087
imp 1677 19088
all 19089
all 19090
spec 19076 0 3449
= 169 17
imp 19093 89
all 19094
imp 19095 89
spec 181 5 3449
= 372 0
imp 19098 89
all 19099
imp 19100 89
imp 97 14877
imp 19101 19102
spec 14890 0 14891
spec 19103 5 19104
mp 1677 19105 3449
spec 97 5 3449
mp 19072 19106 19107
mp 19096 19097 19108
intro 19109
dne 19110
intro 19111
intro 19112
gen 19113
gen 19114
mp 19091 19092 19115
intro 19116
intro 19117
mp 19079 19080 19118
mp 1740 3449 3449
= 169 241
imp 19121 89
all 19122
imp 19123 89
imp 2077 1957
imp 19124 19125
all 19126
all 19127
imp 19128 89
all 19129
imp 19130 89
imp 17789 89
all 19132
imp 2045 89
all 19134
imp 19135 89
= 393 300
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
imp 298 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
all 19146
spec 1780 240 3449
spec 19147 127 19148
spec 19136 5 19149
imp 17858 18802
imp 2121 19151
all 19152
all 19153
imp 19154 89
all 19155
imp 19156 89
* 238 240
s 19158
= 169 19159
imp 19160 89
all 19161
imp 19162 89
* 1 19159
+ 19164 17
= 5 19165
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
imp 19163 19170
imp 19171 89
imp 18918 18802
imp 2030 19173
all 19174
all 19175
imp 19176 89
imp 19172 19177
imp 19178 89
imp 19179 89
all 19180
= 356 240
imp 19182 89
all 19183
imp 19184 89
= 59 548
imp 19186 89
all 19187
imp 19188 89
imp 15304 19189
imp 1705 19190
all 19191
* 241 548
s 19193
= 169 19194
imp 19195 89
all 19196
imp 19197 89
* 1 19194
+ 19199 17
= 5 19200
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
imp 19198 19205
imp 19206 89
= 548 2070
imp 19208 89
all 19209
imp 19210 89
imp 19211 89
imp 2068 19212
imp 19213 89
= 112 2070
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
imp 2068 19219
imp 19220 89
imp 19214 19221
imp 2189 19222
all 19223
all 19224
imp 19225 89
imp 19207 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
imp 15304 19231
imp 19192 19232
imp 19185 19233
= 356 548
imp 19235 89
all 19236
imp 19237 89
= 59 389
imp 19239 89
all 19240
imp 19241 89
imp 1740 19242
imp 1705 19243
all 19244
= 5 18377
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
imp 18376 19250
imp 19251 89
= 389 17851
imp 19253 89
all 19254
imp 19255 89
imp 19256 89
imp 17849 19257
imp 19258 89
= 112 17851
imp 19260 89
all 19261
imp 19262 89
imp 19263 89
imp 17849 19264
imp 19265 89
imp 19259 19266
imp 1935 19267
all 19268
all 19269
imp 19270 89
imp 19252 19271
imp 19272 89
imp 19273 89
all 19274
imp 19275 89
imp 18740 19276
imp 19245 19277
imp 19238 19278
all 19279
= 540 1943
imp 19281 89
all 19282
imp 19283 89
imp 19284 89
imp 1941 19285
imp 19286 89
imp 19287 1957
imp 1935 19288
all 19289
all 19290
imp 19291 89
imp 1931 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
imp 1740 19297
imp 1924 19298
imp 1917 19299
all 19300
all 19301
spec 1973 5 3449
spec 19302 112 19303
spec 19280 17 19304
spec 19234 1 19305
mp 1803 19306 3449
= 8 389
imp 19308 89
all 19309
imp 19310 89
imp 19311 19189
imp 1705 19312
spec 19313 1 3449
mp 1705 19314 3449
= 128 548
imp 19316 89
all 19317
imp 19318 89
= 25 240
imp 19320 89
all 19321
imp 19322 89
imp 15299 108
imp 19323 19324
spec 125 1 3449
spec 124 112 19326
spec 19325 240 19327
mp 1807 19328 3449
mp 19319 19329 3449
mp 18740 19315 19330
intro 19331
intro 19332
gen 19333
mp 1814 19307 19334
= 6422 127
imp 19336 89
all 19337
imp 19338 89
imp 6479 108
imp 17998 19340
spec 124 548 19326
spec 19341 112 19342
* 238 389
s 19344
= 7 19345
imp 19346 89
all 19347
imp 19348 89
* 1 19345
+ 19350 5
= 540 19351
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
imp 19349 19356
imp 19357 89
= 8 540
imp 19359 89
all 19360
imp 19361 89
imp 19358 19362
= 8 393
imp 19364 89
all 19365
imp 19366 89
imp 2077 19367
all 19368
= 8 743
imp 19370 89
all 19371
imp 19372 89
imp 18365 19373
all 19374
all 19375
spec 1978 548 3449
spec 19376 240 19377
spec 19369 17 19378
spec 19363 1 19379
mp 17789 19380 3449
mp 19311 19343 19381
mp 19339 19382 3449
mp 1807 19335 19383
imp 17881 19221
imp 14173 19385
all 19386
all 19387
imp 19388 89
all 19389
imp 19390 89
spec 19389 1 3449
= 5 240
imp 19393 89
= 372 389
imp 19395 89
all 19396
imp 19397 89
= 548 18478
imp 19399 89
all 19400
imp 19401 89
imp 19402 89
imp 18477 19403
imp 19404 89
= 127 18478
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
imp 18477 19410
imp 19411 89
imp 19405 19412
imp 19398 19413
= 240 17851
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
imp 17849 19419
imp 19420 89
imp 19259 19421
imp 544 19422
all 19423
spec 19424 5 3449
spec 19414 1 19425
mp 2030 19426 3449
* 261 743
s 19428
= 7 19429
imp 19430 89
all 19431
imp 19432 89
* 1 19429
+ 19434 5
= 405 19435
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
imp 19433 19440
imp 19441 89
imp 19442 19405
imp 19398 19443
imp 17905 19259
imp 544 19445
all 19446
spec 19447 5 3449
spec 19444 1 19448
mp 2030 19449 3449
mp 17858 19450 3449
mp 18918 19427 19451
intro 19452
spec 18001 240 18002
spec 18008 240 18009
mp 2121 19455 3449
mp 16336 19454 19456
mp 19394 19457 3449
mp 2030 19453 19458
mp 18802 3449 19459
intro 19460
* 6 540
s 19462
= 169 19463
imp 19464 89
all 19465
imp 19466 89
* 1 19463
+ 19468 17
= 127 19469
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
imp 19467 19474
imp 19475 89
subst 8707 5 240 3449 8812
* 549 393
s 19478
= 7 19479
imp 19480 89
all 19481
imp 19482 89
* 1 19479
+ 19484 5
= 743 19485
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
imp 19483 19490
imp 19491 89
* 2263 540
s 19493
= 7 19494
imp 19495 89
all 19496
imp 19497 89
* 1 19494
+ 19499 5
= 127 19500
imp 19501 89
all 19502
imp 19503 89
imp 19504 89
imp 19498 19505
imp 19506 89
= 239 19479
imp 19508 89
all 19509
imp 19510 89
+ 19484 127
= 743 19512
imp 19513 89
all 19514
imp 19515 89
imp 19516 89
imp 19511 19517
imp 19518 89
* 2263 743
s 19520
= 474 19521
imp 19522 89
all 19523
imp 19524 89
* 1 19521
+ 19526 240
= 405 19527
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
imp 19525 19532
imp 19533 89
= 7 19521
imp 19535 89
all 19536
imp 19537 89
+ 19526 5
= 405 19539
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
imp 19538 19544
imp 19545 89
imp 19546 8705
imp 19534 19547
* 2419 405
s 19549
= 169 19550
imp 19551 89
all 19552
imp 19553 89
* 1 19550
+ 19555 17
= 398 19556
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
imp 19554 19561
imp 19562 89
= 7 19550
imp 19564 89
all 19565
imp 19566 89
+ 19555 5
= 398 19568
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
imp 19567 19573
imp 19574 89
imp 19575 104
imp 19563 19576
all 19577
* 261 398
s 19579
= 169 19580
imp 19581 89
all 19582
imp 19583 89
* 1 19580
+ 19585 17
= 407 19586
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
imp 19584 19591
imp 19592 89
= 7 19580
imp 19594 89
all 19595
imp 19596 89
+ 19585 5
= 407 19598
imp 19599 89
all 19600
imp 19601 89
imp 19602 89
imp 19597 19603
imp 19604 89
imp 19605 104
imp 19593 19606
all 19607
all 19608
= 400 329
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
imp 327 19614
imp 19615 89
= 400 341
imp 19617 89
all 19618
imp 19619 89
imp 19620 89
imp 340 19621
imp 19622 89
imp 19623 104
imp 19616 19624
all 19625
all 19626
all 19627
spec 354 393 3449
spec 19628 540 19629
spec 19609 240 19630
spec 19578 112 19631
spec 19548 1 19632
mp 19519 19633 3449
mp 19492 19634 3449
subst 19507 112 1 19635 3449
intro 19636
* 6 743
s 19638
= 169 19639
imp 19640 89
all 19641
imp 19642 89
* 1 19639
+ 19644 17
= 405 19645
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
imp 19643 19650
imp 19651 89
subst 13819 240 5 19477 13919
subst 19652 5 240 19653 3449
mp 19492 19637 19654
subst 19476 240 5 19477 19655
mp 18802 3449 19656
intro 19657
mp 19394 19461 19658
intro 19659
dne 19660
intro 19661
intro 19662
gen 19663
gen 19664
mp 19154 19392 19665
intro 19666
intro 19667
mp 19176 3449 3449
intro 19669
intro 19670
mp 19178 3449 19671
intro 19672
dne 19673
mp 19176 19668 19674
intro 19675
mp 19172 3449 3449
intro 19677
intro 19678
mp 19178 3449 19679
intro 19680
dne 19681
mp 19172 19676 19682
intro 19683
mp 19179 19684 3449
mp 19391 3449 19685
intro 19686
gen 19687
mp 19181 19384 19688
intro 19689
dne 19690
mp 19157 3449 19691
intro 19692
gen 19693
mp 19133 19150 19694
intro 19695
dne 19696
mp 19131 3449 19697
intro 19698
gen 19699
mp 19044 19120 19700
intro 19701
dne 19702
intro 19703
= 25 168
imp 19705 89
all 19706
imp 19707 89
imp 186 108
imp 19708 19709
spec 124 193 19326
spec 19710 17 19711
spec 102 1 3449
mp 102 19712 19713
mp 1862 19714 3449
mp 1740 19704 19715
intro 19716
intro 19717
gen 19718
mp 19068 19119 19719
mp 19047 19055 19720
intro 19721
intro 19722
intro 19723
gen 19724
gen 19725
gen 19726
gen 19727
mp 2012 19034 19728
intro 19729
mp 304 3449 3449
intro 19731
intro 19732
mp 306 3449 19733
intro 19734
dne 19735
+ 5 299
= 19737 127
spec 19321 299 3449
* 5 323
+ 17 19740
= 19741 1
subst 12127 127 300 3449 12129
= 25 42
spec 15 5 3449
spec 19744 299 19745
subst 19742 300 127 19743 19746
mp 19738 19739 19747
intro 19748
mp 19323 3449 19749
intro 19750
gen 19751
mp 303 19736 19752
intro 19753
dne 19754
intro 19755
gen 19756
gen 19757
gen 19758
gen 19759
mp 1979 19730 19760
intro 19761
* 6 240
s 19763
* 19764 1
* 19159 17
s 19766
= 19765 19767
imp 19768 89
all 19769
imp 19770 89
imp 6358 19771
all 19772
imp 19773 89
all 19774
imp 204 1811
imp 1705 19776
all 19777
* 6 548
s 19779
* 19780 1
* 17776 17
s 19782
= 19781 19783
imp 19784 89
all 19785
imp 19786 89
imp 1862 19787
all 19788
imp 19789 89
all 19790
imp 19791 89
imp 19778 19792
imp 1803 19793
spec 1879 17 3449
spec 19794 5 19795
mp 1917 19796 3449
mp 1924 19797 3449
= 372 19159
imp 19799 89
all 19800
imp 19801 89
+ 19164 112
= 5 19803
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
imp 19802 19808
imp 19809 89
imp 2045 18802
imp 2030 19811
all 19812
all 19813
imp 19814 89
imp 19810 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
* 323 5
s 19821
* 322 240
+ 19823 17
* 19822 19824
+ 240 19825
= 19826 329
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
imp 327 19831
imp 19832 89
* 19194 112
s 19834
* 19193 389
+ 19836 127
* 19835 19837
+ 389 19838
= 19839 1943
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
imp 1941 19844
imp 19845 89
imp 1950 19846
imp 1935 19847
all 19848
all 19849
imp 19850 89
imp 19833 19851
imp 19852 89
s 308
* 293 127
+ 19855 5
* 19854 19856
+ 127 19857
spec 19818 19858 3449
= 25 322
imp 19860 89
all 19861
imp 19862 89
imp 121 18007
spec 175 5 3449
spec 19864 293 19865
= 128 322
imp 19867 89
all 19868
imp 19869 89
= 25 127
imp 19871 89
all 19872
imp 19873 89
= 113 240
imp 19875 89
all 19876
imp 19877 89
imp 15299 121
imp 19878 19879
= 128 17
imp 19881 89
all 19882
imp 19883 89
imp 108 1983
imp 19884 19885
all 19886
spec 125 5 3449
spec 19887 112 19888
spec 19880 293 19889
mp 19874 19890 3449
+ 17678 1
= 19892 322
imp 19893 89
all 19894
imp 19895 89
= 128 17678
imp 19897 89
all 19898
imp 19899 89
* 51 240
= 6561 19901
imp 19902 89
all 19903
imp 19904 89
+ 19901 1
= 19906 5
imp 19907 89
all 19908
imp 19909 89
imp 19910 15299
imp 19905 19911
= 2270 17
imp 19913 89
all 19914
imp 19915 89
imp 108 18609
imp 19916 19917
all 19918
spec 125 112 3449
spec 19919 15175 19920
spec 19912 293 19921
= 112 15175
imp 8705 15299
spec 110 112 3449
spec 19924 15175 19925
= 1 17678
spec 56 112 3449
refl 15175
law 19929
subst 19927 15175 112 19928 19930
mp 19923 19926 19931
mp 19900 19922 19932
= 128 127
imp 19934 89
all 19935
imp 19936 89
= 19906 246
imp 19938 89
all 19939
imp 19940 89
imp 15299 19941
imp 17093 19942
= 356 241
imp 19944 89
all 19945
imp 19946 89
+ 14771 1
= 19948 2193
imp 19949 89
all 19950
imp 19951 89
imp 108 19952
imp 19947 19953
all 19954
= 19948 148
imp 19956 89
all 19957
imp 19958 89
imp 108 19959
imp 1917 19960
all 19961
all 19962
spec 157 51 3449
spec 19963 168 19964
spec 19955 112 19965
spec 19943 112 19966
mp 17089 19967 17102
spec 92 112 3449
mp 19937 19968 19969
mp 19896 19933 19970
mp 19870 19891 19971
mp 19863 19866 19972
mp 327 3449 19973
* 1 19856
+ 19975 127
* 19976 294
+ 19977 5
= 19858 19978
spec 19828 19976 3449
s 1894
* 19981 19824
+ 240 19982
* 1 19824
+ 19984 240
* 19985 323
+ 19986 17
= 19983 19987
* 19159 1
s 19989
* 19158 548
+ 19991 5
* 19990 19992
+ 548 19993
* 1 19992
+ 19995 548
* 19996 19159
+ 19997 5
= 19994 19998
all 19999
* 19194 1
s 20001
* 19193 17
+ 20003 5
* 20002 20004
+ 17 20005
* 1 20004
+ 20007 17
* 20008 19194
+ 20009 5
= 20006 20010
all 20011
all 20012
spec 1892 293 3449
spec 20013 127 20014
spec 20000 5 20015
spec 19988 1 20016
mp 19979 19980 20017
intro 20018
mp 19830 19974 20019
intro 20020
mp 19833 3449 20021
* 1937 1
= 20023 19838
imp 20024 89
all 20025
imp 20026 89
* 18340 1
= 20028 5
imp 20029 89
all 20030
imp 20031 89
+ 540 5
= 20033 18377
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
imp 18376 20038
imp 20039 89
imp 20032 20040
imp 18384 20041
+ 19991 112
* 19767 20043
= 169 18386
imp 20045 89
all 20046
imp 20047 89
+ 18391 17
= 393 20049
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
imp 20048 20054
imp 20055 89
* 18386 1
= 20057 5
imp 20058 89
all 20059
imp 20060 89
+ 393 5
= 20062 20049
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
imp 20048 20067
imp 20068 89
imp 20061 20069
imp 20056 20070
all 20071
= 169 18926
imp 20073 89
all 20074
imp 20075 89
+ 18931 17
= 743 20077
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
imp 20076 20082
imp 20083 89
* 18926 1
= 20085 5
imp 20086 89
all 20087
imp 20088 89
+ 743 5
= 20090 20077
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
imp 20076 20095
imp 20096 89
imp 20089 20097
imp 20084 20098
all 20099
all 20100
= 405 329
imp 20102 89
all 20103
imp 20104 89
imp 20105 89
imp 327 20106
imp 20107 89
+ 405 5
= 20109 329
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
imp 327 20114
imp 20115 89
imp 1898 20116
imp 20108 20117
all 20118
all 20119
all 20120
spec 1912 548 3449
spec 20121 240 20122
spec 20101 5 20123
spec 20072 1 20124
spec 20042 20044 20125
mp 1950 20126 3449
= 20023 19835
imp 20128 89
all 20129
imp 20130 89
* 549 389
s 20132
* 20133 127
s 20134
= 20028 20135
imp 20136 89
all 20137
imp 20138 89
* 20135 5
= 20028 20140
imp 20141 89
all 20142
imp 20143 89
imp 20139 20144
= 20057 17
imp 20146 89
all 20147
imp 20148 89
= 20057 69
imp 20150 89
all 20151
imp 20152 89
imp 20149 20153
all 20154
spec 1725 19764 3449
spec 20155 19767 20156
spec 20145 20043 20157
* 6 389
s 20159
* 20160 1
= 20161 20135
imp 20162 89
all 20163
imp 20164 89
imp 2979 20165
spec 20166 5 3449
mp 1935 20167 3449
mp 20131 20158 20168
mp 20027 20127 20169
intro 20170
intro 20171
gen 20172
gen 20173
mp 19850 20022 20174
intro 20175
mp 19853 19859 20176
intro 20177
mp 19820 3449 20178
intro 20179
gen 20180
mp 19775 19798 20181
intro 20182
dne 20183
intro 20184
intro 20185
intro 20186
gen 20187
gen 20188
gen 20189
gen 20190
mp 1974 19762 20191
intro 20192
mp 327 3449 3449
intro 20194
intro 20195
mp 335 3449 20196
intro 20197
dne 20198
mp 327 3449 20199
mp 333 3449 3449
intro 20201
intro 20202
mp 335 3449 20203
intro 20204
dne 20205
= 4324 19803
imp 20207 89
all 20208
imp 20209 89
= 19989 17
imp 20211 89
all 20212
+ 19199 127
= 390 20214
imp 20215 89
all 20216
imp 20217 89
* 8 19159
+ 20219 112
= 4324 20220
spec 20216 8 3449
* 18 19194
+ 20223 127
= 6570 20224
* 5 19159
+ 20226 112
subst 13661 548 20227 3449 13815
* 17 19194
+ 20229 127
+ 20230 1
= 20231 20224
* 19194 5
= 1 20233
refl 19989
law 20235
subst 20234 19989 17 3449 20236
subst 12233 17 19989 20237 12836
+ 20230 20233
= 20239 1
* 127 240
* 1 20241
* 5 20241
+ 14559 112
+ 20243 20244
+ 5 20245
+ 14352 20246
+ 20242 20247
+ 1 20248
= 1 20224
= 20224 1
+ 20243 14559
+ 5 20252
+ 14352 20253
+ 20242 20254
+ 1 20255
+ 20256 112
* 240 548
* 5 20258
* 17 20258
+ 20260 14560
+ 17 20261
+ 2640 20262
+ 20259 20263
+ 5 20264
+ 20265 127
= 20266 1
+ 20255 112
+ 1 20268
+ 20264 127
+ 5 20270
= 20271 8
= 20270 1
+ 20254 112
+ 20242 20274
+ 20263 127
+ 20259 20276
+ 20259 1
= 20277 20278
= 20276 1
+ 20253 112
+ 14352 20281
+ 20262 127
+ 2640 20283
+ 2640 1
= 20284 20285
= 20283 1
+ 20252 112
+ 5 20288
+ 20261 127
+ 17 20290
= 20291 25
+ 20261 1
+ 14560 1
+ 20260 20294
= 20293 20295
* 548 389
* 112 20297
+ 20298 5
+ 20299 1
+ 20298 8
= 20300 20301
all 20302
spec 23 20243 3449
spec 20303 14559 20304
spec 20296 112 20305
refl 20289
law 20307
subst 20292 20288 20245 20306 20308
+ 20262 1
+ 17 20293
= 20310 20311
+ 112 8
= 159 20313
all 20314
spec 23 5 3449
spec 20315 20252 20316
spec 20312 112 20317
subst 20287 20289 20246 20309 20318
refl 20282
law 20320
subst 20286 20281 20246 20319 20321
+ 20263 1
+ 2640 20310
= 20323 20324
+ 16208 5
+ 20326 1
+ 16208 8
= 20327 20328
all 20329
spec 23 14352 3449
spec 20330 20253 20331
spec 20325 112 20332
subst 20280 20282 20247 20322 20333
refl 20275
law 20335
subst 20279 20274 20247 20334 20336
+ 20264 1
+ 20259 20323
= 20338 20339
* 17 20297
+ 20341 5
+ 20342 1
+ 20341 8
= 20343 20344
all 20345
spec 23 20242 3449
spec 20346 20254 20347
spec 20340 112 20348
subst 20273 20275 20248 20337 20349
refl 20269
law 20351
subst 20272 20268 20248 20350 20352
+ 20265 1
+ 5 20338
= 20354 20355
spec 23 1 3449
spec 22 20255 20357
spec 20356 112 20358
subst 20267 20269 20249 20353 20359
= 20224 3454
= 20223 1
+ 20241 240
+ 51 20363
* 13 20364
+ 20258 548
+ 51 20366
* 6547 20367
= 20368 1
+ 20242 14352
+ 1 20370
+ 20371 20253
+ 20259 2640
+ 5 20373
+ 20374 20262
= 20375 1
+ 20370 20253
+ 1 20377
+ 20373 20262
+ 5 20379
= 20380 8
+ 20373 1
+ 20259 20285
= 20382 20383
spec 20346 14352 20347
spec 20384 20253 20385
refl 20378
law 20387
subst 20381 20377 20255 20386 20388
+ 20374 1
+ 5 20382
= 20390 20391
spec 22 20370 20357
spec 20392 20253 20393
subst 20376 20378 20256 20389 20394
* 1 20364
* 5 20364
+ 20396 20397
* 5 20367
* 17 20367
+ 20399 20400
= 20401 1
+ 20371 20397
+ 20374 20400
= 20404 20390
= 20400 1
* 5 51
* 5 20363
+ 20407 20408
* 17 51
* 17 20366
+ 20410 20411
= 20412 1
+ 5 20408
+ 17 20411
= 20415 25
+ 20258 1
* 17 20417
+ 20260 70
= 20418 20419
* 112 8
+ 148 1714
= 20421 20422
all 20423
spec 74 5 3449
spec 20424 20241 20425
spec 20420 240 20426
refl 20414
law 20428
subst 20416 20408 20252 20427 20429
+ 1 20411
= 20412 20431
spec 53 5 3449
refl 20409
law 20434
subst 20432 20407 5 20433 20435
subst 20413 20414 20253 20430 20436
* 17 356
+ 20410 70
= 20438 20439
spec 20424 51 20425
spec 20440 20363 20441
subst 20406 20409 20253 20437 20442
refl 20403
law 20444
subst 20405 20397 20253 20443 20445
+ 1 20400
= 20401 20447
= 20399 1
* 1 20363
+ 52 20450
* 5 20366
+ 20407 20452
= 20453 1
+ 1 20450
+ 5 20452
= 20456 8
* 5 20417
+ 20259 59
= 20458 20459
spec 74 1 3449
spec 73 20241 20461
spec 20460 240 20462
refl 20455
law 20464
subst 20457 20450 20370 20463 20465
+ 1 20452
= 20453 20467
spec 53 1 3449
refl 20451
law 20470
subst 20468 52 1 20469 20471
subst 20454 20455 20371 20466 20472
* 5 356
+ 20407 59
= 20474 20475
spec 73 51 20461
spec 20476 20363 20477
subst 20449 20451 20371 20473 20478
refl 20398
law 20480
subst 20448 20396 20371 20479 20481
subst 20402 20403 20372 20446 20482
* 6547 1
+ 59 70
= 20484 20485
spec 80 1 3449
spec 79 5 20487
spec 20486 20364 20488
subst 20369 20398 20372 20483 20489
subst 20369 20372 20256 20395 20490
* 13 19159
* 6547 19194
= 20493 20484
= 19194 1
+ 20363 51
+ 20366 51
= 20497 1
+ 51 240
+ 20241 20499
+ 20258 356
+ 51 20417
= 20501 20502
+ 20297 8
+ 20297 1
+ 5 20505
= 20504 20506
all 20507
spec 34 20241 3449
spec 20508 51 20509
spec 20503 240 20510
+ 240 51
+ 20241 20512
+ 548 51
+ 20258 20514
= 20515 20417
+ 1 548
= 2270 20517
spec 15 240 3449
spec 20518 51 20519
refl 20513
law 20521
subst 20516 20512 20499 20520 20522
+ 20366 1
+ 20258 2270
= 20524 20525
+ 20297 5
+ 20527 1
= 20528 20504
all 20529
spec 23 20241 3449
spec 20530 240 20531
spec 20526 51 20532
subst 20498 20513 20500 20523 20533
subst 20498 20500 20364 20511 20534
s 20363
= 1 20497
+ 20363 0
s 20538
+ 20366 0
s 20540
= 20541 193
add0 20363
law 20543
refl 20539
law 20545
subst 20542 20538 20363 20544 20546
addS 20363 0
law 20548
subst 20498 20539 20536 20547 20549
refl 20496
law 20551
subst 20537 20496 20536 20550 20552
= 19194 193
= 19193 1
+ 51 127
* 20556 240
* 20499 548
= 20558 1
+ 240 20241
spec 20518 20241 20519
+ 19901 20241
* 51 548
+ 20563 20258
+ 1 20258
= 20564 20565
spec 56 240 3449
refl 20562
law 20568
subst 20566 19901 240 20567 20569
* 20499 1
* 240 1
+ 55 20572
= 20571 20573
+ 51 5
* 20575 1
+ 55 59
= 20576 20577
all 20578
spec 80 51 3449
spec 20579 127 20580
spec 20574 240 20581
subst 20559 20562 20560 20570 20582
subst 20559 20560 20363 20561 20583
= 19193 14405
= 241 1
= 6561 16728
spec 15 127 3449
spec 20587 51 20588
= 1 20512
= 20512 1
+ 127 0
s 20592
= 6679 193
add0 127
law 20595
refl 20593
law 20597
subst 20594 20592 127 20596 20598
addS 127 0
law 20600
subst 20591 20593 238 20599 20601
refl 8626
law 20603
subst 20590 8626 238 20602 20604
subst 20586 8626 20556 20589 20605
refl 19158
law 20607
subst 20585 238 20556 20606 20608
subst 20555 20557 20363 20584 20609
refl 19159
law 20611
subst 20554 19158 20363 20610 20612
subst 20495 20536 20496 20553 20613
subst 20495 20496 20364 20535 20614
refl 20492
law 20616
subst 20494 19159 20364 20615 20617
= 20223 19199
spec 19744 1 19745
refl 20219
law 20621
subst 20619 8 13 20620 20622
subst 20362 20492 20365 20618 20623
subst 20362 20365 20256 20491 20624
refl 20220
law 20626
subst 20361 20219 20256 20625 20627
subst 20251 20257 20249 20360 20628
subst 20250 20220 20249 20629 20627
+ 20246 20371
+ 14560 127
+ 20260 20632
+ 17 20633
+ 20634 20374
= 20635 1
+ 14352 20245
+ 20242 20637
+ 1 20638
+ 5 20639
+ 2640 20633
+ 20259 20641
+ 5 20642
+ 17 20643
= 20644 1
+ 5 20638
+ 1 20646
+ 17 20642
+ 5 20648
= 20649 8
= 20648 1
+ 5 20637
+ 20242 20652
+ 17 20641
+ 20259 20654
= 20655 20278
+ 17 20285
+ 2640 25
= 20657 20658
+ 5 113
= 20313 20660
all 20661
spec 34 5 3449
spec 20662 14352 20663
spec 20659 20245 20664
refl 20653
law 20666
subst 20656 20652 20247 20665 20667
+ 17 20278
+ 20259 25
= 20669 20670
spec 20662 20242 20663
spec 20671 20637 20672
subst 20651 20653 20248 20668 20673
refl 20647
law 20675
subst 20650 20646 20248 20674 20676
spec 20662 1 20663
spec 32 20638 20678
subst 20645 20647 20249 20677 20679
+ 20245 20371
+ 5 20681
+ 20633 20374
+ 17 20683
= 20684 25
= 20683 1
+ 14352 20244
+ 20242 20687
+ 1 20688
+ 20243 20689
+ 2640 20632
+ 20259 20691
+ 5 20692
+ 20260 20693
= 20694 1
+ 20243 20688
+ 1 20696
+ 20260 20692
+ 5 20698
= 20699 8
= 20698 1
+ 20243 20687
+ 20242 20702
+ 20260 20691
+ 20259 20704
= 20705 20278
+ 20260 20285
+ 20260 1
+ 2640 20708
= 20707 20709
+ 20298 1
+ 5 20711
= 20301 20712
all 20713
spec 34 20243 3449
spec 20714 14352 20715
spec 20710 20244 20716
refl 20703
law 20718
subst 20706 20702 20637 20717 20719
+ 20260 20278
+ 20259 20708
= 20721 20722
spec 20714 20242 20715
spec 20723 20687 20724
subst 20701 20703 20638 20720 20725
refl 20697
law 20727
subst 20700 20696 20638 20726 20728
+ 20260 8
+ 5 20708
= 20730 20731
spec 20714 1 20715
spec 20732 20688 20733
subst 20695 20697 20639 20729 20734
+ 20244 20371
+ 20243 20736
+ 20632 20374
+ 20260 20738
= 20739 20708
= 20738 1
+ 14352 112
+ 20242 20742
+ 1 20743
+ 14559 20744
+ 2640 127
+ 20259 20746
+ 5 20747
+ 14560 20748
= 20749 1
+ 14559 20743
+ 1 20751
+ 14560 20747
+ 5 20753
= 20754 8
= 20753 1
+ 14559 20742
+ 20242 20757
+ 14560 20746
+ 20259 20759
= 20760 20278
+ 14560 20285
+ 2640 20294
= 20762 20763
* 112 389
+ 20765 8
+ 20765 1
+ 5 20767
= 20766 20768
all 20769
spec 34 14559 3449
spec 20770 14352 20771
spec 20764 112 20772
refl 20758
law 20774
subst 20761 20757 20687 20773 20775
+ 14560 20278
+ 20259 20294
= 20777 20778
spec 20770 20242 20771
spec 20779 20742 20780
subst 20756 20758 20688 20776 20781
refl 20752
law 20783
subst 20755 20751 20688 20782 20784
+ 14560 8
+ 5 20294
= 20786 20787
spec 20770 1 20771
spec 20788 20743 20789
subst 20750 20752 20689 20785 20790
+ 112 20371
+ 14559 20792
+ 127 20374
+ 14560 20794
= 20795 20294
= 20794 1
+ 112 20370
+ 1 20798
+ 127 20373
+ 5 20800
= 20801 8
= 20800 1
+ 112 14352
+ 20242 20804
+ 127 2640
+ 20259 20806
= 20807 20278
spec 3455 14352 3456
refl 20805
law 20810
subst 20808 20804 20742 20809 20811
+ 127 20278
+ 20259 128
= 20813 20814
spec 6564 20242 6565
spec 20815 14352 20816
subst 20803 20805 20743 20812 20817
refl 20799
law 20819
subst 20802 20798 20743 20818 20820
spec 6564 1 6565
spec 6589 20370 20822
subst 20797 20799 20744 20821 20823
refl 20793
law 20825
subst 20796 20792 20744 20824 20826
+ 20632 1
+ 14560 128
= 20828 20829
+ 20765 5
+ 20831 1
= 20832 20766
all 20833
spec 23 14559 3449
spec 20834 112 20835
spec 20830 20371 20836
subst 20741 20793 20745 20827 20837
subst 20741 20745 20689 20791 20838
refl 20737
law 20840
subst 20740 20736 20689 20839 20841
+ 20633 1
+ 20260 20828
= 20843 20844
spec 20303 20244 20304
spec 20845 20371 20846
subst 20686 20737 20690 20842 20847
subst 20686 20690 20639 20735 20848
refl 20682
law 20850
subst 20685 20681 20639 20849 20851
+ 20634 1
+ 17 20843
= 20853 20854
spec 20315 20245 20316
spec 20855 20371 20856
subst 20636 20682 20640 20852 20857
subst 20636 20640 20249 20680 20858
+ 20246 19989
+ 20634 20233
= 20861 20853
= 20233 1
* 20364 1
* 20367 5
= 20865 1
* 20363 1
+ 55 20867
* 20366 5
+ 357 20869
= 20870 1
+ 1 20867
+ 5 20869
= 20873 8
= 20869 1
* 20241 1
+ 20876 20572
* 20258 5
+ 20878 16214
= 20879 1
+ 20242 20572
+ 20259 16214
= 20882 20278
spec 15482 1 15483
refl 20881
law 20885
subst 20883 20572 14352 20884 20886
+ 1 16214
= 20879 20888
= 20878 1
* 127 14352
* 240 2640
= 20892 1
* 14295 240
* 14559 1
* 5 20572
= 20895 20896
spec 86 1 3449
spec 85 127 20898
spec 20897 240 20899
* 13252 240
* 15499 548
= 20902 14405
= 20572 14352
spec 66 127 3449
spec 20904 1 20905
refl 20901
law 20907
subst 20903 13252 14295 20906 20908
= 1 20902
* 15499 1
* 240 59
= 20911 20912
* 16214 1
* 548 59
= 20914 20915
all 20916
spec 86 127 3449
spec 20917 1 20918
spec 20913 240 20919
subst 20910 20901 20891 20920 20908
subst 20893 20901 20894 20909 20921
subst 20893 20894 20242 20900 20922
* 127 20572
* 240 16214
= 20925 20572
refl 20924
law 20927
subst 20926 20572 14352 20884 20928
* 20258 1
* 240 15456
= 20930 20931
spec 20917 240 20918
spec 20932 1 20933
subst 20890 20924 20891 20929 20934
subst 20890 20891 20242 20923 20935
refl 20877
law 20937
subst 20889 20876 20242 20936 20938
subst 20880 20881 20370 20887 20939
* 20366 1
+ 20930 15456
= 20941 20942
* 20527 1
* 20297 1
+ 20945 59
= 20944 20946
all 20947
spec 80 20241 3449
spec 20948 240 20949
spec 20943 1 20950
subst 20875 20877 20370 20940 20951
refl 20872
law 20953
subst 20874 20867 20370 20952 20954
+ 1 20869
= 20870 20956
spec 56 1 3449
refl 20868
law 20959
subst 20957 55 1 20958 20960
subst 20871 20872 20371 20955 20961
* 20367 1
+ 55 20941
= 20963 20964
spec 20579 20363 20580
spec 20965 1 20966
subst 20866 20868 20371 20962 20967
= 20233 64
subst 20969 19159 20364 20615 20236
subst 20863 20864 20371 20968 20970
refl 20860
law 20972
subst 20862 19989 20371 20971 20973
+ 1 20233
= 20239 20975
= 20230 1
= 20230 3454
= 20229 1
= 20229 70
refl 20226
law 20981
subst 20980 19159 20364 20615 20982
subst 20979 20397 20253 20443 20983
refl 20227
law 20985
subst 20978 20226 20253 20984 20986
subst 20977 20281 20246 20319 20987
+ 20227 19989
refl 20989
law 20990
subst 20976 20227 20246 20988 20991
subst 20240 20860 20631 20974 20992
subst 20240 20631 20249 20859 20993
subst 20240 20249 20220 20630 20994
subst 20232 19989 17 20238 20995
subst 20225 20227 548 20228 20996
mp 20221 20222 20997
intro 20998
mp 20218 3449 20999
intro 21000
gen 21001
mp 20213 3449 21002
intro 21003
dne 21004
mp 20210 3449 21005
intro 21006
gen 21007
mp 332 20206 21008
intro 21009
dne 21010
mp 1903 20200 21011
intro 21012
intro 21013
intro 21014
gen 21015
gen 21016
gen 21017
gen 21018
gen 21019
mp 1913 20193 21020
intro 21021
+ 13036 17
* 2013 21023
+ 112 21024
= 21025 1
* 5 112
* 1 21027
* 1 15474
* 112 112
* 17 21030
* 1 21031
+ 17 15474
+ 5 21033
+ 21032 21034
+ 21029 21035
+ 21028 21036
+ 64 21037
* 5 21023
+ 21039 112
* 21040 238
+ 21041 17
= 1 21042
= 21042 1
+ 21032 21033
+ 21029 21045
+ 21028 21046
+ 64 21047
+ 21048 5
* 17 127
* 5 21050
* 112 127
* 5 21052
* 127 127
* 112 21054
* 5 21055
+ 112 21052
+ 21056 21057
+ 21053 21058
+ 21051 21059
+ 15472 21060
+ 21061 17
= 21062 1
+ 21047 5
+ 64 21064
+ 21060 17
+ 15472 21066
+ 15472 1
= 21067 21068
= 21066 1
+ 21046 5
+ 21028 21071
+ 21059 17
+ 21051 21073
+ 21051 1
= 21074 21075
= 21073 1
+ 21045 5
+ 21029 21078
+ 21058 17
+ 21053 21080
+ 21053 1
= 21081 21082
= 21080 1
+ 21033 5
+ 21032 21085
+ 21057 17
+ 21056 21087
+ 21056 1
= 21088 21089
= 21087 1
+ 5 15474
+ 17 21092
spec 6586 15474 6592
+ 15474 5
+ 17 21095
+ 21052 17
+ 112 21097
= 21098 113
+ 21052 1
+ 1 21052
= 21100 21101
spec 15 15474 3449
spec 21102 5 21103
refl 21096
law 21105
subst 21099 21095 21092 21104 21106
+ 21057 1
+ 112 21100
= 21108 21109
spec 6606 15474 6607
spec 21110 5 21111
subst 21091 21096 21093 21107 21112
subst 21091 21093 21034 21094 21113
refl 21086
law 21115
subst 21090 21085 21034 21114 21116
+ 21058 1
+ 21056 21108
= 21118 21119
* 240 240
* 127 21121
* 17 21122
+ 21123 5
+ 21124 1
+ 21123 8
= 21125 21126
all 21127
spec 23 21032 3449
spec 21128 21033 21129
spec 21120 5 21130
subst 21084 21086 21035 21117 21131
refl 21079
law 21133
subst 21083 21078 21035 21132 21134
+ 21059 1
+ 21053 21118
= 21136 21137
* 17 20241
+ 21139 5
+ 21140 1
+ 21139 8
= 21141 21142
all 21143
spec 23 21029 3449
spec 21144 21045 21145
spec 21138 5 21146
subst 21077 21079 21036 21135 21147
refl 21072
law 21149
subst 21076 21071 21036 21148 21150
+ 21060 1
+ 21051 21136
= 21152 21153
* 112 240
* 17 21155
+ 21156 5
+ 21157 1
+ 21156 8
= 21158 21159
all 21160
spec 23 21028 3449
spec 21161 21046 21162
spec 21154 5 21163
subst 21070 21072 21037 21151 21164
refl 21065
law 21166
subst 21069 21064 21037 21165 21167
+ 21061 1
+ 15472 21152
= 21169 21170
+ 21095 1
+ 15474 8
= 21172 21173
all 21174
spec 23 64 3449
spec 21175 21047 21176
spec 21171 5 21177
subst 21063 21065 21038 21168 21178
= 21042 42
= 21041 1
+ 21029 17
+ 64 21182
* 21183 8617
+ 21053 112
+ 15472 21185
* 21186 20556
= 21187 1
+ 64 21028
+ 21189 21046
+ 15472 21051
+ 21191 1
+ 15472 21075
= 21192 21193
spec 21175 21028 21176
spec 21194 21046 21195
* 64 8617
* 21182 8617
+ 21197 21198
* 15472 20556
* 21185 20556
+ 21200 21201
= 21202 1
+ 21189 21198
+ 21191 21201
= 21205 21192
= 21201 1
+ 21029 21032
+ 21208 21033
+ 21053 21056
+ 21210 1
+ 21053 21089
= 21211 21212
spec 21144 21032 21145
spec 21213 21033 21214
* 21029 8617
* 17 8617
+ 21216 21217
* 21053 20556
* 112 20556
+ 21219 21220
= 21221 1
+ 21208 21217
+ 21210 21220
= 21224 21211
= 21220 1
+ 20410 15474
* 112 51
+ 21228 21052
= 21229 21101
spec 53 17 3449
refl 21227
law 21232
subst 21230 20410 17 21231 21233
* 112 356
+ 21228 1714
= 21235 21236
* 127 8
* 127 5
+ 21239 13252
= 21238 21240
all 21241
spec 74 17 3449
spec 21242 51 21243
spec 21237 112 21244
subst 21226 21227 21033 21234 21245
refl 21223
law 21247
subst 21225 21217 21033 21246 21248
+ 1 21220
= 21221 21250
= 21219 1
* 21029 51
* 21029 112
+ 21253 21254
* 21053 51
* 21053 127
+ 21256 21257
= 21258 1
+ 21029 21254
+ 21053 21257
= 21261 21082
= 21257 1
* 15474 112
* 1 21264
* 21052 127
* 5 21266
= 21267 59
* 21052 1
* 112 13252
= 21269 21270
* 21239 1
* 127 59
= 21272 21273
all 21274
spec 86 17 3449
spec 21275 112 21276
spec 21271 112 21277
refl 21265
law 21279
subst 21268 21264 21031 21278 21280
* 21053 1
* 5 21269
= 21282 21283
spec 85 15474 20898
spec 21284 112 21285
subst 21263 21265 21032 21281 21286
refl 21260
law 21288
subst 21262 21254 21032 21287 21289
+ 1 21257
= 21258 21291
spec 53 21029 3449
refl 21255
law 21294
subst 21292 21253 21029 21293 21295
subst 21259 21260 21208 21290 21296
* 21053 356
+ 21256 21282
= 21298 21299
* 21139 8
* 21139 5
* 21139 1
+ 21302 21303
= 21301 21304
all 21305
spec 74 21029 3449
spec 21306 51 21307
spec 21300 112 21308
subst 21252 21255 21208 21297 21309
refl 21218
law 21311
subst 21251 21216 21208 21310 21312
subst 21222 21223 21209 21249 21313
* 21185 1
+ 21282 1714
= 21315 21316
* 21140 1
+ 21303 59
= 21318 21319
all 21320
spec 80 21029 3449
spec 21321 17 21322
spec 21317 8617 21323
subst 21207 21218 21209 21314 21324
subst 21207 21209 21046 21215 21325
refl 21204
law 21327
subst 21206 21198 21046 21326 21328
+ 1 21201
= 21202 21330
= 21200 1
* 64 51
* 64 112
+ 21333 21334
* 15472 51
* 15472 127
+ 21336 21337
= 21338 1
+ 64 21334
+ 15472 21337
= 21341 21068
* 15472 1
* 5 70
= 21343 21344
spec 85 5 20898
spec 21345 112 21346
refl 21340
law 21348
subst 21342 21334 21028 21347 21349
+ 1 21337
= 21338 21351
spec 53 64 3449
refl 21335
law 21354
subst 21352 21333 64 21353 21355
subst 21339 21340 21189 21350 21356
* 15472 356
+ 21336 21343
= 21358 21359
* 15474 8
* 15474 5
+ 21362 15534
= 21361 21363
all 21364
spec 74 64 3449
spec 21365 51 21366
spec 21360 112 21367
subst 21332 21335 21189 21357 21368
refl 21199
law 21370
subst 21331 21197 21189 21369 21371
subst 21203 21204 21190 21329 21372
* 21186 1
+ 21343 21315
= 21374 21375
* 21095 1
+ 15534 59
= 21377 21378
all 21379
spec 80 64 3449
spec 21380 21182 21381
spec 21376 8617 21382
subst 21188 21199 21190 21373 21383
subst 21188 21190 21048 21196 21384
* 21183 261
* 21186 238
= 21387 21374
= 238 1
= 1 8626
= 8626 1
= 20593 193
add0 112
law 21393
refl 8685
law 21395
subst 21392 8684 112 21394 21396
addS 112 0
law 21398
subst 21391 8685 261 21397 21399
refl 8624
law 21401
subst 21390 8624 261 21400 21402
subst 21389 8624 8617 8629 21403
refl 21386
law 21405
subst 21388 261 8617 21404 21406
* 1 238
= 21041 21408
= 21040 1
+ 64 21029
+ 21411 17
+ 15472 21053
+ 21413 1
+ 15472 21082
= 21414 21415
spec 21175 21029 21176
spec 21416 17 21417
= 21040 6570
= 21039 1
* 1 21092
* 5 25
+ 15472 59
= 21422 21423
spec 73 5 20461
spec 21424 15474 21425
= 21039 59
= 21023 1
= 21023 42
= 13252 14295
spec 66 112 3449
spec 21430 17 21431
refl 1882
law 21433
subst 21429 788 15474 21432 21434
subst 21428 21095 21092 21104 21435
refl 1885
law 21437
subst 21427 1882 21092 21436 21438
subst 21420 21421 21411 21426 21439
refl 1886
law 21441
subst 21419 1885 21411 21440 21442
subst 21410 21412 21183 21418 21443
refl 1887
law 21445
subst 21409 1886 21183 21444 21446
subst 21181 21386 21184 21407 21447
subst 21181 21184 21048 21385 21448
refl 1888
law 21450
subst 21180 1887 21048 21449 21451
subst 21044 21049 21038 21179 21452
subst 21043 1888 21038 21453 21451
+ 21032 21092
+ 21029 21455
+ 21028 21456
+ 64 21457
+ 17 21458
+ 17 21052
+ 21056 21460
+ 21053 21461
+ 21051 21462
+ 15472 21463
+ 112 21464
= 21465 1
+ 17 21457
+ 64 21467
+ 112 21463
+ 15472 21469
= 21470 21068
= 21469 1
+ 17 21456
+ 21028 21473
+ 112 21462
+ 21051 21475
= 21476 21075
= 21475 1
+ 17 21455
+ 21029 21479
+ 112 21461
+ 21053 21481
= 21482 21082
= 21481 1
+ 21032 21093
+ 112 21460
+ 21056 21486
= 21487 21089
refl 21485
law 21489
subst 21488 21093 21034 21094 21490
+ 112 21089
+ 21056 113
= 21492 21493
spec 6590 21032 6591
spec 21494 21092 21495
subst 21484 21485 21035 21491 21496
refl 21480
law 21498
subst 21483 21479 21035 21497 21499
+ 112 21082
+ 21053 113
= 21501 21502
spec 6590 21029 6591
spec 21503 21455 21504
subst 21478 21480 21036 21500 21505
refl 21474
law 21507
subst 21477 21473 21036 21506 21508
+ 112 21075
+ 21051 113
= 21510 21511
spec 6590 21028 6591
spec 21512 21456 21513
subst 21472 21474 21037 21509 21514
refl 21468
law 21516
subst 21471 21467 21037 21515 21517
+ 112 21068
+ 15472 113
= 21519 21520
spec 6590 64 6591
spec 21521 21457 21522
subst 21466 21468 21038 21518 21523
= 21025 113
= 21024 1
+ 1 2733
+ 51 21527
* 21528 21092
* 5 127
+ 5 21530
+ 51 21531
* 21532 21460
= 21533 1
+ 21028 21208
+ 64 21535
+ 21092 21536
+ 21051 21210
+ 15472 21538
+ 21460 21539
= 21540 1
+ 21032 15474
+ 21029 21542
+ 21028 21543
+ 64 21544
+ 5 21545
+ 21056 21052
+ 21053 21547
+ 21051 21548
+ 15472 21549
+ 17 21550
= 21551 1
+ 5 21544
+ 64 21553
+ 17 21549
+ 15472 21555
= 21556 21068
= 21555 1
+ 5 21543
+ 21028 21559
+ 17 21548
+ 21051 21561
= 21562 21075
= 21561 1
+ 5 21542
+ 21029 21565
+ 17 21547
+ 21053 21567
= 21568 21082
+ 17 21089
+ 21056 25
= 21570 21571
spec 20662 21032 20663
spec 21572 15474 21573
refl 21566
law 21575
subst 21569 21565 21455 21574 21576
+ 17 21082
+ 21053 25
= 21578 21579
spec 20662 21029 20663
spec 21580 21542 21581
subst 21564 21566 21456 21577 21582
refl 21560
law 21584
subst 21563 21559 21456 21583 21585
+ 17 21075
+ 21051 25
= 21587 21588
spec 20662 21028 20663
spec 21589 21543 21590
subst 21558 21560 21457 21586 21591
refl 21554
law 21593
subst 21557 21553 21457 21592 21594
+ 17 21068
+ 15472 25
= 21596 21597
spec 20662 64 20663
spec 21598 21544 21599
subst 21552 21554 21458 21595 21600
+ 15474 21536
+ 5 21602
+ 21052 21539
+ 17 21604
= 21605 25
= 21604 1
+ 15474 21535
+ 64 21608
+ 21052 21538
+ 15472 21610
= 21611 21068
= 21610 1
+ 15474 21208
+ 21028 21614
+ 21052 21210
+ 21051 21616
= 21617 21075
= 21616 1
+ 15474 21032
+ 21029 21620
+ 21052 21056
+ 21053 21622
= 21623 21082
spec 21102 21032 21103
refl 21621
law 21626
subst 21624 21620 21542 21625 21627
+ 21052 21082
+ 21053 21100
= 21629 21630
+ 20241 8
+ 20241 1
+ 5 21633
= 21632 21634
all 21635
spec 34 15474 3449
spec 21636 21029 21637
spec 21631 21032 21638
subst 21619 21621 21543 21628 21639
refl 21615
law 21641
subst 21618 21614 21543 21640 21642
+ 21052 21075
+ 21051 21100
= 21644 21645
spec 21636 21028 21637
spec 21646 21208 21647
subst 21613 21615 21544 21643 21648
refl 21609
law 21650
subst 21612 21608 21544 21649 21651
+ 21052 21068
+ 15472 21100
= 21653 21654
spec 21636 64 21637
spec 21655 21535 21656
subst 21607 21609 21545 21652 21657
refl 21603
law 21659
subst 21606 21602 21545 21658 21660
+ 21460 1
+ 17 21100
= 21662 21663
spec 20315 15474 20316
spec 21664 21536 21665
subst 21541 21603 21546 21661 21666
subst 21541 21546 21458 21601 21667
* 51 21092
* 21527 21092
+ 21669 21670
* 51 21460
* 21531 21460
+ 21672 21673
= 21674 1
+ 21092 21670
+ 21460 21673
= 21677 21662
= 21673 1
+ 21028 21032
+ 21411 21680
+ 21051 21056
+ 21413 21682
= 21683 1
+ 21029 21680
+ 64 21685
+ 21053 21682
+ 15472 21687
= 21688 21068
+ 21053 21075
+ 21051 21082
= 21690 21691
+ 21139 1
+ 5 21693
= 21142 21694
all 21695
spec 34 21029 3449
spec 21696 21028 21697
spec 21692 21032 21698
refl 21686
law 21700
subst 21689 21685 21535 21699 21701
spec 21416 21680 21417
subst 21684 21686 21536 21702 21703
* 2733 21092
+ 21421 21705
* 5 21460
* 21530 21460
+ 21707 21708
= 21709 1
+ 21411 21705
+ 21413 21708
= 21712 21414
= 21708 1
* 2733 5
* 2733 15474
+ 21715 21716
* 21530 17
* 21530 21052
+ 21718 21719
= 21720 1
+ 21028 21716
+ 21051 21719
= 21723 21075
= 21719 1
* 112 15474
* 1 21726
* 127 21052
* 5 21728
= 21729 59
= 21728 1
* 788 112
* 13036 127
= 21733 14295
refl 21732
law 21735
subst 21734 788 15474 21432 21736
= 1 21733
* 127 1714
= 13658 21739
all 20913
spec 86 112 3449
spec 21741 17 21742
spec 21740 112 21743
subst 21738 21732 21726 21744 21736
subst 21731 21732 21264 21737 21745
subst 21731 21264 21031 21278 21746
refl 21727
law 21748
subst 21730 21726 21031 21747 21749
* 21530 1
* 5 13252
= 21751 21752
spec 85 112 20898
spec 21753 15474 21754
subst 21725 21727 21032 21750 21755
refl 21722
law 21757
subst 21724 21716 21032 21756 21758
+ 1 21719
= 21720 21760
= 21718 1
* 1 148
* 5 146
= 21764 59
spec 21430 5 21431
refl 21763
law 21767
subst 21765 148 21027 21766 21768
spec 21753 5 21754
subst 21762 21763 21028 21769 21770
refl 21717
law 21772
subst 21761 21715 21028 21771 21773
subst 21721 21722 21680 21759 21774
* 21530 25
+ 21718 21751
= 21776 21777
* 15467 8
* 15467 5
* 15467 1
+ 21780 21781
= 21779 21782
all 21783
spec 74 2733 3449
spec 21784 5 21785
spec 21778 15474 21786
subst 21714 21717 21680 21775 21787
refl 21711
law 21789
subst 21713 21705 21680 21788 21790
+ 1 21708
= 21709 21792
refl 21706
law 21794
subst 21793 21421 21411 21426 21795
subst 21710 21711 21681 21791 21796
* 21531 1
+ 59 21751
= 21798 21799
spec 79 2733 20487
spec 21800 21092 21801
subst 21679 21706 21681 21797 21802
subst 21679 21681 21536 21704 21803
refl 21676
law 21805
subst 21678 21670 21536 21804 21806
+ 1 21673
= 21674 21808
= 21672 1
* 51 15474
+ 357 21811
* 51 21052
+ 14771 21813
= 21814 1
+ 5 21811
+ 17 21813
= 21817 25
spec 56 15474 3449
refl 21816
law 21820
subst 21818 21811 15474 21819 21821
+ 1 21813
= 21814 21823
spec 56 5 3449
refl 21812
law 21826
subst 21824 357 5 21825 21827
subst 21815 21816 21092 21822 21828
* 51 25
+ 14771 55
= 21830 21831
* 51 8
+ 357 55
= 21833 21834
all 21835
spec 74 51 3449
spec 21836 5 21837
spec 21832 15474 21838
subst 21810 21812 21092 21829 21839
refl 21671
law 21841
subst 21809 21669 21092 21840 21842
subst 21675 21676 21537 21807 21843
* 21532 1
+ 55 21798
= 21845 21846
spec 20579 21527 20580
spec 21847 21092 21848
subst 21534 21671 21537 21844 21849
subst 21534 21537 21458 21668 21850
* 21528 1882
* 21532 21023
= 21853 21845
refl 21852
law 21855
subst 21854 1882 21092 21436 21856
* 1 21023
= 21024 21858
= 2013 1
+ 21527 51
+ 21531 51
= 21862 1
+ 51 2733
+ 1 21864
+ 5 356
+ 51 8
= 21866 21867
spec 34 1 3449
spec 33 51 21869
spec 21868 2733 21870
+ 2733 51
+ 1 21872
+ 21530 51
+ 5 21874
= 21875 8
+ 21530 1
+ 1 21530
= 21877 21878
spec 15 2733 3449
spec 21879 51 21880
refl 21873
law 21882
subst 21876 21872 21864 21881 21883
+ 21531 1
+ 5 21877
= 21885 21886
spec 22 2733 20357
spec 21887 51 21888
subst 21863 21873 21865 21884 21889
subst 21863 21865 21528 21871 21890
s 21527
= 1 21862
+ 21527 0
s 21894
+ 21531 0
s 21896
= 21897 193
add0 21527
law 21899
refl 21895
law 21901
subst 21898 21894 21527 21900 21902
addS 21527 0
law 21904
subst 21863 21895 21892 21903 21905
refl 21861
law 21907
subst 21893 21861 21892 21906 21908
= 2013 193
= 246 1
* 8617 1
* 20556 5
= 21913 1
+ 55 1714
+ 357 21239
= 21916 1
+ 1 1714
+ 5 21239
= 21919 8
spec 21430 1 21431
refl 21918
law 21922
subst 21920 1714 2733 21921 21923
+ 1 21239
= 21916 21925
refl 21915
law 21927
subst 21926 55 1 20958 21928
subst 21917 21918 21527 21924 21929
* 20556 1
+ 55 13252
= 21931 21932
spec 20579 112 20580
spec 21933 1 21934
subst 21914 21915 21527 21930 21935
= 246 64
refl 266
law 21938
subst 21937 261 8617 21404 21939
subst 21911 21912 21527 21936 21940
refl 1881
law 21942
subst 21910 266 21527 21941 21943
subst 21860 21892 21861 21909 21944
subst 21860 21861 21528 21891 21945
refl 1883
law 21947
subst 21859 1881 21528 21946 21948
subst 21526 21852 21529 21857 21949
subst 21526 21529 21458 21851 21950
refl 1884
law 21952
subst 21525 1883 21458 21951 21953
subst 21026 21459 21038 21524 21954
subst 21026 21038 1888 21454 21955
gen 21956
gen 21957
gen 21958
gen 21959
mp 1893 21022 21960
intro 21961
imp 1862 19771
all 21963
imp 21964 89
all 21965
imp 21966 89
imp 204 21967
all 21968
spec 21968 1 3449
spec 92 1 3449
mp 92 21970 21971
intro 21972
imp 278 19771
all 21974
imp 21975 89
all 21976
imp 21977 89
imp 234 21978
imp 21968 21979
all 21980
imp 388 1871
all 21982
imp 21983 89
all 21984
imp 21985 89
imp 97 21986
ind 21968
* 6 112
s 21989
* 21990 1
* 294 0
s 21992
= 21991 21993
imp 21994 89
all 21995
imp 21996 89
imp 388 21997
all 21998
spec 21984 0 3449
spec 181 1 3449
imp 97 186
imp 1677 22002
imp 108 14877
imp 2464 22004
all 22005
spec 125 193 3449
spec 22006 0 22007
spec 22003 1 22008
mp 388 22009 3449
spec 97 1 3449
mp 97 22010 22011
mp 180 22001 22012
intro 22013
dne 22014
intro 22015
gen 22016
mp 21999 22000 22017
intro 22018
intro 22019
mp 21987 21988 22020
spec 19710 5 19711
mp 102 22022 19713
mp 234 22023 3449
mp 204 3449 22024
= 7 238
imp 22026 89
all 22027
imp 22028 89
* 19194 17
s 22030
= 19781 22031
imp 22032 89
all 22033
imp 22034 89
imp 22029 22035
all 22036
imp 22037 89
all 22038
imp 22039 89
* 1823 5
= 22041 19990
imp 22042 89
all 22043
imp 22044 89
imp 22045 89
all 22046
imp 8814 89
all 22048
imp 22049 89
* 1937 5
= 22051 20002
imp 22052 89
all 22053
imp 22054 89
imp 22055 89
all 22056
imp 22057 89
imp 6358 22058
imp 19937 22059
imp 19192 22060
imp 19185 22061
imp 18740 19242
imp 1705 22063
all 22064
* 2032 5
s 20028
= 22066 22067
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 234 22074
imp 19323 22075
imp 22065 22076
imp 19238 22077
all 22078
= 356 389
imp 22080 89
all 22081
imp 22082 89
= 59 540
imp 22084 89
all 22085
imp 22086 89
imp 1807 22087
imp 1705 22088
all 22089
* 2064 5
* 18460 1
s 22092
= 22091 22093
imp 22094 89
all 22095
imp 22096 89
imp 22097 89
all 22098
imp 22099 89
imp 234 22100
imp 1818 22101
imp 22090 22102
imp 22083 22103
all 22104
all 22105
spec 1839 112 3449
spec 22106 17 22107
spec 22079 17 22108
spec 22062 5 22109
mp 1803 22110 3449
mp 1814 22111 3449
spec 92 17 3449
mp 22050 22112 22113
mp 2085 22114 3449
* 20133 17
s 22116
= 20161 22117
imp 22118 89
all 22119
imp 22120 89
imp 898 22121
all 22122
imp 22123 89
all 22124
imp 22125 89
* 19463 1
* 19494 17
s 22128
= 22127 22129
imp 22130 89
all 22131
imp 22132 89
imp 8908 22133
all 22134
imp 22135 89
all 22136
imp 22137 89
* 127 22117
+ 22139 17
* 20133 22140
s 22141
= 20161 22142
imp 22143 89
all 22144
imp 22145 89
imp 898 22146
all 22147
* 17 19990
+ 22149 1
spec 22136 22150 3449
* 2064 1
= 22152 5
imp 22153 89
all 22154
imp 22155 89
s 20233
* 19835 22157
* 112 22157
+ 22159 5
* 19194 22160
s 22161
= 1 22142
* 20133 1
s 22164
* 127 22165
+ 22166 1
* 20133 22167
s 22168
* 20135 22165
= 22169 22170
* 19494 1
s 22172
* 5 22173
+ 22174 1
* 19494 22175
s 22176
* 19494 5
s 22178
* 22179 22173
= 22177 22180
all 22181
spec 1850 19194 3449
spec 22182 112 22183
spec 22171 5 22184
refl 22162
law 22186
subst 22163 22162 22158 22185 22187
imp 12132 89
* 20135 22117
= 20161 22190
imp 22191 89
all 22192
imp 22193 89
* 19494 240
s 22195
= 22152 22196
imp 22197 89
all 22198
imp 22199 89
* 22196 5
= 22152 22201
imp 22202 89
all 22203
imp 22204 89
imp 22200 22205
= 20085 17
imp 22207 89
all 22208
imp 22209 89
= 20085 69
imp 22211 89
all 22212
imp 22213 89
imp 22210 22214
all 22215
* 193 548
s 22217
spec 1725 22218 3449
spec 22216 19835 22219
spec 22206 22157 22220
= 7 240
imp 22222 89
all 22223
imp 22224 89
= 22127 22196
imp 22226 89
all 22227
imp 22228 89
imp 2979 22229
spec 22230 1 3449
spec 210 1 3449
spec 209 127 22232
spec 1728 1 3449
spec 1727 127 22234
mp 898 22235 3449
mp 15304 22233 22236
mp 22189 22237 3449
mp 22225 22231 22238
mp 20165 22221 22239
mp 22194 3449 22240
intro 22241
* 19494 112
s 22243
* 22196 22244
= 22127 22245
imp 22246 89
all 22247
imp 22248 89
subst 8815 1 127 3449 8822
* 549 540
s 22251
* 22252 1
= 22253 5
imp 22254 89
all 22255
imp 22256 89
* 22157 19835
= 1 22190
* 20135 1
* 1 20135
= 22260 22261
spec 66 19835 3449
spec 22262 22157 22263
refl 22158
law 22265
subst 22259 22158 22258 22264 22266
* 18430 1
= 22268 22117
imp 22269 89
all 22270
imp 22271 89
= 22253 22244
imp 22273 89
all 22274
imp 22275 89
* 22244 5
= 22253 22277
imp 22278 89
all 22279
imp 22280 89
imp 22276 22281
* 2263 393
s 22283
* 22284 1
= 22285 17
imp 22286 89
all 22287
imp 22288 89
= 22285 69
imp 22290 89
all 22291
imp 22292 89
imp 22289 22293
all 22294
spec 1725 18401 3449
spec 22295 22157 22296
spec 22282 19835 22297
* 18401 17
= 22299 22157
spec 22270 17 3449
mp 22300 22301 3449
intro 22302
mp 22272 22298 22303
subst 22257 22258 22158 22267 22304
subst 22249 127 1 22250 22305
mp 22194 3449 22306
intro 22307
mp 22189 22242 22308
intro 22309
dne 22310
subst 22156 22158 22162 22188 22311
intro 22312
gen 22313
mp 22148 22151 22314
intro 22315
mp 22138 3449 22316
intro 22317
gen 22318
mp 22044 3449 22319
intro 22320
dne 22321
mp 22126 3449 22322
intro 22323
gen 22324
mp 22047 22115 22325
intro 22326
dne 22327
mp 22040 3449 22328
intro 22329
gen 22330
mp 21966 22025 22331
intro 22332
dne 22333
intro 22334
intro 22335
gen 22336
mp 21981 22021 22337
mp 21969 21973 22338
intro 22339
intro 22340
gen 22341
gen 22342
mp 1880 21962 22343
intro 22344
s 148
* 17 22346
+ 22347 5
* 112 22348
s 22349
= 22350 1
* 17 17
* 5 22352
* 1 22353
* 1 17
+ 22355 15472
+ 22354 22356
+ 51 22357
s 788
* 22359 22346
= 1 22360
= 22360 1
+ 51 15472
+ 51 22355
* 22363 22364
+ 51 15474
+ 51 21027
* 22366 22367
= 22368 1
+ 22354 15472
+ 22364 22370
* 5 21031
+ 22372 15474
+ 22367 22373
= 22374 1
+ 22355 22370
+ 51 22376
+ 21027 22373
+ 51 22378
= 22379 356
+ 22372 1
+ 21027 22381
+ 21027 1
+ 22372 22383
= 22382 22384
+ 21050 8
+ 21050 1
+ 5 22387
= 22386 22388
all 22389
spec 34 22355 3449
spec 22390 22354 22391
spec 22385 15472 22392
refl 22377
law 22394
subst 22380 22376 22357 22393 22395
+ 22367 1
+ 51 22383
= 22397 22398
+ 20575 1
= 22400 21867
all 22401
spec 23 51 3449
spec 22402 22355 22403
spec 22399 22370 22404
subst 22375 22377 22358 22396 22405
* 51 22364
* 15472 22364
+ 22407 22408
* 51 22367
* 15474 22367
+ 22410 22411
= 22412 1
+ 22364 22408
+ 22367 22411
= 22415 22397
= 22411 1
+ 15472 22354
+ 15474 1
+ 1 15474
= 22419 22420
spec 15 15472 3449
spec 22421 22354 22422
* 15472 22355
+ 21336 22424
* 15474 51
* 15474 21027
+ 22426 22427
= 22428 1
+ 15472 22424
+ 15474 22427
= 22431 22419
= 22427 1
* 1 22352
* 5 22434
* 5 21030
* 17 22436
= 22437 1
* 64 22352
spec 21345 22352 21346
* 59 22352
* 69 21030
* 1 21030
= 22442 22443
= 70 22355
spec 66 5 3449
spec 22445 1 22446
refl 22441
law 22448
subst 22444 59 64 22447 22449
= 1 22442
spec 15495 1 15496
spec 84 22352 22452
subst 22451 22441 22435 22453 22449
subst 22438 22441 22439 22450 22454
subst 22438 22439 22354 22440 22455
* 17 22355
* 5 22457
* 112 21027
* 17 22459
= 22460 70
= 22459 1
* 22355 17
* 21027 1
* 5 1714
= 22464 22465
spec 85 17 20898
spec 22466 17 22467
* 70 17
* 148 112
= 22470 2733
spec 15525 1 15526
refl 22469
law 22473
subst 22471 70 22355 22472 22474
= 1 22470
spec 21275 1 21276
spec 15494 17 22477
subst 22476 22469 22457 22478 22474
subst 22462 22469 22463 22475 22479
subst 22462 22463 22434 22468 22480
refl 22458
law 22482
subst 22461 22457 22434 22481 22483
spec 15536 22355 15537
subst 22433 22458 22435 22484 22485
subst 22433 22435 22354 22456 22486
refl 22430
law 22488
subst 22432 22424 22354 22487 22489
+ 1 22427
= 22428 22491
spec 53 15472 3449
refl 22425
law 22494
subst 22492 21336 15472 22493 22495
subst 22429 22430 22418 22490 22496
* 15474 356
+ 22426 15534
= 22498 22499
* 21052 8
* 21052 5
+ 22502 21269
= 22501 22503
all 22504
spec 74 15472 3449
spec 22505 51 22506
spec 22500 22355 22507
subst 22417 22425 22418 22497 22508
subst 22417 22418 22370 22423 22509
refl 22414
law 22511
subst 22416 22408 22370 22510 22512
+ 1 22411
= 22412 22514
= 22410 1
* 51 51
* 51 22355
+ 22517 22518
* 51 21027
+ 22517 22520
= 22521 1
+ 51 22518
+ 51 22520
= 22524 356
spec 56 22355 3449
refl 22523
law 22527
subst 22525 22518 22355 22526 22528
+ 1 22520
= 22521 22530
spec 56 51 3449
refl 22519
law 22533
subst 22531 22517 51 22532 22534
subst 22522 22523 22364 22529 22535
* 51 356
+ 22517 55
= 22537 22538
spec 21836 51 21837
spec 22539 22355 22540
subst 22516 22519 22364 22536 22541
refl 22409
law 22543
subst 22515 22407 22364 22542 22544
subst 22413 22414 22371 22513 22545
* 22366 1
+ 55 15534
= 22547 22548
spec 20579 15472 20580
spec 22549 22364 22550
subst 22369 22409 22371 22546 22551
subst 22369 22371 22358 22406 22552
* 22363 1841
* 22366 22346
= 22555 22547
= 22346 1
+ 22355 51
+ 1 21027
= 22383 22559
spec 15 22355 3449
spec 22560 51 22561
s 22355
+ 21027 51
= 1 22564
= 22564 1
+ 22355 0
s 22567
+ 21027 0
s 22569
= 22570 193
add0 22355
law 22572
refl 22568
law 22574
subst 22571 22567 22355 22573 22575
addS 22355 0
law 22577
subst 22566 22568 22563 22576 22578
refl 22558
law 22580
subst 22565 22558 22563 22579 22581
= 22346 193
refl 1841
law 22584
subst 22583 70 22355 22472 22585
subst 22557 22563 22558 22582 22586
subst 22557 22558 22364 22562 22587
refl 22554
law 22589
subst 22556 1841 22364 22588 22590
* 1 22346
= 22360 22592
= 22359 1
+ 15472 51
spec 22421 51 22422
s 15472
+ 15474 51
= 1 22598
= 22598 1
+ 15472 0
s 22601
+ 15474 0
s 22603
= 22604 193
add0 15472
law 22606
refl 22602
law 22608
subst 22605 22601 15472 22607 22609
addS 15472 0
law 22611
subst 22600 22602 22597 22610 22612
refl 22595
law 22614
subst 22599 22595 22597 22613 22615
= 22359 193
refl 1846
law 22618
subst 22617 69 15472 15527 22619
subst 22594 22597 22595 22616 22620
subst 22594 22595 22363 22596 22621
refl 1847
law 22623
subst 22593 1846 22363 22622 22624
subst 22362 22554 22365 22591 22625
subst 22362 22365 22358 22553 22626
subst 22361 1847 22358 22627 22624
+ 22357 51
+ 21027 15474
+ 22372 22630
+ 22631 51
= 22632 1
+ 51 22356
+ 22354 22634
+ 22372 356
+ 51 22381
= 22636 22637
* 17 21055
+ 22639 8
+ 22639 1
+ 5 22641
= 22640 22642
all 22643
spec 34 22354 3449
spec 22644 51 22645
spec 22638 22356 22646
+ 22356 51
+ 22354 22648
+ 22630 51
+ 22372 22650
= 22651 22381
= 22650 1
+ 22355 22363
+ 21027 356
= 22655 22398
spec 22390 51 22391
spec 22656 15472 22657
+ 22355 22595
+ 21027 22598
= 22660 22383
refl 22659
law 22662
subst 22661 22595 22363 22596 22663
+ 22630 1
+ 21027 22419
= 22665 22666
+ 21050 5
+ 22668 1
= 22669 22386
all 22670
spec 23 22355 3449
spec 22671 15472 22672
spec 22667 51 22673
subst 22653 22659 22654 22664 22674
subst 22653 22654 22634 22658 22675
refl 22649
law 22677
subst 22652 22648 22634 22676 22678
+ 22631 1
+ 22372 22665
= 22680 22681
+ 22639 5
+ 22683 1
= 22684 22640
all 22685
spec 23 22354 3449
spec 22686 22356 22687
spec 22682 51 22688
subst 22633 22649 22635 22679 22689
subst 22633 22635 22358 22647 22690
s 22357
= 1 22632
+ 22357 0
s 22694
+ 22631 0
s 22696
= 22697 193
add0 22357
law 22699
refl 22695
law 22701
subst 22698 22694 22357 22700 22702
addS 22357 0
law 22704
subst 22633 22695 22692 22703 22705
refl 22629
law 22707
subst 22693 22629 22692 22706 22708
= 22350 193
= 22349 1
* 1 15472
+ 22712 5
+ 1 22713
* 17 22714
* 5 15474
+ 22716 17
+ 5 22717
* 112 22718
= 22719 1
* 17 22713
+ 70 22721
* 112 22717
+ 148 22723
= 22724 1
+ 22355 22721
+ 21027 22723
= 22727 22383
= 22723 1
* 17 22712
+ 22730 69
* 112 22716
+ 22732 788
= 22733 1
+ 22354 69
+ 22372 788
= 22736 22381
refl 22735
law 22738
subst 22737 69 15472 15527 22739
+ 1 788
= 22733 22741
= 22732 1
* 17 15472
* 1 22744
* 5 21726
= 22746 59
= 21726 1
* 15472 17
spec 15536 17 15537
* 69 17
= 21732 2733
refl 22751
law 22753
subst 22752 69 15472 15527 22754
= 1 21732
* 788 1
* 112 70
= 22757 22758
spec 21275 5 21276
spec 22759 17 22760
subst 22756 22751 22744 22761 22754
subst 22748 22751 22749 22755 22762
subst 22748 22749 22353 22750 22763
refl 22745
law 22765
subst 22747 22744 22353 22764 22766
* 22355 15472
spec 22466 15472 22467
* 70 15472
* 148 15474
= 22771 21029
refl 22770
law 22773
subst 22772 70 22355 22472 22774
= 1 22771
spec 15494 15472 22477
subst 22776 22770 22730 22777 22774
subst 22743 22770 22768 22775 22778
subst 22743 22768 22745 22769 22779
subst 22743 22745 22354 22767 22780
refl 22731
law 22782
subst 22742 22730 22354 22781 22783
subst 22734 22735 22370 22740 22784
+ 22716 1
* 112 22786
+ 22732 1714
= 22787 22788
spec 21242 22712 21243
spec 22789 5 22790
subst 22729 22731 22370 22785 22791
refl 22726
law 22793
subst 22728 22721 22370 22792 22794
+ 1 22723
= 22724 22796
refl 22722
law 22798
subst 22797 70 22355 22472 22799
subst 22725 22726 22376 22795 22800
spec 21242 1 21243
spec 20423 22713 22802
subst 22720 22722 22376 22801 22803
subst 22720 22376 22357 22393 22804
= 22349 1714
= 22348 1
+ 22713 1
+ 22717 5
= 22809 1
+ 22712 13
+ 22716 8
+ 5 22786
= 22812 22813
* 17 21052
+ 22815 8
+ 22815 1
+ 5 22817
= 22816 22818
all 22819
spec 34 22712 3449
spec 22820 1 22821
spec 22814 5 22822
+ 22712 8
+ 22716 18
= 22825 22786
refl 22824
law 22827
subst 22826 8 13 20620 22828
+ 22717 1
+ 22716 25
= 22830 22831
+ 22815 5
+ 22833 1
= 22834 22816
all 22835
spec 23 22712 3449
spec 22836 5 22837
spec 22832 1 22838
subst 22810 22824 22811 22829 22839
subst 22810 22811 22714 22823 22840
= 22348 13
= 22347 1
* 5 22364
* 17 22367
= 22845 1
+ 5 22712
spec 19744 22712 19745
* 5 22355
+ 20407 22849
* 17 21027
+ 20410 22851
= 22852 1
+ 5 22849
+ 17 22851
= 22855 25
= 22851 1
* 64 17
spec 21345 17 21346
* 59 17
* 69 112
= 22861 2733
refl 22860
law 22863
subst 22862 59 64 22447 22864
= 1 22861
spec 84 17 22452
subst 22866 22860 22849 22867 22864
subst 22857 22860 22858 22865 22868
subst 22857 22858 22712 22859 22869
refl 22854
law 22871
subst 22856 22849 22712 22870 22872
+ 1 22851
= 22852 22874
refl 22850
law 22876
subst 22875 20407 5 20433 22877
subst 22853 22854 22847 22873 22878
spec 20440 22355 20441
subst 22846 22850 22847 22879 22880
subst 22846 22847 22713 22848 22881
= 22347 70
refl 1842
law 22884
subst 22883 1841 22364 22588 22885
subst 22843 22844 22713 22882 22886
refl 1843
law 22888
subst 22842 1842 22713 22887 22889
subst 22807 22808 22714 22841 22890
refl 1844
law 22892
subst 22806 1843 22714 22891 22893
subst 22711 22715 22357 22805 22894
refl 1845
law 22896
subst 22710 1844 22357 22895 22897
subst 22351 22692 22629 22709 22898
subst 22351 22629 22358 22691 22899
subst 22351 22358 1847 22628 22900
gen 22901
gen 22902
gen 22903
mp 1851 22345 22904
intro 22905
* 17776 5
* 18401 1
s 22908
= 22907 22909
imp 22910 89
all 22911
imp 22912 89
imp 22913 89
all 22914
imp 22915 89
= 58 240
imp 22917 89
all 22918
spec 19191 193 3449
spec 1696 1 3449
mp 1696 22920 22921
imp 1983 186
imp 19038 22923
spec 22006 17 22007
spec 22924 112 22925
+ 193 5
= 22927 17
spec 1860 5 3449
+ 6 17
= 22930 1
+ 51 13
+ 168 5
= 1 22933
= 22933 1
+ 8661 5
= 22936 1
+ 51 18
= 22938 356
refl 21867
law 22940
subst 22939 8 13 20620 22941
+ 8661 1
+ 51 25
= 22943 22944
spec 22402 5 22403
spec 22945 1 22946
subst 22937 21867 22932 22942 22947
= 22933 13
= 168 1
+ 5 51
spec 19744 51 19745
= 1 8679
= 8679 1
+ 5 0
s 22955
= 8683 193
add0 5
law 22958
refl 22956
law 22960
subst 22957 22955 5 22959 22961
addS 5 0
law 22963
subst 22954 22956 6 22962 22964
refl 22951
law 22966
subst 22953 22951 6 22965 22967
subst 22950 22951 20575 22952 22968
refl 7
law 22970
subst 22949 6 20575 22969 22971
subst 22935 22400 22932 22948 22972
subst 22934 7 22932 22973 22971
+ 356 5
spec 22402 1 22403
spec 22401 5 22976
= 22930 42
= 6 1
+ 1 51
spec 15 1 3449
spec 14 51 22981
= 1 22951
= 22951 1
+ 1 0
s 22985
= 22956 193
add0 1
law 22988
refl 22986
law 22990
subst 22987 22985 1 22989 22991
addS 1 0
law 22993
subst 22984 22986 193 22992 22994
refl 22980
law 22996
subst 22983 22980 193 22995 22997
subst 22979 22980 356 22982 22998
refl 22927
law 23000
subst 22978 193 356 22999 23001
subst 22931 22975 22932 22977 23002
subst 22931 22932 7 22974 23003
subst 22931 7 17 3449 23004
mp 22928 22929 23005
intro 23006
mp 1862 22926 23007
mp 2508 23008 3449
mp 6358 22922 23009
* 19345 5
s 22268
= 23011 23012
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
all 23017
imp 23018 89
* 17776 1
* 17775 17775
* 17775 23021
s 23022
= 23020 23023
imp 23024 89
all 23025
= 356 17775
imp 23027 89
all 23028
imp 23029 89
spec 1791 1819 3449
spec 17099 240 17100
mp 17089 23032 17102
mp 19238 23033 3449
mp 23030 23031 23034
* 241 540
s 23036
* 23037 5
s 22253
= 23038 23039
imp 23040 89
all 23041
imp 23042 89
imp 23043 89
all 23044
imp 23045 89
* 238 17
* 238 19344
* 23047 23048
+ 23049 5
* 19345 23050
= 23051 23012
imp 23052 89
all 23053
imp 23054 89
* 261 17775
* 6340 23056
+ 23057 1
spec 23044 23058 3449
* 17776 23058
* 18401 23057
s 23061
= 23060 23062
spec 23053 23057 3449
= 23051 1
* 17776 23057
+ 23066 23020
* 19345 23049
+ 23068 23011
= 23069 1
+ 23066 23023
* 19344 19344
* 19344 23072
s 23073
+ 23068 23074
= 23075 1
* 1936 23057
s 23077
+ 23066 23078
* 18339 23049
s 23080
+ 23068 23081
= 23082 1
+ 17776 1936
* 23084 23057
s 23085
+ 19345 18339
* 23087 23049
s 23088
* 1 23049
s 23090
= 23089 23091
= 1 18430
= 18430 1
+ 261 168
* 23095 548
s 23096
+ 238 261
* 23098 389
s 23099
= 23100 1
+ 17775 1936
s 23102
= 1 23087
+ 19345 1
+ 19344 1
s 23106
= 23105 23107
spec 11 17775 3449
spec 23108 1936 23109
refl 23084
law 23111
subst 23104 23084 23103 23110 23112
= 23100 193
* 23098 1
+ 249 266
= 23115 23116
+ 241 5
* 23118 1
+ 16974 59
= 23119 23120
all 23121
spec 80 261 3449
spec 23122 168 23123
spec 23117 548 23124
refl 23097
law 23126
subst 23114 23096 23102 23125 23127
subst 23101 23103 23084 23113 23128
s 14545
= 18430 23130
+ 261 17
s 23132
= 1 23098
addS 261 17
law 23135
refl 23095
law 23137
subst 23134 23095 23133 23136 23138
= 241 193
+ 238 112
= 1 23141
refl 23132
law 23143
subst 23142 23132 127 3449 23144
refl 238
law 23146
subst 23140 127 23132 23145 23147
subst 20586 23133 23095 23139 23148
refl 18401
law 23150
subst 23131 238 23095 23149 23151
subst 23094 23097 23084 23129 23152
subst 23093 18401 23084 23153 23151
refl 23086
law 23155
subst 23092 23084 18401 23154 23156
+ 23066 23077
s 23158
+ 23068 23080
s 23160
= 23161 193
= 1 23088
* 23087 1
* 19345 1
* 18339 1
+ 23165 23166
= 23164 23167
+ 23037 5
* 23169 1
* 23037 1
+ 23171 59
= 23170 23172
all 23173
spec 80 17776 3449
spec 23174 1936 23175
spec 23168 23057 23176
refl 23085
law 23178
subst 23163 23085 23158 23177 23179
refl 23159
law 23181
subst 23162 23158 23085 23180 23182
addS 23066 23077
law 23184
subst 23083 23159 23086 23183 23185
subst 23083 23086 23062 23157 23186
+ 23068 193
= 23075 23188
= 1 23080
= 23080 1
* 168 6340
* 548 23056
* 23192 23193
* 389 23048
* 1 23195
= 23196 23073
* 261 23047
= 1 23198
= 23198 1
* 261 451
* 238 17534
= 23202 249
refl 23201
law 23204
subst 23203 451 548 3449 23205
+ 22716 21027
+ 15472 23207
+ 5 23208
= 1 23202
= 23202 1
+ 5 15472
* 8617 23212
* 20556 21033
= 23214 1
+ 23212 23207
+ 21033 1
+ 17 22419
= 23217 23218
spec 20315 15472 20316
spec 23219 23207 23220
* 51 23212
* 112 23212
+ 23222 23223
* 51 21033
* 127 21033
+ 23225 23226
= 23227 1
+ 23212 23223
+ 21033 23226
= 23230 23217
= 23226 1
+ 21027 22716
+ 1 21050
= 22387 23234
spec 15 21027 3449
spec 23235 22716 23236
* 112 15472
+ 148 23238
* 127 15474
+ 146 23240
= 23241 1
+ 21027 23238
+ 21050 23240
= 23244 22387
= 23240 1
* 5 788
* 17 13036
= 23248 70
refl 23247
law 23250
subst 23249 788 15474 21432 23251
* 21027 17
* 21050 1
* 17 13252
= 23254 23255
spec 15495 112 15496
spec 23256 17 23257
* 148 17
* 146 112
= 23260 2733
refl 23259
law 23262
subst 23261 148 21027 21766 23263
= 1 23260
* 146 1
* 127 70
= 23266 23267
spec 21741 5 21742
spec 23268 17 23269
subst 23265 23259 23238 23270 23263
subst 23246 23259 23253 23264 23271
subst 23246 23253 23247 23258 23272
subst 23246 23247 22716 23252 23273
refl 23243
law 23275
subst 23245 23238 22716 23274 23276
+ 1 23240
= 23241 23278
refl 23239
law 23280
subst 23279 148 21027 21766 23281
subst 23242 23243 23233 23277 23282
* 127 25
+ 146 13252
= 23284 23285
* 240 8
+ 15499 20572
= 23287 23288
all 23289
spec 74 112 3449
spec 23290 5 23291
spec 23286 15472 23292
subst 23232 23239 23233 23283 23293
subst 23232 23233 23207 23237 23294
refl 23229
law 23296
subst 23231 23223 23207 23295 23297
+ 1 23226
= 23227 23299
= 23225 1
* 51 15472
+ 357 23302
+ 14771 21811
= 23304 1
+ 5 23302
+ 17 21811
= 23307 25
spec 56 15472 3449
refl 23306
law 23310
subst 23308 23302 15472 23309 23311
+ 1 21811
= 23304 23313
refl 23303
law 23315
subst 23314 357 5 21825 23316
subst 23305 23306 23212 23312 23317
spec 21832 15472 21838
subst 23301 23303 23212 23318 23319
refl 23224
law 23321
subst 23300 23222 23212 23320 23322
subst 23228 23229 23216 23298 23323
spec 21933 23212 21934
subst 23215 23224 23216 23324 23325
subst 23215 23216 23209 23221 23326
* 8617 451
* 20556 17534
= 23329 21931
= 17534 1
* 8661 5
* 8617 17
= 23333 1
+ 357 69
+ 14771 788
= 23336 1
+ 5 69
+ 17 788
= 23339 25
refl 23338
law 23341
subst 23340 69 15472 15527 23342
= 23336 22741
refl 23335
law 23345
subst 23344 357 5 21825 23346
subst 23337 23338 23212 23343 23347
= 21912 21915
spec 20579 17 20580
spec 23349 5 23350
subst 23334 23335 23212 23348 23351
= 17534 22355
refl 451
law 23354
subst 23353 168 8661 8696 23355
subst 23331 23332 23212 23352 23356
refl 23328
law 23358
subst 23330 451 23212 23357 23359
* 1 17534
= 23202 23361
subst 23362 261 8617 21404 23205
subst 23211 23328 23213 23360 23363
subst 23211 23213 23209 23327 23364
subst 23210 23201 23209 23365 23205
+ 5 21027
* 8661 23367
+ 17 21050
* 8617 23369
= 23370 1
+ 15472 22716
+ 23367 23372
+ 15474 22815
+ 23369 23374
= 23375 1
+ 21027 23372
+ 5 23377
+ 21050 23374
+ 17 23379
= 23380 25
= 23379 1
+ 15472 23233
+ 21050 22815
+ 15474 23384
= 23385 22419
refl 23383
law 23387
subst 23386 23233 23207 23237 23388
+ 21050 22419
+ 15474 22387
= 23390 23391
+ 21155 8
+ 21155 1
+ 5 23394
= 23393 23395
all 23396
spec 34 21027 3449
spec 23397 15472 23398
spec 23392 22716 23399
subst 23382 23383 23208 23389 23400
refl 23378
law 23402
subst 23381 23377 23208 23401 23403
+ 23369 1
+ 17 22387
= 23405 23406
spec 20315 21027 20316
spec 23407 23372 23408
subst 23376 23378 23209 23404 23409
* 51 23367
* 17 23367
+ 23411 23412
* 51 23369
* 112 23369
+ 23414 23415
= 23416 1
+ 23367 23412
+ 23369 23415
= 23419 23405
= 23415 1
+ 69 22851
* 112 21050
+ 788 23423
= 23424 1
+ 15472 22851
+ 15474 23423
= 23427 22419
= 23423 1
* 15472 112
spec 15536 112 15537
* 788 127
= 23432 14295
refl 22861
law 23434
subst 23433 69 15472 15527 23435
= 1 23432
spec 22759 112 22760
subst 23437 22861 22851 23438 23435
subst 23429 22861 23430 23436 23439
subst 23429 23430 22716 23431 23440
refl 23426
law 23442
subst 23428 22851 22716 23441 23443
+ 1 23423
= 23424 23445
refl 23422
law 23447
subst 23446 69 15472 15527 23448
subst 23425 23426 23372 23444 23449
* 112 25
+ 788 1714
= 23451 23452
spec 21242 5 21243
spec 23453 21027 23454
subst 23421 23422 23372 23450 23455
refl 23418
law 23457
subst 23420 23412 23372 23456 23458
+ 1 23415
= 23416 23460
= 23414 1
+ 357 22520
* 51 21050
+ 14771 23464
= 23465 1
+ 5 22520
+ 17 23464
= 23468 25
spec 56 21027 3449
refl 23467
law 23471
subst 23469 22520 21027 23470 23472
+ 1 23464
= 23465 23474
refl 23463
law 23476
subst 23475 357 5 21825 23477
subst 23466 23467 23367 23473 23478
spec 21832 21027 21838
subst 23462 23463 23367 23479 23480
refl 23413
law 23482
subst 23461 23411 23367 23481 23483
subst 23417 23418 23373 23459 23484
spec 23349 23367 23350
subst 23371 23413 23373 23485 23486
subst 23371 23373 23209 23410 23487
* 8661 6340
* 8617 23047
= 23490 21912
= 23047 1
* 8617 5
* 20556 17
= 23494 1
+ 357 148
+ 14771 146
= 23497 1
+ 5 148
+ 17 146
= 23500 25
refl 23499
law 23502
subst 23501 148 21027 21766 23503
+ 1 146
= 23497 23505
refl 23496
law 23507
subst 23506 357 5 21825 23508
subst 23498 23499 23367 23504 23509
spec 21933 5 21934
subst 23495 23496 23367 23510 23511
= 23047 22355
refl 6340
law 23514
subst 23513 261 8617 21404 23515
subst 23492 23493 23367 23512 23516
refl 23489
law 23518
subst 23491 6340 23367 23517 23519
* 1 23047
= 23198 23521
refl 23192
law 23523
subst 23522 168 8661 8696 23524
subst 23200 23489 23368 23520 23525
subst 23200 23368 23209 23488 23526
subst 23200 23209 23201 23366 23527
subst 23200 23201 17775 23206 23528
subst 23199 23192 17775 23529 23524
* 19344 1
= 23531 23073
= 1 23195
= 23195 1
* 548 261
* 23535 17775
* 389 238
* 23537 19344
* 1 19344
= 23538 23539
spec 16201 261 16202
refl 23536
law 23542
subst 23540 23535 17775 23541 23543
= 1 23538
* 23537 1
* 389 249
= 23546 23547
spec 16231 261 16232
spec 23548 17775 23549
subst 23545 23536 23193 23550 23543
subst 23534 23536 23021 23544 23551
refl 23193
law 23553
subst 23533 23193 23021 23552 23554
refl 23022
law 23556
subst 23532 23021 23193 23555 23557
subst 23197 17775 23192 23530 23558
* 23047 1
* 18339 23560
* 23198 15455
= 23561 23562
* 18385 59
* 540 1
* 246 23565
= 23564 23566
all 23567
* 14685 59
* 2193 70
= 23569 23570
all 23571
all 23572
spec 1798 168 3449
spec 23573 548 23574
spec 23568 6340 23575
spec 23563 23056 23576
subst 23191 23194 23022 23559 23577
refl 23077
law 23579
subst 23190 23077 23022 23578 23580
refl 23071
law 23582
subst 23189 23022 23077 23581 23583
subst 23076 23079 23062 23187 23584
+ 23068 1
= 23069 23586
refl 23067
law 23588
subst 23587 23020 23023 3449 23589
subst 23070 23071 23062 23585 23590
+ 23049 1
* 19345 23592
+ 23068 23165
= 23593 23594
* 23037 8
+ 23038 23171
= 23596 23597
all 23598
spec 74 17776 3449
spec 23599 23057 23600
spec 23595 1 23601
subst 23065 23067 23062 23591 23602
mp 23063 23064 23603
intro 23604
mp 23055 23059 23605
intro 23606
mp 23046 3449 23607
intro 23608
gen 23609
mp 23026 23035 23610
intro 23611
dne 23612
mp 23019 3449 23613
intro 23614
gen 23615
mp 22919 23010 23616
intro 23617
dne 23618
mp 22916 3449 23619
intro 23620
gen 23621
mp 233 3449 23622
intro 23623
dne 23624
intro 23625
intro 23626
intro 23627
intro 23628
gen 23629
gen 23630
gen 23631
gen 23632
mp 1840 22906 23633
intro 23634
* 13036 69
= 23636 1
* 112 83
* 112 69
* 127 23639
= 23640 1
* 112 21344
* 146 148
= 1 23643
spec 23268 70 23269
refl 1794
law 23646
subst 23644 1794 23642 23645 23647
= 23640 13252
= 23639 1
* 17 148
= 1 23651
= 23651 1
= 23651 70
refl 21344
law 23655
subst 23654 70 22355 22472 23656
subst 23653 22849 22712 22870 23657
subst 23652 21344 22712 23658 23656
* 17 64
= 23238 1
* 1 69
= 23247 59
refl 23662
law 23664
subst 23663 69 15472 15527 23665
* 22355 5
spec 22466 5 22467
* 70 5
= 23259 22355
refl 23669
law 23671
subst 23670 70 22355 22472 23672
= 1 23259
spec 15494 5 22477
subst 23674 23669 23660 23675 23672
subst 23661 23669 23667 23673 23676
subst 23661 23667 23662 23668 23677
subst 23661 23662 22712 23666 23678
= 23639 1714
refl 83
law 23681
subst 23680 59 64 22447 23682
subst 23650 23660 22712 23679 23683
subst 23650 22712 21344 23659 23684
refl 23638
law 23686
subst 23649 83 21344 23685 23687
subst 23641 23642 1794 23648 23688
spec 21740 59 21743
subst 23637 23638 1794 23689 23690
gen 23691
gen 23692
gen 23693
gen 23694
mp 1799 23635 23695
intro 23696
spec 1782 1 3449
mp 1705 23698 3449
* 17 22352
s 23700
= 2220 23701
imp 23702 89
all 23703
imp 23704 89
s 59
* 6 23706
= 23707 1786
spec 23703 23706 3449
s 64
* 193 23710
* 1 1
* 1 23712
s 23713
= 23711 23714
subst 8707 5 193 3449 8812
* 6 5
s 23717
* 18020 23718
= 23719 1
+ 23712 23713
+ 23712 23721
+ 23712 23722
+ 1 23723
+ 1 23724
+ 1 23725
+ 51 23726
+ 51 23727
* 193 193
* 193 23729
s 23730
* 6 6
* 6 23732
s 23733
= 1 23734
= 23734 1
+ 23727 51
+ 1784 1785
+ 1784 23738
+ 1784 23739
+ 5 23740
+ 5 23741
+ 5 23742
+ 51 23743
+ 23744 51
= 23745 1
+ 23726 51
+ 51 23747
+ 23743 51
+ 51 23749
= 23750 356
= 23749 1
+ 51 23725
+ 1 23753
spec 21868 23725 21870
+ 23725 51
+ 1 23756
+ 23742 51
+ 5 23758
= 23759 8
= 23758 1
+ 51 23724
+ 1 23762
spec 21868 23724 21870
+ 23724 51
+ 1 23765
+ 23741 51
+ 5 23767
= 23768 8
= 23767 1
+ 51 23723
+ 1 23771
spec 21868 23723 21870
+ 23723 51
+ 1 23774
+ 23740 51
+ 5 23776
= 23777 8
= 23776 1
+ 51 23722
+ 23712 23780
+ 1784 356
+ 1784 1
+ 51 23783
= 23782 23784
+ 22352 8
+ 22352 1
+ 5 23787
= 23786 23788
all 23789
spec 34 23712 3449
spec 23790 51 23791
spec 23785 23722 23792
+ 23722 51
+ 23712 23794
+ 23739 51
+ 1784 23796
= 23797 23783
= 23796 1
+ 51 23721
+ 23712 23800
spec 23785 23721 23792
+ 23721 51
+ 23712 23803
+ 23738 51
+ 1784 23805
= 23806 23783
= 23805 1
+ 51 23713
+ 23712 23809
spec 23785 23713 23792
+ 23713 51
+ 23712 23812
+ 1785 51
+ 1784 23814
= 23815 23783
+ 1785 1
+ 1 1785
= 23817 23818
spec 15 23713 3449
spec 23819 51 23820
refl 23813
law 23822
subst 23816 23812 23809 23821 23823
+ 23738 1
+ 1784 23817
= 23825 23826
+ 22352 5
+ 23828 1
= 23829 23786
all 23830
spec 23 23712 3449
spec 23831 23713 23832
spec 23827 51 23833
subst 23808 23813 23810 23824 23834
subst 23808 23810 23800 23811 23835
refl 23804
law 23837
subst 23807 23803 23800 23836 23838
+ 23739 1
+ 1784 23825
= 23840 23841
spec 23831 23721 23832
spec 23842 51 23843
subst 23799 23804 23801 23839 23844
subst 23799 23801 23780 23802 23845
refl 23795
law 23847
subst 23798 23794 23780 23846 23848
+ 23740 1
+ 1784 23840
= 23850 23851
spec 23831 23722 23832
spec 23852 51 23853
subst 23779 23795 23781 23849 23854
subst 23779 23781 23771 23793 23855
refl 23775
law 23857
subst 23778 23774 23771 23856 23858
+ 23741 1
+ 5 23850
= 23860 23861
spec 22 23723 20357
spec 23862 51 23863
subst 23770 23775 23772 23859 23864
subst 23770 23772 23762 23773 23865
refl 23766
law 23867
subst 23769 23765 23762 23866 23868
+ 23742 1
+ 5 23860
= 23870 23871
spec 22 23724 20357
spec 23872 51 23873
subst 23761 23766 23763 23869 23874
subst 23761 23763 23753 23764 23875
refl 23757
law 23877
subst 23760 23756 23753 23876 23878
+ 23743 1
+ 5 23870
= 23880 23881
spec 22 23725 20357
spec 23882 51 23883
subst 23752 23757 23754 23879 23884
subst 23752 23754 23727 23755 23885
refl 23748
law 23887
subst 23751 23747 23727 23886 23888
+ 23744 1
+ 51 23880
= 23890 23891
spec 22402 23726 22403
spec 23892 51 23893
subst 23746 23748 23728 23889 23894
s 23727
= 1 23745
+ 23727 0
s 23898
+ 23744 0
s 23900
= 23901 193
add0 23727
law 23903
refl 23899
law 23905
subst 23902 23898 23727 23904 23906
addS 23727 0
law 23908
subst 23746 23899 23896 23907 23909
refl 23737
law 23911
subst 23897 23737 23896 23910 23912
= 23734 193
= 23733 1
+ 1 23712
+ 1 23916
+ 51 23917
* 356 23918
+ 5 1784
+ 5 23920
+ 51 23921
* 20575 23922
= 23923 1
+ 1 23722
+ 23918 23925
+ 5 23739
+ 23922 23927
= 23928 1
+ 23917 23925
+ 51 23930
+ 23921 23927
+ 51 23932
= 23933 356
= 23932 1
+ 23916 23925
+ 1 23936
+ 23920 23927
+ 5 23938
= 23939 8
= 23938 1
+ 23712 23925
+ 1 23942
+ 1784 23927
+ 5 23944
= 23945 8
+ 1784 8
+ 5 23783
= 23947 23948
spec 23790 1 23791
spec 23949 23722 23950
refl 23943
law 23952
subst 23946 23942 23724 23951 23953
+ 23920 1
= 23955 23948
spec 22 23712 20357
spec 23956 23925 23957
subst 23941 23943 23725 23954 23958
refl 23937
law 23960
subst 23940 23936 23725 23959 23961
+ 23921 1
+ 5 23955
= 23963 23964
spec 22 23916 20357
spec 23965 23925 23966
subst 23935 23937 23726 23962 23967
refl 23931
law 23969
subst 23934 23930 23726 23968 23970
+ 23922 1
+ 51 23963
= 23972 23973
spec 22402 23917 22403
spec 23974 23925 23975
subst 23929 23931 23727 23971 23976
* 51 23918
* 1 23918
+ 23978 23979
* 51 23922
* 5 23922
+ 23981 23982
= 23983 1
+ 23918 23979
+ 23922 23982
= 23986 23972
= 23982 1
* 1 23917
+ 52 23989
* 5 23921
+ 20407 23991
= 23992 1
+ 1 23989
+ 5 23991
= 23995 8
= 23991 1
* 1 23916
+ 23712 23998
* 5 23920
+ 1784 24000
= 24001 23783
* 5 8
+ 1784 59
= 24003 24004
spec 73 1 20461
spec 24005 23712 24006
refl 23999
law 24008
subst 24002 23998 23721 24007 24009
spec 24005 23916 24006
subst 23997 23999 23722 24010 24011
refl 23994
law 24013
subst 23996 23989 23722 24012 24014
+ 1 23991
= 23992 24016
refl 23990
law 24018
subst 24017 52 1 20469 24019
subst 23993 23994 23925 24015 24020
spec 20476 23917 20477
subst 23988 23990 23925 24021 24022
refl 23985
law 24024
subst 23987 23979 23925 24023 24025
+ 1 23982
= 23983 24027
= 23981 1
* 51 23917
+ 22517 24030
* 51 23921
+ 22517 24032
= 24033 1
+ 51 24030
+ 51 24032
= 24036 356
= 24032 1
* 51 23916
+ 55 24039
* 51 23920
+ 357 24041
= 24042 1
+ 1 24039
+ 5 24041
= 24045 8
= 24041 1
* 51 23712
+ 55 24048
* 51 1784
+ 357 24050
= 24051 1
+ 1 24048
+ 5 24050
= 24054 8
spec 56 23712 3449
refl 24053
law 24057
subst 24055 24048 23712 24056 24058
+ 1 24050
= 24051 24060
refl 24049
law 24062
subst 24061 55 1 20958 24063
subst 24052 24053 23916 24059 24064
spec 21836 1 21837
spec 21835 23712 24066
subst 24047 24049 23916 24065 24067
refl 24044
law 24069
subst 24046 24039 23916 24068 24070
+ 1 24041
= 24042 24072
refl 24040
law 24074
subst 24073 55 1 20958 24075
subst 24043 24044 23917 24071 24076
spec 21835 23916 24066
subst 24038 24040 23917 24077 24078
refl 24035
law 24080
subst 24037 24030 23917 24079 24081
+ 1 24032
= 24033 24083
refl 24031
law 24085
subst 24084 22517 51 22532 24086
subst 24034 24035 23918 24082 24087
spec 22539 23917 22540
subst 24029 24031 23918 24088 24089
refl 23980
law 24091
subst 24028 23978 23918 24090 24092
subst 23984 23985 23926 24026 24093
spec 20579 1 20580
spec 20578 23918 24095
subst 23924 23980 23926 24094 24096
subst 23924 23926 23727 23977 24097
* 356 23729
* 20575 23732
= 24100 20576
= 23732 1
* 356 356
* 20575 20575
= 24104 1
+ 356 23916
spec 22401 23916 22976
* 1 356
+ 22537 24108
* 51 20575
* 5 20575
+ 24110 24111
= 24112 1
+ 356 24108
+ 20575 24111
= 24115 22400
= 24111 1
+ 52 23712
+ 20407 1784
+ 1 1784
= 24119 24120
refl 24118
law 24122
subst 24121 52 1 20469 24123
spec 20476 1 20477
subst 24117 24118 23916 24124 24125
refl 24114
law 24127
subst 24116 24108 23916 24126 24128
+ 1 24111
= 24112 24130
= 24110 1
+ 22517 357
= 24133 1
+ 51 55
+ 51 357
= 24136 356
refl 24135
law 24138
subst 24137 55 1 20958 24139
+ 1 357
= 24133 24141
refl 22538
law 24143
subst 24142 22517 51 22532 24144
subst 24134 24135 356 24140 24145
spec 22539 1 22540
subst 24132 22538 356 24146 24147
refl 24109
law 24149
subst 24131 22537 356 24148 24150
subst 24113 24114 24106 24129 24151
spec 20578 356 24095
subst 24105 24109 24106 24152 24153
subst 24105 24106 23918 24107 24154
* 356 193
* 20575 6
= 24157 20576
refl 24156
law 24159
subst 24158 193 356 22999 24160
* 1 6
= 23732 24162
refl 23729
law 24164
subst 24163 193 356 22999 24165
subst 24102 24156 24103 24161 24166
subst 24102 24103 23918 24155 24167
refl 24099
law 24169
subst 24101 23729 23918 24168 24170
* 1 23732
= 23733 24172
refl 23730
law 24174
subst 24173 193 356 22999 24175
subst 23915 24099 23919 24171 24176
subst 23915 23919 23727 24098 24177
refl 23731
law 24179
subst 23914 23730 23727 24178 24180
subst 23736 23896 23737 23913 24181
subst 23736 23737 23728 23895 24182
subst 23735 23731 23728 24183 24180
+ 51 356
+ 51 23916
* 24185 24186
+ 51 20575
+ 51 23920
* 24188 24189
= 24190 1
+ 1 23925
+ 51 24192
+ 24186 24193
+ 5 23927
+ 51 24195
+ 24189 24196
= 24197 1
+ 23916 24193
+ 51 24199
+ 23920 24196
+ 51 24201
= 24202 356
= 24201 1
+ 23712 24193
+ 1 24205
+ 1784 24196
+ 5 24207
= 24208 8
= 24207 1
+ 23712 24192
+ 51 24211
+ 1784 24195
+ 51 24213
= 24214 356
= 24213 1
spec 23949 23925 23950
subst 24216 23943 23725 23954 24217
refl 24212
law 24219
subst 24215 24211 23725 24218 24220
spec 23785 24192 23792
subst 24210 24212 23753 24221 24222
refl 24206
law 24224
subst 24209 24205 23753 24223 24225
spec 23956 24193 23957
subst 24204 24206 23754 24226 24227
subst 24204 23754 23727 23755 24228
refl 24200
law 24230
subst 24203 24199 23727 24229 24231
+ 24189 1
+ 51 23955
= 24233 24234
spec 22402 23916 22403
spec 24235 24193 24236
subst 24198 24200 23728 24232 24237
* 51 24186
* 356 24186
+ 24239 24240
* 51 24189
* 20575 24189
+ 24242 24243
= 24244 1
+ 24186 24240
+ 24189 24243
= 24247 24233
= 24243 1
+ 1 23721
+ 24186 24250
+ 5 23738
+ 24189 24252
= 24253 1
+ 23916 24250
+ 51 24255
+ 23920 24252
+ 51 24257
= 24258 356
= 24257 1
+ 23712 24250
+ 1 24261
+ 1784 24252
+ 5 24263
= 24264 8
spec 23949 23721 23950
refl 24262
law 24267
subst 24265 24261 23925 24266 24268
spec 23956 24250 23957
subst 24260 24262 24192 24269 24270
refl 24256
law 24272
subst 24259 24255 24192 24271 24273
spec 24235 24250 24236
subst 24254 24256 24193 24274 24275
* 1 24186
+ 24239 24277
* 5 24189
+ 24242 24279
= 24280 1
+ 24186 24277
+ 24189 24279
= 24283 24233
= 24279 1
+ 52 23998
+ 20407 24000
= 24287 1
+ 1 23998
+ 5 24000
= 24290 8
refl 24289
law 24292
subst 24291 23998 23721 24007 24293
+ 1 24000
= 24287 24295
refl 24286
law 24297
subst 24296 52 1 20469 24298
subst 24288 24289 24250 24294 24299
spec 20476 23916 20477
subst 24285 24286 24250 24300 24301
refl 24282
law 24303
subst 24284 24277 24250 24302 24304
+ 1 24279
= 24280 24306
= 24242 1
+ 22517 24039
+ 22517 24041
= 24310 1
+ 51 24039
+ 51 24041
= 24313 356
refl 24312
law 24315
subst 24314 24039 23916 24068 24316
= 24310 24072
refl 24309
law 24319
subst 24318 22517 51 22532 24320
subst 24311 24312 24186 24317 24321
spec 22539 23916 22540
subst 24308 24309 24186 24322 24323
refl 24278
law 24325
subst 24307 24239 24186 24324 24326
subst 24281 24282 24251 24305 24327
spec 20578 24186 24095
subst 24249 24278 24251 24328 24329
subst 24249 24251 24193 24276 24330
refl 24246
law 24332
subst 24248 24240 24193 24331 24333
+ 1 24243
= 24244 24335
refl 24241
law 24337
subst 24336 24239 24186 24324 24338
subst 24245 24246 24194 24334 24339
* 24188 1
+ 55 20576
= 24341 24342
spec 20579 356 20580
spec 24343 24186 24344
subst 24191 24241 24194 24340 24345
subst 24191 24194 23728 24238 24346
* 193 1
s 24348
* 24185 24349
* 24188 23718
= 24351 24341
= 23718 1
+ 23916 51
+ 23920 51
= 24355 1
+ 51 23712
+ 1 24357
spec 21868 23712 21870
+ 23712 51
+ 1 24360
+ 1784 51
+ 5 24362
= 24363 8
= 23783 24120
spec 15 23712 3449
spec 24365 51 24366
refl 24361
law 24368
subst 24364 24360 24357 24367 24369
spec 23956 51 23957
subst 24356 24361 24358 24370 24371
subst 24356 24358 24186 24359 24372
s 23916
= 1 24355
+ 23916 0
s 24376
+ 23920 0
s 24378
= 24379 193
add0 23916
law 24381
refl 24377
law 24383
subst 24380 24376 23916 24382 24384
addS 23916 0
law 24386
subst 24356 24377 24374 24385 24387
refl 24354
law 24389
subst 24375 24354 24374 24388 24390
= 23718 193
= 23717 1
* 356 1
* 20575 5
= 24395 1
+ 55 23712
+ 357 1784
= 24398 24120
refl 24397
law 24400
subst 24399 55 1 20958 24401
spec 20578 1 24095
subst 24396 24397 23916 24402 24403
= 23717 64
refl 24348
law 24406
subst 24405 193 356 22999 24407
subst 24393 24394 23916 24404 24408
refl 24349
law 24410
subst 24392 24348 23916 24409 24411
subst 24353 24374 24354 24391 24412
subst 24353 24354 24186 24373 24413
refl 24350
law 24415
subst 24352 24349 24186 24414 24416
* 1 23718
= 23719 24418
s 193
= 18020 1
+ 356 51
+ 20575 51
= 24423 1
+ 51 22980
+ 51 22951
= 24426 356
refl 24425
law 24428
subst 24427 22980 356 22982 24429
spec 22401 51 22976
subst 24424 24425 24185 24430 24431
s 356
= 1 24423
+ 356 0
s 24435
+ 20575 0
s 24437
= 24438 193
add0 356
law 24440
refl 24436
law 24442
subst 24439 24435 356 24441 24443
addS 356 0
law 24445
subst 24424 24436 24433 24444 24446
refl 24422
law 24448
subst 24434 24422 24433 24447 24449
= 18020 193
refl 24420
law 24452
subst 24451 193 356 22999 24453
subst 24421 24433 24422 24450 24454
subst 24421 24422 24185 24432 24455
* 24420 24349
refl 24457
law 24458
subst 24419 24420 24185 24456 24459
subst 23720 24350 24187 24417 24460
subst 23720 24187 23728 24347 24461
subst 23720 23728 23731 24184 24462
subst 23715 193 5 23716 24463
mp 23708 23709 24464
intro 24465
mp 23705 3449 24466
intro 24467
gen 24468
mp 196 23699 24469
intro 24470
dne 24471
intro 24472
gen 24473
mp 1792 23697 24474
intro 24475
spec 198 1 3449
spec 15389 1 15390
mp 1705 24478 3449
subst 8815 1 0 3449 8822
mp 15387 24479 24480
intro 24481
mp 192 24477 24482
intro 24483
gen 24484
mp 1783 24476 24485
intro 24486
imp 316 89
all 24488
+ 1894 5
= 24490 17
imp 24491 89
all 24492
imp 24493 89
imp 24494 89
imp 340 24495
imp 24496 89
imp 24497 89
all 24498
imp 24499 89
* 193 5
spec 1769 24501 3449
spec 24500 17 24502
imp 348 89
all 24504
imp 24505 89
spec 24504 1 3449
= 24490 240
imp 24508 89
all 24509
imp 24510 89
imp 24511 89
imp 340 24512
imp 24513 89
imp 24514 348
* 1820 1
+ 24516 5
= 24517 548
imp 24518 89
all 24519
imp 24520 89
imp 24521 89
imp 17499 24522
imp 24523 89
imp 24524 17508
all 24525
= 309 389
imp 24527 89
all 24528
imp 24529 89
imp 24530 89
imp 298 24531
imp 24532 89
= 389 300
imp 24534 89
all 24535
imp 24536 89
imp 24537 89
imp 298 24538
imp 24539 89
imp 24533 24540
all 24541
all 24542
spec 1774 112 3449
spec 24543 17 24544
spec 24526 5 24545
spec 24515 1 24546
mp 316 24547 3449
mp 307 24507 24548
intro 24549
mp 24506 3449 24550
intro 24551
gen 24552
mp 24489 24503 24553
intro 24554
dne 24555
gen 24556
gen 24557
gen 24558
mp 1781 24487 24559
intro 24560
mp 298 3449 3449
intro 24562
intro 24563
mp 315 3449 24564
intro 24565
dne 24566
mp 298 3449 24567
mp 313 3449 3449
intro 24569
intro 24570
mp 315 3449 24571
intro 24572
dne 24573
spec 331 1 3449
+ 19821 17
= 24576 42
= 1894 328
spec 66 294 3449
spec 24578 1 24579
refl 309
law 24581
subst 24577 308 299 24580 24582
= 1 24576
subst 24584 309 127 3449 24582
subst 16661 309 300 24583 24585
mp 301 24575 24586
intro 24587
mp 333 3449 24588
intro 24589
gen 24590
mp 312 24574 24591
intro 24592
dne 24593
mp 304 24568 24594
intro 24595
intro 24596
gen 24597
gen 24598
gen 24599
gen 24600
mp 1775 24561 24601
intro 24602
= 279 168
imp 24604 89
all 24605
imp 24606 89
imp 24607 89
imp 278 24608
imp 24609 89
imp 24610 89
all 24611
imp 24612 89
imp 1768 24613
all 24614
= 7 168
imp 24616 89
all 24617
imp 24618 89
+ 2220 5
= 24620 0
imp 24621 89
all 24622
imp 24623 89
imp 24624 89
imp 24619 24625
imp 24626 89
imp 24627 89
all 24628
imp 24629 89
ind 1768
+ 58 0
= 24632 0
imp 24633 89
all 24634
imp 24635 89
imp 24636 89
imp 1696 24637
imp 24638 89
spec 24628 0 3449
mp 1696 3449 22921
* 193 0
+ 24642 0
= 24643 0
spec 24634 0 3449
* 6 0
+ 24646 0
= 24647 1
mul0 193
law 24649
add0 24642
law 24651
subst 24648 24642 0 24650 24652
mp 24644 24645 24653
intro 24654
mp 24636 24641 24655
intro 24656
mp 24639 24640 24657
intro 24658
mp 24630 24631 24659
+ 249 5
= 24661 261
imp 24662 89
all 24663
imp 24664 89
imp 24665 89
imp 22029 24666
imp 24667 89
imp 24668 89
all 24669
imp 24670 89
mp 1762 3449 3449
intro 24672
intro 24673
mp 1764 3449 24674
intro 24675
dne 24676
+ 16974 5
= 24678 238
imp 24679 89
all 24680
imp 24681 89
imp 24682 89
imp 898 24683
imp 24684 89
imp 24685 89
all 24686
imp 24687 89
= 6 261
imp 24689 89
= 17718 238
imp 24691 89
all 24692
imp 24693 89
+ 249 168
= 24695 261
imp 24696 89
all 24697
imp 24698 89
imp 24699 89
imp 24694 24700
imp 24701 89
spec 24686 6 3449
imp 22950 89
= 17723 5
imp 24705 89
all 24706
imp 24707 89
imp 24704 24708
imp 14877 24709
spec 210 6 3449
spec 24710 261 24711
mp 19059 24712 3449
mp 24690 24713 3449
mp 24694 3449 24714
+ 266 6
= 24716 168
spec 24697 1 3449
+ 246 168
= 24719 1
s 279
+ 246 17
s 24722
= 24723 193
refl 24721
law 24725
subst 24724 279 17 3449 24726
addS 266 5
law 24728
subst 24720 24721 168 24727 24729
mp 24717 24718 24730
intro 24731
mp 24699 24715 24732
intro 24733
mp 24702 24703 24734
intro 24735
mp 24688 3449 24736
intro 24737
+ 249 0
= 24739 261
imp 24740 89
all 24741
imp 24742 89
imp 24743 89
imp 17093 24744
imp 24745 89
spec 24686 0 3449
spec 1696 112 3449
mp 17093 3449 24748
* 261 193
+ 24750 0
= 24751 168
spec 24741 193 3449
* 238 6
+ 24754 0
= 24755 1
+ 266 261
+ 246 238
= 24758 1
+ 64 1
+ 64 168
= 24760 24761
= 1 238
= 1 168
refl 6
law 24765
subst 24764 6 261 3449 24766
refl 261
law 24768
subst 24763 261 6 24767 24769
+ 58 6
refl 24771
law 24772
subst 24762 6 261 24770 24773
subst 24759 24716 168 24730 24774
mulS 261 1
law 24776
add0 24750
law 24778
subst 24756 24750 24757 24777 24779
subst 24756 24757 168 24775 24780
mp 24752 24753 24781
intro 24782
mp 24743 24749 24783
intro 24784
mp 24746 24747 24785
intro 24786
mp 24688 3449 24787
intro 24788
mp 24690 24738 24789
intro 24790
dne 24791
mp 24688 3449 24792
intro 24793
gen 24794
mp 1761 24677 24795
intro 24796
dne 24797
intro 24798
mp 278 3449 3449
intro 24800
intro 24801
mp 1764 3449 24802
intro 24803
dne 24804
mp 278 24799 24805
mp 24671 3449 24806
intro 24807
gen 24808
mp 1767 3449 24809
intro 24810
dne 24811
intro 24812
gen 24813
mp 24615 24660 24814
gen 24815
mp 1770 24603 24816
intro 24817
= 8 261
imp 24819 89
all 24820
imp 24821 89
imp 24822 1744
imp 1705 24823
all 24824
imp 24825 1748
imp 24826 89
imp 24827 89
imp 1705 24828
imp 24829 89
imp 24830 89
all 24831
imp 24832 89
imp 1756 24833
all 24834
imp 216 89
all 24836
imp 24837 89
imp 24838 1744
imp 1705 24839
all 24840
imp 24841 200
imp 24842 89
imp 24843 89
imp 1705 24844
imp 24845 89
imp 24846 89
all 24847
imp 24848 89
ind 1756
= 59 168
imp 24851 89
all 24852
imp 24853 89
imp 24838 24854
imp 1705 24855
all 24856
imp 102 89
imp 24857 24858
imp 24859 89
imp 24860 89
imp 1696 24861
imp 24862 89
spec 24847 193 3449
= 356 0
imp 24865 89
all 24866
imp 24867 89
spec 181 0 3449
imp 108 1705
imp 1701 24870
all 24871
spec 125 51 3449
spec 24872 1 24873
spec 24871 0 24874
mp 1705 24875 3449
mp 24838 24876 3449
mp 24868 24869 24877
intro 24878
dne 24879
intro 24880
intro 24881
gen 24882
mp 24857 3449 24883
mp 102 24884 19713
intro 24885
mp 24860 24641 24886
intro 24887
mp 24863 24864 24888
intro 24889
mp 24849 24850 24890
= 8 238
imp 24892 89
all 24893
imp 24894 89
imp 24895 1744
imp 1705 24896
all 24897
imp 1983 89
imp 24898 24899
imp 24900 89
imp 24901 89
imp 1705 24902
imp 24903 89
imp 24904 89
all 24905
imp 24906 89
* 5 168
= 356 24908
imp 24909 89
all 24910
imp 24911 89
* 17 261
= 59 24913
imp 24914 89
all 24915
imp 24916 89
imp 24822 24917
imp 1705 24918
all 24919
= 113 24908
imp 24921 89
all 24922
imp 24923 89
imp 24924 89
imp 24920 24925
imp 24926 89
imp 24927 89
imp 24912 24928
imp 24929 89
spec 24905 24162 3449
= 356 168
imp 24932 89
all 24933
imp 24934 89
spec 1712 1 3449
spec 1711 6 24936
mp 1705 24937 3449
spec 1696 5 3449
mp 24935 24938 24939
mp 24912 3449 24940
imp 24764 89
= 70 112
imp 24943 89
all 24944
imp 24945 89
= 70 148
imp 24947 89
all 24948
imp 24949 89
imp 24946 24950
spec 1725 1 3449
spec 1724 5 24952
spec 24951 168 24953
imp 1807 1855
imp 1705 24955
spec 24956 1 3449
mp 1705 24957 3449
spec 1727 17 22234
spec 209 168 22232
mp 24822 24960 3449
mp 24942 24961 3449
mp 278 24959 24962
mp 1740 24958 24963
mp 1744 24954 24964
mp 24917 3449 24965
intro 24966
= 64 24908
spec 24915 5 3449
= 22355 24913
subst 8815 1 168 3449 8822
* 1 261
= 266 24972
spec 66 168 3449
spec 24973 5 24974
subst 24970 168 1 24971 24975
mp 24968 24969 24976
intro 24977
mp 24917 3449 24978
intro 24979
mp 24942 24967 24980
intro 24981
dne 24982
intro 24983
intro 24984
gen 24985
mp 24920 3449 24986
= 8 24908
imp 24988 89
all 24989
imp 24990 89
spec 18848 1 18849
spec 19886 24162 24992
mp 121 24993 3449
spec 1735 1 3449
spec 1734 6 24995
mp 24935 24996 24939
mp 24991 24994 24997
mp 24924 24987 24998
intro 24999
mp 24927 24941 25000
intro 25001
mp 24930 24931 25002
intro 25003
intro 25004
mp 121 3449 3449
intro 25006
intro 25007
mp 1749 3449 25008
intro 25009
dne 25010
mp 121 25005 25011
intro 25012
mp 1747 3449 3449
intro 25014
intro 25015
mp 1749 3449 25016
intro 25017
dne 25018
mp 1747 25013 25019
intro 25020
mp 1750 3449 3449
intro 25022
intro 25023
mp 1752 3449 25024
intro 25025
dne 25026
mp 1750 25021 25027
intro 25028
mp 1752 3449 19016
intro 25030
dne 25031
mp 1705 25029 25032
intro 25033
mp 1753 25034 3449
mp 24907 3449 25035
intro 25036
gen 25037
mp 1755 3449 25038
intro 25039
dne 25040
intro 25041
gen 25042
mp 24835 24891 25043
gen 25044
mp 1758 24818 25045
intro 25046
+ 20410 1
= 25048 69
imp 25049 89
all 25050
imp 25051 89
= 25 20410
imp 25053 89
all 25054
imp 25055 89
= 113 21228
imp 25057 89
all 25058
imp 25059 89
+ 21228 1
= 25061 5
imp 25062 89
all 25063
imp 25064 89
imp 25065 121
imp 25060 25066
spec 19887 20407 19888
spec 25067 59 25068
= 5 20407
imp 6741 121
spec 110 5 3449
spec 25071 20407 25072
= 1 20410
refl 20407
law 25075
subst 25074 20407 5 20433 25076
mp 25070 25073 25077
mp 25056 25069 25078
= 25061 148
imp 25080 89
all 25081
imp 25082 89
imp 1705 25083
imp 22050 25084
= 147 21239
imp 25086 89
all 25087
imp 25088 89
imp 108 25089
imp 19937 25090
all 25091
= 6561 112
imp 25093 89
all 25094
imp 25095 89
+ 15477 1
= 25097 148
imp 25098 89
all 25099
imp 25100 89
imp 108 25101
imp 25096 25102
all 25103
all 25104
spec 157 5 3449
spec 25105 5 25106
spec 25092 51 25107
spec 25085 1 25108
mp 19051 25109 19053
mp 1705 25110 3449
mp 25052 25079 25111
intro 25112
gen 25113
gen 25114
mp 1736 25047 25115
intro 25116
+ 8679 1
= 25118 22951
imp 25119 89
all 25120
imp 25121 89
= 6604 18
imp 25123 89
all 25124
imp 25125 89
imp 25126 19884
all 25127
spec 166 5 3449
spec 25128 1 25129
spec 164 51 25130
= 169 22951
imp 25132 89
all 25133
imp 25134 89
= 25118 168
imp 25136 89
all 25137
imp 25138 89
+ 8624 1
= 25140 261
imp 25141 89
all 25142
imp 25143 89
= 25140 5
imp 25145 89
all 25146
imp 25147 89
imp 14877 25148
imp 25144 25149
+ 8626 1
= 25151 17
imp 25152 89
all 25153
imp 25154 89
= 25151 5
imp 25156 89
all 25157
imp 25158 89
imp 108 25159
imp 25155 25160
all 25161
spec 125 22951 3449
spec 25162 6 25163
spec 25150 22980 25164
= 22951 6
imp 22954 25148
spec 110 22951 3449
spec 25167 6 25168
subst 24764 6 20575 22969 24766
subst 22954 20575 6 25170 22952
mp 25166 25169 25171
mp 25139 25165 25172
= 7 22951
imp 25174 89
all 25175
imp 25176 89
= 372 168
imp 25178 89
all 25179
imp 25180 89
imp 186 14877
imp 25181 25182
spec 14890 193 14891
spec 25183 22980 25184
mp 173 25185 3449
= 193 22980
imp 22979 186
spec 110 193 3449
spec 25188 22980 25189
subst 22983 22980 356 22982 22997
subst 22979 356 22980 25191 22999
mp 25187 25190 25192
mp 25177 25186 25193
mp 25135 25173 25194
mp 25122 25131 25195
intro 25196
gen 25197
gen 25198
mp 1729 25117 25199
intro 25200
= 13252 788
imp 25202 89
all 25203
imp 25204 89
* 112 64
= 25206 69
spec 25203 64 3449
* 127 15472
= 25209 1
* 1714 5
* 21239 17
= 25212 22355
refl 25211
law 25214
subst 25213 1714 17 3449 25215
= 1 25212
spec 21741 1 21742
spec 21274 5 25218
subst 25217 25211 25206 25219 25215
subst 25210 25211 69 25216 25220
mp 25207 25208 25221
intro 25222
mp 25205 3449 25223
intro 25224
gen 25225
mp 1717 3449 25226
intro 25227
dne 25228
intro 25229
gen 25230
gen 25231
gen 25232
mp 1726 25201 25233
intro 25234
+ 22517 1
= 25236 69
imp 25237 89
all 25238
imp 25239 89
= 356 22517
imp 25241 89
all 25242
imp 25243 89
= 25236 5
imp 25245 89
all 25246
imp 25247 89
imp 25248 1705
imp 25244 25249
spec 24872 22517 24873
spec 25250 59 25251
= 51 22517
= 51 1
imp 25254 1705
spec 110 51 3449
spec 25255 22517 25256
= 1 22517
refl 22517
law 25259
subst 25258 22517 51 22532 25260
mp 25253 25257 25261
mp 25244 25252 25262
= 25236 148
imp 25264 89
all 25265
imp 25266 89
imp 1705 25267
imp 1917 25268
= 19948 21239
imp 25270 89
all 25271
imp 25272 89
imp 108 25273
imp 1803 25274
all 25275
spec 19963 5 19964
spec 25276 51 25277
spec 25269 1 25278
mp 1701 25279 3449
mp 1705 25280 3449
mp 25240 25263 25281
intro 25282
intro 25283
gen 25284
gen 25285
mp 1713 25235 25286
intro 25287
imp 97 1696
spec 175 0 3449
spec 25289 1 25290
mp 97 25291 22011
gen 25292
mp 1697 25288 25293
intro 25294
= 51 438
imp 25296 89
all 25297
imp 25298 89
imp 25299 89
imp 437 25300
imp 25301 89
= 51 300
imp 25303 89
all 25304
imp 25305 89
imp 25306 89
imp 298 25307
imp 25308 89
= 51 462
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
imp 460 25314
imp 25315 89
imp 25309 25316
imp 1677 25317
all 25318
all 25319
imp 25302 89
imp 25320 25321
imp 25322 89
imp 25323 89
imp 25302 25324
imp 25325 89
imp 25326 89
all 25327
imp 25328 89
spec 1690 51 3449
s 22517
= 433 25331
imp 25332 89
all 25333
imp 25334 89
* 1 25331
+ 25336 51
= 51 25337
imp 25338 89
all 25339
imp 25340 89
imp 25341 89
imp 25335 25342
imp 25343 89
* 168 51
s 25345
= 7 25346
imp 25347 89
all 25348
imp 25349 89
* 1 25346
+ 25351 5
= 51 25352
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
imp 25350 25357
imp 25358 89
* 454 51
s 25360
= 453 25361
imp 25362 89
all 25363
imp 25364 89
* 1 25361
+ 25366 451
= 51 25367
imp 25368 89
all 25369
imp 25370 89
imp 25371 89
imp 25365 25372
imp 25373 89
imp 25359 25374
imp 1677 25375
all 25376
all 25377
imp 25344 89
imp 25378 25379
imp 25380 89
imp 25381 89
imp 25344 25382
imp 25383 89
spec 25327 51 3449
+ 432 0
= 25386 25331
spec 25333 0 3449
= 25386 1
+ 51 51
= 1 25331
= 25331 1
= 1 25390
= 25390 1
+ 51 0
s 25395
= 25396 193
add0 51
law 25398
refl 25396
law 25400
subst 25397 25395 51 25399 25401
addS 51 0
law 25403
subst 25394 25396 432 25402 25404
refl 25390
law 25406
subst 25393 25390 432 25405 25407
= 25331 193
refl 25331
law 25410
subst 25409 22517 51 22532 25411
subst 25392 432 25390 25408 25412
subst 25391 25331 25390 25413 25411
+ 25390 0
add0 25390
law 25416
= 25386 22985
refl 25386
law 25419
subst 25418 432 25390 25408 25420
subst 25389 25415 25390 25417 25421
subst 25389 25390 25331 25414 25422
mp 25387 25388 25423
intro 25424
mp 25335 3449 25425
* 0 25331
+ 25427 51
= 51 25428
spec 25339 0 3449
= 1 25428
= 25428 1
+ 0 51
spec 3 51 3449
= 25428 22980
= 25427 1
* 0 25390
spec 49 25390 3449
= 25427 48
refl 25427
law 25440
subst 25439 25331 25390 25413 25441
subst 25436 25437 0 25438 25442
refl 25428
law 25444
subst 25435 25427 0 25443 25445
subst 25432 25433 51 25434 25446
subst 25431 25428 51 25447 25445
mp 25429 25430 25448
intro 25449
mp 25341 25426 25450
intro 25451
mp 25344 3449 25452
mp 25378 3449 19115
mp 25344 25454 25452
intro 25455
mp 25381 25453 25456
intro 25457
mp 25384 25385 25458
intro 25459
mp 25329 25330 25460
intro 25461
mp 1692 25295 25462
intro 25463
imp 204 89
spec 236 1 3449
spec 235 5 25466
mp 25465 25467 3449
mp 186 3449 25468
intro 25469
dne 25470
intro 25471
gen 25472
gen 25473
mp 1673 25464 25474
intro 25475
imp 9637 89
imp 9780 10811
imp 25478 89
imp 25479 89
imp 9682 25480
imp 25481 89
imp 25482 89
all 25483
imp 25484 89
imp 25485 89
all 25486
imp 25487 89
= 169 15049
imp 25489 89
all 25490
imp 25491 89
+ 15054 17
= 127 25493
imp 25494 89
all 25495
imp 25496 89
imp 25497 89
imp 25492 25498
imp 25499 89
= 829 14941
imp 25501 89
all 25502
imp 25503 89
+ 14946 18
= 127 25505
imp 25506 89
all 25507
imp 25508 89
imp 25509 89
imp 25504 25510
imp 25511 89
imp 25512 89
imp 9780 25513
imp 25514 89
imp 25515 89
imp 25500 25516
imp 25517 89
imp 25518 89
all 25519
imp 25520 89
imp 25521 89
all 25522
= 239 238
imp 25524 89
all 25525
imp 25526 89
spec 1121 112 3449
spec 92 261 3449
mp 25527 25528 25529
= 240 8
imp 25531 89
imp 10809 25532
imp 25533 89
imp 25534 89
imp 10724 25535
imp 25536 89
imp 25537 89
all 25538
imp 25539 89
imp 25540 89
all 25541
imp 25542 89
= 548 8
imp 25544 89
imp 10985 25545
imp 25546 89
imp 25547 89
imp 10900 25548
imp 25549 89
imp 25550 89
all 25551
imp 25552 89
imp 25553 89
all 25554
imp 25555 89
imp 2399 4308
imp 25557 89
imp 25558 89
imp 371 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
all 25565
imp 25566 89
= 240 25
imp 25568 89
imp 10809 25569
imp 25570 89
imp 25571 89
imp 25567 25572
imp 25573 89
imp 25574 89
all 25575
imp 25576 89
spec 25554 5 3449
spec 25575 1 3449
= 240 364
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
imp 362 25584
imp 25585 89
= 240 3747
imp 25587 89
all 25588
imp 25589 89
imp 25590 89
imp 3745 25591
imp 25592 89
= 540 838
imp 25594 89
all 25595
imp 25596 89
imp 25597 89
imp 836 25598
imp 25599 89
imp 25600 89
imp 3714 25601
imp 25602 89
imp 25603 89
imp 18162 25604
imp 25605 89
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
all 25610
imp 25611 89
imp 3758 25612
all 25613
imp 25614 89
imp 25593 25615
imp 25616 89
imp 25617 89
imp 25586 25618
imp 25619 89
imp 25620 89
all 25621
imp 25622 89
spec 9680 112 3449
= 356 15176
imp 25625 89
all 25626
imp 25627 89
+ 15181 0
= 127 25629
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
imp 25628 25634
imp 25635 89
= 829 17729
imp 25637 89
all 25638
imp 25639 89
+ 17734 18
= 389 25641
imp 25642 89
all 25643
imp 25644 89
imp 25645 89
imp 25640 25646
imp 25647 89
imp 25648 89
imp 1346 25649
imp 25650 89
imp 25651 89
imp 18151 25652
imp 25653 89
imp 25654 89
all 25655
imp 25656 89
imp 25657 89
all 25658
imp 25659 89
imp 1150 25660
all 25661
imp 25662 89
imp 25500 25663
imp 25664 89
imp 25665 89
imp 25636 25666
imp 25667 89
spec 25621 17 3449
mp 25636 3449 3449
mp 25500 3449 3449
* 830 389
s 25672
= 829 25673
imp 25674 89
all 25675
imp 25676 89
* 1 25673
+ 25678 18
= 540 25679
imp 25680 89
all 25681
imp 25682 89
imp 25683 89
imp 25677 25684
imp 25685 89
imp 25686 89
imp 3714 25687
imp 25688 89
imp 25689 89
imp 18384 25690
imp 25691 89
imp 25692 89
all 25693
imp 25694 89
imp 25695 89
all 25696
imp 25697 89
imp 10841 25698
spec 25699 1 3449
imp 6479 186
imp 544 25701
spec 22006 548 22007
spec 25702 549 25703
mp 1150 25704 3449
mp 14869 25705 14895
mp 9657 25700 25706
intro 25707
gen 25708
mp 25662 25671 25709
intro 25710
mp 25665 25670 25711
intro 25712
mp 25668 25669 25713
intro 25714
mp 25623 25624 25715
intro 25716
mp 9682 3449 25717
mp 9780 3449 3449
= 3499 14970
imp 25720 89
all 25721
imp 25722 89
+ 14975 548
= 240 25724
imp 25725 89
all 25726
imp 25727 89
imp 25728 89
imp 25723 25729
imp 25730 89
imp 14995 16661
imp 25731 25732
* 10856 240
s 25734
= 169 25735
imp 25736 89
all 25737
imp 25738 89
* 1 25735
+ 25740 17
= 548 25741
imp 25742 89
all 25743
imp 25744 89
imp 25745 89
imp 25739 25746
imp 25747 89
= 7 25735
imp 25749 89
all 25750
imp 25751 89
+ 25740 5
= 548 25753
imp 25754 89
all 25755
imp 25756 89
imp 25757 89
imp 25752 25758
imp 25759 89
imp 25760 104
imp 25748 25761
all 25762
spec 18155 241 18176
spec 25763 127 25764
spec 25733 8 25765
mp 14954 25766 3449
mp 25512 25767 3449
mp 10810 25719 25768
intro 25769
mp 25479 25718 25770
intro 25771
mp 25482 25579 25772
intro 25773
mp 25577 25578 25774
intro 25775
intro 25776
mp 25512 3449 3449
intro 25778
intro 25779
mp 25514 3449 25780
intro 25781
dne 25782
mp 25512 25777 25783
intro 25784
intro 25719
intro 25786
mp 25514 3449 25787
intro 25788
dne 25789
mp 9780 25785 25790
intro 25791
mp 25515 3449 3449
intro 25793
intro 25794
mp 25517 3449 25795
intro 25796
dne 25797
mp 25515 25792 25798
intro 25799
intro 25671
intro 25801
mp 25517 3449 25802
intro 25803
dne 25804
mp 25500 25800 25805
intro 25806
mp 25518 25807 3449
mp 25556 3449 25808
intro 25809
gen 25810
mp 25520 3449 25811
intro 25812
dne 25813
mp 25543 3449 25814
intro 25815
gen 25816
mp 25523 25530 25817
intro 25818
dne 25819
intro 25820
mp 1122 3449 3449
intro 25822
intro 25823
mp 1124 3449 25824
intro 25825
dne 25826
mp 1122 25821 25827
intro 25828
mp 1124 3449 15098
intro 25830
dne 25831
mp 894 25829 25832
intro 25833
mp 1125 3449 3449
intro 25835
intro 25836
mp 1127 3449 25837
intro 25838
dne 25839
mp 1125 25834 25840
intro 25841
mp 371 3449 3449
intro 25843
intro 25844
mp 1127 3449 25845
intro 25846
dne 25847
mp 371 25842 25848
intro 25849
mp 1128 25850 3449
mp 25488 3449 25851
intro 25852
gen 25853
mp 1130 3449 25854
intro 25855
dne 25856
mp 25477 3449 25857
intro 25858
gen 25859
mp 1133 3449 25860
intro 25861
dne 25862
intro 25863
gen 25864
gen 25865
gen 25866
gen 25867
gen 25868
gen 25869
gen 25870
mp 1669 25476 25871
intro 25872
spec 15174 0 15227
mp 384 25874 3449
mp 371 25875 3449
intro 25876
mp 859 3449 3449
intro 25878
intro 25879
mp 861 3449 25880
intro 25881
dne 25882
mp 859 25877 25883
intro 25884
mp 861 3449 15234
intro 25886
dne 25887
mp 384 25885 25888
intro 25889
mp 862 3449 3449
intro 25891
intro 25892
mp 864 3449 25893
intro 25894
dne 25895
mp 862 25890 25896
intro 25897
mp 864 3449 25845
intro 25899
dne 25900
mp 371 25898 25901
intro 25902
mp 865 25903 3449
mp 611 3449 25904
intro 25905
gen 25906
mp 867 3449 25907
intro 25908
dne 25909
mp 2503 3449 25910
intro 25911
gen 25912
mp 870 3449 25913
intro 25914
dne 25915
intro 25916
gen 25917
gen 25918
gen 25919
gen 25920
gen 25921
gen 25922
mp 878 25873 25923
intro 25924
+ 1894 17
= 25926 240
imp 25927 89
all 25928
imp 25929 89
imp 25930 89
imp 327 25931
imp 25932 89
+ 19989 112
= 25934 548
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
imp 19802 25939
imp 25940 89
= 7 19159
imp 25942 89
all 25943
imp 25944 89
+ 19989 5
= 25946 548
imp 25947 89
all 25948
imp 25949 89
imp 25950 89
imp 25945 25951
imp 25952 89
imp 25953 6741
imp 25941 25954
+ 20001 17
= 25956 389
imp 25957 89
all 25958
imp 25959 89
imp 25960 89
imp 19198 25961
imp 25962 89
= 7 19194
imp 25964 89
all 25965
imp 25966 89
+ 20001 5
= 25968 389
imp 25969 89
all 25970
imp 25971 89
imp 25972 89
imp 25967 25973
imp 25974 89
imp 25975 104
imp 25963 25976
all 25977
= 267 540
imp 25979 89
all 25980
imp 25981 89
imp 25982 89
imp 265 25983
imp 25984 89
= 279 540
imp 25986 89
all 25987
imp 25988 89
imp 25989 89
imp 278 25990
imp 25991 89
imp 25992 104
imp 25985 25993
all 25994
all 25995
spec 291 127 3449
spec 25996 293 25997
spec 25978 5 25998
spec 25955 1 25999
+ 19164 5
= 548 26001
imp 26002 89
all 26003
imp 26004 89
imp 26005 89
imp 25945 26006
imp 26007 89
imp 26008 25953
+ 20023 5
= 26010 389
imp 26011 89
all 26012
imp 26013 89
imp 26014 89
imp 1941 26015
imp 26016 89
imp 1950 26017
all 26018
= 540 300
imp 26020 89
all 26021
imp 26022 89
imp 26023 89
imp 298 26024
imp 26025 89
= 309 540
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
imp 298 26031
imp 26032 89
imp 26026 26033
all 26034
all 26035
spec 320 127 3449
spec 26036 112 26037
spec 26019 17 26038
spec 26009 5 26039
mp 336 26040 3449
mp 25933 26000 26041
spec 26009 1 26039
mp 348 26043 3449
mp 24514 26042 26044
intro 26045
intro 26046
gen 26047
gen 26048
gen 26049
gen 26050
gen 26051
mp 355 25925 26052
intro 26053
mp 306 3449 24564
intro 26055
dne 26056
mp 298 3449 26057
spec 25928 1 3449
= 24576 1
subst 26060 300 127 19743 24583
mp 310 26059 26061
intro 26062
mp 25930 3449 26063
intro 26064
gen 26065
mp 303 19736 26066
intro 26067
dne 26068
mp 313 26058 26069
intro 26070
intro 26071
gen 26072
gen 26073
gen 26074
gen 26075
mp 321 26054 26076
intro 26077
imp 251 89
all 26079
= 247 24722
= 3454 6570
imp 26082 12124
spec 16732 17 16733
spec 26083 246 26084
+ 14685 127
= 26086 1
+ 16974 112
+ 14685 112
= 26088 26089
imp 1740 6741
imp 121 26091
spec 214 5 3449
spec 26092 1 26093
= 372 241
imp 26095 89
all 26096
imp 26097 89
= 239 549
imp 26099 89
all 26100
imp 26101 89
+ 2193 112
= 26103 548
+ 16974 127
= 26105 548
imp 26106 204
imp 26104 26107
imp 26102 26108
= 474 2263
imp 26110 89
all 26111
imp 26112 89
+ 550 127
= 26114 389
* 549 1
+ 26116 240
= 26117 389
imp 26118 204
imp 26115 26119
imp 26113 26120
all 26121
= 3499 2419
imp 26123 89
all 26124
imp 26125 89
+ 3740 240
= 26127 540
* 2263 1
+ 26129 17
= 26130 540
imp 26131 204
imp 26128 26132
imp 26126 26133
all 26134
all 26135
= 239 2384
imp 26137 89
all 26138
imp 26139 89
+ 2420 112
= 26141 393
* 2419 1
+ 26143 17
= 26144 393
imp 26145 204
imp 26142 26146
imp 26140 26147
all 26148
all 26149
all 26150
= 247 743
= 250 743
imp 26153 204
imp 26152 26154
imp 245 26155
all 26156
all 26157
all 26158
all 26159
spec 259 240 3449
spec 26160 127 26161
spec 26151 17 26162
spec 26136 112 26163
spec 26122 1 26164
spec 26109 5 26165
mp 26098 26166 3449
mp 251 26167 3449
mp 248 26168 3449
mp 108 26094 26169
= 474 549
imp 26171 89
all 26172
imp 26173 89
= 26086 548
= 26088 548
imp 26176 1740
imp 26175 26177
imp 26174 26178
= 3499 2263
imp 26180 89
all 26181
imp 26182 89
+ 550 240
= 26184 389
+ 26116 127
= 26186 389
imp 26187 204
imp 26185 26188
imp 26183 26189
all 26190
= 2264 2419
imp 26192 89
all 26193
imp 26194 89
+ 3740 548
= 26196 540
imp 26197 26132
imp 26195 26198
all 26199
all 26200
spec 26151 112 26162
spec 26201 17 26202
spec 26191 5 26203
spec 26179 1 26204
mp 245 26205 3449
mp 248 26206 3449
mp 251 26207 3449
mp 204 26170 26208
subst 8707 5 1 26209 8812
subst 8815 1 5 26210 8822
refl 24722
law 26212
subst 26090 5 1 26211 26213
= 1 26103
refl 250
law 26216
subst 26215 250 240 3449 26217
subst 6487 250 24722 26214 26218
subst 26087 240 24722 26219 3449
mp 26081 26085 26220
mp 8704 3449 26221
intro 26222
gen 26223
mp 26080 3449 26224
intro 26225
dne 26226
mp 37 3449 26227
intro 26228
gen 26229
mp 270 3449 26230
intro 26231
dne 26232
intro 26233
mp 283 3449 3449
intro 26235
intro 26236
mp 285 3449 26237
intro 26238
dne 26239
mp 283 26234 26240
intro 26241
mp 285 3449 24802
intro 26243
dne 26244
mp 278 26242 26245
intro 26246
mp 286 26247 3449
intro 26248
mp 271 3449 3449
intro 26250
intro 26251
mp 273 3449 26252
intro 26253
dne 26254
mp 271 26249 26255
intro 26256
mp 265 3449 3449
intro 26258
intro 26259
mp 273 3449 26260
intro 26261
dne 26262
mp 265 26257 26263
intro 26264
mp 274 26265 3449
intro 26266
intro 26267
gen 26268
gen 26269
gen 26270
gen 26271
mp 292 26078 26272
intro 26273
s 26086
+ 26275 1
= 26276 26086
imp 26277 89
all 26278
imp 26279 89
spec 181 247 3449
+ 26103 1
= 26282 26086
imp 26283 89
all 26284
imp 26285 89
= 26276 26103
imp 26287 89
all 26288
imp 26289 89
+ 15048 240
s 26291
+ 26292 1
* 549 17
+ 26294 127
= 26293 26295
imp 26296 89
all 26297
imp 26298 89
+ 26295 1
= 26300 5
imp 26301 89
all 26302
imp 26303 89
= 26293 5
imp 26305 89
all 26306
imp 26307 89
imp 26304 26308
imp 26299 26309
* 2263 127
+ 26311 548
s 26312
+ 26313 1
= 26314 17
imp 26315 89
all 26316
imp 26317 89
= 26314 5
imp 26319 89
all 26320
imp 26321 89
imp 108 26322
imp 26318 26323
all 26324
s 247
spec 125 26326 3449
spec 26325 250 26327
spec 26310 247 26328
+ 14685 241
+ 26330 1
= 26331 26103
imp 26332 89
all 26333
imp 26334 89
= 26276 26330
imp 26336 89
all 26337
imp 26338 89
+ 15048 549
= 26293 26340
imp 26341 89
all 26342
imp 26343 89
+ 26340 1
= 26345 5
imp 26346 89
all 26347
imp 26348 89
imp 26349 26308
imp 26344 26350
spec 26325 24758 26327
spec 26351 250 26352
+ 14685 238
+ 26354 1
= 26355 26330
imp 26356 89
all 26357
imp 26358 89
= 26276 26354
imp 26360 89
all 26361
imp 26362 89
+ 15048 241
= 26293 26364
imp 26365 89
all 26366
imp 26367 89
+ 26364 1
= 26369 5
imp 26370 89
all 26371
imp 26372 89
imp 26373 26308
imp 26368 26374
+ 246 261
spec 26325 26376 26327
spec 26375 24758 26377
= 26326 26376
= 26275 1
imp 26380 26308
spec 110 26326 3449
spec 26381 26376 26382
= 1 26354
addS 246 112
law 26385
refl 26376
law 26387
subst 26384 26376 26326 26386 26388
mp 26379 26383 26389
mp 26363 26378 26390
+ 14685 1
= 26392 14685
imp 26393 89
all 26394
imp 26395 89
+ 15048 1
= 26397 15048
imp 26398 89
all 26399
imp 26400 89
+ 15048 5
= 26369 26402
imp 26403 89
all 26404
imp 26405 89
imp 15357 26406
imp 26401 26407
+ 26311 1
= 26409 26311
imp 26410 89
all 26411
imp 26412 89
+ 26311 17
+ 26414 1
+ 26311 5
= 26415 26416
imp 26417 89
all 26418
imp 26419 89
imp 108 26420
imp 26413 26421
all 26422
+ 18180 1
= 26424 112
imp 26425 89
all 26426
imp 26427 89
+ 18180 17
+ 26429 1
= 26430 135
imp 26431 89
all 26432
imp 26433 89
imp 108 26434
imp 26428 26435
all 26436
all 26437
spec 144 246 3449
spec 26438 246 26439
spec 26423 261 26440
spec 26408 238 26441
spec 92 246 3449
mp 26396 26442 26443
mp 245 26444 3449
mp 26359 26391 26445
mp 26339 26353 26446
+ 2193 1
= 26448 26103
imp 26449 89
all 26450
imp 26451 89
= 26331 2193
imp 26453 89
all 26454
imp 26455 89
= 26345 26294
imp 26457 89
all 26458
imp 26459 89
+ 26294 1
= 26461 5
imp 26462 89
all 26463
imp 26464 89
imp 26465 26349
imp 26460 26466
+ 26311 2263
+ 26468 1
= 26469 17
imp 26470 89
all 26471
imp 26472 89
= 26469 5
imp 26474 89
all 26475
imp 26476 89
imp 108 26477
imp 26473 26478
all 26479
spec 125 24758 3449
spec 26480 249 26481
spec 26467 250 26482
* 241 168
+ 26484 1
= 26485 2193
imp 26486 89
all 26487
imp 26488 89
= 26331 26484
imp 26490 89
all 26491
imp 26492 89
* 549 261
= 26345 26494
imp 26495 89
all 26496
imp 26497 89
+ 26494 1
= 26499 5
imp 26500 89
all 26501
imp 26502 89
imp 26503 26349
imp 26498 26504
spec 26480 24754 26481
spec 26505 249 26506
= 24758 24754
= 26330 1
imp 26509 26349
spec 110 24758 3449
spec 26510 24754 26511
= 1 26484
mulS 238 5
law 26514
refl 24754
law 26516
subst 26513 24754 24758 26515 26517
mp 26508 26512 26518
mp 26493 26507 26519
= 26499 550
imp 26521 89
all 26522
imp 26523 89
imp 14877 26524
imp 15047 26525
= 2264 2263
imp 26527 89
all 26528
imp 26529 89
* 2263 17
+ 26531 1
= 26532 3740
imp 26533 89
all 26534
imp 26535 89
imp 108 26536
imp 26530 26537
all 26538
= 15754 112
imp 26540 89
all 26541
imp 26542 89
* 2419 17
+ 26544 1
= 26545 148
imp 26546 89
all 26547
imp 26548 89
imp 108 26549
imp 26543 26550
all 26551
all 26552
spec 157 238 3449
spec 26553 238 26554
spec 26539 6 26555
spec 26526 1 26556
mp 15043 26557 15081
mp 186 26558 3449
mp 26489 26520 26559
mp 26456 26483 26560
= 250 250
spec 26450 17 3449
mp 26562 26563 26217
intro 26564
mp 26452 26561 26565
mp 26335 26447 26566
mp 26290 26329 26567
= 250 247
= 26103 1
imp 26570 26304
spec 110 250 3449
spec 26571 247 26572
= 1 26086
refl 247
law 26575
subst 26574 247 240 3449 26576
subst 26570 240 247 26577 3449
mp 26569 26573 26578
mp 26286 26568 26579
mp 26280 26281 26580
intro 26581
mp 186 26582 25468
intro 26583
dne 26584
intro 26585
intro 26586
intro 26587
gen 26588
gen 26589
gen 26590
gen 26591
gen 26592
gen 26593
mp 260 26274 26594
intro 26595
imp 8815 89
spec 209 5 22232
imp 1748 1740
spec 206 5 3449
spec 26599 1 26600
mp 200 26601 3449
mp 204 26598 26602
spec 25071 1 25072
subst 8815 1 5 3449 8822
mp 104 26604 26605
mp 108 3449 26606
intro 26607
mp 26597 26603 26608
intro 26609
gen 26610
gen 26611
mp 237 26596 26612
intro 26613
imp 117 89
= 221 220
* 112 193
= 220 26617
= 17 112
imp 26618 26619
imp 2508 26620
= 26617 221
imp 26622 15282
imp 19884 26623
all 26624
spec 226 5 3449
spec 26625 17 26626
spec 26621 1 26627
imp 24899 1807
spec 206 17 3449
spec 26629 5 26630
mp 26615 26631 3449
mp 1818 26628 26632
* 112 6
= 1 26634
refl 220
law 26636
subst 26635 220 221 3449 26637
mp 26616 26633 26638
subst 8707 5 17 26639 8812
mp 37 3449 26640
intro 26641
= 26617 220
imp 26643 8704
imp 132 26644
* 127 193
= 26646 221
= 127 5
imp 26647 26648
imp 18845 26649
all 26650
spec 226 17 3449
spec 26651 5 26652
spec 26645 1 26653
mp 117 26654 3449
mp 222 26655 3449
mp 37 3449 26656
intro 26657
mp 26615 26642 26658
intro 26659
dne 26660
intro 26661
gen 26662
gen 26663
gen 26664
mp 230 26614 26665
intro 26666
= 24162 0
= 127 128
= 1 20592
refl 8684
law 26671
subst 26670 8684 112 21394 26672
subst 26669 0 1 24480 26673
subst 8705 113 17 3449 26674
intro 26675
= 24760 0
= 21068 0
imp 26678 191
spec 218 64 3449
spec 26679 1 26680
+ 15472 5
= 26682 1
= 1 24908
mulS 1 5
law 26685
refl 24162
law 26687
subst 26684 24162 24760 26686 26688
subst 26683 24162 0 3449 26689
mp 26677 26681 26690
mp 191 26676 26691
intro 26692
+ 26634 24162
+ 26634 0
= 26694 26695
+ 1 24908
= 26697 22985
= 24908 0
imp 26698 26699
+ 1 24913
= 26701 13
= 24913 5
imp 26702 26703
all 26704
spec 46 24162 3449
spec 26705 0 26706
spec 26700 26634 26707
* 127 168
+ 26709 24908
= 26710 1
* 113 6
* 6373 168
= 26713 1
* 17 6
* 112 168
= 26716 1
+ 26709 0
= 1 26718
add0 26634
law 26720
refl 26695
law 26722
subst 26719 26695 26634 26721 26723
= 1 26709
refl 26634
law 26726
subst 26725 26634 26715 3449 26727
subst 26717 26634 26695 26724 26728
* 1 168
= 26713 26730
refl 26712
law 26732
subst 26731 113 17 3449 26733
subst 26714 26715 26695 26729 26734
+ 21027 112
+ 64 26736
+ 1 26737
= 1 26713
* 6570 20575
+ 5 127
* 26741 8661
= 26742 1
+ 1 64
+ 26744 26736
+ 23212 1
+ 5 21068
= 26746 26747
spec 22 64 20357
spec 26748 26736 26749
* 1 20575
* 112 20575
+ 26751 26752
* 5 8661
* 127 8661
+ 26754 26755
= 26756 1
+ 26744 26752
+ 23212 26755
= 26759 26746
= 26755 1
+ 112 21027
spec 3455 21027 3456
+ 21228 148
* 127 51
+ 26765 146
= 26766 1
+ 112 148
+ 127 146
= 26769 128
refl 26768
law 26771
subst 26770 148 21027 21766 26772
= 26766 23505
spec 53 112 3449
refl 26764
law 26776
subst 26774 21228 112 26775 26777
subst 26767 26768 26762 26773 26778
* 127 356
+ 26765 13252
= 26780 26781
spec 23290 51 23291
spec 26782 5 26783
subst 26761 26764 26762 26779 26784
subst 26761 26762 26736 26763 26785
refl 26758
law 26787
subst 26760 26752 26736 26786 26788
+ 1 26755
= 26756 26790
= 26754 1
+ 52 64
+ 20407 15472
+ 1 15472
= 26794 26795
refl 26793
law 26797
subst 26796 52 1 20469 26798
spec 20476 5 20477
subst 26792 26793 26744 26799 26800
refl 26753
law 26802
subst 26791 26751 26744 26801 26803
subst 26757 26758 26745 26789 26804
* 26741 1
+ 59 13252
= 26806 26807
spec 79 112 20487
spec 26808 20575 26809
subst 26743 26753 26745 26805 26810
subst 26743 26745 26738 26750 26811
* 6570 6
* 26741 168
= 26814 26806
refl 26813
law 26816
subst 26815 6 20575 22969 26817
spec 3455 1 3456
subst 26731 113 6570 26819 26733
subst 26714 26813 26740 26818 26820
subst 26714 26740 26738 26812 26821
subst 26739 26712 26738 26822 26733
+ 26736 26744
+ 21050 127
+ 26825 23212
= 26826 1
+ 64 112
+ 1 26828
+ 21027 26829
+ 15472 127
+ 5 26831
+ 21050 26832
= 26833 1
+ 21027 26828
+ 1 26835
+ 21050 26831
+ 5 26837
= 26838 8
+ 21050 21068
+ 15472 22387
= 26840 26841
spec 23397 64 23398
spec 26842 112 26843
refl 26836
law 26845
subst 26839 26835 26737 26844 26846
spec 23397 1 23398
spec 22389 26828 26848
subst 26834 26836 26738 26847 26849
+ 112 26744
+ 21027 26851
+ 127 23212
+ 21050 26853
= 26854 22387
= 26853 1
+ 112 64
+ 1 26857
+ 127 15472
+ 5 26859
= 26860 8
spec 3455 64 3456
refl 26858
law 26863
subst 26861 26857 26828 26862 26864
spec 6589 64 20822
subst 26856 26858 26829 26865 26866
refl 26852
law 26868
subst 26855 26851 26829 26867 26869
+ 26825 1
+ 21050 128
= 26871 26872
+ 21155 5
+ 26874 1
= 26875 23393
all 26876
spec 23 21027 3449
spec 26877 112 26878
spec 26873 26744 26879
subst 26827 26852 26830 26870 26880
subst 26827 26830 26738 26850 26881
+ 26736 24162
+ 26825 24908
= 26884 26871
= 24908 1
= 24908 59
subst 26887 6 20575 22969 26688
subst 26886 26751 26744 26801 26888
refl 26883
law 26890
subst 26885 24162 26744 26889 26891
= 26710 26697
= 26709 1
= 26709 13252
subst 26895 6 20575 22969 26727
subst 26894 26752 26736 26786 26896
refl 26694
law 26898
subst 26893 26634 26736 26897 26899
subst 26711 26883 26824 26892 26900
subst 26711 26824 26738 26882 26901
subst 26711 26738 26712 26823 26902
subst 26711 26712 26695 26735 26903
mp 26696 26708 26904
mp 26668 26693 26905
mp 8704 3449 26906
intro 26907
gen 26908
mp 116 3449 26909
intro 26910
dne 26911
intro 26912
intro 26913
gen 26914
gen 26915
gen 26916
mp 227 26667 26917
intro 26918
+ 5 193
= 26920 0
= 193 0
imp 26921 26922
imp 217 26923
all 26924
= 22985 0
= 0 0
imp 26926 26927
ind 217
refl 0
law 26930
intro 26931
mp 26928 26929 26932
= 9 0
nz 8
law 26935
= 828 1
+ 17 6
= 1 26938
addS 5 1
law 26940
refl 26920
law 26942
subst 26939 26920 9 26941 26943
subst 26937 26920 0 3449 26944
mp 26934 26936 26945
intro 26946
dne 26947
intro 26948
intro 26949
gen 26950
mp 26925 26933 26951
gen 26952
mp 219 26919 26953
intro 26954
spec 14890 1 14891
spec 22005 5 26956
spec 18001 1 18002
mp 108 26958 3449
mp 187 26959 3449
mp 186 26957 26960
mp 204 26961 3449
mp 19096 19097 26962
intro 26963
dne 26964
intro 26965
intro 26966
gen 26967
gen 26968
mp 215 26955 26969
intro 26970
mp 192 24477 3449
spec 2500 1 3449
+ 238 5
= 26974 1
= 1 133
refl 135
law 26977
subst 26976 135 17 3449 26978
subst 12233 17 135 26979 12836
= 26974 128
+ 51 6570
+ 112 193
+ 127 6
= 1 26984
= 26984 1
+ 127 20575
= 26987 1
+ 51 6373
= 26989 356
refl 8620
law 26991
subst 26990 113 6570 26819 26992
spec 8673 1 8674
subst 26988 8620 26982 26993 26994
= 26984 128
refl 26983
law 26997
subst 26996 193 356 22999 26998
subst 26986 8619 26982 26995 26999
subst 26985 26983 26982 27000 26998
+ 8617 1
+ 20556 5
= 27003 1
+ 20556 1
= 27005 8672
spec 22402 112 22403
spec 27006 1 27007
subst 27004 8620 26982 26993 27008
= 26974 13
refl 372
law 27011
subst 27010 261 8617 21404 27012
subst 26975 27002 26982 27009 27013
subst 26975 26982 26983 27001 27014
subst 26981 193 5 23716 27015
subst 26975 135 17 26980 27016
mp 2461 26973 27017
intro 27018
mp 2502 3449 27019
intro 27020
gen 27021
mp 196 26972 27022
intro 27023
dne 27024
mp 2464 3449 27025
intro 27026
= 112 113
= 1 8684
refl 7279
law 27030
subst 27029 7279 17 7281 27031
subst 27028 0 1 24480 27032
subst 3773 25 5 3449 27033
mp 37 3449 27034
intro 27035
dne 27036
mp 2464 3449 27037
intro 27038
mp 192 27027 27039
intro 27040
dne 27041
mp 2464 3449 27042
intro 27043
gen 27044
mp 107 3449 27045
intro 27046
dne 27047
intro 27048
intro 27049
gen 27050
gen 27051
mp 211 26971 27052
intro 27053
= 8 168
imp 27055 89
all 27056
imp 27057 89
imp 1670 27058
all 27059
imp 206 27060
all 27061
imp 97 89
imp 27063 24838
all 27064
ind 206
mp 97 3449 22011
intro 27067
dne 27068
intro 27069
gen 27070
mp 27065 27066 27071
= 25 261
imp 27073 89
all 27074
imp 27075 89
spec 175 1 3449
spec 174 17 27077
spec 26629 1 3449
= 239 6
imp 27080 89
all 27081
imp 27082 89
imp 1983 27083
spec 175 17 3449
spec 27084 1 27085
mp 121 27086 3449
subst 14887 193 5 23716 27087
mp 2464 3449 27088
intro 27089
mp 1748 27079 27090
mp 1740 27078 27091
subst 24895 193 5 23716 27092
mp 27076 3449 27093
intro 27094
gen 27095
mp 196 26972 27096
intro 27097
dne 27098
mp 27058 3449 27099
intro 27100
spec 97 6 3449
subst 24822 0 1 24480 27102
mp 27058 3449 27103
intro 27104
mp 192 27101 27105
intro 27106
dne 27107
intro 27108
gen 27109
intro 27110
gen 27111
mp 27062 27072 27112
mp 207 27054 27113
intro 27114
imp 26922 89
= 6 193
imp 27117 89
all 27118
imp 27119 89
imp 27116 27120
imp 198 27121
all 27122
imp 26927 89
= 0 193
imp 27125 89
all 27126
imp 27127 89
imp 27124 27128
ind 198
mp 26927 3449 26931
intro 27131
dne 27132
intro 27133
mp 27129 27130 27134
= 193 193
spec 27118 1 3449
refl 193
law 27138
mp 27136 27137 27139
intro 27140
intro 27141
intro 27142
gen 27143
mp 27123 27135 27144
mp 199 27115 27145
intro 27146
mp 186 26957 3449
spec 110 1 3449
spec 109 5 27149
subst 8707 5 1 3449 8812
mp 8815 27150 27151
mp 204 27148 27152
mp 19096 19097 27153
intro 27154
intro 27155
gen 27156
gen 27157
mp 190 27147 27158
intro 27159
nz 1
law 27161
= 26920 22955
+ 1 6
= 27164 22985
= 6 0
imp 27165 27166
+ 1 168
= 27168 13
= 168 5
imp 27169 27170
all 27171
spec 46 193 3449
spec 27172 0 27173
spec 27167 5 27174
= 26938 1
= 1 7279
refl 22955
law 27178
subst 27177 22955 5 22959 27179
subst 22935 5 22955 27180 3449
+ 17 20575
= 27182 1
+ 17 356
= 27184 22944
spec 20662 51 20663
spec 27185 1 27186
subst 27183 21867 22932 22942 27187
= 26938 25
subst 27189 193 356 22999 26943
subst 27176 21866 22932 27188 27190
subst 27176 22932 7 22974 27191
subst 27176 7 22955 27181 27192
mp 27163 27175 27193
mp 26922 27162 27194
mp 89 3449 27195
intro 27196
gen 27197
mp 179 3449 27198
intro 27199
dne 27200
intro 27201
gen 27202
mp 182 27160 27203
intro 27204
spec 25179 1 3449
+ 261 5
= 27207 193
subst 15289 25 5 3449 15311
subst 8707 5 25 27209 8812
= 27207 1
+ 51 42
s 25
s 135
= 1 27214
= 27214 1
+ 42 51
+ 6582 51
= 27218 1
+ 1 8661
spec 21868 17 21870
+ 1 8679
+ 5 8624
= 27223 8
refl 27222
law 27225
subst 27224 8679 8661 8680 27226
+ 6582 1
= 27228 20660
spec 22 17 20357
spec 27229 51 27230
subst 27219 27222 27220 27227 27231
subst 27219 27220 27212 27221 27232
s 42
= 1 27218
+ 42 0
s 27236
+ 6582 0
s 27238
= 27239 193
add0 42
law 27241
refl 27237
law 27243
subst 27240 27236 42 27242 27244
addS 42 0
law 27246
subst 27219 27237 27234 27245 27247
refl 27217
law 27249
subst 27235 27217 27234 27248 27250
= 27214 193
spec 6571 1 6572
refl 27213
law 27254
subst 27252 25 42 27253 27255
subst 27216 27234 27217 27251 27256
subst 27216 27217 27212 27233 27257
subst 27215 27213 27212 27258 27255
+ 8617 5
= 27260 1
+ 51 135
= 27262 356
refl 22944
law 27264
subst 27263 25 42 27253 27265
= 27002 8620
spec 22402 17 22403
spec 27267 1 27268
subst 27261 22944 27212 27266 27269
= 27207 13
refl 169
law 27272
subst 27271 168 8661 8696 27273
subst 27211 22943 27212 27270 27274
subst 27211 27212 27213 27259 27275
subst 27208 25 5 27210 27276
mp 170 27206 27277
intro 27278
mp 25181 3449 27279
intro 27280
gen 27281
mp 107 3449 27282
intro 27283
dne 27284
intro 27285
gen 27286
gen 27287
mp 176 27205 27288
intro 27289
spec 130 1 3449
+ 113 5
= 27292 18
= 6604 113
= 6373 112
imp 27294 27295
= 18555 8
= 18554 5
imp 27297 27298
all 27299
spec 40 113 3449
spec 27300 17 27301
spec 27296 5 27302
+ 6373 17
= 27304 1
+ 1 6582
+ 133 5
= 1 27307
= 27307 1
+ 17 127
+ 27310 5
= 27311 1
+ 5 6570
spec 32 112 20678
+ 17 6373
= 27315 25
refl 20660
law 27317
subst 27316 113 6570 26819 27318
+ 27310 1
= 27320 6558
spec 20315 112 20316
spec 27321 1 27322
subst 27312 20660 27313 27319 27323
subst 27312 27313 27306 27314 27324
= 27307 13
refl 159
law 27327
subst 27326 135 6582 6597 27328
subst 27309 27228 27306 27325 27329
subst 27308 159 27306 27330 27328
+ 6570 5
+ 26741 17
= 27333 1
+ 1 135
+ 5 133
= 27336 8
refl 27335
law 27338
subst 27337 135 6582 6597 27339
+ 26741 1
= 27341 6588
spec 22 112 20357
spec 27342 5 27343
subst 27334 27335 27306 27340 27344
= 27304 42
refl 27292
law 27347
subst 27346 113 6570 26819 27348
subst 27305 27332 27306 27345 27349
subst 27305 27306 159 27331 27350
subst 27305 159 18 3449 27351
mp 27293 27303 27352
mp 114 27291 27353
intro 27354
mp 132 3449 27355
intro 27356
gen 27357
mp 162 3449 27358
intro 27359
dne 27360
intro 27361
gen 27362
gen 27363
gen 27364
mp 167 27290 27365
intro 27366
* 240 112
+ 27368 1
= 27369 146
imp 27370 89
all 27371
imp 27372 89
* 548 127
+ 27374 1
= 27375 27368
imp 27376 89
all 27377
imp 27378 89
+ 21027 13252
+ 27368 27380
= 27381 146
spec 27377 27380 3449
+ 21050 64
+ 27374 27384
= 27385 2733
= 1 4324
refl 1899
law 27388
subst 27387 1899 127 3449 27389
subst 12127 127 1899 27390 12129
* 4324 5
+ 21050 27392
+ 27374 27393
* 4324 1
= 27394 27395
subst 6374 113 17 3449 6376
subst 12233 17 113 27397 12836
= 27394 1
+ 21027 21155
+ 14352 27400
+ 64 27401
* 1899 113
* 4324 6373
= 1 27404
= 27404 1
+ 5 240
* 27407 6570
+ 17 548
* 27409 26741
= 27410 1
+ 64 21027
+ 14352 21155
+ 27412 27413
+ 15472 21050
* 127 548
+ 2640 27416
+ 27415 27417
= 27418 1
+ 21027 27413
+ 64 27420
+ 21050 27417
+ 15472 27422
= 27423 21068
+ 21050 20285
+ 2640 22387
= 27425 27426
spec 23397 14352 23398
spec 27427 21155 27428
refl 27421
law 27430
subst 27424 27420 27401 27429 27431
+ 27415 1
= 27433 26841
spec 21175 21027 21176
spec 27434 27413 27435
subst 27419 27421 27402 27432 27436
* 5 6570
* 240 6570
+ 27438 27439
* 17 26741
* 548 26741
+ 27441 27442
= 27443 1
+ 27412 27439
+ 27415 27442
= 27446 27433
= 27442 1
+ 20572 27368
+ 16214 27374
= 27450 1
+ 14352 27368
+ 2640 27374
= 27453 20285
spec 15482 112 15483
refl 27452
law 27456
subst 27454 27368 21155 27455 27457
+ 1 27374
= 27450 27459
refl 27449
law 27461
subst 27460 20572 14352 20884 27462
subst 27451 27452 27413 27458 27463
* 548 8
+ 16214 15456
= 27465 27466
* 389 8
+ 15512 15455
= 27468 27469
all 27470
spec 74 240 3449
spec 27471 1 27472
spec 27467 112 27473
subst 27448 27449 27413 27464 27474
refl 27445
law 27476
subst 27447 27439 27413 27475 27477
+ 1 27442
= 27443 27479
= 27441 1
+ 59 21027
+ 69 21050
= 27483 23234
refl 27482
law 27485
subst 27484 59 64 22447 27486
spec 20424 1 20425
spec 72 112 27488
subst 27481 27482 27412 27487 27489
refl 27440
law 27491
subst 27480 27438 27412 27490 27492
subst 27444 27445 27414 27478 27493
* 27409 1
+ 70 15456
= 27495 27496
* 135 1
+ 1714 59
= 27498 27499
all 27500
spec 80 5 3449
spec 27501 240 27502
spec 27497 6570 27503
subst 27411 27440 27414 27494 27504
subst 27411 27414 27402 27437 27505
* 27407 113
* 27409 6373
= 27508 27495
refl 27507
law 27510
subst 27509 113 6570 26819 27511
* 1 6373
= 27404 27513
spec 20518 5 20519
refl 27403
law 27516
subst 27514 1899 27407 27515 27517
subst 27406 27507 27408 27512 27518
subst 27406 27408 27402 27506 27519
subst 27405 27403 27402 27520 27517
+ 14352 21027
+ 64 27522
+ 21155 27523
+ 2640 21050
+ 15472 27525
+ 27416 27526
= 27527 1
+ 21155 27522
+ 64 27529
+ 27416 27525
+ 15472 27531
= 27532 21068
= 27531 1
+ 21155 21027
+ 14352 27535
+ 27416 21050
+ 2640 27537
= 27538 20285
+ 27416 1
+ 1 27416
= 27540 27541
spec 15 21155 3449
spec 27542 21027 27543
refl 27536
law 27545
subst 27539 27535 27400 27544 27546
+ 27416 20285
+ 2640 27540
= 27548 27549
* 240 389
+ 27551 8
+ 27551 1
+ 5 27553
= 27552 27554
all 27555
spec 34 21155 3449
spec 27556 14352 27557
spec 27550 21027 27558
subst 27534 27536 27401 27547 27559
refl 27530
law 27561
subst 27533 27529 27401 27560 27562
+ 27416 21068
+ 15472 27540
= 27564 27565
spec 27556 64 27557
spec 27566 27522 27567
subst 27528 27530 27402 27563 27568
* 1899 1
+ 21027 27570
+ 21155 27571
+ 27416 27393
= 27573 27540
= 27393 1
+ 64 14352
+ 21027 27576
+ 15472 2640
+ 21050 27578
= 27579 1
+ 21027 14352
+ 64 27581
+ 21050 2640
+ 15472 27583
= 27584 21068
spec 23235 14352 23236
refl 27582
law 27587
subst 27585 27581 27522 27586 27588
spec 26842 14352 26843
subst 27580 27582 27523 27589 27590
= 27393 22387
= 27392 1
* 27407 1
* 27409 5
= 27595 1
+ 59 20572
+ 69 16214
= 27598 1
+ 64 20572
+ 15472 16214
= 27601 21068
refl 27600
law 27603
subst 27602 20572 14352 20884 27604
= 27598 20888
refl 27597
law 27607
subst 27606 59 64 22447 27608
subst 27599 27600 27576 27605 27609
spec 27497 1 27503
subst 27596 27597 27576 27610 27611
= 27392 64
refl 27570
law 27614
subst 27613 1899 27407 27515 27615
subst 27593 27594 27576 27612 27616
refl 27571
law 27618
subst 27592 27570 27576 27617 27619
subst 27575 27577 27523 27591 27620
refl 27572
law 27622
subst 27574 27571 27523 27621 27623
+ 1 27393
= 27394 27625
+ 27368 27571
refl 27627
law 27628
subst 27626 27368 21155 27455 27629
subst 27399 27572 27524 27624 27630
subst 27399 27524 27402 27569 27631
subst 27399 27402 27403 27521 27632
subst 27396 113 17 27398 27633
subst 27386 1899 127 27391 27634
mp 27382 27383 27635
intro 27636
mp 27379 3449 27637
intro 27638
gen 27639
mp 116 3449 27640
intro 27641
dne 27642
mp 27373 3449 27643
intro 27644
gen 27645
mp 131 3449 27646
intro 27647
dne 27648
intro 27649
intro 27650
gen 27651
gen 27652
gen 27653
gen 27654
mp 158 27367 27655
intro 27656
+ 2375 1
= 27658 133
imp 27659 89
all 27660
imp 27661 89
+ 548 127
+ 27663 1
= 27664 2375
imp 27665 89
all 27666
imp 27667 89
+ 2375 8
= 27669 133
spec 27666 8 3449
+ 27663 18
= 27672 6570
+ 4324 1
= 27672 27674
= 27672 1
+ 112 240
+ 5 27677
+ 1 27678
+ 1899 113
+ 4324 6373
= 1 27681
= 27681 1
+ 27407 6570
+ 27409 26741
= 27685 1
+ 1 27677
+ 5 27687
spec 32 27677 20678
+ 240 6570
+ 5 27690
+ 548 26741
+ 17 27692
= 27693 25
= 27692 1
+ 1 2375
+ 5 27663
= 27697 8
spec 20518 112 20519
refl 27696
law 27700
subst 27698 2375 27677 27699 27701
+ 548 8
+ 5 2270
= 27703 27704
+ 389 8
+ 5 6422
= 27706 27707
all 27708
spec 34 240 3449
spec 27709 1 27710
spec 27705 112 27711
subst 27695 27696 27687 27702 27712
refl 27691
law 27714
subst 27694 27690 27687 27713 27715
+ 27409 1
+ 17 2270
= 27717 27718
spec 20315 240 20316
spec 27719 6570 27720
subst 27686 27691 27688 27716 27721
subst 27686 27688 27679 27689 27722
+ 27407 113
+ 27409 6373
= 27725 27717
refl 27724
law 27727
subst 27726 113 6570 26819 27728
+ 1 6373
= 27681 27730
refl 27680
law 27732
subst 27731 1899 27407 27515 27733
subst 27683 27724 27684 27729 27734
subst 27683 27684 27679 27723 27735
subst 27682 27680 27679 27736 27733
+ 27677 13
+ 127 548
+ 27739 6547
= 27740 1
+ 1 27407
+ 112 27742
+ 5 27409
+ 127 27744
= 27745 1
+ 112 27407
+ 1 27747
+ 127 27409
+ 5 27749
= 27750 8
spec 6559 240 6566
refl 27748
law 27753
subst 27751 27747 27678 27752 27754
spec 6589 27407 20822
subst 27746 27748 27679 27755 27756
+ 240 13
+ 112 27758
+ 548 6547
+ 127 27760
= 27761 128
= 27760 1
+ 1 1899
+ 5 4324
= 27765 8
refl 27764
law 27767
subst 27766 1899 27407 27515 27768
spec 27705 5 27711
subst 27763 27764 27742 27769 27770
refl 27759
law 27772
subst 27762 27758 27742 27771 27773
+ 27739 1
+ 127 2270
= 27775 27776
+ 1899 1
= 27778 6560
all 27779
spec 23 112 3449
spec 27780 240 27781
spec 27777 13 27782
subst 27741 27759 27743 27774 27783
subst 27741 27743 27679 27757 27784
+ 27677 8
+ 27739 18
= 27787 27775
refl 27786
law 27789
subst 27788 8 13 20620 27790
+ 1 18
= 27672 27792
refl 27669
law 27794
subst 27793 2375 27677 27699 27795
subst 27676 27786 27738 27791 27796
subst 27676 27738 27679 27785 27797
subst 27676 27679 27680 27737 27798
subst 27675 113 17 27398 27799
subst 27673 1899 127 27391 27800
mp 27670 27671 27801
intro 27802
mp 27668 3449 27803
intro 27804
gen 27805
mp 116 3449 27806
intro 27807
dne 27808
mp 27662 3449 27809
intro 27810
gen 27811
mp 131 3449 27812
intro 27813
dne 27814
intro 27815
intro 27816
gen 27817
gen 27818
gen 27819
gen 27820
mp 145 27657 27821
intro 27822
= 6587 17
spec 25094 8 3449
+ 240 18
= 27826 1
= 27826 13
= 1 18554
subst 27829 6373 112 3449 18679
subst 12132 112 6373 27830 12230
+ 1 26741
+ 18554 5
= 1 27833
= 27833 1
+ 18852 5
= 27836 1
+ 5 3454
spec 32 127 20678
+ 17 1899
= 27840 25
spec 20587 1 20588
refl 6588
law 27843
subst 27841 128 3454 27842 27844
+ 18852 1
+ 17 6561
= 27846 27847
spec 20315 127 20316
spec 27848 1 27849
subst 27837 6588 27838 27845 27850
subst 27837 27838 27832 27839 27851
= 27833 13
spec 20587 5 20588
refl 6604
law 27855
subst 27853 6373 26741 27854 27856
subst 27835 27341 27832 27852 27857
subst 27834 6604 27832 27858 27856
+ 127 13
+ 240 6547
= 27861 1
+ 5 18554
= 27863 8
refl 27730
law 27865
subst 27864 6373 26741 27854 27866
all 27705
spec 34 127 3449
spec 27868 1 27869
spec 6563 5 27870
subst 27862 27730 27832 27867 27871
= 27826 6561
refl 6587
law 27874
subst 27873 8 13 20620 27875
subst 27827 27860 27832 27872 27876
subst 27827 27832 6604 27859 27877
subst 27828 6373 112 27831 27878
subst 27827 113 17 27398 27879
mp 27824 27825 27880
intro 27881
mp 25096 3449 27882
intro 27883
gen 27884
mp 116 3449 27885
intro 27886
dne 27887
mp 19884 3449 27888
intro 27889
gen 27890
mp 116 3449 27891
intro 27892
dne 27893
intro 27894
intro 27895
gen 27896
gen 27897
gen 27898
mp 126 27823 27899
intro 27900
= 22955 1
spec 106 0 3449
= 7279 1
subst 27904 5 1 3449 22959
mp 27902 27903 27905
intro 27906
intro 27907
gen 27908
gen 27909
mp 111 27901 27910
intro 27911
= 22980 193
spec 100 51 3449
= 1 6
subst 27915 193 356 22999 27139
subst 22984 356 193 27916 22982
mp 27913 27914 27917
intro 27918
gen 27919
mp 103 27912 27920
intro 27921
spec 95 1 3449
spec 3 1 3449
mp 3 27923 27924
intro 27925
gen 27926
mp 98 27922 27927
intro 27928
= 22985 1
spec 90 0 3449
mp 27930 27931 22989
intro 27932
gen 27933
mp 93 27929 27934
intro 27935
* 69 193
* 17 221
= 27937 27938
imp 84 27939
all 27940
* 59 0
* 1 0
* 5 27943
= 27942 27944
ind 84
* 69 0
= 27947 1
* 5 0
* 17 0
= 27950 70
= 1 27949
mul0 1
law 27953
refl 27943
law 27955
subst 27952 27943 0 27954 27956
refl 27949
law 27958
subst 27951 0 27943 27957 27959
= 1 27950
mul0 5
law 27962
subst 27961 27949 0 27963 27959
subst 15387 27949 27944 27960 27964
mul0 59
law 27966
subst 27948 0 27944 27965 27967
mp 27945 27946 27968
* 788 6
= 27970 1
+ 82 69
+ 789 788
= 27973 1
+ 83 69
+ 23639 788
= 27976 1
+ 59 5
* 17 27978
+ 69 17
* 112 27980
= 27981 1714
= 1 26715
mulS 5 1
law 27984
refl 221
law 27986
subst 27983 221 27978 27985 27987
refl 27979
law 27989
subst 27982 27978 221 27988 27990
= 1 27981
+ 69 1
* 112 27993
+ 23639 1714
= 27994 27995
spec 21242 59 21243
spec 27996 5 27997
subst 27992 27979 27975 27998 27990
subst 27977 27979 27938 27991 27999
= 27973 22741
refl 27972
law 28002
subst 28001 82 83 3449 28003
subst 27974 27975 27938 28000 28004
mulS 69 1
law 28006
subst 27971 27972 27938 28005 28007
intro 28008
gen 28009
mp 27941 27969 28010
gen 28011
gen 28012
mp 87 27936 28013
intro 28014
* 3220 5
= 28016 1
* 1 18
* 5 3220
= 28019 1
+ 22355 64
+ 21027 15472
= 28022 1
+ 70 64
+ 148 15472
+ 148 1
= 28025 28026
spec 66 1 3449
spec 65 5 28028
refl 28024
law 28030
subst 28027 64 59 28029 28031
= 28022 26795
spec 65 17 28028
refl 28021
law 28035
subst 28033 22355 70 28034 28036
subst 28023 28024 77 28032 28037
* 5 113
+ 21027 59
= 28039 28040
spec 73 17 20461
spec 28041 5 28042
subst 28020 28021 77 28038 28043
* 3220 1
* 1 3220
= 28045 28046
spec 66 18 3449
spec 28047 1 28048
subst 28017 28018 77 28044 28049
gen 28050
gen 28051
gen 28052
mp 81 28015 28053
intro 28054
* 17 26920
+ 69 220
= 28056 28057
imp 72 28058
all 28059
* 5 22985
+ 59 27949
= 28061 28062
ind 72
* 17 22955
= 28065 1
= 69 1
+ 59 0
+ 69 0
= 28069 27993
refl 28068
law 28071
subst 28070 0 27949 27964 28072
= 1 28069
add0 59
law 28075
subst 28074 28068 59 28076 28072
subst 28067 28068 28062 28073 28077
= 28065 70
refl 28061
law 28080
subst 28079 22985 1 22989 28081
subst 28066 59 28062 28078 28082
mp 28063 28064 28083
* 112 26938
= 28085 1
* 17 9
* 112 828
= 28088 1
+ 68 17
* 112 18
+ 28091 112
= 28092 1
+ 71 17
+ 788 148
+ 28095 112
= 28096 1
+ 70 17
+ 69 28098
+ 148 112
+ 788 28100
+ 788 1
= 28101 28102
mulS 17 1
law 28104
subst 26635 220 28098 28105 26637
refl 28099
law 28107
subst 28103 28098 220 28106 28108
+ 28095 1
+ 788 28026
= 28110 28111
+ 13036 5
+ 28113 1
+ 13036 8
= 28114 28115
all 28116
spec 23 69 3449
spec 28117 70 28118
spec 28112 17 28119
subst 28097 28099 28057 28109 28120
= 28092 6570
refl 28090
law 28123
subst 28122 68 71 3449 28124
subst 28093 28094 28057 28121 28125
mulS 17 8
law 28127
subst 28089 28090 28057 28126 28128
= 28085 1714
refl 28056
law 28131
subst 28130 26920 9 26941 28132
subst 28086 28087 28057 28129 28133
intro 28134
gen 28135
mp 28060 28084 28136
gen 28137
gen 28138
mp 75 28055 28139
intro 28140
= 221 24501
imp 65 28142
all 28143
= 27943 48
ind 65
= 27949 1
* 0 5
= 1 28148
spec 49 1 3449
refl 48
law 28151
subst 28149 48 0 28150 28152
subst 28147 0 48 28153 27954
mp 28145 28146 28154
= 26715 1
= 27980 1
+ 64 5
= 1 18017
spec 62 1 3449
spec 61 5 28160
refl 24501
law 28162
subst 28159 24501 28158 28161 28163
= 27980 42
refl 27978
law 28166
subst 28165 59 64 3449 28167
subst 28157 28158 24501 28164 28168
subst 28156 27978 24501 28169 27985
intro 28170
gen 28171
mp 28144 28155 28172
gen 28173
mp 67 28141 28174
intro 28175
* 6 193
+ 221 193
= 28177 28178
imp 61 28179
all 28180
+ 27943 0
= 24642 28182
ind 61
= 24646 1
+ 27949 0
= 1 28186
add0 27943
law 28188
refl 28182
law 28190
subst 28187 28182 27943 28189 28191
subst 15387 27943 28182 28192 27957
subst 28185 0 28182 28193 24650
mp 28183 28184 28194
* 168 6
= 28196 1
+ 451 168
= 28198 1
+ 60 6
+ 69 5
+ 28201 168
= 28202 1
+ 60 5
s 28204
+ 28201 17
s 28206
= 28207 1
+ 27978 1
s 28209
+ 27980 5
s 28211
= 28212 1
+ 27978 193
+ 27980 6
= 28215 27164
refl 28214
law 28217
subst 28216 27978 221 27988 28218
= 1 28215
addS 27978 1
law 28221
subst 28220 28214 28210 28222 28218
subst 28213 28214 28178 28219 28223
= 28207 193
+ 28201 1
+ 27993 5
= 28226 28227
+ 1882 1
+ 28102 5
= 28229 28230
all 28231
spec 29 59 3449
spec 28232 1 28233
spec 28228 5 28234
refl 28205
law 28236
subst 28225 28204 28209 28235 28237
subst 28208 28210 28178 28224 28238
addS 60 5
law 28240
subst 28203 28205 28178 28239 28241
= 28198 27168
subst 28243 58 60 3449 24773
subst 28199 28200 28178 28242 28244
mulS 6 1
law 28246
subst 28197 24771 28178 28245 28247
intro 28248
gen 28249
mp 28181 28195 28250
gen 28251
mp 63 28176 28252
intro 28253
* 51 193
= 28255 193
imp 56 28256
all 28257
* 51 0
= 28259 0
ind 56
mul0 51
law 28262
mp 28260 28261 28263
* 51 6
= 28265 1
+ 55 51
+ 357 51
= 28268 1
+ 55 0
s 28270
+ 357 0
s 28272
= 28273 1
s 55
= 358 193
refl 28275
law 28277
subst 28276 55 1 3449 28278
= 28273 193
add0 55
law 28281
refl 28271
law 28283
subst 28280 28270 55 28282 28284
subst 28274 28275 193 28279 28285
addS 55 0
law 28287
subst 28269 28271 193 28286 28288
mulS 51 1
law 28290
subst 28266 28267 193 28289 28291
intro 28292
gen 28293
mp 28258 28264 28294
mp 57 28254 28295
intro 28296
= 20407 1
+ 27943 1
+ 27949 5
= 28300 1
= 28300 13
refl 28299
law 28303
subst 28302 27943 0 27954 28304
subst 28301 2 1 27924 28305
mulS 1 0
law 28307
subst 28298 28299 1 28306 28308
gen 28309
mp 54 28297 28310
intro 28311
* 0 193
= 28313 0
imp 49 28314
all 28315
* 0 0
= 28317 0
ind 49
mul0 0
law 28320
mp 28318 28319 28321
* 0 6
= 28323 1
+ 48 0
+ 28148 0
= 28326 1
add0 48
law 28328
subst 28327 48 0 3449 28329
mulS 0 1
law 28331
subst 28324 28325 0 28330 28332
intro 28333
gen 28334
mp 28316 28322 28335
mp 50 28312 28336
intro 28337
= 113 25
imp 28339 8704
= 128 8
imp 28341 26648
all 28342
spec 40 17 3449
spec 28343 5 28344
spec 28340 1 28345
= 135 1
= 6582 1
spec 14 5 22981
subst 28348 13 8 28349 3449
subst 28347 42 8 28350 27253
mp 36 28346 28351
intro 28352
gen 28353
gen 28354
gen 28355
mp 47 28338 28356
intro 28357
+ 17 193
= 28359 26920
imp 28360 37
imp 38 28361
all 28362
= 22955 22985
imp 28364 104
ind 38
subst 27904 22985 1 22989 3449
subst 6741 22955 1 28367 27180
intro 28368
mp 28365 28366 28369
= 27213 9
inj 25 8
law 28372
+ 112 6
= 28374 1
subst 28375 26920 9 26941 3449
= 1 28374
addS 17 1
law 28378
refl 28359
law 28380
subst 28377 28359 27213 28379 28381
subst 27216 28359 9 28376 28382
mp 28371 28373 28383
mp 36 3449 28384
intro 28385
intro 28386
gen 28387
mp 28363 28370 28388
gen 28389
gen 28390
mp 41 28358 28391
intro 28392
= 6409 1
= 6528 1
+ 6547 1
+ 3447 1
= 28397 6585
spec 20315 17 20316
spec 28398 1 28399
= 6528 13
refl 19
law 28402
subst 28401 18 6547 6573 28403
subst 28395 28396 31 28400 28404
= 1 6528
+ 3220 1
= 28407 6584
spec 6606 5 6607
spec 28408 1 28409
subst 28406 19 20 28410 28403
subst 28394 19 31 28405 28411
gen 28412
gen 28413
gen 28414
mp 35 28393 28415
intro 28416
+ 17 13
+ 135 17
= 1 28419
spec 6606 1 6607
spec 20314 5 28421
refl 26
law 28423
subst 28420 26 28418 28422 28424
= 6409 113
refl 20
law 28427
subst 28426 8 13 20620 28428
subst 28394 28418 26 28425 28429
subst 28395 20 26 28430 28410
gen 28431
gen 28432
gen 28433
mp 30 28417 28434
intro 28435
+ 18 193
+ 17 26920
= 28437 28438
imp 21 28439
all 28440
+ 8 0
+ 5 22985
= 28442 28443
ind 21
+ 18 0
= 28446 1
= 1 22955
refl 22985
law 28449
subst 28448 22985 1 22989 28450
subst 15280 1 22985 28451 12839
add0 8
law 28453
subst 28447 8 28443 28452 28454
mp 28444 28445 28455
+ 3220 6
= 28457 1
s 19
s 6528
= 28460 1
s 20
= 6447 1
+ 17 9
+ 112 828
= 28465 113
refl 28464
law 28467
subst 28466 9 26920 26944 28468
= 1 28465
addS 17 8
law 28471
subst 28470 28464 28462 28472 28468
subst 28463 28464 28438 28469 28473
= 28460 193
refl 28459
law 28476
subst 28475 19 20 3449 28477
subst 28461 28462 28438 28474 28478
addS 18 1
law 28480
subst 28458 28459 28438 28479 28481
intro 28482
gen 28483
mp 28441 28456 28484
gen 28485
gen 28486
mp 24 28436 28487
intro 28488
= 26920 22927
imp 14 28490
all 28491
= 22985 2
ind 14
+ 0 5
= 1 28495
refl 2
law 28497
subst 28496 2 1 27924 28498
subst 27902 1 2 28499 22989
mp 28493 28494 28500
s 13
= 1 22930
spec 11 1 3449
spec 10 5 28504
subst 28503 22927 28502 28505 23001
= 828 193
refl 9
law 28508
subst 28507 8 13 3449 28509
subst 26937 28502 22927 28506 28510
subst 27176 9 22927 28511 26941
intro 28512
gen 28513
mp 28492 28501 28514
gen 28515
mp 16 28489 28516
intro 28517
+ 6 193
s 26920
= 28519 28520
imp 10 28521
all 28522
+ 193 0
= 28524 22986
ind 10
+ 6 0
= 28527 1
subst 27117 1 22985 28451 27139
add0 193
law 28530
subst 28528 193 22986 28529 28531
mp 28525 28526 28532
+ 168 6
= 28534 1
s 7
s 22933
= 28537 1
s 9
s 828
= 28540 193
refl 28539
law 28542
subst 28541 9 26920 26944 28543
= 28537 193
refl 28536
law 28546
subst 28545 7 9 3449 28547
subst 28538 28539 28520 28544 28548
addS 6 1
law 28550
subst 28535 28536 28520 28549 28551
intro 28552
gen 28553
mp 28523 28533 28554
gen 28555
mp 12 28518 28556
intro 28557
+ 0 193
= 28559 193
imp 3 28560
all 28561
+ 0 0
= 28563 0
ind 3
add0 0
law 28566
mp 28564 28565 28567
+ 0 6
= 28569 1
s 2
s 28495
= 28572 193
refl 28571
law 28574
subst 28573 2 1 3449 28575
addS 0 1
law 28577
subst 28570 28571 193 28576 28578
intro 28579
gen 28580
mp 28562 28568 28581
mp 4 28558 28582"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n4 + n5) = n2) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (n4 + n10)) + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, ((((((((∀ n18 : Nat, (((n4 + n18) = n2) → False)) → False) → ((n4 + n13) = n2)) → ((((∀ n18 : Nat, (((n2 + n18) = n4) → False)) → False) → (n13 = 0)) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n2) + n18) = n4) → False)) → False) → (n14 = 0)) → ((((∀ n18 : Nat, (((n4 + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n4 + n18) = n2) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n2) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n4) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n14) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = n10) → False)) → False) → (n15 = 0)) → ((((∀ n18 : Nat, (((n10 + n18) = n13) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n10 + n18) = n13) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n13) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n13) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n15) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n10) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ (n21 * n3)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n10) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n10) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n18 : Nat, ((n0 = ((n18 * (Nat.succ ((Nat.succ n4) * n1))) + n17)) → False)) → False) → False)) → False) → ((n12 = (((n14 * n15) * n16) * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n13 : Nat, ((((Nat.succ (n4 + n10)) + n13) = n2) → False)) → False) → False) → (n12 = 0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n5) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (n4 + n10)) + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, ((((((((∀ n18 : Nat, (((n4 + n18) = n2) → False)) → False) → ((n4 + n13) = n2)) → ((((∀ n18 : Nat, (((n2 + n18) = n4) → False)) → False) → (n13 = 0)) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n2) + n18) = n4) → False)) → False) → (n14 = 0)) → ((((∀ n18 : Nat, (((n4 + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n4 + n18) = n2) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n2) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n4) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n14) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = n10) → False)) → False) → (n15 = 0)) → ((((∀ n18 : Nat, (((n10 + n18) = n13) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n10 + n18) = n13) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n13) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n13) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n15) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n10) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ (n21 * n3)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n10) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n10) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n18 : Nat, ((n0 = ((n18 * (Nat.succ ((Nat.succ n4) * n1))) + n17)) → False)) → False) → False)) → False) → ((n12 = (((n14 * n15) * n16) * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n13 : Nat, ((((Nat.succ (n4 + n10)) + n13) = n2) → False)) → False) → False) → (n12 = 0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n6 = n7)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n4 + n5) = n2) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n2)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ (n4 + n10)) + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, ((((∃ n18 : Nat, ((n4 + n18) = n2)) → ((n4 + n13) = n2)) ∧ ((∃ n18 : Nat, ((n2 + n18) = n4)) → (n13 = 0))) ∧ ((((∃ n18 : Nat, (((Nat.succ n2) + n18) = n4)) → (n14 = 0)) ∧ ((∃ n18 : Nat, ((n4 + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n4 + n18) = n2) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n2)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n4) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n14) = n19))))))))))) ∧ ((((∃ n18 : Nat, (((Nat.succ n13) + n18) = n10)) → (n15 = 0)) ∧ ((∃ n18 : Nat, ((n10 + n18) = n13)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n10 + n18) = n13) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n13)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n13) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n15) = n19))))))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n10)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ (n21 * n3)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 * n3))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n10) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n10) * n19))) + n16)))))))) ∧ (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n18 : Nat, (n0 = ((n18 * (Nat.succ ((Nat.succ n4) * n1))) + n17)))) ∧ (n12 = (((n14 * n15) * n16) * n17))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n4 + n10)) + n13) = n2)) → False) → (n12 = 0))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n5)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ (n4 + n10)) + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, ((((∃ n18 : Nat, ((n4 + n18) = n2)) → ((n4 + n13) = n2)) ∧ ((∃ n18 : Nat, ((n2 + n18) = n4)) → (n13 = 0))) ∧ ((((∃ n18 : Nat, (((Nat.succ n2) + n18) = n4)) → (n14 = 0)) ∧ ((∃ n18 : Nat, ((n4 + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n4 + n18) = n2) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n2)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n4) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n14) = n19))))))))))) ∧ ((((∃ n18 : Nat, (((Nat.succ n13) + n18) = n10)) → (n15 = 0)) ∧ ((∃ n18 : Nat, ((n10 + n18) = n13)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n10 + n18) = n13) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n13)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n13) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n15) = n19))))))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n10)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ (n21 * n3)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 * n3))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n10) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n10) * n19))) + n16)))))))) ∧ (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n18 : Nat, (n0 = ((n18 * (Nat.succ ((Nat.succ n4) * n1))) + n17)))) ∧ (n12 = (((n14 * n15) * n16) * n17))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n4 + n10)) + n13) = n2)) → False) → (n12 = 0))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → (n6 = n7)))))))))))) :=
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
