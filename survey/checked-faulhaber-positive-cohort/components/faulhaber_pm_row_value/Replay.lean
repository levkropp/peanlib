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
v n6
v n0
+ 5 6
v n8
= 7 8
bot
imp 9 10
all 11
imp 12 10
imp 13 4
+ 8 6
= 15 5
imp 16 10
all 17
imp 18 10
z
= 1 20
imp 19 21
imp 22 10
imp 14 23
imp 24 10
s 8
+ 26 6
= 27 5
imp 28 10
all 29
imp 30 10
v n3
= 32 20
imp 31 33
v n9
+ 35 32
v n11
= 36 37
s 20
s 39
+ 40 6
v n1
* 39 42
s 43
= 41 44
imp 45 10
all 46
imp 47 10
v n2
* 6 44
+ 50 39
= 49 51
imp 52 10
all 53
imp 54 10
imp 55 10
imp 48 56
imp 57 10
s 49
+ 59 6
v n16
= 60 61
imp 62 10
all 63
imp 64 10
s 42
+ 66 6
* 59 32
s 68
= 67 69
imp 70 10
all 71
imp 72 10
* 6 69
+ 74 42
= 1 75
imp 76 10
all 77
imp 78 10
imp 79 10
imp 73 80
imp 81 10
* 59 42
s 83
+ 84 6
s 59
* 86 32
s 87
= 85 88
imp 89 10
all 90
imp 91 10
* 6 88
+ 93 83
= 1 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 92 99
imp 100 10
imp 82 101
imp 65 102
all 103
all 104
s 0
+ 106 6
v n14
s 108
* 109 42
s 110
= 107 111
imp 112 10
all 113
imp 114 10
* 6 111
+ 116 0
= 49 117
imp 118 10
all 119
imp 120 10
imp 121 10
imp 115 122
imp 123 10
imp 124 10
imp 105 125
imp 126 10
imp 127 10
imp 58 128
imp 129 10
imp 130 10
all 131
imp 132 10
imp 133 10
all 134
imp 135 10
= 60 108
imp 137 10
all 138
imp 139 10
imp 140 102
all 141
all 142
s 1
+ 144 6
v n12
s 146
* 147 42
s 148
= 145 149
imp 150 10
all 151
imp 152 10
* 6 149
+ 154 1
= 49 155
imp 156 10
all 157
imp 158 10
imp 159 10
imp 153 160
imp 161 10
imp 162 10
imp 143 163
imp 164 10
imp 165 10
imp 58 166
imp 167 10
imp 168 10
all 169
imp 170 10
imp 171 10
all 172
imp 173 10
= 60 8
imp 175 10
all 176
imp 177 10
imp 178 102
all 179
all 180
s 32
+ 182 6
s 5
* 184 42
s 185
= 183 186
imp 187 10
all 188
imp 189 10
* 6 186
+ 191 32
= 49 192
imp 193 10
all 194
imp 195 10
imp 196 10
imp 190 197
imp 198 10
imp 199 10
imp 181 200
imp 201 10
imp 202 10
imp 58 203
imp 204 10
imp 205 10
all 206
imp 207 10
imp 208 10
all 209
imp 210 10
* 42 6
* 212 3
= 213 49
imp 214 10
imp 211 215
imp 216 10
imp 217 10
imp 174 218
imp 219 10
imp 220 10
imp 136 221
imp 222 10
imp 223 10
imp 38 224
imp 225 10
imp 226 10
all 227
imp 228 10
imp 229 10
all 230
imp 231 10
imp 232 10
all 233
imp 234 10
imp 235 10
all 236
imp 237 10
imp 13 238
imp 239 10
imp 34 240
imp 241 10
* 184 35
s 243
= 183 244
imp 245 10
all 246
imp 247 10
v n10
* 6 244
+ 250 32
= 249 251
imp 252 10
all 253
imp 254 10
imp 255 10
imp 248 256
imp 257 10
+ 39 6
= 259 44
imp 260 10
all 261
imp 262 10
+ 50 20
= 49 264
imp 265 10
all 266
imp 267 10
imp 268 10
imp 263 269
imp 270 10
s 3
* 272 42
s 273
= 145 274
imp 275 10
all 276
imp 277 10
* 6 274
+ 279 1
= 49 280
imp 281 10
all 282
imp 283 10
imp 284 10
imp 278 285
imp 286 10
= 67 8
imp 288 10
all 289
imp 290 10
* 182 1
s 292
= 60 293
imp 294 10
all 295
imp 296 10
* 6 293
+ 298 49
= 0 299
imp 300 10
all 301
imp 302 10
imp 303 10
imp 297 304
imp 305 10
+ 37 32
s 307
+ 308 6
v n13
= 309 310
imp 311 10
all 312
imp 313 10
+ 61 6
v n18
= 315 316
imp 317 10
all 318
imp 319 10
v n15
+ 321 1
v n17
= 322 323
imp 320 324
+ 316 6
= 326 61
imp 327 10
all 328
imp 329 10
imp 330 21
imp 331 10
imp 325 332
imp 333 10
s 316
+ 335 6
= 336 61
imp 337 10
all 338
imp 339 10
imp 340 33
v n19
+ 342 32
v n21
= 343 344
v n26
= 60 346
imp 347 10
all 348
imp 349 10
imp 350 102
all 351
all 352
v n24
s 354
* 355 42
s 356
= 107 357
imp 358 10
all 359
imp 360 10
* 6 357
+ 362 0
= 49 363
imp 364 10
all 365
imp 366 10
imp 367 10
imp 361 368
imp 369 10
imp 370 10
imp 353 371
imp 372 10
imp 373 10
imp 58 374
imp 375 10
imp 376 10
all 377
imp 378 10
imp 379 10
all 380
imp 381 10
= 60 354
imp 383 10
all 384
imp 385 10
imp 386 102
all 387
all 388
v n22
s 390
* 391 42
s 392
= 145 393
imp 394 10
all 395
imp 396 10
* 6 393
+ 398 1
= 49 399
imp 400 10
all 401
imp 402 10
imp 403 10
imp 397 404
imp 405 10
imp 406 10
imp 389 407
imp 408 10
imp 409 10
imp 58 410
imp 411 10
imp 412 10
all 413
imp 414 10
imp 415 10
all 416
imp 417 10
imp 418 218
imp 419 10
imp 420 10
imp 382 421
imp 422 10
imp 423 10
imp 345 424
imp 425 10
imp 426 10
all 427
imp 428 10
imp 429 10
all 430
imp 431 10
imp 432 10
all 433
imp 434 10
imp 435 10
all 436
imp 437 10
imp 320 438
imp 439 10
imp 341 440
imp 441 10
= 107 8
imp 443 10
all 444
imp 445 10
= 49 20
imp 446 447
= 15 0
imp 449 10
all 450
imp 451 10
= 307 8
= 60 310
imp 454 10
all 455
imp 456 10
imp 457 102
all 458
all 459
s 37
* 461 42
s 462
= 107 463
imp 464 10
all 465
imp 466 10
* 6 463
+ 468 0
= 49 469
imp 470 10
all 471
imp 472 10
imp 473 10
imp 467 474
imp 475 10
imp 476 10
imp 460 477
imp 478 10
imp 479 10
imp 58 480
imp 481 10
imp 482 10
all 483
imp 484 10
imp 485 10
all 486
imp 487 10
= 145 111
imp 489 10
all 490
imp 491 10
+ 116 1
= 49 493
imp 494 10
all 495
imp 496 10
imp 497 10
imp 492 498
imp 499 10
imp 500 10
imp 105 501
imp 502 10
imp 503 10
imp 58 504
imp 505 10
imp 506 10
all 507
imp 508 10
imp 509 10
all 510
imp 511 10
* 212 5
= 513 49
imp 514 10
imp 211 515
imp 516 10
imp 517 10
imp 512 518
imp 519 10
imp 520 10
imp 488 521
imp 522 10
imp 523 10
imp 453 524
imp 525 10
imp 526 10
all 527
imp 528 10
imp 529 10
all 530
imp 531 10
imp 532 10
all 533
imp 534 10
imp 535 10
all 536
imp 537 10
imp 452 538
imp 539 10
imp 448 540
imp 541 10
= 60 146
imp 543 10
all 544
imp 545 10
* 42 344
s 547
+ 548 6
= 549 88
imp 550 10
all 551
imp 552 10
+ 93 547
= 1 554
imp 555 10
all 556
imp 557 10
imp 558 10
imp 553 559
imp 560 10
imp 82 561
imp 546 562
all 563
all 564
s 249
* 566 42
s 567
= 145 568
imp 569 10
all 570
imp 571 10
* 6 568
+ 573 1
= 49 574
imp 575 10
all 576
imp 577 10
imp 578 10
imp 572 579
imp 580 10
imp 581 10
imp 565 582
imp 583 10
imp 584 10
imp 58 585
imp 586 10
imp 587 10
all 588
imp 589 10
imp 590 10
all 591
imp 592 10
s 61
* 594 342
s 595
= 67 596
imp 597 10
all 598
imp 599 10
v n20
* 6 596
+ 602 42
= 601 603
imp 604 10
all 605
imp 606 10
imp 607 10
imp 600 608
imp 609 10
* 32 49
* 611 42
* 612 6
= 0 613
imp 614 10
imp 610 615
imp 616 10
imp 617 10
imp 593 618
imp 619 10
imp 620 10
imp 542 621
imp 622 10
imp 623 10
imp 442 624
imp 625 10
imp 626 10
imp 334 627
imp 628 10
imp 629 10
all 630
imp 631 10
imp 632 10
all 633
imp 634 10
imp 635 10
all 636
imp 637 10
imp 638 10
all 639
imp 640 10
imp 641 10
all 642
imp 643 10
imp 314 644
imp 314 10
= 6 20
imp 646 647
imp 648 10
imp 645 649
imp 650 10
+ 49 42
s 652
+ 653 6
s 182
* 655 1
s 656
= 654 657
imp 658 10
all 659
imp 660 10
* 6 657
+ 662 652
= 0 663
imp 664 10
all 665
imp 666 10
imp 667 10
imp 661 668
imp 669 10
imp 670 10
imp 651 671
imp 672 10
imp 673 10
imp 306 674
imp 675 10
imp 676 10
all 677
imp 678 10
imp 679 10
all 680
imp 681 10
imp 291 682
all 683
imp 684 10
imp 287 685
imp 686 10
imp 687 10
imp 271 688
imp 689 10
imp 690 10
all 691
imp 692 10
imp 693 10
all 694
imp 695 10
= 183 274
imp 697 10
all 698
imp 699 10
+ 279 32
= 49 701
imp 702 10
all 703
imp 704 10
imp 705 10
imp 700 706
imp 707 10
+ 147 6
= 709 0
imp 710 10
all 711
imp 712 10
= 42 20
imp 713 714
+ 0 6
= 716 146
imp 717 10
all 718
imp 719 10
+ 8 32
= 721 321
= 60 601
imp 723 10
all 724
imp 725 10
imp 726 102
all 727
all 728
* 335 42
s 730
= 107 731
imp 732 10
all 733
imp 734 10
* 6 731
+ 736 0
= 49 737
imp 738 10
all 739
imp 740 10
imp 741 10
imp 735 742
imp 743 10
imp 744 10
imp 729 745
imp 746 10
imp 747 10
imp 58 748
imp 749 10
imp 750 10
all 751
imp 752 10
imp 753 10
all 754
imp 755 10
= 145 463
imp 757 10
all 758
imp 759 10
+ 468 1
= 49 761
imp 762 10
all 763
imp 764 10
imp 765 10
imp 760 766
imp 767 10
imp 768 10
imp 460 769
imp 770 10
imp 771 10
imp 58 772
imp 773 10
imp 774 10
all 775
imp 776 10
imp 777 10
all 778
imp 779 10
* 212 0
= 781 49
imp 782 10
imp 211 783
imp 784 10
imp 785 10
imp 780 786
imp 787 10
imp 788 10
imp 756 789
imp 790 10
imp 791 10
imp 722 792
imp 793 10
imp 794 10
all 795
imp 796 10
imp 797 10
all 798
imp 799 10
imp 800 10
all 801
imp 802 10
imp 803 10
all 804
imp 805 10
imp 720 806
imp 807 10
imp 715 808
imp 809 10
= 60 35
imp 811 10
all 812
imp 813 10
* 42 316
s 815
+ 816 6
= 817 88
imp 818 10
all 819
imp 820 10
+ 93 815
= 1 822
imp 823 10
all 824
imp 825 10
imp 826 10
imp 821 827
imp 828 10
imp 82 829
imp 814 830
all 831
all 832
imp 708 10
imp 833 834
imp 835 10
imp 836 10
imp 58 837
imp 838 10
imp 839 10
all 840
imp 841 10
imp 842 10
all 843
imp 844 10
= 49 212
imp 846 10
imp 845 847
imp 848 10
imp 849 10
imp 810 850
imp 851 10
imp 852 10
all 853
imp 854 10
imp 855 10
all 856
imp 857 10
imp 858 671
imp 859 10
imp 860 10
imp 306 861
imp 862 10
imp 863 10
all 864
imp 865 10
imp 866 10
all 867
imp 868 10
imp 291 869
all 870
imp 871 10
imp 708 872
imp 873 10
imp 874 10
imp 271 875
imp 876 10
imp 877 10
all 878
imp 879 10
imp 880 10
all 881
imp 882 10
* 611 6
= 42 884
imp 883 885
imp 696 886
imp 258 887
imp 242 888
imp 25 889
imp 4 890
all 891
all 892
all 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900"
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
+ 744 1
= 879 240
imp 880 89
all 881
imp 882 89
= 5 0
imp 883 884
+ 240 1
= 886 743
imp 887 89
all 888
imp 889 89
+ 540 112
= 891 407
= 169 511
imp 893 89
all 894
imp 895 89
imp 896 470
all 897
all 898
s 655
* 900 5
s 901
= 474 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 240
= 17 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 89
imp 899 916
imp 917 89
imp 918 89
imp 445 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
= 239 629
imp 928 89
all 929
imp 930 89
+ 634 127
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 89
imp 626 940
imp 941 89
imp 942 89
imp 445 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
* 59 240
= 952 17
imp 953 89
imp 576 954
imp 955 89
imp 956 89
imp 951 957
imp 958 89
imp 959 89
imp 927 960
imp 961 89
imp 962 89
imp 892 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 890 977
imp 978 89
imp 885 979
imp 980 89
= 169 393
imp 982 89
all 983
imp 984 89
* 5 407
s 986
+ 987 1
= 988 456
imp 989 89
all 990
imp 991 89
+ 461 986
= 127 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
imp 307 1000
imp 985 1001
all 1002
all 1003
s 389
* 1005 5
s 1006
= 372 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 112
= 17 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
imp 1020 89
imp 1004 1021
imp 1022 89
imp 1023 89
imp 445 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
= 17 59
imp 1033 89
imp 1032 1034
imp 1035 89
imp 1036 89
imp 981 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 1045 846
imp 1046 89
imp 1047 89
imp 336 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 388 1056
all 1057
imp 1058 89
imp 384 1059
imp 1060 89
imp 1061 89
imp 371 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 191
all 1071
all 1072
all 1073
s 238
* 1075 5
s 1076
= 372 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 112
= 17 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
= 7 241
imp 1091 89
all 1092
imp 1093 89
s 891
+ 1095 1
= 1096 743
imp 1097 89
all 1098
imp 1099 89
+ 407 1
= 1101 428
imp 1102 89
all 1103
imp 1104 89
+ 398 127
= 1106 400
imp 1105 1107
+ 428 1
= 1109 407
imp 1110 89
all 1111
imp 1112 89
imp 1113 415
imp 1114 89
imp 1108 1115
imp 1116 89
s 428
+ 1118 1
= 1119 407
imp 1120 89
all 1121
imp 1122 89
imp 1123 426
+ 655 112
= 1125 511
v n23
= 169 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 470
all 1132
all 1133
v n21
s 1135
* 1136 5
s 1137
= 474 1138
imp 1139 89
all 1140
imp 1141 89
* 1 1138
+ 1143 240
= 17 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1142 1149
imp 1150 89
imp 1151 89
imp 1134 1152
imp 1153 89
imp 1154 89
imp 445 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
= 169 1135
imp 1164 89
all 1165
imp 1166 89
imp 1167 470
all 1168
all 1169
v n19
s 1171
* 1172 5
s 1173
= 239 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 127
= 17 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 89
imp 1170 1188
imp 1189 89
imp 1190 89
imp 445 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 582
imp 1200 89
imp 1201 89
imp 1163 1202
imp 1203 89
imp 1204 89
imp 1126 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1105 1219
imp 1220 89
imp 1124 1221
imp 1222 89
* 5 511
s 1224
+ 1225 1
= 1226 456
imp 1227 89
all 1228
imp 1229 89
+ 461 1224
= 127 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1230 1236
imp 1237 89
imp 307 1238
imp 723 1239
all 1240
all 1241
imp 1242 760
imp 1243 89
imp 1244 89
imp 445 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
s 407
* 1254 655
s 1255
= 7 1256
imp 1257 89
all 1258
imp 1259 89
* 1 1256
+ 1261 5
= 430 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1260 1267
imp 1268 89
imp 1269 792
imp 1270 89
imp 1271 89
imp 1253 1272
imp 1273 89
imp 1274 89
imp 719 1275
imp 1276 89
imp 1277 89
imp 1223 1278
imp 1279 89
imp 1280 89
imp 1117 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1100 1298
imp 1100 89
imp 1300 191
imp 1301 89
imp 1299 1302
imp 1303 89
imp 1304 846
imp 1305 89
imp 1306 89
imp 336 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1094 1315
all 1316
imp 1317 89
imp 1090 1318
imp 1319 89
imp 1320 89
imp 371 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
= 239 551
imp 1330 89
all 1331
imp 1332 89
+ 556 127
= 17 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1333 1339
imp 1340 89
= 7 389
imp 1342 89
all 1343
imp 1344 89
+ 743 112
s 1346
+ 1347 1
= 1348 398
imp 1349 89
all 1350
imp 1351 89
= 1109 430
imp 1353 89
all 1354
imp 1355 89
+ 400 127
= 1357 655
imp 1356 1358
+ 430 1
= 1360 428
imp 1361 89
all 1362
imp 1363 89
imp 1364 415
imp 1365 89
imp 1359 1366
imp 1367 89
s 430
+ 1369 1
= 1370 428
imp 1371 89
all 1372
imp 1373 89
imp 1374 426
+ 511 112
= 1376 475
v n25
= 169 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 470
all 1383
all 1384
s 1127
* 1386 5
s 1387
= 474 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 240
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1401 89
imp 1385 1402
imp 1403 89
imp 1404 89
imp 445 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 239 1138
imp 1414 89
all 1415
imp 1416 89
+ 1143 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1134 1426
imp 1427 89
imp 1428 89
imp 445 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 582
imp 1438 89
imp 1439 89
imp 1413 1440
imp 1441 89
imp 1442 89
imp 1377 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1356 1457
imp 1458 89
imp 1375 1459
imp 1460 89
* 5 475
s 1462
+ 1463 1
= 1464 456
imp 1465 89
all 1466
imp 1467 89
+ 461 1462
= 127 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1468 1474
imp 1475 89
imp 307 1476
imp 723 1477
all 1478
all 1479
imp 1480 760
imp 1481 89
imp 1482 89
imp 445 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
* 1118 511
s 1492
= 7 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 5
= 1171 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 792
imp 1507 89
imp 1508 89
imp 1491 1509
imp 1510 89
imp 1511 89
imp 719 1512
imp 1513 89
imp 1514 89
imp 1461 1515
imp 1516 89
imp 1517 89
imp 1368 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1352 1535
imp 1352 89
imp 1537 191
imp 1538 89
imp 1536 1539
imp 1540 89
imp 1541 846
imp 1542 89
imp 1543 89
imp 336 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1345 1552
all 1553
imp 1554 89
imp 1341 1555
imp 1556 89
imp 1557 89
imp 371 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
+ 240 127
s 1567
+ 1568 1
= 1569 389
imp 1570 89
all 1571
imp 1572 89
+ 743 1
= 1574 398
imp 1575 89
all 1576
imp 1577 89
+ 393 127
= 1579 405
imp 1578 1580
= 399 743
imp 1582 89
all 1583
imp 1584 89
imp 1585 415
imp 1586 89
imp 1581 1587
imp 1588 89
+ 772 1
= 1590 743
imp 1591 89
all 1592
imp 1593 89
imp 1594 426
+ 407 112
= 1596 428
= 474 514
imp 1598 89
all 1599
imp 1600 89
+ 519 240
= 17 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1601 1607
imp 1608 89
imp 1609 89
imp 510 1610
imp 1611 89
imp 1612 89
imp 445 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
= 239 902
imp 1622 89
all 1623
imp 1624 89
+ 907 127
= 17 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
imp 1633 89
imp 899 1634
imp 1635 89
imp 1636 89
imp 445 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 582
imp 1646 89
imp 1647 89
imp 1621 1648
imp 1649 89
imp 1650 89
imp 1597 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1578 1665
imp 1666 89
imp 1595 1667
imp 1668 89
= 474 393
imp 1670 89
all 1671
imp 1672 89
imp 1673 611
+ 393 1
= 1675 240
imp 1676 89
all 1677
imp 1678 89
+ 398 112
= 1680 540
= 169 430
imp 1682 89
all 1683
imp 1684 89
imp 1685 470
all 1686
all 1687
* 1118 5
s 1689
= 239 1690
imp 1691 89
all 1692
imp 1693 89
* 1 1690
+ 1695 127
= 17 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1694 1701
imp 1702 89
imp 1703 89
imp 1688 1704
imp 1705 89
imp 1706 89
imp 445 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 695
imp 1716 89
imp 1717 89
imp 654 1718
imp 1719 89
imp 1720 89
imp 1681 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1679 1735
imp 1736 89
imp 1674 1737
imp 1738 89
* 5 428
s 1740
+ 1741 1
= 1742 456
imp 1743 89
all 1744
imp 1745 89
+ 461 1740
= 127 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1746 1752
imp 1753 89
imp 307 1754
imp 623 1755
all 1756
all 1757
imp 1758 940
imp 1759 89
imp 1760 89
imp 445 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
* 744 407
s 1770
= 7 1771
imp 1772 89
all 1773
imp 1774 89
* 1 1771
+ 1776 5
= 400 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
imp 1784 792
imp 1785 89
imp 1786 89
imp 1769 1787
imp 1788 89
imp 1789 89
imp 1739 1790
imp 1791 89
imp 1792 89
imp 1669 1793
imp 1794 89
imp 1795 89
imp 1589 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1573 1813
imp 1573 89
imp 1815 191
imp 1816 89
imp 1814 1817
imp 1818 89
= 17 8
imp 1820 89
imp 1819 1821
imp 1822 89
imp 1823 89
imp 1566 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1329 1832
all 1833
all 1834
all 1835
all 1836
all 1837
all 1838
all 1839
+ 627 1
= 1841 240
imp 1842 89
all 1843
imp 1844 89
imp 1845 884
= 886 405
imp 1847 89
all 1848
imp 1849 89
= 891 400
= 169 1171
imp 1852 89
all 1853
imp 1854 89
imp 1855 470
all 1856
all 1857
* 1369 5
s 1859
= 474 1860
imp 1861 89
all 1862
imp 1863 89
* 1 1860
+ 1865 240
= 17 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
imp 1873 89
imp 1858 1874
imp 1875 89
imp 1876 89
imp 445 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 960
imp 1886 89
imp 1887 89
imp 1851 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1850 1902
imp 1903 89
imp 1846 1904
imp 1905 89
* 5 400
s 1907
+ 1908 1
= 1909 456
imp 1910 89
all 1911
imp 1912 89
+ 461 1907
= 127 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1913 1919
imp 1920 89
imp 307 1921
imp 985 1922
all 1923
all 1924
imp 1925 1021
imp 1926 89
imp 1927 89
imp 445 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 1034
imp 1937 89
imp 1938 89
imp 1906 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 846
imp 1948 89
imp 1949 89
imp 336 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1094 1958
all 1959
imp 1960 89
imp 1090 1961
imp 1962 89
imp 1963 89
imp 371 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
+ 1254 1
= 1973 240
imp 1974 89
all 1975
imp 1976 89
imp 1977 884
= 886 407
imp 1979 89
all 1980
imp 1981 89
= 891 655
= 474 1174
imp 1984 89
all 1985
imp 1986 89
+ 1179 240
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1170 1996
imp 1997 89
imp 1998 89
imp 445 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 960
imp 2008 89
imp 2009 89
imp 1983 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 1982 2024
imp 2025 89
imp 1978 2026
imp 2027 89
* 5 655
s 2029
+ 2030 1
= 2031 456
imp 2032 89
all 2033
imp 2034 89
+ 461 2029
= 127 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2035 2041
imp 2042 89
imp 307 2043
imp 985 2044
all 2045
all 2046
imp 2047 1021
imp 2048 89
imp 2049 89
imp 445 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 1034
imp 2059 89
imp 2060 89
imp 2028 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 846
imp 2070 89
imp 2071 89
imp 336 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 1345 2080
all 2081
imp 2082 89
imp 1341 2083
imp 2084 89
imp 2085 89
imp 371 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
s 540
+ 2095 1
= 2096 548
imp 2097 89
all 2098
imp 2099 89
imp 2100 884
+ 548 1
= 2102 540
imp 2103 89
all 2104
imp 2105 89
+ 393 112
= 2107 405
= 474 664
imp 2109 89
all 2110
imp 2111 89
+ 669 240
= 17 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2112 2118
imp 2119 89
imp 2120 89
imp 662 2121
imp 2122 89
imp 2123 89
imp 445 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
= 169 400
imp 2133 89
all 2134
imp 2135 89
imp 2136 470
all 2137
all 2138
* 772 5
s 2140
= 239 2141
imp 2142 89
all 2143
imp 2144 89
* 1 2141
+ 2146 127
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2145 2152
imp 2153 89
imp 2154 89
imp 2139 2155
imp 2156 89
imp 2157 89
imp 445 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 957
imp 2167 89
imp 2168 89
imp 2132 2169
imp 2170 89
imp 2171 89
imp 2108 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2106 2186
imp 2187 89
imp 2101 2188
imp 2189 89
= 169 743
imp 2191 89
all 2192
imp 2193 89
* 5 405
s 2195
+ 2196 1
= 2197 456
imp 2198 89
all 2199
imp 2200 89
+ 461 2195
= 127 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2201 2207
imp 2208 89
imp 307 2209
imp 2194 2210
all 2211
all 2212
* 2095 5
s 2214
= 372 2215
imp 2216 89
all 2217
imp 2218 89
* 1 2215
+ 2220 112
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2219 2226
imp 2227 89
imp 2228 89
imp 2213 2229
imp 2230 89
imp 2231 89
imp 445 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 1034
imp 2241 89
imp 2242 89
imp 2190 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 1821
imp 2252 89
imp 2253 89
imp 2094 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 1972 2262
all 2263
all 2264
all 2265
all 2266
= 372 127
imp 2268 89
all 2269
imp 2270 89
= 548 790
imp 2272 89
imp 1269 2273
imp 2274 89
imp 2275 89
imp 1253 2276
imp 2277 89
imp 2278 89
imp 719 2279
imp 2280 89
imp 2281 89
imp 1223 2282
imp 2283 89
imp 2284 89
imp 1117 2285
imp 2286 89
imp 2287 89
all 2288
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
imp 1100 2302
imp 1300 884
imp 2304 89
imp 2303 2305
imp 2306 89
s 393
+ 2308 1
= 2309 240
imp 2310 89
all 2311
imp 2312 89
imp 2313 884
= 886 393
imp 2315 89
all 2316
imp 2317 89
= 891 398
= 474 1690
imp 2320 89
all 2321
imp 2322 89
+ 1695 240
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2323 2329
imp 2330 89
imp 2331 89
imp 1688 2332
imp 2333 89
imp 2334 89
imp 445 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 960
imp 2344 89
imp 2345 89
imp 2319 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2318 2360
imp 2361 89
imp 2314 2362
imp 2363 89
imp 985 1755
all 2365
all 2366
imp 2367 1021
imp 2368 89
imp 2369 89
imp 445 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 1034
imp 2379 89
imp 2380 89
imp 2364 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
* 240 127
* 2390 1
= 5 2391
imp 2389 2392
imp 2307 2393
imp 2271 2394
all 2395
all 2396
all 2397
* 241 5
s 2399
= 239 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 127
= 17 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
= 7 548
imp 2414 89
all 2415
imp 2416 89
s 1680
+ 2418 1
= 2419 400
imp 2420 89
all 2421
imp 2422 89
= 1360 1171
imp 2424 89
all 2425
imp 2426 89
+ 655 127
= 2428 511
imp 2427 2429
+ 1171 1
= 2431 430
imp 2432 89
all 2433
imp 2434 89
imp 2435 415
imp 2436 89
imp 2430 2437
imp 2438 89
+ 1172 1
= 2440 430
imp 2441 89
all 2442
imp 2443 89
imp 2444 426
+ 475 112
= 2446 446
v n27
= 169 2448
imp 2449 89
all 2450
imp 2451 89
imp 2452 470
all 2453
all 2454
s 1378
* 2456 5
s 2457
= 474 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 240
= 17 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
imp 2471 89
imp 2455 2472
imp 2473 89
imp 2474 89
imp 445 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
= 239 1388
imp 2484 89
all 2485
imp 2486 89
+ 1393 127
= 17 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2487 2493
imp 2494 89
imp 2495 89
imp 1385 2496
imp 2497 89
imp 2498 89
imp 445 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 582
imp 2508 89
imp 2509 89
imp 2483 2510
imp 2511 89
imp 2512 89
imp 2447 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2427 2527
imp 2528 89
imp 2445 2529
imp 2530 89
* 5 446
s 2532
+ 2533 1
= 2534 456
imp 2535 89
all 2536
imp 2537 89
+ 461 2532
= 127 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2538 2544
imp 2545 89
imp 307 2546
imp 723 2547
all 2548
all 2549
imp 2550 760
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
* 1369 475
s 2562
= 7 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 5
= 1135 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
imp 2576 792
imp 2577 89
imp 2578 89
imp 2561 2579
imp 2580 89
imp 2581 89
imp 719 2582
imp 2583 89
imp 2584 89
imp 2531 2585
imp 2586 89
imp 2587 89
imp 2439 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2423 2605
imp 2423 89
imp 2607 191
imp 2608 89
imp 2606 2609
imp 2610 89
imp 2611 846
imp 2612 89
imp 2613 89
imp 336 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2417 2622
all 2623
imp 2624 89
imp 2413 2625
imp 2626 89
imp 2627 89
imp 371 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
= 372 2400
imp 2637 89
all 2638
imp 2639 89
+ 2405 112
= 17 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
* 5 1171
s 2649
+ 2650 1
= 2651 456
imp 2652 89
all 2653
imp 2654 89
+ 461 2649
= 127 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2655 2661
imp 2662 89
imp 307 2663
imp 985 2664
all 2665
all 2666
imp 2667 1021
imp 2668 89
imp 2669 89
imp 445 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 1034
imp 2679 89
imp 2680 89
imp 2028 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 846
imp 2690 89
imp 2691 89
imp 336 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2417 2700
all 2701
imp 2702 89
imp 2648 2703
imp 2704 89
imp 2705 89
imp 371 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
* 127 112
* 2715 1
= 5 2716
imp 2714 2717
imp 2636 2718
all 2719
all 2720
imp 2398 2721
all 2722
all 2723
all 2724
all 2725
all 2726
all 2727
all 2728
all 2729
all 2730
= 239 112
imp 2732 89
all 2733
imp 2734 89
s 133
+ 2736 1
= 2737 135
imp 2738 89
all 2739
imp 2740 89
imp 108 2741
imp 2735 2742
all 2743
all 2744
all 2745
all 2746
imp 186 89
imp 2748 204
all 2749
all 2750
= 169 0
imp 2752 89
all 2753
imp 2754 89
imp 2755 470
all 2756
all 2757
imp 445 89
imp 2758 2759
imp 2760 89
imp 2761 89
imp 445 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
= 356 6
imp 2771 89
all 2772
imp 2773 89
all 2774
= 356 17
imp 2776 89
all 2777
imp 2778 89
= 356 5
imp 2780 89
all 2781
imp 2782 89
= 356 69
imp 2784 89
all 2785
imp 2786 89
imp 2783 2787
imp 2779 2788
all 2789
all 2790
* 112 1
= 2792 17
imp 2793 89
all 2794
imp 2795 89
= 2792 69
imp 2797 89
all 2798
imp 2799 89
imp 2796 2800
all 2801
all 2802
all 2803
imp 173 108
all 2805
all 2806
= 25 69
imp 2808 89
all 2809
imp 2810 89
imp 2783 2811
all 2812
all 2813
= 8 112
imp 2815 89
all 2816
imp 2817 89
= 59 17
imp 2819 89
all 2820
imp 2821 89
imp 2818 2822
imp 2783 2823
all 2824
imp 121 89
imp 2825 2826
imp 2827 89
imp 2828 89
imp 2783 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
all 2834
all 2835
= 279 17
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 278 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
all 2846
all 2847
imp 316 307
all 2849
all 2850
all 2851
all 2852
imp 307 89
all 2854
imp 2855 89
all 2856
all 2857
all 2858
imp 2783 197
all 2860
* 5 5
* 5 2862
s 2863
= 58 2864
imp 2865 89
all 2866
imp 2867 89
imp 2783 2868
all 2869
* 788 59
* 148 70
= 2871 2872
all 2873
all 2874
all 2875
all 2876
= 356 127
imp 2878 89
all 2879
imp 2880 89
= 8 127
imp 2882 89
all 2883
imp 2884 89
= 59 240
imp 2886 89
all 2887
imp 2888 89
imp 2885 2889
imp 2783 2890
all 2891
= 25 112
imp 2893 89
all 2894
imp 2895 89
* 168 240
s 2897
* 2898 5
* 261 240
s 2900
* 2901 1
s 2902
= 2899 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 234 2910
imp 2896 2911
imp 2892 2912
imp 2881 2913
all 2914
all 2915
all 2916
all 2917
s 70
* 5 2919
+ 2920 1
* 17 2921
s 2922
s 69
* 2924 2919
= 2923 2925
all 2926
all 2927
all 2928
= 59 112
imp 2930 89
all 2931
imp 2932 89
imp 204 2933
imp 2783 2934
all 2935
= 7 112
imp 2937 89
all 2938
imp 2939 89
* 6 127
s 2941
* 2942 1
* 323 17
s 2944
= 2943 2945
imp 2946 89
all 2947
imp 2948 89
imp 2940 2949
all 2950
imp 2951 89
all 2952
imp 2953 89
imp 2936 2954
imp 2779 2955
all 2956
all 2957
s 266
+ 788 5
* 2959 2960
+ 17 2961
* 1 2960
+ 2963 17
* 2964 261
+ 2965 5
= 2962 2966
all 2967
all 2968
all 2969
all 2970
* 323 1
= 2972 5
imp 2973 89
all 2974
imp 2975 89
+ 240 5
= 2977 329
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 327 2982
imp 2983 89
imp 2976 2984
imp 336 2985
all 2986
all 2987
all 2988
all 2989
all 2990
= 356 112
imp 2992 89
all 2993
imp 2994 89
= 59 127
imp 2996 89
all 2997
imp 2998 89
imp 2818 2999
imp 2783 3000
all 3001
= 5 329
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 327 3007
imp 3008 89
= 169 240
imp 3010 89
all 3011
imp 3012 89
* 168 548
s 3014
= 7 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 5
= 389 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
= 112 3021
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3019 3033
imp 3034 89
imp 3028 3035
imp 3013 3036
all 3037
all 3038
imp 3039 89
imp 3009 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 2818 3045
imp 3002 3046
imp 2995 3047
all 3048
all 3049
all 3050
all 3051
imp 307 2885
all 3053
all 3054
all 3055
all 3056
= 128 5
imp 3058 89
all 3059
imp 3060 89
* 168 127
s 3062
= 7 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 5
= 112 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
imp 3028 3076
imp 3013 3077
all 3078
all 3079
imp 3080 89
all 3081
imp 3082 89
imp 3061 3083
imp 2825 3084
imp 2783 3085
all 3086
all 3087
all 3088
all 3089
s 246
= 372 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 112
= 17 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
= 169 548
imp 3105 89
all 3106
imp 3107 89
* 168 389
s 3109
= 7 3110
imp 3111 89
all 3112
imp 3113 89
* 1 3110
+ 3115 5
= 540 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3114 3121
imp 3122 89
imp 3123 307
imp 3108 3124
all 3125
all 3126
imp 3127 89
imp 3104 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
all 3136
all 3137
all 3138
all 3139
* 168 540
s 3141
= 7 3142
imp 3143 89
all 3144
imp 3145 89
* 1 3142
+ 3147 5
= 393 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3146 3153
imp 3154 89
imp 3155 3028
imp 3013 3156
all 3157
all 3158
= 169 112
imp 3160 89
all 3161
imp 3162 89
= 240 3069
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3067 3168
imp 3169 89
imp 3170 3028
imp 3163 3171
imp 3159 3172
all 3173
all 3174
all 3175
all 3176
all 3177
all 3178
all 3179
imp 3108 470
all 3181
all 3182
imp 3104 89
imp 3183 3184
imp 3185 89
imp 3186 89
imp 445 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
= 169 549
imp 3196 89
all 3197
imp 3198 89
imp 3199 470
all 3200
all 3201
* 238 112
s 3203
+ 3204 1
= 3205 1077
imp 3206 89
all 3207
imp 3208 89
+ 1082 3203
= 17 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3209 3215
imp 3216 89
imp 3217 89
imp 3202 3218
imp 3219 89
imp 3220 89
imp 445 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3195 3229
all 3230
all 3231
imp 3195 89
all 3233
imp 3234 89
all 3235
imp 384 89
imp 2758 3237
imp 3238 89
imp 3239 89
imp 445 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
= 1 51
imp 3248 3249
all 3250
imp 1090 89
imp 3202 3252
imp 3253 89
imp 3254 89
imp 445 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
= 169 389
imp 3264 89
all 3265
imp 3266 89
imp 3267 470
all 3268
all 3269
imp 2648 89
imp 3270 3271
imp 3272 89
imp 3273 89
imp 445 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
* 168 1
= 5 3283
imp 3284 89
imp 3282 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3263 3290
all 3291
all 3292
imp 3195 2783
all 3294
all 3295
imp 2413 89
imp 3270 3297
imp 3298 89
imp 3299 89
imp 445 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3282 104
imp 3308 3309
all 3310
all 3311
all 3312
+ 1005 1
= 3314 548
imp 3315 89
all 3316
imp 3317 89
imp 3318 415
= 2102 389
imp 3320 89
all 3321
imp 3322 89
= 2107 743
= 169 428
imp 3325 89
all 3326
imp 3327 89
imp 3328 470
all 3329
all 3330
* 1254 5
s 3332
= 474 3333
imp 3334 89
all 3335
imp 3336 89
* 1 3333
+ 3338 240
= 17 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3337 3344
imp 3345 89
imp 3346 89
imp 3331 3347
imp 3348 89
imp 3349 89
imp 445 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
* 59 540
= 3359 17
imp 3360 89
imp 576 3361
imp 3362 89
imp 3363 89
imp 2166 3364
imp 3365 89
imp 3366 89
imp 3358 3367
imp 3368 89
imp 3369 89
imp 3324 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3323 3384
imp 3385 89
imp 3319 3386
imp 3387 89
+ 240 112
= 3389 548
= 169 405
imp 3391 89
all 3392
imp 3393 89
imp 3394 470
all 3395
all 3396
* 2308 5
s 3398
= 474 3399
imp 3400 89
all 3401
imp 3402 89
* 1 3399
+ 3404 240
= 17 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3403 3410
imp 3411 89
imp 3412 89
imp 3397 3413
imp 3414 89
imp 3415 89
imp 445 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 2194 470
all 3425
all 3426
= 239 2215
imp 3428 89
all 3429
imp 3430 89
+ 2220 127
= 17 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 3431 3437
imp 3438 89
imp 3439 89
imp 3427 3440
imp 3441 89
imp 3442 89
imp 445 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
* 59 127
= 3452 17
imp 576 3453
imp 3451 3454
imp 3424 3455
imp 3390 3456
imp 3388 3457
all 3458
all 3459
all 3460
all 3461
all 3462
all 3463
all 3464
= 372 17
imp 3466 89
all 3467
imp 3468 89
imp 3469 191
imp 3453 89
imp 576 3471
imp 3472 89
imp 3473 89
imp 3451 3474
imp 3475 89
imp 3476 89
imp 3424 3477
imp 3478 89
imp 3479 89
imp 3390 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 2896 3494
imp 3495 89
imp 3470 3496
imp 3497 89
imp 3498 191
imp 3469 3499
all 3500
all 3501
all 3502
imp 2735 884
= 113 127
imp 3505 89
all 3506
imp 3507 89
+ 548 112
= 3509 389
imp 723 470
all 3511
all 3512
= 474 746
imp 3514 89
all 3515
imp 3516 89
+ 751 240
= 17 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3517 3523
imp 3524 89
imp 3525 89
imp 3513 3526
imp 3527 89
imp 3528 89
imp 445 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
= 239 3399
imp 3538 89
all 3539
imp 3540 89
+ 3404 127
= 17 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3541 3547
imp 3548 89
imp 3549 89
imp 3397 3550
imp 3551 89
imp 3552 89
imp 445 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 957
imp 3562 89
imp 3563 89
imp 3537 3564
imp 3565 89
imp 3566 89
imp 3510 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3508 3581
imp 3582 89
imp 3504 3583
imp 3584 89
imp 2735 191
imp 3561 3474
imp 3587 89
imp 3588 89
imp 3537 3589
imp 3590 89
imp 3591 89
imp 3510 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3508 3606
imp 3607 89
imp 3586 3608
imp 3609 89
imp 3610 104
imp 3585 3611
all 3612
all 3613
all 3614
all 3615
= 18 112
imp 3508 3617
imp 132 884
imp 3619 89
imp 3618 3620
imp 3621 89
imp 3508 2893
imp 132 191
imp 3624 89
imp 3623 3625
imp 3626 89
imp 3627 104
imp 3622 3628
all 3629
all 3630
all 3631
all 3632
* 5 548
s 3634
+ 3635 1
= 3636 456
imp 3637 89
all 3638
imp 3639 89
+ 461 3634
= 127 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3640 3646
imp 3647 89
imp 307 3648
imp 2755 3649
all 3650
all 3651
imp 3652 3237
imp 3653 89
imp 3654 89
imp 445 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 3249
all 3664
all 3665
* 5 389
s 3667
+ 3668 1
= 3669 456
imp 3670 89
all 3671
imp 3672 89
+ 461 3667
= 127 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
imp 307 3681
imp 3199 3682
all 3683
all 3684
imp 3685 3252
imp 3686 89
imp 3687 89
imp 445 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
* 5 540
s 3697
+ 3698 1
= 3699 456
imp 3700 89
all 3701
imp 3702 89
+ 461 3697
= 127 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3703 3709
imp 3710 89
imp 307 3711
imp 3267 3712
all 3713
all 3714
imp 3715 3271
imp 3716 89
imp 3717 89
imp 445 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
* 1 112
= 5 3727
imp 3728 89
imp 3726 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3696 3734
all 3735
all 3736
all 3737
imp 3715 3297
imp 3739 89
imp 3740 89
imp 445 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3726 104
imp 3749 3750
all 3751
all 3752
all 3753
all 3754
+ 548 240
= 3756 540
+ 389 1
= 3758 393
imp 3759 89
all 3760
imp 3761 89
imp 3762 3757
= 1675 389
imp 3764 89
all 3765
imp 3766 89
= 240 0
imp 3767 3768
imp 3769 89
imp 3763 3770
imp 3771 89
= 474 548
imp 3773 89
all 3774
imp 3775 89
= 2309 389
imp 3777 89
all 3778
imp 3779 89
imp 3780 426
= 1346 398
= 239 3333
imp 3783 89
all 3784
imp 3785 89
+ 3338 127
= 17 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3786 3792
imp 3793 89
imp 3794 89
imp 3331 3795
imp 3796 89
imp 3797 89
imp 445 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 582
imp 3807 89
imp 3808 89
imp 2343 3809
imp 3810 89
imp 3811 89
imp 3782 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3762 3826
imp 3827 89
imp 3781 3828
imp 3829 89
* 1005 743
s 3831
= 372 3832
imp 3833 89
all 3834
imp 3835 89
* 1 3832
+ 3837 112
= 405 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3836 3843
imp 3844 89
+ 389 240
s 3846
+ 3847 1
= 3848 393
imp 3849 89
all 3850
imp 3851 89
= 474 743
imp 3853 89
all 3854
imp 3855 89
imp 3856 611
= 1574 240
imp 3858 89
all 3859
imp 3860 89
= 1596 540
imp 1645 695
imp 3863 89
imp 3864 89
imp 654 3865
imp 3866 89
imp 3867 89
imp 3862 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3861 3882
imp 3883 89
imp 3857 3884
imp 3885 89
imp 2136 739
all 3887
all 3888
imp 3889 2155
imp 3890 89
imp 3891 89
imp 445 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 787 2273
imp 3901 89
imp 3902 89
imp 3900 3903
imp 3904 89
imp 3905 89
imp 3886 3906
imp 3907 89
imp 3908 89
imp 606 3909
imp 3910 89
imp 3911 89
imp 419 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3852 3929
imp 3852 89
imp 3931 884
imp 3932 89
imp 3930 3933
imp 3934 89
= 2096 389
imp 3936 89
all 3937
imp 3938 89
imp 3939 884
= 3758 540
imp 3941 89
all 3942
imp 3943 89
= 1346 405
imp 3806 957
imp 3946 89
imp 3947 89
imp 2132 3948
imp 3949 89
imp 3950 89
imp 3945 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3944 3965
imp 3966 89
imp 3940 3967
imp 3968 89
imp 3394 1922
all 3970
all 3971
= 372 3399
imp 3973 89
all 3974
imp 3975 89
+ 3404 112
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3976 3982
imp 3983 89
imp 3984 89
imp 3972 3985
imp 3986 89
imp 3987 89
imp 445 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 1034
imp 3997 89
imp 3998 89
imp 3969 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
* 788 1
= 5 4008
imp 4007 4009
imp 3935 4010
imp 3845 4011
imp 3830 4012
imp 3776 4013
imp 3772 4014
imp 3757 4015
all 4016
all 4017
all 4018
all 4019
all 4020
all 4021
all 4022
all 4023
all 4024
all 4025
all 4026
= 7 540
imp 4028 89
all 4029
imp 4030 89
= 1590 240
imp 4032 89
all 4033
imp 4034 89
imp 4035 884
= 886 398
imp 4037 89
all 4038
imp 4039 89
= 891 428
imp 1621 960
imp 4042 89
imp 4043 89
imp 4041 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4040 4058
imp 4059 89
imp 4036 4060
imp 4061 89
imp 985 1239
all 4063
all 4064
imp 4065 1021
imp 4066 89
imp 4067 89
imp 445 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 1034
imp 4077 89
imp 4078 89
imp 4062 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 846
imp 4088 89
imp 4089 89
imp 336 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4031 4098
all 4099
imp 4100 89
imp 1020 4101
imp 4102 89
imp 4103 89
imp 371 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
= 239 1007
imp 4113 89
all 4114
imp 4115 89
+ 1012 127
= 17 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4116 4122
imp 4123 89
s 618
+ 4125 1
= 4126 407
imp 4127 89
all 4128
imp 4129 89
+ 655 1
= 4131 511
imp 4132 89
all 4133
imp 4134 89
+ 428 127
= 4136 430
imp 4135 4137
+ 511 1
= 4139 655
imp 4140 89
all 4141
imp 4142 89
imp 4143 415
imp 4144 89
imp 4138 4145
imp 4146 89
+ 512 1
= 4148 655
imp 4149 89
all 4150
imp 4151 89
imp 4152 426
+ 1171 112
= 4154 1135
v n26
= 169 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 470
all 4161
all 4162
v n24
s 4164
* 4165 5
s 4166
= 474 4167
imp 4168 89
all 4169
imp 4170 89
* 1 4167
+ 4172 240
= 17 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4171 4178
imp 4179 89
imp 4180 89
imp 4163 4181
imp 4182 89
imp 4183 89
imp 445 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
= 169 4164
imp 4193 89
all 4194
imp 4195 89
imp 4196 470
all 4197
all 4198
s 446
* 4200 5
s 4201
= 239 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 127
= 17 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
imp 4215 89
imp 4199 4216
imp 4217 89
imp 4218 89
imp 445 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 582
imp 4228 89
imp 4229 89
imp 4192 4230
imp 4231 89
imp 4232 89
imp 4155 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4135 4247
imp 4248 89
imp 4153 4249
imp 4250 89
* 5 1135
s 4252
+ 4253 1
= 4254 456
imp 4255 89
all 4256
imp 4257 89
+ 461 4252
= 127 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
imp 307 4266
imp 723 4267
all 4268
all 4269
imp 4270 760
imp 4271 89
imp 4272 89
imp 445 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
* 900 1171
s 4282
= 7 4283
imp 4284 89
all 4285
imp 4286 89
* 1 4283
+ 4288 5
= 475 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4287 4294
imp 4295 89
imp 4296 792
imp 4297 89
imp 4298 89
imp 4281 4299
imp 4300 89
imp 4301 89
imp 719 4302
imp 4303 89
imp 4304 89
imp 4251 4305
imp 4306 89
imp 4307 89
imp 4147 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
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
imp 4130 4325
imp 4130 89
imp 4327 191
imp 4328 89
imp 4326 4329
imp 4330 89
imp 4331 846
imp 4332 89
imp 4333 89
imp 336 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4031 4342
all 4343
imp 4344 89
imp 4124 4345
imp 4346 89
imp 4347 89
imp 371 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
= 474 2215
imp 4357 89
all 4358
imp 4359 89
+ 2220 240
= 17 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4360 4366
imp 4367 89
= 7 393
imp 4369 89
all 4370
imp 4371 89
imp 4372 2622
all 4373
imp 4374 89
imp 4368 4375
imp 4376 89
imp 4377 89
imp 371 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4372 2700
all 4387
imp 4388 89
imp 2228 4389
imp 4390 89
imp 4391 89
imp 371 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
= 17 2716
imp 4400 4401
imp 4386 4402
= 7 743
imp 4404 89
all 4405
imp 4406 89
s 1596
+ 4408 1
= 4409 428
imp 4410 89
all 4411
imp 4412 89
= 4139 475
imp 4414 89
all 4415
imp 4416 89
+ 430 127
= 4418 1171
imp 4417 4419
+ 475 1
= 4421 511
imp 4422 89
all 4423
imp 4424 89
imp 4425 415
imp 4426 89
imp 4420 4427
imp 4428 89
+ 476 1
= 4430 511
imp 4431 89
all 4432
imp 4433 89
imp 4434 426
+ 1135 112
= 4436 1127
v n28
= 169 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 470
all 4443
all 4444
s 4156
* 4446 5
s 4447
= 474 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 240
= 17 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
imp 4461 89
imp 4445 4462
imp 4463 89
imp 4464 89
imp 445 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
= 239 4167
imp 4474 89
all 4475
imp 4476 89
+ 4172 127
= 17 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4477 4483
imp 4484 89
imp 4485 89
imp 4163 4486
imp 4487 89
imp 4488 89
imp 445 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 582
imp 4498 89
imp 4499 89
imp 4473 4500
imp 4501 89
imp 4502 89
imp 4437 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4417 4517
imp 4518 89
imp 4435 4519
imp 4520 89
* 5 1127
s 4522
+ 4523 1
= 4524 456
imp 4525 89
all 4526
imp 4527 89
+ 461 4522
= 127 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4528 4534
imp 4535 89
imp 307 4536
imp 723 4537
all 4538
all 4539
imp 4540 760
imp 4541 89
imp 4542 89
imp 445 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
* 512 1135
s 4552
= 7 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 5
= 446 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
imp 4566 792
imp 4567 89
imp 4568 89
imp 4551 4569
imp 4570 89
imp 4571 89
imp 719 4572
imp 4573 89
imp 4574 89
imp 4521 4575
imp 4576 89
imp 4577 89
imp 4429 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4413 4595
imp 4413 89
imp 4597 191
imp 4598 89
imp 4596 4599
imp 4600 89
imp 4601 846
imp 4602 89
imp 4603 89
imp 336 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4407 4612
all 4613
imp 4614 89
imp 3549 4615
imp 4616 89
imp 4617 89
imp 371 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
= 421 240
imp 4627 89
all 4628
imp 4629 89
imp 4630 884
= 886 400
imp 4632 89
all 4633
imp 4634 89
= 891 430
imp 503 960
imp 4637 89
imp 4638 89
imp 4636 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4635 4653
imp 4654 89
imp 4631 4655
imp 4656 89
imp 985 1477
all 4658
all 4659
imp 4660 1021
imp 4661 89
imp 4662 89
imp 445 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 1034
imp 4672 89
imp 4673 89
imp 4657 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 846
imp 4683 89
imp 4684 89
imp 336 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4407 4693
all 4694
imp 4695 89
imp 3984 4696
imp 4697 89
imp 4698 89
imp 371 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 2392
imp 4626 4708
all 4709
= 372 540
imp 4711 89
all 4712
imp 4713 89
s 2107
+ 4715 1
= 4716 405
imp 4717 89
all 4718
imp 4719 89
= 410 655
imp 4721 89
all 4722
imp 4723 89
+ 407 127
= 4725 428
imp 4724 4726
= 4131 400
imp 4728 89
all 4729
imp 4730 89
imp 4731 415
imp 4732 89
imp 4727 4733
imp 4734 89
+ 900 1
= 4736 400
imp 4737 89
all 4738
imp 4739 89
imp 4740 426
+ 430 112
= 4742 1171
= 474 4202
imp 4744 89
all 4745
imp 4746 89
+ 4207 240
= 17 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4747 4753
imp 4754 89
imp 4755 89
imp 4199 4756
imp 4757 89
imp 4758 89
imp 445 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
= 239 478
imp 4768 89
all 4769
imp 4770 89
+ 483 127
= 17 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
imp 4779 89
imp 473 4780
imp 4781 89
imp 4782 89
imp 445 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 582
imp 4792 89
imp 4793 89
imp 4767 4794
imp 4795 89
imp 4796 89
imp 4743 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4724 4811
imp 4812 89
imp 4741 4813
imp 4814 89
imp 723 2664
all 4816
all 4817
imp 4818 760
imp 4819 89
imp 4820 89
imp 445 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
* 420 430
s 4830
= 7 4831
imp 4832 89
all 4833
imp 4834 89
* 1 4831
+ 4836 5
= 511 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4835 4842
imp 4843 89
imp 4844 2273
imp 4845 89
imp 4846 89
imp 4829 4847
imp 4848 89
imp 4849 89
imp 719 4850
imp 4851 89
imp 4852 89
imp 4815 4853
imp 4854 89
imp 4855 89
imp 4735 4856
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
imp 4870 89
all 4871
imp 4872 89
imp 4720 4873
imp 4720 89
imp 4875 884
imp 4876 89
imp 4874 4877
imp 4878 89
imp 981 2061
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
* 548 240
* 4888 1
= 5 4889
imp 4887 4890
imp 4879 4891
imp 4714 4892
all 4893
all 4894
all 4895
imp 1506 2273
imp 4897 89
imp 4898 89
imp 1491 4899
imp 4900 89
imp 4901 89
imp 719 4902
imp 4903 89
imp 4904 89
imp 1461 4905
imp 4906 89
imp 4907 89
imp 1368 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 1352 4925
imp 1537 884
imp 4927 89
imp 4926 4928
imp 4929 89
imp 985 739
all 4931
all 4932
imp 4933 1021
imp 4934 89
imp 4935 89
imp 445 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 1034
imp 4945 89
imp 4946 89
imp 1906 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
* 389 548
* 4956 1
= 5 4957
imp 4955 4958
imp 4930 4959
imp 2271 4960
all 4961
all 4962
all 4963
+ 400 112
s 4965
+ 4966 1
= 4967 655
imp 4968 89
all 4969
imp 4970 89
= 2431 1135
imp 4972 89
all 4973
imp 4974 89
+ 511 127
= 4976 475
imp 4975 4977
+ 1135 1
= 4979 1171
imp 4980 89
all 4981
imp 4982 89
imp 4983 415
imp 4984 89
imp 4978 4985
imp 4986 89
+ 1136 1
= 4988 1171
imp 4989 89
all 4990
imp 4991 89
imp 4992 426
+ 446 112
= 4994 4164
v n29
= 169 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 470
all 5001
all 5002
s 2448
* 5004 5
s 5005
= 474 5006
imp 5007 89
all 5008
imp 5009 89
* 1 5006
+ 5011 240
= 17 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
imp 5019 89
imp 5003 5020
imp 5021 89
imp 5022 89
imp 445 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
= 239 2458
imp 5032 89
all 5033
imp 5034 89
+ 2463 127
= 17 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5035 5041
imp 5042 89
imp 5043 89
imp 2455 5044
imp 5045 89
imp 5046 89
imp 445 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 582
imp 5056 89
imp 5057 89
imp 5031 5058
imp 5059 89
imp 5060 89
imp 4995 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 4975 5075
imp 5076 89
imp 4993 5077
imp 5078 89
* 5 4164
s 5080
+ 5081 1
= 5082 456
imp 5083 89
all 5084
imp 5085 89
+ 461 5080
= 127 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5086 5092
imp 5093 89
imp 307 5094
imp 723 5095
all 5096
all 5097
imp 5098 760
imp 5099 89
imp 5100 89
imp 445 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
* 1172 446
s 5110
= 7 5111
imp 5112 89
all 5113
imp 5114 89
* 1 5111
+ 5116 5
= 1127 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 5115 5122
imp 5123 89
imp 5124 792
imp 5125 89
imp 5126 89
imp 5109 5127
imp 5128 89
imp 5129 89
imp 719 5130
imp 5131 89
imp 5132 89
imp 5079 5133
imp 5134 89
imp 5135 89
imp 4987 5136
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
imp 5150 89
all 5151
imp 5152 89
imp 4971 5153
imp 4971 89
imp 5155 191
imp 5156 89
imp 5154 5157
imp 5158 89
imp 5159 846
imp 5160 89
imp 5161 89
imp 336 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 2417 5170
all 5171
imp 5172 89
imp 2413 5173
imp 5174 89
imp 5175 89
imp 371 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
= 1119 240
imp 5185 89
all 5186
imp 5187 89
imp 5188 884
= 886 428
imp 5190 89
all 5191
imp 5192 89
= 891 511
imp 1163 960
imp 5195 89
imp 5196 89
imp 5194 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5193 5211
imp 5212 89
imp 5189 5213
imp 5214 89
imp 985 4267
all 5216
all 5217
imp 5218 1021
imp 5219 89
imp 5220 89
imp 445 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 1034
imp 5230 89
imp 5231 89
imp 5215 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 846
imp 5241 89
imp 5242 89
imp 336 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 2417 5251
all 5252
imp 5253 89
imp 2648 5254
imp 5255 89
imp 5256 89
imp 371 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 4890
imp 5184 5266
all 5267
all 5268
imp 4964 5269
imp 4296 2273
imp 5271 89
imp 5272 89
imp 4281 5273
imp 5274 89
imp 5275 89
imp 719 5276
imp 5277 89
imp 5278 89
imp 4251 5279
imp 5280 89
imp 5281 89
imp 4147 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 4130 5299
imp 4327 884
imp 5301 89
imp 5300 5302
imp 5303 89
* 540 127
* 5305 1
= 5 5306
imp 4087 5307
imp 5304 5308
imp 2271 5309
all 5310
all 5311
all 5312
s 429
+ 5314 1
= 5315 430
imp 5316 89
all 5317
imp 5318 89
= 4421 446
imp 5320 89
all 5321
imp 5322 89
+ 1171 127
= 5324 1135
imp 5323 5325
+ 446 1
= 5327 475
imp 5328 89
all 5329
imp 5330 89
imp 5331 415
imp 5332 89
imp 5326 5333
imp 5334 89
+ 4200 1
= 5336 475
imp 5337 89
all 5338
imp 5339 89
imp 5340 426
+ 1127 112
= 5342 1378
v n30
= 169 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 470
all 5349
all 5350
s 4438
* 5352 5
s 5353
= 474 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 240
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
imp 5367 89
imp 5351 5368
imp 5369 89
imp 5370 89
imp 445 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
= 239 4448
imp 5380 89
all 5381
imp 5382 89
+ 4453 127
= 17 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
imp 5391 89
imp 4445 5392
imp 5393 89
imp 5394 89
imp 445 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 582
imp 5404 89
imp 5405 89
imp 5379 5406
imp 5407 89
imp 5408 89
imp 5343 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5323 5423
imp 5424 89
imp 5341 5425
imp 5426 89
* 5 1378
s 5428
+ 5429 1
= 5430 456
imp 5431 89
all 5432
imp 5433 89
+ 461 5428
= 127 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5434 5440
imp 5441 89
imp 307 5442
imp 723 5443
all 5444
all 5445
imp 5446 760
imp 5447 89
imp 5448 89
imp 445 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
* 476 1127
s 5458
= 7 5459
imp 5460 89
all 5461
imp 5462 89
* 1 5459
+ 5464 5
= 4164 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5463 5470
imp 5471 89
imp 5472 792
imp 5473 89
imp 5474 89
imp 5457 5475
imp 5476 89
imp 5477 89
imp 719 5478
imp 5479 89
imp 5480 89
imp 5427 5481
imp 5482 89
imp 5483 89
imp 5335 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5319 5501
imp 5319 89
imp 5503 191
imp 5504 89
imp 5502 5505
imp 5506 89
imp 5507 846
imp 5508 89
imp 5509 89
imp 336 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 2417 5518
all 5519
imp 5520 89
imp 2413 5521
imp 5522 89
imp 5523 89
imp 371 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
= 4736 240
imp 5533 89
all 5534
imp 5535 89
imp 5536 884
= 886 655
imp 5538 89
all 5539
imp 5540 89
= 891 1171
imp 4767 960
imp 5543 89
imp 5544 89
imp 5542 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5541 5559
imp 5560 89
imp 5537 5561
imp 5562 89
imp 985 2547
all 5564
all 5565
imp 5566 1021
imp 5567 89
imp 5568 89
imp 445 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 1034
imp 5578 89
imp 5579 89
imp 5563 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 846
imp 5589 89
imp 5590 89
imp 336 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 2417 5599
all 5600
imp 5601 89
imp 2648 5602
imp 5603 89
imp 5604 89
imp 371 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
* 389 112
* 5614 1
= 5 5615
imp 5613 5616
imp 5532 5617
all 5618
all 5619
imp 5313 5620
all 5621
imp 2576 2273
imp 5623 89
imp 5624 89
imp 2561 5625
imp 5626 89
imp 5627 89
imp 719 5628
imp 5629 89
imp 5630 89
imp 2531 5631
imp 5632 89
imp 5633 89
imp 2439 5634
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
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 2423 5651
imp 2607 884
imp 5653 89
imp 5652 5654
imp 5655 89
imp 2689 2392
imp 5656 5657
imp 2271 5658
all 5659
all 5660
all 5661
s 1125
+ 5663 1
= 5664 511
imp 5665 89
all 5666
imp 5667 89
= 4979 1127
imp 5669 89
all 5670
imp 5671 89
+ 475 127
= 5673 446
imp 5672 5674
+ 1127 1
= 5676 1135
imp 5677 89
all 5678
imp 5679 89
imp 5680 415
imp 5681 89
imp 5675 5682
imp 5683 89
+ 1386 1
= 5685 1135
imp 5686 89
all 5687
imp 5688 89
imp 5689 426
+ 4164 112
= 5691 4156
v n31
= 169 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 470
all 5698
all 5699
s 4996
* 5701 5
s 5702
= 474 5703
imp 5704 89
all 5705
imp 5706 89
* 1 5703
+ 5708 240
= 17 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5707 5714
imp 5715 89
imp 5716 89
imp 5700 5717
imp 5718 89
imp 5719 89
imp 445 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
= 239 5006
imp 5729 89
all 5730
imp 5731 89
+ 5011 127
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5732 5738
imp 5739 89
imp 5740 89
imp 5003 5741
imp 5742 89
imp 5743 89
imp 445 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 582
imp 5753 89
imp 5754 89
imp 5728 5755
imp 5756 89
imp 5757 89
imp 5692 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5672 5772
imp 5773 89
imp 5690 5774
imp 5775 89
* 5 4156
s 5777
+ 5778 1
= 5779 456
imp 5780 89
all 5781
imp 5782 89
+ 461 5777
= 127 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5783 5789
imp 5790 89
imp 307 5791
imp 723 5792
all 5793
all 5794
imp 5795 760
imp 5796 89
imp 5797 89
imp 445 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
* 1136 4164
s 5807
= 7 5808
imp 5809 89
all 5810
imp 5811 89
* 1 5808
+ 5813 5
= 1378 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5812 5819
imp 5820 89
imp 5821 792
imp 5822 89
imp 5823 89
imp 5806 5824
imp 5825 89
imp 5826 89
imp 719 5827
imp 5828 89
imp 5829 89
imp 5776 5830
imp 5831 89
imp 5832 89
imp 5684 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5668 5850
imp 5668 89
imp 5852 191
imp 5853 89
imp 5851 5854
imp 5855 89
imp 5856 846
imp 5857 89
imp 5858 89
imp 336 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 2417 5867
all 5868
imp 5869 89
imp 2413 5870
imp 5871 89
imp 5872 89
imp 371 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
= 1370 240
imp 5882 89
all 5883
imp 5884 89
imp 5885 884
= 886 430
imp 5887 89
all 5888
imp 5889 89
= 891 475
imp 1413 960
imp 5892 89
imp 5893 89
imp 5891 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5890 5908
imp 5909 89
imp 5886 5910
imp 5911 89
imp 985 4537
all 5913
all 5914
imp 5915 1021
imp 5916 89
imp 5917 89
imp 445 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 1034
imp 5927 89
imp 5928 89
imp 5912 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 846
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
imp 2417 5948
all 5949
imp 5950 89
imp 2648 5951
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
imp 5962 2717
imp 5881 5963
all 5964
all 5965
imp 5662 5966
all 5967
all 5968
imp 4566 2273
imp 5970 89
imp 5971 89
imp 4551 5972
imp 5973 89
imp 5974 89
imp 719 5975
imp 5976 89
imp 5977 89
imp 4521 5978
imp 5979 89
imp 5980 89
imp 4429 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 4413 5998
imp 4597 884
imp 6000 89
imp 5999 6001
imp 6002 89
imp 2364 4674
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 2392
imp 6003 6012
imp 2271 6013
all 6014
all 6015
all 6016
s 4742
+ 6018 1
= 6019 1171
imp 6020 89
all 6021
imp 6022 89
= 5327 4164
imp 6024 89
all 6025
imp 6026 89
+ 1135 127
= 6028 1127
imp 6027 6029
+ 4164 1
= 6031 446
imp 6032 89
all 6033
imp 6034 89
imp 6035 415
imp 6036 89
imp 6030 6037
imp 6038 89
+ 4165 1
= 6040 446
imp 6041 89
all 6042
imp 6043 89
imp 6044 426
+ 1378 112
= 6046 2448
v n32
= 169 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 470
all 6053
all 6054
s 5344
* 6056 5
s 6057
= 474 6058
imp 6059 89
all 6060
imp 6061 89
* 1 6058
+ 6063 240
= 17 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6062 6069
imp 6070 89
imp 6071 89
imp 6055 6072
imp 6073 89
imp 6074 89
imp 445 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
= 239 5354
imp 6084 89
all 6085
imp 6086 89
+ 5359 127
= 17 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6087 6093
imp 6094 89
imp 6095 89
imp 5351 6096
imp 6097 89
imp 6098 89
imp 445 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 582
imp 6108 89
imp 6109 89
imp 6083 6110
imp 6111 89
imp 6112 89
imp 6047 6113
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
imp 6027 6127
imp 6128 89
imp 6045 6129
imp 6130 89
* 5 2448
s 6132
+ 6133 1
= 6134 456
imp 6135 89
all 6136
imp 6137 89
+ 461 6132
= 127 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6138 6144
imp 6145 89
imp 307 6146
imp 723 6147
all 6148
all 6149
imp 6150 760
imp 6151 89
imp 6152 89
imp 445 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
* 4200 1378
s 6162
= 7 6163
imp 6164 89
all 6165
imp 6166 89
* 1 6163
+ 6168 5
= 4156 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6167 6174
imp 6175 89
imp 6176 792
imp 6177 89
imp 6178 89
imp 6161 6179
imp 6180 89
imp 6181 89
imp 719 6182
imp 6183 89
imp 6184 89
imp 6131 6185
imp 6186 89
imp 6187 89
imp 6039 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6023 6205
imp 6023 89
imp 6207 191
imp 6208 89
imp 6206 6209
imp 6210 89
imp 6211 846
imp 6212 89
imp 6213 89
imp 336 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 2417 6222
all 6223
imp 6224 89
imp 2413 6225
imp 6226 89
imp 6227 89
imp 371 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 985 5095
all 6237
all 6238
imp 6239 1021
imp 6240 89
imp 6241 89
imp 445 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 1034
imp 6251 89
imp 6252 89
imp 2028 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 846
imp 6262 89
imp 6263 89
imp 336 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 2417 6272
all 6273
imp 6274 89
imp 2648 6275
imp 6276 89
imp 6277 89
imp 371 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 2717
imp 6236 6287
all 6288
all 6289
imp 6017 6290
all 6291
all 6292
all 6293
= 1096 655
imp 6295 89
all 6296
imp 6297 89
= 1101 1135
imp 6299 89
all 6300
imp 6301 89
= 1106 475
imp 6302 6303
= 4979 407
imp 6305 89
all 6306
imp 6307 89
imp 6308 415
imp 6309 89
imp 6304 6310
imp 6311 89
= 4988 407
imp 6313 89
all 6314
imp 6315 89
imp 6316 426
= 1125 4164
imp 5031 1202
imp 6319 89
imp 6320 89
imp 6318 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6302 6335
imp 6336 89
imp 6317 6337
imp 6338 89
* 1254 446
s 6340
= 7 6341
imp 6342 89
all 6343
imp 6344 89
* 1 6341
+ 6346 5
= 1127 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6345 6352
imp 6353 89
imp 6354 2273
imp 6355 89
imp 6356 89
imp 5109 6357
imp 6358 89
imp 6359 89
imp 719 6360
imp 6361 89
imp 6362 89
imp 6339 6363
imp 6364 89
imp 6365 89
imp 6312 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6298 6383
imp 6298 89
imp 6385 884
imp 6386 89
imp 6384 6387
imp 6388 89
imp 2364 5232
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 2392
imp 6389 6398
imp 2271 6399
all 6400
all 6401
all 6402
= 2419 475
imp 6404 89
all 6405
imp 6406 89
= 1360 1378
imp 6408 89
all 6409
imp 6410 89
= 2428 4164
imp 6411 6412
+ 1378 1
= 6414 430
imp 6415 89
all 6416
imp 6417 89
imp 6418 415
imp 6419 89
imp 6413 6420
imp 6421 89
+ 2456 1
= 6423 430
imp 6424 89
all 6425
imp 6426 89
imp 6427 426
= 2446 4438
v n33
= 169 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 470
all 6435
all 6436
s 5693
* 6438 5
s 6439
= 474 6440
imp 6441 89
all 6442
imp 6443 89
* 1 6440
+ 6445 240
= 17 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6444 6451
imp 6452 89
imp 6453 89
imp 6437 6454
imp 6455 89
imp 6456 89
imp 445 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 2510
imp 6466 89
imp 6467 89
imp 6429 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6411 6482
imp 6483 89
imp 6428 6484
imp 6485 89
* 5 4438
s 6487
+ 6488 1
= 6489 456
imp 6490 89
all 6491
imp 6492 89
+ 461 6487
= 127 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6493 6499
imp 6500 89
imp 307 6501
imp 723 6502
all 6503
all 6504
imp 6505 760
imp 6506 89
imp 6507 89
imp 445 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
* 1369 4156
s 6517
= 7 6518
imp 6519 89
all 6520
imp 6521 89
* 1 6518
+ 6523 5
= 2448 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6522 6529
imp 6530 89
imp 6531 792
imp 6532 89
imp 6533 89
imp 6516 6534
imp 6535 89
imp 6536 89
imp 719 6537
imp 6538 89
imp 6539 89
imp 6486 6540
imp 6541 89
imp 6542 89
imp 6422 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6407 6560
imp 6407 89
imp 6562 191
imp 6563 89
imp 6561 6564
imp 6565 89
imp 6566 846
imp 6567 89
imp 6568 89
imp 336 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 2417 6577
all 6578
imp 6579 89
imp 2413 6580
imp 6581 89
imp 6582 89
imp 371 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 985 5443
all 6592
all 6593
imp 6594 1021
imp 6595 89
imp 6596 89
imp 445 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 1034
imp 6606 89
imp 6607 89
imp 2028 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 846
imp 6617 89
imp 6618 89
imp 336 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 2417 6627
all 6628
imp 6629 89
imp 2648 6630
imp 6631 89
imp 6632 89
imp 371 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 2717
imp 6591 6642
all 6643
all 6644
imp 6403 6645
all 6646
all 6647
all 6648
all 6649
= 1096 430
imp 6651 89
all 6652
imp 6653 89
= 1101 446
imp 6655 89
all 6656
imp 6657 89
= 1106 1135
imp 6658 6659
= 5327 407
imp 6661 89
all 6662
imp 6663 89
imp 6664 415
imp 6665 89
imp 6660 6666
imp 6667 89
= 5336 407
imp 6669 89
all 6670
imp 6671 89
imp 6672 426
= 1125 1378
imp 5379 1202
imp 6675 89
imp 6676 89
imp 6674 6677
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
imp 6658 6691
imp 6692 89
imp 6673 6693
imp 6694 89
* 1254 1127
s 6696
= 7 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 5
= 4164 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
imp 6710 2273
imp 6711 89
imp 6712 89
imp 1253 6713
imp 6714 89
imp 6715 89
imp 719 6716
imp 6717 89
imp 6718 89
imp 6695 6719
imp 6720 89
imp 6721 89
imp 6668 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6654 6739
imp 6654 89
imp 6741 884
imp 6742 89
imp 6740 6743
imp 6744 89
imp 6745 2393
imp 2271 6746
all 6747
all 6748
all 6749
= 2419 1135
imp 6751 89
all 6752
imp 6753 89
= 1360 4156
imp 6755 89
all 6756
imp 6757 89
= 2428 1378
imp 6758 6759
+ 4156 1
= 6761 430
imp 6762 89
all 6763
imp 6764 89
imp 6765 415
imp 6766 89
imp 6760 6767
imp 6768 89
+ 4446 1
= 6770 430
imp 6771 89
all 6772
imp 6773 89
imp 6774 426
= 2446 4996
v n34
= 169 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 470
all 6782
all 6783
s 6048
* 6785 5
s 6786
= 474 6787
imp 6788 89
all 6789
imp 6790 89
* 1 6787
+ 6792 240
= 17 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6791 6798
imp 6799 89
imp 6800 89
imp 6784 6801
imp 6802 89
imp 6803 89
imp 445 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 2510
imp 6813 89
imp 6814 89
imp 6776 6815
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
imp 6758 6829
imp 6830 89
imp 6775 6831
imp 6832 89
* 1369 2448
s 6834
= 7 6835
imp 6836 89
all 6837
imp 6838 89
* 1 6835
+ 6840 5
= 4438 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6839 6846
imp 6847 89
imp 6848 792
imp 6849 89
imp 6850 89
imp 2561 6851
imp 6852 89
imp 6853 89
imp 719 6854
imp 6855 89
imp 6856 89
imp 6833 6857
imp 6858 89
imp 6859 89
imp 6769 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6754 6877
imp 6754 89
imp 6879 191
imp 6880 89
imp 6878 6881
imp 6882 89
imp 6883 846
imp 6884 89
imp 6885 89
imp 336 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 2417 6894
all 6895
imp 6896 89
imp 2413 6897
imp 6898 89
imp 6899 89
imp 371 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 2718
all 6909
all 6910
imp 6750 6911
all 6912
all 6913
all 6914
all 6915
all 6916
* 1254 4164
s 6918
= 7 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 5
= 1378 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
imp 6932 2273
imp 6933 89
imp 6934 89
imp 1253 6935
imp 6936 89
imp 6937 89
imp 719 6938
imp 6939 89
imp 6940 89
imp 1223 6941
imp 6942 89
imp 6943 89
imp 1117 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 1100 6961
imp 6962 2305
imp 6963 89
imp 6964 2393
imp 2271 6965
all 6966
all 6967
all 6968
* 1369 4438
s 6970
= 7 6971
imp 6972 89
all 6973
imp 6974 89
* 1 6971
+ 6976 5
= 4996 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6975 6982
imp 6983 89
imp 6984 792
imp 6985 89
imp 6986 89
imp 2561 6987
imp 6988 89
imp 6989 89
imp 719 6990
imp 6991 89
imp 6992 89
imp 2531 6993
imp 6994 89
imp 6995 89
imp 2439 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 2423 7013
imp 7014 2609
imp 7015 89
imp 7016 846
imp 7017 89
imp 7018 89
imp 336 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 2417 7027
all 7028
imp 7029 89
imp 2413 7030
imp 7031 89
imp 7032 89
imp 371 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 2718
all 7042
all 7043
imp 6969 7044
all 7045
all 7046
all 7047
all 7048
all 7049
all 7050
= 4156 1262
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 1260 7056
imp 7057 89
imp 7058 2273
imp 7059 89
imp 7060 89
imp 1253 7061
imp 7062 89
imp 7063 89
imp 719 7064
imp 7065 89
imp 7066 89
imp 1223 7067
imp 7068 89
imp 7069 89
imp 1117 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 1100 7087
imp 7088 2305
imp 7089 89
imp 7090 2393
imp 2271 7091
all 7092
all 7093
all 7094
= 5344 2569
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 2567 7100
imp 7101 89
imp 7102 792
imp 7103 89
imp 7104 89
imp 2561 7105
imp 7106 89
imp 7107 89
imp 719 7108
imp 7109 89
imp 7110 89
imp 2531 7111
imp 7112 89
imp 7113 89
imp 2439 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 2423 7131
imp 7132 2609
imp 7133 89
imp 7134 846
imp 7135 89
imp 7136 89
imp 336 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 2417 7145
all 7146
imp 7147 89
imp 2413 7148
imp 7149 89
imp 7150 89
imp 371 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 2718
all 7160
all 7161
imp 7095 7162
all 7163
all 7164
all 7165
all 7166
all 7167
all 7168
all 7169
hyp
spec 2730 393 7171
spec 7170 540 7172
spec 7051 389 7173
spec 6917 548 7174
spec 6650 240 7175
spec 6294 127 7176
spec 5969 112 7177
spec 5622 17 7178
spec 5270 127 7179
+ 549 1
* 2308 398
s 7182
= 7181 7183
imp 7184 89
all 7185
imp 7186 89
* 1 7183
+ 7188 548
= 407 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
= 1841 393
imp 7197 89
all 7198
imp 7199 89
= 548 0
imp 7200 7201
= 1675 405
imp 7203 89
all 7204
imp 7205 89
= 1680 400
* 59 743
= 7208 17
imp 7209 89
imp 576 7210
imp 7211 89
imp 7212 89
imp 1715 7213
imp 7214 89
imp 7215 89
imp 1885 7216
imp 7217 89
imp 7218 89
imp 7207 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7206 7233
imp 7234 89
imp 7202 7235
imp 7236 89
+ 540 389
= 7238 743
imp 7206 7239
+ 405 1
= 7241 393
imp 7242 89
all 7243
imp 7244 89
= 389 0
imp 7245 7246
imp 7247 89
imp 7240 7248
imp 7249 89
+ 393 540
= 7251 405
imp 1578 7252
= 540 0
imp 1585 7254
imp 7255 89
imp 7253 7256
imp 7257 89
= 239 393
imp 7259 89
all 7260
imp 7261 89
imp 1594 7246
* 59 405
= 7264 17
imp 7265 89
imp 576 7266
imp 7267 89
imp 7268 89
imp 1645 7269
imp 7270 89
imp 7271 89
imp 1621 7272
imp 7273 89
imp 7274 89
imp 1597 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 1578 7289
imp 7290 89
imp 7263 7291
imp 7292 89
= 3314 1771
imp 7294 89
all 7295
imp 7296 89
+ 1776 389
= 400 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7297 7303
imp 7304 89
+ 743 127
s 7306
+ 7307 1
= 7308 398
imp 7309 89
all 7310
imp 7311 89
imp 623 1477
all 7313
all 7314
imp 7315 940
imp 7316 89
imp 7317 89
imp 445 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
= 389 790
imp 7327 89
imp 1506 7328
imp 7329 89
imp 7330 89
imp 7326 7331
imp 7332 89
imp 7333 89
imp 1739 7334
imp 7335 89
imp 7336 89
imp 1461 7337
imp 7338 89
imp 7339 89
imp 1368 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7312 7357
imp 7312 89
imp 7359 611
imp 7360 89
imp 7358 7361
imp 7362 89
= 1841 548
imp 7364 89
all 7365
imp 7366 89
imp 7367 884
= 2102 405
imp 7369 89
all 7370
imp 7371 89
= 2107 400
imp 1885 2169
imp 7374 89
imp 7375 89
imp 7373 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7372 7390
imp 7391 89
imp 7368 7392
imp 7393 89
imp 2194 739
all 7395
all 7396
imp 7397 2229
imp 7398 89
imp 7399 89
imp 445 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 1034
imp 7409 89
imp 7410 89
imp 7394 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
= 17 4957
imp 7419 7420
imp 7363 7421
imp 7305 7422
imp 7293 7423
imp 7262 7424
imp 7258 7425
imp 7252 7426
+ 743 393
= 7428 398
= 7241 407
imp 7430 89
all 7431
imp 7432 89
imp 7433 7429
= 1101 405
imp 7435 89
all 7436
imp 7437 89
= 393 0
imp 7438 7439
imp 7440 89
imp 7434 7441
imp 7442 89
= 1973 405
imp 7444 89
all 7445
imp 7446 89
imp 7447 7254
= 4965 655
= 239 1860
imp 7450 89
all 7451
imp 7452 89
+ 1865 127
= 17 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7453 7459
imp 7460 89
imp 7461 89
imp 1858 7462
imp 7463 89
imp 7464 89
imp 445 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
* 59 398
= 7474 17
imp 7475 89
imp 576 7476
imp 7477 89
imp 7478 89
imp 7473 7479
imp 7480 89
imp 7481 89
imp 2007 7482
imp 7483 89
imp 7484 89
imp 7449 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7433 7499
imp 7500 89
imp 7448 7501
imp 7502 89
* 627 400
s 7504
= 2096 7505
imp 7506 89
all 7507
imp 7508 89
* 1 7505
+ 7510 540
= 428 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 7509 7516
imp 7517 89
+ 405 240
s 7519
+ 7520 1
= 7521 407
imp 7522 89
all 7523
imp 7524 89
imp 2136 4267
all 7526
all 7527
imp 7528 2155
imp 7529 89
imp 7530 89
imp 445 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 5273
imp 7540 89
imp 7541 89
imp 3886 7542
imp 7543 89
imp 7544 89
imp 4251 7545
imp 7546 89
imp 7547 89
imp 4147 7548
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
imp 7562 89
all 7563
imp 7564 89
imp 7525 7565
imp 7525 89
imp 7567 884
imp 7568 89
imp 7566 7569
imp 7570 89
= 1590 389
imp 7572 89
all 7573
imp 7574 89
imp 7575 884
= 3758 398
imp 7577 89
all 7578
imp 7579 89
= 1346 428
imp 1621 3948
imp 7582 89
imp 7583 89
imp 7581 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7580 7598
imp 7599 89
imp 7576 7600
imp 7601 89
imp 3394 1239
all 7603
all 7604
imp 7605 3985
imp 7606 89
imp 7607 89
imp 445 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 1034
imp 7617 89
imp 7618 89
imp 7602 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
* 540 389
* 7628 1
= 5 7629
imp 7627 7630
imp 7571 7631
imp 7518 7632
imp 7503 7633
imp 3856 7634
imp 7443 7635
imp 7429 7636
all 7637
+ 405 743
= 7639 407
imp 404 7640
= 743 0
imp 414 7642
imp 7643 89
imp 7641 7644
imp 7645 89
= 7181 405
imp 7647 89
all 7648
imp 7649 89
imp 425 7439
* 59 407
= 7652 17
imp 7653 89
imp 576 7654
imp 7655 89
imp 7656 89
imp 539 7657
imp 7658 89
imp 7659 89
imp 503 7660
imp 7661 89
imp 7662 89
imp 431 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 404 7677
imp 7678 89
imp 7651 7679
imp 7680 89
= 372 774
imp 7682 89
all 7683
imp 7684 89
+ 779 112
= 655 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7685 7691
imp 7692 89
+ 398 548
s 7694
+ 7695 1
= 7696 400
imp 7697 89
all 7698
imp 7699 89
= 474 405
imp 7701 89
all 7702
imp 7703 89
imp 7704 611
= 7241 240
imp 7706 89
all 7707
imp 7708 89
= 4965 540
imp 7473 695
imp 7711 89
imp 7712 89
imp 654 7713
imp 7714 89
imp 7715 89
imp 7710 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7709 7730
imp 7731 89
imp 7705 7732
imp 7733 89
imp 3328 2547
all 7735
all 7736
imp 7737 3795
imp 7738 89
imp 7739 89
imp 445 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 5625
imp 7749 89
imp 7750 89
imp 7734 7751
imp 7752 89
imp 7753 89
imp 2531 7754
imp 7755 89
imp 7756 89
imp 2439 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7700 7774
imp 7700 89
imp 7776 884
imp 7777 89
imp 7775 7778
imp 7779 89
= 1973 540
imp 7781 89
all 7782
imp 7783 89
imp 7784 884
= 613 407
imp 7786 89
all 7787
imp 7788 89
= 618 655
imp 689 957
imp 7791 89
imp 7792 89
imp 2007 7793
imp 7794 89
imp 7795 89
imp 7790 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7789 7810
imp 7811 89
imp 7785 7812
imp 7813 89
= 372 746
imp 7815 89
all 7816
imp 7817 89
+ 751 112
= 17 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7818 7824
imp 7825 89
imp 7826 89
imp 4818 7827
imp 7828 89
imp 7829 89
imp 445 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 1034
imp 7839 89
imp 7840 89
imp 7814 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
* 393 17
* 7850 1
= 5 7851
imp 7849 7852
imp 7780 7853
imp 7693 7854
imp 7681 7855
imp 7650 7856
imp 7646 7857
imp 7640 7858
all 7859
all 7860
+ 398 405
= 7862 400
imp 1105 7863
= 405 0
imp 1113 7865
imp 7866 89
imp 7864 7867
imp 7868 89
= 3314 398
imp 7870 89
all 7871
imp 7872 89
= 372 1256
imp 7874 89
all 7875
imp 7876 89
+ 1261 112
= 430 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 7877 7883
imp 7884 89
+ 407 389
s 7886
+ 7887 1
= 7888 428
imp 7889 89
all 7890
imp 7891 89
= 474 398
imp 7893 89
all 7894
imp 7895 89
imp 7896 611
= 399 240
imp 7898 89
all 7899
imp 7900 89
= 429 540
imp 539 695
imp 7903 89
imp 7904 89
imp 654 7905
imp 7906 89
imp 7907 89
imp 7902 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7901 7922
imp 7923 89
imp 7897 7924
imp 7925 89
imp 659 4537
all 7927
all 7928
imp 7929 678
imp 7930 89
imp 7931 89
imp 445 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 5972
imp 7941 89
imp 7942 89
imp 7926 7943
imp 7944 89
imp 7945 89
imp 4521 7946
imp 7947 89
imp 7948 89
imp 4429 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7892 7966
imp 7892 89
imp 7968 884
imp 7969 89
imp 7967 7970
imp 7971 89
= 421 393
imp 7973 89
all 7974
imp 7975 89
imp 7976 884
= 1675 400
imp 7978 89
all 7979
imp 7980 89
= 1680 430
imp 1715 957
imp 7983 89
imp 7984 89
imp 503 7985
imp 7986 89
imp 7987 89
imp 7982 7988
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
imp 7981 8002
imp 8003 89
imp 7977 8004
imp 8005 89
= 372 629
imp 8007 89
all 8008
imp 8009 89
+ 634 112
= 17 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8010 8016
imp 8017 89
imp 8018 89
imp 7315 8019
imp 8020 89
imp 8021 89
imp 445 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 1034
imp 8031 89
imp 8032 89
imp 8006 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 4009
imp 7972 8042
imp 7885 8043
imp 1223 8044
imp 7873 8045
imp 7869 8046
imp 7863 8047
all 8048
all 8049
all 8050
+ 407 398
= 8052 428
imp 4724 8053
= 398 0
imp 4731 8055
imp 8056 89
imp 8054 8057
imp 8058 89
= 474 407
imp 8060 89
all 8061
imp 8062 89
= 372 4831
imp 8064 89
all 8065
imp 8066 89
+ 4836 112
= 511 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8067 8073
imp 8074 89
+ 400 240
s 8076
+ 8077 1
= 8078 655
imp 8079 89
all 8080
imp 8081 89
imp 2136 5095
all 8083
all 8084
imp 8085 2155
imp 8086 89
imp 8087 89
imp 445 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 5124 2273
imp 8097 89
imp 8098 89
imp 8096 8099
imp 8100 89
imp 8101 89
imp 3886 8102
imp 8103 89
imp 8104 89
imp 5079 8105
imp 8106 89
imp 8107 89
imp 4987 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8082 8125
imp 8082 89
imp 8127 884
imp 8128 89
imp 8126 8129
imp 8130 89
= 1119 389
imp 8132 89
all 8133
imp 8134 89
imp 8135 884
= 3758 428
imp 8137 89
all 8138
imp 8139 89
= 1346 511
imp 1163 3948
imp 8142 89
imp 8143 89
imp 8141 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8140 8158
imp 8159 89
imp 8136 8160
imp 8161 89
imp 3394 4267
all 8163
all 8164
imp 8165 3985
imp 8166 89
imp 8167 89
imp 445 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 1034
imp 8177 89
imp 8178 89
imp 8162 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 4009
imp 8131 8188
imp 8075 8189
imp 4815 8190
imp 8063 8191
imp 8059 8192
imp 8053 8193
all 8194
all 8195
all 8196
all 8197
= 8076 655
imp 1356 8199
imp 1364 3768
imp 8201 89
imp 8200 8202
imp 8203 89
= 372 1493
imp 8205 89
all 8206
imp 8207 89
+ 1498 112
= 1171 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8208 8214
imp 8215 89
+ 428 240
s 8217
+ 8218 1
= 8219 430
imp 8220 89
all 8221
imp 8222 89
imp 2136 5443
all 8224
all 8225
imp 8226 2155
imp 8227 89
imp 8228 89
imp 445 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 5472 2273
imp 8238 89
imp 8239 89
imp 8237 8240
imp 8241 89
imp 8242 89
imp 3886 8243
imp 8244 89
imp 8245 89
imp 5427 8246
imp 8247 89
imp 8248 89
imp 5335 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8223 8266
imp 8223 89
imp 8268 884
imp 8269 89
imp 8267 8270
imp 8271 89
imp 3394 2547
all 8273
all 8274
imp 8275 3985
imp 8276 89
imp 8277 89
imp 445 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 8286 1034
imp 8287 89
imp 8288 89
imp 3969 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 4009
imp 8272 8298
imp 8216 8299
imp 1461 8300
imp 3776 8301
imp 8204 8302
imp 8199 8303
all 8304
all 8305
all 8306
all 8307
all 8308
= 3756 430
= 3758 511
imp 8311 89
all 8312
imp 8313 89
imp 8314 8310
= 4139 389
imp 8316 89
all 8317
imp 8318 89
imp 8319 3768
imp 8320 89
imp 8315 8321
imp 8322 89
= 4148 389
imp 8324 89
all 8325
imp 8326 89
imp 8327 426
= 1346 1135
imp 4192 3809
imp 8330 89
imp 8331 89
imp 8329 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8314 8346
imp 8347 89
imp 8328 8348
imp 8349 89
* 1005 1171
s 8351
= 372 8352
imp 8353 89
all 8354
imp 8355 89
* 1 8352
+ 8357 112
= 475 8358
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
imp 8356 8363
imp 8364 89
= 3848 511
imp 8366 89
all 8367
imp 8368 89
= 399 1127
imp 8370 89
all 8371
imp 8372 89
= 406 446
imp 8373 8374
= 5676 398
imp 8376 89
all 8377
imp 8378 89
imp 8379 415
imp 8380 89
imp 8375 8381
imp 8382 89
= 5685 398
imp 8384 89
all 8385
imp 8386 89
imp 8387 426
= 429 4156
imp 5728 585
imp 8390 89
imp 8391 89
imp 8389 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8373 8406
imp 8407 89
imp 8388 8408
imp 8409 89
imp 2136 5792
all 8411
all 8412
imp 8413 2155
imp 8414 89
imp 8415 89
imp 445 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
* 772 4164
s 8425
= 7 8426
imp 8427 89
all 8428
imp 8429 89
* 1 8426
+ 8431 5
= 1378 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 8430 8437
imp 8438 89
imp 8439 2273
imp 8440 89
imp 8441 89
imp 8424 8442
imp 8443 89
imp 8444 89
imp 3886 8445
imp 8446 89
imp 8447 89
imp 8410 8448
imp 8449 89
imp 8450 89
imp 8383 8451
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
imp 8369 8468
imp 8369 89
imp 8470 884
imp 8471 89
imp 8469 8472
imp 8473 89
imp 3394 4537
all 8475
all 8476
imp 8477 3985
imp 8478 89
imp 8479 89
imp 445 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 1034
imp 8489 89
imp 8490 89
imp 3969 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 4009
imp 8474 8500
imp 8365 8501
imp 8350 8502
imp 3776 8503
imp 8323 8504
imp 8310 8505
all 8506
all 8507
all 8508
all 8509
all 8510
all 8511
= 3756 511
= 3758 1171
imp 8514 89
all 8515
imp 8516 89
imp 8517 8513
= 2431 389
imp 8519 89
all 8520
imp 8521 89
imp 8522 3768
imp 8523 89
imp 8518 8524
imp 8525 89
= 2440 389
imp 8527 89
all 8528
imp 8529 89
imp 8530 426
= 1346 446
imp 2483 3809
imp 8533 89
imp 8534 89
imp 8532 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8517 8549
imp 8550 89
imp 8531 8551
imp 8552 89
* 1005 475
s 8554
= 372 8555
imp 8556 89
all 8557
imp 8558 89
* 1 8555
+ 8560 112
= 1135 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8559 8566
imp 8567 89
= 3848 1171
imp 8569 89
all 8570
imp 8571 89
= 399 4164
imp 8573 89
all 8574
imp 8575 89
= 406 1127
imp 8576 8577
= 6031 398
imp 8579 89
all 8580
imp 8581 89
imp 8582 415
imp 8583 89
imp 8578 8584
imp 8585 89
= 6040 398
imp 8587 89
all 8588
imp 8589 89
imp 8590 426
= 429 2448
imp 6083 585
imp 8593 89
imp 8594 89
imp 8592 8595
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
imp 8606 89
all 8607
imp 8608 89
imp 8576 8609
imp 8610 89
imp 8591 8611
imp 8612 89
* 772 1378
s 8614
= 7 8615
imp 8616 89
all 8617
imp 8618 89
* 1 8615
+ 8620 5
= 4156 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8619 8626
imp 8627 89
imp 8628 2273
imp 8629 89
imp 8630 89
imp 3900 8631
imp 8632 89
imp 8633 89
imp 3886 8634
imp 8635 89
imp 8636 89
imp 8613 8637
imp 8638 89
imp 8639 89
imp 8586 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8572 8657
imp 8572 89
imp 8659 884
imp 8660 89
imp 8658 8661
imp 8662 89
imp 8663 4010
imp 8568 8664
imp 8553 8665
imp 3776 8666
imp 8526 8667
imp 8513 8668
all 8669
all 8670
all 8671
all 8672
all 8673
all 8674
all 8675
* 1005 1135
s 8677
= 372 8678
imp 8679 89
all 8680
imp 8681 89
* 1 8678
+ 8683 112
= 446 8684
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 8682 8689
imp 8690 89
* 772 4156
s 8692
= 7 8693
imp 8694 89
all 8695
imp 8696 89
* 1 8693
+ 8698 5
= 2448 8699
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
imp 8697 8704
imp 8705 89
imp 8706 2273
imp 8707 89
imp 8708 89
imp 3900 8709
imp 8710 89
imp 8711 89
imp 3886 8712
imp 8713 89
imp 8714 89
imp 606 8715
imp 8716 89
imp 8717 89
imp 419 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 3852 8735
imp 8736 3933
imp 8737 89
imp 8738 4010
imp 8691 8739
imp 3830 8740
imp 3776 8741
imp 3772 8742
imp 3757 8743
all 8744
all 8745
all 8746
all 8747
all 8748
all 8749
all 8750
all 8751
= 1127 3838
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 3836 8757
imp 8758 89
= 4438 780
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 778 8764
imp 8765 89
imp 8766 2273
imp 8767 89
imp 8768 89
imp 3900 8769
imp 8770 89
imp 8771 89
imp 3886 8772
imp 8773 89
imp 8774 89
imp 606 8775
imp 8776 89
imp 8777 89
imp 419 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 3852 8795
imp 8796 3933
imp 8797 89
imp 8798 4010
imp 8759 8799
imp 3830 8800
imp 3776 8801
imp 3772 8802
imp 3757 8803
all 8804
all 8805
all 8806
all 8807
all 8808
all 8809
all 8810
all 8811
all 8812
spec 4026 398 7171
spec 8813 405 8814
spec 8752 743 8815
spec 8676 393 8816
spec 8512 540 8817
spec 8309 389 8818
spec 8198 17 8819
spec 8051 548 8820
spec 7861 240 8821
spec 7638 5 8822
spec 7427 1 8823
mp 7239 8824 7171
mp 7250 8825 7171
mp 4714 8826 7171
mp 7237 8827 7171
mp 7196 8828 7171
mp 4879 8829 7171
mp 4887 8830 7171
intro 8831
intro 8832
intro 8833
gen 8834
gen 8835
gen 8836
mp 4896 7180 8837
spec 4710 5 8838
spec 4403 1 8839
mp 4356 8840 7171
mp 4112 8841 7171
intro 8842
intro 8843
intro 8844
intro 8845
intro 8846
intro 8847
gen 8848
gen 8849
gen 8850
gen 8851
gen 8852
gen 8853
gen 8854
gen 8855
gen 8856
gen 8857
intro 8858
mp 3930 7171 7171
intro 8860
intro 8861
mp 3934 7171 8862
intro 8863
dne 8864
+ 127 548
+ 548 127
= 1 3846
+ 1 389
= 3758 8869
spec 15 548 7171
spec 8870 127 8871
refl 8867
law 8873
subst 8868 8867 8866 8872 8874
+ 548 540
s 8876
+ 8877 1
= 8878 5
imp 8879 89
all 8880
imp 8881 89
+ 240 548
+ 548 389
= 8884 1
+ 389 548
= 1 8886
spec 8870 240 8871
refl 3756
law 8889
subst 8887 3756 8883 8888 8890
subst 8885 3756 540 7171 8891
= 3758 389
imp 8893 89
all 8894
imp 8895 89
= 7181 389
imp 8897 89
all 8898
imp 8899 89
= 613 5
imp 8901 89
all 8902
imp 8903 89
+ 389 5
= 8878 8905
imp 8906 89
all 8907
imp 8908 89
imp 8904 8909
imp 8900 8910
= 3314 540
imp 8912 89
all 8913
imp 8914 89
+ 389 17
s 8916
+ 8917 1
+ 540 5
= 8918 8919
imp 8920 89
all 8921
imp 8922 89
imp 108 8923
imp 8915 8924
all 8925
= 2096 112
imp 8927 89
all 8928
imp 8929 89
+ 540 17
s 8931
+ 8932 1
= 8933 135
imp 8934 89
all 8935
imp 8936 89
imp 108 8937
imp 8930 8938
all 8939
all 8940
spec 2746 127 7171
spec 8941 240 8942
spec 8926 548 8943
spec 8911 548 8944
mp 3776 8945 7171
spec 92 548 7171
mp 8896 8946 8947
subst 8882 8883 540 8892 8948
subst 4407 8866 8867 8875 8949
mp 3852 8865 8950
* 2715 5
= 17 8952
* 2390 17
= 112 8954
* 4888 112
= 127 8956
* 4956 127
= 240 8958
* 7628 240
= 548 8960
= 1973 398
imp 8962 89
all 8963
imp 8964 89
imp 8965 884
= 399 407
imp 8967 89
all 8968
imp 8969 89
= 429 655
imp 539 957
imp 8972 89
imp 8973 89
imp 2007 8974
imp 8975 89
imp 8976 89
imp 8971 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8970 8991
imp 8992 89
imp 8966 8993
imp 8994 89
imp 659 2664
all 8996
all 8997
= 372 664
imp 8999 89
all 9000
imp 9001 89
+ 669 112
= 17 9003
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 9002 9008
imp 9009 89
imp 9010 89
imp 8998 9011
imp 9012 89
imp 9013 89
imp 445 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
= 389 59
imp 9023 89
imp 9022 9024
imp 9025 89
imp 9026 89
imp 8995 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
* 393 540
* 9035 548
= 389 9036
* 743 393
* 9038 389
= 540 9039
= 393 1
* 2390 112
* 9042 17
* 4888 127
* 9044 112
= 9045 1
* 743 5
* 9047 1
* 9048 393
* 405 17
* 9050 5
* 9051 743
= 9052 1
* 9038 59
* 405 743
* 9055 1
* 9055 540
= 9056 9057
= 1 69
= 1 540
refl 389
law 9061
subst 9060 389 59 7171 9062
refl 59
law 9064
subst 9059 59 389 9063 9065
refl 9039
law 9067
subst 9058 389 59 9066 9068
* 393 743
* 5 9070
* 1 9071
* 9055 69
= 1 9073
= 9073 1
* 9070 64
* 743 405
* 5 17
* 9077 9078
= 9079 1
* 5 743
* 1 9081
* 393 9082
* 17 405
* 5 9084
* 743 9085
= 9086 1
* 393 9081
* 1 9088
* 743 9084
* 5 9090
= 9091 59
= 9090 1
* 5 393
* 9094 743
* 17 743
* 9096 1
* 743 1
* 17 9098
= 9097 9099
* 148 1
* 112 59
= 9101 9102
all 9103
spec 86 5 7171
spec 9104 393 9105
spec 9100 743 9106
* 393 5
* 9108 743
* 743 17
* 9110 405
* 1 405
= 9111 9112
* 1 743
= 9098 9114
spec 66 393 7171
spec 9115 5 9116
refl 9109
law 9118
subst 9113 9108 9094 9117 9119
= 1 9111
* 9110 1
* 743 70
= 9122 9123
* 405 5
* 9125 1
* 405 59
= 9126 9127
all 9128
spec 86 393 7171
spec 9129 5 9130
spec 9124 743 9131
subst 9121 9109 9088 9132 9119
subst 9093 9109 9095 9120 9133
subst 9093 9095 9071 9107 9134
refl 9089
law 9136
subst 9092 9088 9071 9135 9137
* 1 393
* 9139 9081
* 9081 1
* 5 9098
= 9141 9142
spec 86 1 7171
spec 85 393 9144
spec 9143 9081 9145
* 393 1
* 9147 9081
* 9047 9084
* 1 9084
= 9149 9150
spec 9115 1 9116
refl 9148
law 9153
subst 9151 9147 9139 9152 9154
= 1 9149
* 743 59
= 9048 9157
spec 9129 1 9130
spec 9158 9081 9159
subst 9156 9148 9083 9160 9154
subst 9087 9148 9140 9155 9161
subst 9087 9140 9089 9146 9162
subst 9087 9089 9072 9138 9163
* 743 64
* 393 9165
* 405 9078
* 743 9167
= 9168 9098
= 9167 1
* 1 9047
* 5 9050
= 9172 59
* 405 1
= 9174 9112
spec 66 743 7171
spec 9175 5 9176
refl 9171
law 9178
subst 9173 9047 9081 9177 9179
* 9114 5
* 2195 1
* 5 9174
= 9182 9183
spec 85 743 9144
spec 9184 5 9185
* 9098 5
* 9125 17
* 1 17
= 9188 9189
spec 9175 1 9176
refl 9187
law 9192
subst 9190 9098 9114 9191 9193
= 1 9188
* 398 5
* 9196 1
* 398 59
= 9197 9198
all 9199
spec 86 743 7171
spec 9200 1 9201
spec 9128 5 9202
subst 9195 9187 9165 9203 9193
subst 9170 9187 9181 9194 9204
subst 9170 9181 9171 9186 9205
subst 9170 9171 9082 9180 9206
refl 9166
law 9208
subst 9169 9165 9082 9207 9209
* 9077 1
* 743 9174
= 9211 9212
spec 9129 743 9130
spec 9213 64 9214
subst 9080 9166 9083 9210 9215
subst 9080 9083 9072 9164 9216
* 9070 59
* 9077 69
= 9219 9211
= 70 9189
spec 66 5 7171
spec 9221 1 9222
refl 9218
law 9224
subst 9220 59 64 9223 9225
* 1 69
= 9073 9227
spec 9175 393 9176
refl 9054
law 9230
subst 9228 9038 9070 9229 9231
subst 9075 9218 9076 9226 9232
subst 9075 9076 9072 9217 9233
subst 9074 9054 9072 9234 9231
* 9082 393
* 9085 743
= 9237 1
* 9081 393
* 1 9239
* 9084 743
* 5 9241
= 9242 59
= 9241 1
* 5 9038
* 17 9055
= 9246 70
refl 9245
law 9248
subst 9247 9038 9070 9229 9249
* 9084 1
* 17 9174
= 9251 9252
spec 9104 743 9105
spec 9253 393 9254
subst 9244 9245 9071 9250 9255
refl 9240
law 9257
subst 9243 9239 9071 9256 9258
* 9085 1
* 5 9251
= 9260 9261
spec 85 9081 9144
spec 9262 393 9263
subst 9238 9240 9072 9259 9264
= 9052 9114
= 9051 1
* 9084 5
= 9268 1
* 5 9114
* 17 2195
= 9271 1
* 64 743
* 9078 1
* 5 70
= 9274 9275
spec 85 5 9144
spec 9276 743 9277
* 69 405
= 9279 9112
refl 7208
law 9281
subst 9280 59 64 9223 9282
= 1 9279
spec 9104 1 9105
spec 84 743 9285
subst 9284 7208 9270 9286 9282
subst 9272 7208 9273 9283 9287
subst 9272 9273 9082 9278 9288
* 17 9125
= 9290 70
refl 9142
law 9292
subst 9291 9098 9114 9191 9293
spec 9253 1 9254
subst 9269 9142 9270 9294 9295
subst 9269 9270 9082 9289 9296
= 9051 64
refl 9048
law 9299
subst 9298 9047 9081 9177 9300
subst 9267 9141 9082 9297 9301
refl 9049
law 9303
subst 9266 9048 9082 9302 9304
subst 9053 9236 9072 9265 9305
subst 9053 9072 9054 9235 9306
subst 9053 9054 9039 9069 9307
* 1 240
* 9309 127
* 9310 112
= 9311 9052
= 1 548
imp 4740 7642
* 59 400
= 9315 17
imp 9316 89
imp 576 9317
imp 9318 89
imp 9319 89
imp 4791 9320
imp 9321 89
imp 9322 89
imp 4767 9323
imp 9324 89
imp 9325 89
imp 4743 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 4724 9340
imp 9341 89
imp 9314 9342
imp 9343 89
imp 4740 3768
* 59 393
= 9346 17
imp 9347 89
imp 576 9348
imp 9349 89
imp 9350 89
imp 4791 9351
imp 9352 89
imp 9353 89
imp 4767 9354
imp 9355 89
imp 9356 89
imp 4743 9357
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
imp 4724 9371
imp 9372 89
imp 9345 9373
imp 9374 89
imp 1374 7201
imp 1437 7213
imp 9377 89
imp 9378 89
imp 1413 9379
imp 9380 89
imp 9381 89
imp 1377 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 1356 9396
imp 9397 89
imp 9376 9398
imp 9399 89
imp 1374 191
imp 1437 3474
imp 9402 89
imp 9403 89
imp 1413 9404
imp 9405 89
imp 9406 89
imp 1377 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 1356 9421
imp 9422 89
imp 9401 9423
imp 9424 89
= 548 1
imp 9425 9426
imp 9400 9427
imp 4152 884
imp 4227 957
imp 9430 89
imp 9431 89
imp 4192 9432
imp 9433 89
imp 9434 89
imp 4155 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 4135 9449
imp 9450 89
imp 9429 9451
imp 9452 89
imp 4152 191
imp 4227 3474
imp 9455 89
imp 9456 89
imp 4192 9457
imp 9458 89
imp 9459 89
imp 4155 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 4135 9474
imp 9475 89
imp 9454 9476
imp 9477 89
imp 9478 104
imp 9453 9479
all 9480
= 2440 112
imp 9482 89
all 9483
imp 9484 89
imp 9485 884
= 113 1171
imp 9487 89
all 9488
imp 9489 89
= 3509 446
imp 2483 3564
imp 9492 89
imp 9493 89
imp 9491 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9490 9508
imp 9509 89
imp 9486 9510
imp 9511 89
imp 9485 191
imp 2483 3589
imp 9514 89
imp 9515 89
imp 9491 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9490 9530
imp 9531 89
imp 9513 9532
imp 9533 89
imp 9534 104
imp 9512 9535
all 9536
all 9537
spec 3615 428 7171
spec 9538 407 9539
spec 9481 240 9540
spec 9428 743 9541
mp 9375 9542 7171
mp 9344 9543 7171
refl 240
law 9545
subst 9313 240 743 9544 9546
* 9174 127
* 9548 112
= 9549 9052
= 1 240
imp 7873 884
= 399 389
imp 9553 89
all 9554
imp 9555 89
= 429 743
imp 3358 8974
imp 9558 89
imp 9559 89
imp 9557 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9556 9574
imp 9575 89
imp 9552 9576
imp 9577 89
imp 7873 415
imp 539 3364
imp 9580 89
imp 9581 89
imp 3358 9582
imp 9583 89
imp 9584 89
imp 9557 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9556 9599
imp 9600 89
imp 9579 9601
imp 9602 89
= 2096 407
imp 9604 89
all 9605
imp 9606 89
imp 9607 3768
= 1101 540
imp 9609 89
all 9610
imp 9611 89
= 1125 405
imp 1199 9351
imp 9614 89
imp 9615 89
imp 2132 9616
imp 9617 89
imp 9618 89
imp 9613 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9612 9633
imp 9634 89
imp 9608 9635
imp 9636 89
imp 9607 191
imp 1199 3474
imp 9639 89
imp 9640 89
imp 2132 9641
imp 9642 89
imp 9643 89
imp 9613 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9612 9658
imp 9659 89
imp 9638 9660
imp 9661 89
= 240 1
imp 9662 9663
imp 9637 9664
= 2309 400
imp 9666 89
all 9667
imp 9668 89
imp 9669 884
= 410 393
imp 9671 89
all 9672
imp 9673 89
= 4742 398
imp 4791 957
imp 9676 89
imp 9677 89
imp 2343 9678
imp 9679 89
imp 9680 89
imp 9675 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9674 9695
imp 9696 89
imp 9670 9697
imp 9698 89
imp 9669 191
imp 4791 3474
imp 9701 89
imp 9702 89
imp 2343 9703
imp 9704 89
imp 9705 89
imp 9675 9706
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
imp 9717 89
all 9718
imp 9719 89
imp 9674 9720
imp 9721 89
imp 9700 9722
imp 9723 89
imp 9724 104
imp 9699 9725
all 9726
= 879 112
imp 9728 89
all 9729
imp 9730 89
imp 9731 884
= 113 743
imp 9733 89
all 9734
imp 9735 89
= 3509 407
imp 927 3564
imp 9738 89
imp 9739 89
imp 9737 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9736 9754
imp 9755 89
imp 9732 9756
imp 9757 89
imp 9731 191
imp 927 3589
imp 9760 89
imp 9761 89
imp 9737 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9736 9776
imp 9777 89
imp 9759 9778
imp 9779 89
imp 9780 104
imp 9758 9781
all 9782
all 9783
spec 3615 548 7171
spec 9784 405 9785
spec 9727 127 9786
spec 9665 5 9787
mp 9603 9788 7171
= 7 407
imp 9790 89
all 9791
imp 9792 89
imp 9793 611
= 1101 5
imp 9795 89
all 9796
imp 9797 89
= 1125 127
imp 985 470
all 9800
all 9801
= 474 1007
imp 9803 89
all 9804
imp 9805 89
+ 1012 240
= 17 9807
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
imp 9806 9812
imp 9813 89
imp 9814 89
imp 9802 9815
imp 9816 89
imp 9817 89
imp 445 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 1199 695
imp 9827 89
imp 9828 89
imp 9826 9829
imp 9830 89
imp 9831 89
imp 9799 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9798 9846
imp 9847 89
imp 9794 9848
imp 9849 89
= 1 389
+ 407 548
= 9852 428
imp 4724 9853
imp 4731 7201
imp 9855 89
imp 9854 9856
imp 9857 89
+ 400 389
= 9859 655
imp 1356 9860
imp 1364 7246
imp 9862 89
imp 9861 9863
imp 9864 89
imp 1356 4721
imp 1364 191
imp 9867 89
imp 9866 9868
imp 9869 89
= 389 1
imp 9870 9871
imp 9865 9872
+ 428 5
= 9874 430
imp 4135 9875
imp 4143 884
imp 9877 89
imp 9876 9878
imp 9879 89
imp 4135 1353
imp 4143 191
imp 9882 89
imp 9881 9883
imp 9884 89
imp 9885 104
imp 9880 9886
all 9887
= 18 511
imp 9490 9889
= 2431 112
imp 9891 89
all 9892
imp 9893 89
imp 9894 884
imp 9895 89
imp 9890 9896
imp 9897 89
= 25 511
imp 9490 9899
imp 9894 191
imp 9901 89
imp 9900 9902
imp 9903 89
imp 9904 104
imp 9898 9905
all 9906
all 9907
spec 3632 428 7171
spec 9908 407 9909
spec 9888 548 9910
spec 9873 398 9911
mp 9858 9912 7171
mp 8059 9913 7171
refl 548
law 9915
subst 9851 548 398 9914 9916
subst 9850 398 548 9917 7171
mp 9578 9789 9918
refl 127
law 9920
subst 9551 127 5 9919 9921
* 9050 1
* 9923 112
= 9924 9052
= 1 127
= 7181 664
imp 9927 89
all 9928
imp 9929 89
+ 669 548
= 17 9931
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 9930 9936
imp 9937 89
imp 9938 89
imp 8998 9939
imp 9940 89
imp 9941 89
imp 445 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 1685 1477
all 9951
all 9952
= 3314 1690
imp 9954 89
all 9955
imp 9956 89
+ 1695 389
= 17 9958
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 9957 9963
imp 9964 89
imp 9965 89
imp 9953 9966
imp 9967 89
imp 9968 89
imp 445 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
= 372 1690
imp 9978 89
all 9979
imp 9980 89
+ 1695 112
= 17 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 9981 9987
imp 9988 89
imp 9989 89
imp 9953 9990
imp 9991 89
imp 9992 89
imp 445 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
= 127 1
imp 10001 10002
imp 9977 10003
imp 896 4267
all 10005
all 10006
imp 10007 1634
imp 10008 89
imp 10009 89
imp 445 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
= 372 902
imp 10019 89
all 10020
imp 10021 89
+ 907 112
= 17 10023
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 10022 10028
imp 10029 89
imp 10030 89
imp 10007 10031
imp 10032 89
imp 10033 89
imp 445 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 104
imp 10018 10043
all 10044
imp 3267 2547
all 10046
all 10047
imp 10048 3297
imp 10049 89
imp 10050 89
imp 445 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10048 3271
imp 10060 89
imp 10061 89
imp 445 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10070 104
imp 10059 10071
all 10072
all 10073
spec 3754 400 7171
spec 10074 405 10075
spec 10045 112 10076
spec 10004 1 10077
mp 9950 10078 7171
mp 9022 10079 7171
refl 112
law 10081
subst 9926 112 1 10080 10082
* 9051 1
= 10084 9052
= 1 112
= 879 4831
imp 10087 89
all 10088
imp 10089 89
+ 4836 743
= 511 10091
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
imp 10090 10096
imp 10097 89
= 239 1493
imp 10099 89
all 10100
imp 10101 89
+ 1498 127
= 1171 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 10102 10108
imp 10109 89
= 112 1
imp 1506 10111
imp 10110 10112
= 169 4283
imp 10114 89
all 10115
imp 10116 89
+ 4288 17
= 475 10118
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 10117 10123
imp 10124 89
imp 4296 104
imp 10125 10126
all 10127
* 261 475
s 10129
= 169 10130
imp 10131 89
all 10132
imp 10133 89
* 1 10130
+ 10135 17
= 1135 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10134 10141
imp 10142 89
= 7 10130
imp 10144 89
all 10145
imp 10146 89
+ 10135 5
= 1135 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10147 10153
imp 10154 89
imp 10155 104
imp 10143 10156
all 10157
all 10158
= 446 329
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 327 10164
imp 10165 89
= 446 341
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 340 10171
imp 10172 89
imp 10173 104
imp 10166 10174
all 10175
all 10176
all 10177
spec 354 430 7171
spec 10178 655 10179
spec 10159 407 10180
spec 10128 17 10181
spec 10113 393 10182
mp 8075 10183 7171
mp 10098 10184 7171
refl 17
law 10186
subst 10086 17 393 10185 10187
subst 10085 393 17 10188 9304
subst 9925 1 112 10083 10189
subst 9550 5 127 9922 10190
subst 9312 743 240 9547 10191
subst 9046 9049 9039 9308 10192
subst 9041 9043 9039 10193 7171
intro 10194
mp 9023 7171 7171
intro 10196
intro 10197
mp 9025 7171 10198
intro 10199
dne 10200
mp 9023 10195 10201
intro 10202
mp 9022 7171 7171
intro 10204
intro 10205
mp 9025 7171 10206
intro 10207
dne 10208
mp 9022 10203 10209
intro 10210
mp 9026 7171 7171
intro 10212
intro 10213
mp 9028 7171 10214
intro 10215
dne 10216
mp 9026 10211 10217
intro 10218
mp 8995 7171 7171
intro 10220
intro 10221
mp 9028 7171 10222
intro 10223
dne 10224
mp 8995 10219 10225
intro 10226
mp 9029 10227 7171
mp 9040 7171 10228
intro 10229
gen 10230
mp 9031 7171 10231
intro 10232
dne 10233
mp 9037 7171 10234
intro 10235
gen 10236
mp 9034 7171 10237
intro 10238
dne 10239
intro 10240
mp 2272 7171 7171
intro 10242
intro 10243
mp 3901 7171 10244
intro 10245
dne 10246
mp 2272 10241 10247
intro 10248
mp 787 7171 7171
intro 10250
intro 10251
mp 3901 7171 10252
intro 10253
dne 10254
mp 787 10249 10255
intro 10256
mp 3902 7171 7171
intro 10258
intro 10259
mp 3904 7171 10260
intro 10261
dne 10262
mp 3902 10257 10263
intro 10264
mp 3900 7171 7171
intro 10266
intro 10267
mp 3904 7171 10268
intro 10269
dne 10270
mp 3900 10265 10271
intro 10272
mp 3905 7171 7171
intro 10274
intro 10275
mp 3907 7171 10276
intro 10277
dne 10278
mp 3905 10273 10279
intro 10280
mp 3886 7171 7171
intro 10282
intro 10283
mp 3907 7171 10284
intro 10285
dne 10286
mp 3886 10281 10287
intro 10288
mp 3908 7171 7171
intro 10290
intro 10291
mp 3910 7171 10292
intro 10293
dne 10294
mp 3908 10289 10295
intro 10296
mp 606 7171 7171
intro 10298
intro 10299
mp 3910 7171 10300
intro 10301
dne 10302
mp 606 10297 10303
intro 10304
mp 3911 7171 7171
intro 10306
intro 10307
mp 3913 7171 10308
intro 10309
dne 10310
mp 3911 10305 10311
intro 10312
mp 419 7171 7171
intro 10314
intro 10315
mp 3913 7171 10316
intro 10317
dne 10318
mp 419 10313 10319
intro 10320
mp 3914 10321 7171
mp 8961 7171 10322
intro 10323
gen 10324
mp 3916 7171 10325
intro 10326
dne 10327
mp 8959 7171 10328
intro 10329
gen 10330
mp 3919 7171 10331
intro 10332
dne 10333
mp 8957 7171 10334
intro 10335
gen 10336
mp 3922 7171 10337
intro 10338
dne 10339
mp 8955 7171 10340
intro 10341
gen 10342
mp 3925 7171 10343
intro 10344
dne 10345
mp 8953 7171 10346
intro 10347
gen 10348
mp 3928 8951 10349
intro 10350
dne 10351
intro 10352
intro 10353
intro 10354
intro 10355
intro 10356
intro 10357
intro 10358
gen 10359
gen 10360
gen 10361
gen 10362
gen 10363
gen 10364
gen 10365
gen 10366
gen 10367
gen 10368
gen 10369
mp 4027 8859 10370
intro 10371
= 169 1005
imp 10373 89
all 10374
imp 10375 89
imp 10376 3712
all 10377
all 10378
s 241
* 10380 5
s 10381
= 239 10382
imp 10383 89
all 10384
imp 10385 89
* 1 10382
+ 10387 127
= 17 10388
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
imp 10386 10393
imp 10394 89
imp 10395 89
imp 10379 10396
imp 10397 89
imp 10398 89
imp 445 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
= 372 10382
imp 10408 89
all 10409
imp 10410 89
+ 10387 112
= 17 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10411 10417
imp 10418 89
imp 10419 89
imp 10379 10420
imp 10421 89
imp 10422 89
imp 445 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 104
imp 10407 10432
all 10433
all 10434
imp 3753 10435
all 10436
imp 2755 3682
all 10438
all 10439
= 239 358
imp 10441 89
all 10442
imp 10443 89
+ 363 127
= 17 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10444 10450
imp 10451 89
imp 10452 89
imp 10440 10453
imp 10454 89
imp 10455 89
imp 445 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10440 3237
imp 10465 89
imp 10466 89
imp 445 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 104
imp 10464 10476
all 10477
all 10478
ind 3753
= 17 1
= 1 5
imp 2755 3712
all 10483
all 10484
imp 10485 3237
imp 10486 89
imp 10487 89
imp 445 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 3249
spec 3665 17 7171
spec 10497 1 10498
mp 10475 10499 7171
refl 1
law 10501
subst 10482 1 51 10500 10502
spec 10497 5 10498
mp 10464 10504 7171
subst 10481 51 1 10503 10505
intro 10506
intro 10507
gen 10508
gen 10509
mp 10479 10480 10510
s 9094
+ 10512 1
= 10513 456
imp 10514 89
all 10515
imp 10516 89
+ 461 9094
= 127 10518
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
imp 10517 10523
imp 10524 89
imp 307 10525
imp 544 10526
all 10527
all 10528
imp 10529 565
imp 10530 89
imp 10531 89
imp 445 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
* 1 127
= 17 10541
imp 10542 89
imp 10540 10543
imp 10544 89
imp 10545 89
all 10546
= 169 2095
imp 10548 89
all 10549
imp 10550 89
imp 10551 10526
all 10552
all 10553
s 549
* 10555 5
s 10556
= 372 10557
imp 10558 89
all 10559
imp 10560 89
* 1 10557
+ 10562 112
= 17 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 10561 10568
imp 10569 89
imp 10570 89
imp 10554 10571
imp 10572 89
imp 10573 89
imp 445 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
s 9081
+ 10583 1
= 10584 456
imp 10585 89
all 10586
imp 10587 89
+ 461 9081
= 127 10589
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 10588 10594
imp 10595 89
imp 307 10596
imp 985 10597
all 10598
all 10599
imp 10600 1021
imp 10601 89
imp 10602 89
imp 445 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
= 5 9309
imp 10612 89
imp 10611 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10582 10618
imp 3199 10597
all 10620
all 10621
imp 10622 3252
imp 10623 89
imp 10624 89
imp 445 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 3267 2210
all 10634
all 10635
imp 10636 3271
imp 10637 89
imp 10638 89
imp 445 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
* 1 548
= 5 10648
imp 10649 89
imp 10647 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10633 10655
all 10656
spec 3737 112 7171
spec 10657 17 10658
spec 10619 5 10659
mp 10407 10660 7171
= 17 9309
imp 10662 89
imp 10611 10663
imp 10664 89
imp 10665 89
all 10666
= 239 10557
imp 10668 89
all 10669
imp 10670 89
+ 10562 127
= 17 10672
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
imp 10671 10677
imp 10678 89
imp 10679 89
imp 10554 10680
imp 10681 89
imp 10682 89
imp 445 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
= 169 2308
imp 10692 89
all 10693
imp 10694 89
imp 10695 10597
all 10696
all 10697
s 1005
* 10699 5
s 10700
= 372 10701
imp 10702 89
all 10703
imp 10704 89
* 1 10701
+ 10706 112
= 17 10707
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 10705 10712
imp 10713 89
imp 10714 89
imp 10698 10715
imp 10716 89
imp 10717 89
imp 445 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 2240 10650
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10726 10731
imp 3199 2210
all 10733
all 10734
imp 10735 3252
imp 10736 89
imp 10737 89
imp 445 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
* 5 398
s 10747
+ 10748 1
= 10749 456
imp 10750 89
all 10751
imp 10752 89
+ 461 10747
= 127 10754
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 10753 10759
imp 10760 89
imp 307 10761
imp 3267 10762
all 10763
all 10764
imp 10765 3271
imp 10766 89
imp 10767 89
imp 445 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
* 1 389
= 5 10777
imp 10778 89
imp 10776 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 10746 10784
all 10785
spec 3737 127 7171
spec 10786 112 10787
spec 10732 5 10788
mp 10691 10789 7171
= 112 17
* 5 240
* 17 548
= 10793 1
mp 10662 7171 7171
intro 10795
intro 10796
mp 10664 7171 10797
intro 10798
dne 10799
subst 10086 17 9309 10800 10187
= 10793 10648
imp 4124 89
imp 10600 10803
imp 10804 89
imp 10805 89
imp 445 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 4368 89
imp 2213 10815
imp 10816 89
imp 10817 89
imp 445 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 2240 10481
imp 10826 10827
imp 3394 10762
all 10829
all 10830
imp 10831 3550
imp 10832 89
imp 10833 89
imp 445 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10831 3985
imp 10843 89
imp 10844 89
imp 445 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 104
imp 10842 10854
all 10855
spec 10856 5 7171
spec 10828 1 10857
= 112 10792
imp 10859 89
imp 10814 10860
mp 10814 7171 7171
intro 10862
intro 10863
mp 10861 7171 10864
intro 10865
dne 10866
mp 10814 10858 10867
mp 10611 7171 7171
intro 10869
intro 10870
mp 10664 7171 10871
intro 10872
dne 10873
mp 10611 10868 10874
refl 10792
law 10876
subst 10802 5 1 10875 10877
subst 10794 9309 17 10801 10878
mp 10859 7171 7171
intro 10880
intro 10881
mp 10861 7171 10882
intro 10883
dne 10884
subst 10002 10792 17 10879 10885
mp 10791 7171 10886
intro 10887
gen 10888
mp 10667 10790 10889
intro 10890
dne 10891
mp 37 7171 10892
intro 10893
gen 10894
mp 10547 10661 10895
intro 10896
dne 10897
intro 10898
intro 10899
gen 10900
gen 10901
intro 10902
gen 10903
mp 10437 10511 10904
gen 10905
mp 3755 10372 10906
intro 10907
imp 10547 89
= 112 9309
imp 10910 89
imp 10611 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
* 241 17
s 10917
= 7 10918
imp 10919 89
all 10920
imp 10921 89
* 1 10918
+ 10923 5
= 112 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 10922 10929
imp 10930 89
imp 10931 89
all 10932
= 240 300
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 298 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
all 10943
spec 2858 5 7171
spec 10944 1 10945
spec 2856 112 10946
= 127 10648
imp 10948 89
imp 2240 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
spec 10952 1 7171
= 127 438
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 437 10960
imp 10961 89
= 548 300
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 298 10967
imp 10968 89
= 548 10518
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10517 10974
imp 10975 89
imp 10969 10976
imp 544 10977
all 10978
all 10979
= 169 551
imp 10981 89
all 10982
imp 10983 89
+ 556 17
= 127 10985
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 10984 10990
imp 10991 89
imp 10992 89
imp 10980 10993
imp 10994 89
imp 10995 89
imp 10962 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
spec 10609 17 7171
* 51 17
s 11003
= 433 11004
imp 11005 89
all 11006
imp 11007 89
* 1 11004
+ 11009 51
= 112 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 11008 11015
imp 11016 89
* 454 127
s 11018
= 3699 11019
imp 11020 89
all 11021
imp 11022 89
* 1 11019
+ 11024 3697
= 240 11025
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 11023 11030
imp 11031 89
imp 3170 11032
imp 3267 11033
all 11034
all 11035
imp 11036 10932
imp 11037 89
imp 11038 89
imp 11017 11039
imp 11040 89
spec 10999 5 7171
mp 11017 7171 7171
= 372 2095
imp 11044 89
all 11045
imp 11046 89
= 7 2901
imp 11048 89
all 11049
imp 11050 89
* 1 2901
+ 11052 5
= 548 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11051 11058
imp 11059 89
* 830 240
s 11061
= 10513 11062
imp 11063 89
all 11064
imp 11065 89
* 1 11062
+ 11067 9094
= 548 11068
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 11066 11073
imp 11074 89
imp 11060 11075
imp 11047 11076
* 454 548
s 11078
= 10584 11079
imp 11080 89
all 11081
imp 11082 89
* 1 11079
+ 11084 9081
= 389 11085
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
imp 11083 11090
imp 11091 89
imp 3028 11092
imp 10695 11093
all 11094
spec 11095 5 7171
spec 11077 1 11096
= 3758 1005
imp 11098 89
all 11099
imp 11100 89
= 372 5
imp 11102 89
all 11103
imp 11104 89
imp 8904 11105
imp 4714 11106
= 239 17
imp 11108 89
all 11109
imp 11110 89
= 239 5
imp 11112 89
all 11113
imp 11114 89
imp 108 11115
imp 11111 11116
all 11117
spec 125 6 7171
spec 11118 548 11119
spec 11107 549 11120
mp 3267 11121 7171
spec 102 548 7171
mp 11101 11122 11123
mp 10376 11097 11124
mp 3170 11125 7171
intro 11126
intro 11127
gen 11128
gen 11129
mp 11036 7171 11130
mp 10931 11131 7171
intro 11132
mp 11038 11043 11133
intro 11134
mp 11041 11042 11135
intro 11136
mp 11001 11002 11137
intro 11138
mp 10611 7171 11139
* 10380 17
s 11141
= 3636 11142
imp 11143 89
all 11144
imp 11145 89
* 1 11142
+ 11147 3634
= 112 11148
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
imp 11146 11153
imp 11154 89
= 239 11142
imp 11156 89
all 11157
imp 11158 89
+ 11147 127
= 112 11160
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 11159 11165
imp 11166 89
* 10555 112
s 11168
= 474 11169
imp 11170 89
all 11171
imp 11172 89
* 1 11169
+ 11174 240
= 127 11175
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
imp 11173 11180
imp 11181 89
= 7 11169
imp 11183 89
all 11184
imp 11185 89
+ 11174 5
= 127 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11186 11192
imp 11193 89
imp 11194 10002
imp 11182 11195
* 10699 127
s 11197
= 169 11198
imp 11199 89
all 11200
imp 11201 89
* 1 11198
+ 11203 17
= 240 11204
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
imp 11202 11209
imp 11210 89
= 7 11198
imp 11212 89
all 11213
imp 11214 89
+ 11203 5
= 240 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 11215 11221
imp 11222 89
imp 11223 104
imp 11211 11224
all 11225
= 169 2901
imp 11227 89
all 11228
imp 11229 89
+ 11052 17
= 548 11231
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 11230 11236
imp 11237 89
imp 11060 104
imp 11238 11239
all 11240
all 11241
= 389 329
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 327 11247
imp 11248 89
= 389 341
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 340 11254
imp 11255 89
imp 11256 104
imp 11249 11257
all 11258
all 11259
all 11260
spec 354 17 7171
spec 11261 5 11262
spec 11242 238 11263
spec 11226 112 11264
spec 11196 9309 11265
mp 11167 11266 7171
= 474 241
imp 11268 89
all 11269
imp 11270 89
= 7181 549
imp 11272 89
all 11273
imp 11274 89
* 549 112
s 11276
= 7 11277
imp 11278 89
all 11279
imp 11280 89
* 1 11277
+ 11282 5
= 127 11283
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 11281 11288
imp 11289 89
= 3669 11169
imp 11291 89
all 11292
imp 11293 89
+ 11174 3667
= 127 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 11294 11300
imp 11301 89
imp 11290 11302
imp 11275 11303
imp 10376 11033
all 11305
spec 11306 127 7171
spec 11304 1 11307
spec 92 238 7171
mp 11271 11308 11309
mp 10931 11310 7171
mp 11155 11267 11311
mp 10910 11140 11312
intro 11313
mp 10913 10955 11314
intro 11315
mp 10954 7171 11316
intro 11317
gen 11318
mp 10933 10947 11319
intro 11320
dne 11321
intro 11322
mp 1090 7171 7171
intro 11324
intro 11325
mp 3686 7171 11326
intro 11327
dne 11328
mp 1090 11323 11329
intro 11330
mp 3685 7171 7171
intro 11332
intro 11333
mp 3686 7171 11334
intro 11335
dne 11336
mp 3685 11331 11337
intro 11338
mp 3687 7171 7171
intro 11340
intro 11341
mp 3689 7171 11342
intro 11343
dne 11344
mp 3687 11339 11345
intro 11346
mp 445 7171 7171
intro 11348
intro 11349
mp 3689 7171 11350
intro 11351
dne 11352
mp 445 11347 11353
intro 11354
mp 3690 11355 7171
mp 10916 7171 11356
intro 11357
gen 11358
mp 3692 7171 11359
intro 11360
dne 11361
mp 10909 7171 11362
intro 11363
gen 11364
mp 3695 7171 11365
intro 11366
dne 11367
intro 11368
gen 11369
gen 11370
gen 11371
mp 3738 10908 11372
intro 11373
= 5 51
= 17 51
= 239 11004
imp 11377 89
all 11378
imp 11379 89
+ 11009 127
= 112 11381
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
imp 11380 11386
imp 11387 89
= 7 11004
imp 11389 89
all 11390
imp 11391 89
+ 11009 5
= 112 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11392 11398
imp 11399 89
imp 11400 10111
imp 11388 11401
* 51 112
s 11403
= 169 11404
imp 11405 89
all 11406
imp 11407 89
* 1 11404
+ 11409 17
= 127 11410
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 11408 11415
imp 11416 89
= 7 11404
imp 11418 89
all 11419
imp 11420 89
+ 11409 5
= 127 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11421 11427
imp 11428 89
imp 11429 104
imp 11417 11430
all 11431
= 548 329
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 327 11437
imp 11438 89
= 548 341
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 340 11444
imp 11445 89
imp 11446 104
imp 11439 11447
all 11448
all 11449
all 11450
spec 354 5 7171
spec 11451 1 11452
spec 352 0 11453
spec 11432 17 11454
spec 11402 51 11455
mp 384 11456 7171
mp 445 11457 7171
intro 11458
mp 384 7171 7171
intro 11460
intro 11461
mp 3653 7171 11462
intro 11463
dne 11464
mp 384 11459 11465
intro 11466
mp 3652 7171 7171
intro 11468
intro 11469
mp 3653 7171 11470
intro 11471
dne 11472
mp 3652 11467 11473
intro 11474
mp 3654 7171 7171
intro 11476
intro 11477
mp 3656 7171 11478
intro 11479
dne 11480
mp 3654 11475 11481
intro 11482
mp 3656 7171 11350
intro 11484
dne 11485
mp 445 11483 11486
intro 11487
mp 3657 11488 7171
mp 11376 7171 11489
intro 11490
gen 11491
mp 3659 7171 11492
intro 11493
dne 11494
mp 11375 7171 11495
intro 11496
gen 11497
mp 3662 7171 11498
intro 11499
dne 11500
intro 11501
gen 11502
gen 11503
mp 3666 11374 11504
intro 11505
imp 132 89
= 18 25
+ 1 112
= 11509 13
= 112 5
imp 11510 11511
all 11512
spec 46 5 7171
spec 11513 1 11514
spec 44 17 11515
+ 112 17
= 11517 1
= 1 135
mp 3623 7171 7171
intro 11520
intro 11521
mp 3626 7171 11522
intro 11523
dne 11524
= 886 5
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
= 8 240
imp 11531 89
all 11532
imp 11533 89
imp 11530 11534
spec 206 112 7171
spec 11535 17 11536
mp 11507 11537 7171
mp 3508 11525 11538
refl 25
law 11540
subst 11519 25 112 11539 11541
mp 3618 7171 7171
intro 11543
intro 11544
mp 3621 7171 11545
intro 11546
dne 11547
mp 3508 11548 11538
subst 11518 112 25 11542 11549
mp 11508 11516 11550
mp 104 7171 11551
intro 11552
mp 3624 7171 7171
intro 11554
intro 11555
mp 3626 7171 11556
intro 11557
dne 11558
mp 132 11559 7171
subst 10482 1 0 11560 10502
mp 3619 7171 7171
intro 11562
intro 11563
mp 3621 7171 11564
intro 11565
dne 11566
mp 132 11567 7171
subst 10481 0 1 11561 11568
mp 104 7171 11569
intro 11570
mp 11507 11553 11571
intro 11572
dne 11573
intro 11574
intro 11575
gen 11576
gen 11577
gen 11578
gen 11579
mp 3633 11506 11580
intro 11581
imp 2735 89
= 474 5
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 11588 11534
spec 2750 112 7171
spec 11589 17 11590
mp 11583 11591 7171
imp 3427 2229
imp 11593 89
imp 11594 89
imp 445 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
all 11604
spec 3235 127 7171
= 127 112
imp 576 89
all 11608
spec 3235 17 7171
= 240 127
= 69 193
imp 11612 89
all 11613
= 59 0
imp 11615 89
spec 198 59 7171
= 0 59
= 0 1
imp 11619 89
imp 2783 11620
spec 189 0 7171
spec 11621 59 11622
= 356 148
imp 11624 89
all 11625
imp 11626 89
imp 2783 11627
imp 2995 11628
spec 2790 5 7171
spec 11629 1 11630
imp 3513 7827
imp 11632 89
imp 11633 89
imp 445 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 2783
spec 3295 548 7171
spec 11643 5 11644
mp 3561 11645 7171
mp 2779 11631 11646
imp 9802 1021
imp 11648 89
imp 11649 89
imp 445 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 2783
spec 3295 112 7171
spec 11659 1 11660
mp 576 11661 7171
mp 2783 11647 11662
mp 2787 11623 11663
subst 9059 59 0 7171 9065
mp 11618 11664 11665
intro 11666
mp 11616 11617 11667
= 548 240
* 548 193
* 240 193
= 11670 11671
* 389 193
= 11673 11670
= 389 548
imp 11674 11675
* 540 193
= 11677 221
= 540 5
imp 11678 11679
all 11680
spec 229 548 7171
spec 11681 240 11682
spec 11676 1 11683
* 389 1
* 548 1
= 11685 11686
* 389 788
= 11688 1
* 69 548
* 240 69
* 788 389
= 11692 1
* 69 240
* 788 548
= 11695 1
* 17 240
* 5 11697
* 548 788
= 1 11699
= 11699 1
* 240 9078
* 17 112
* 548 11703
= 11704 1
* 240 17
* 5 11706
* 548 112
* 17 11708
= 11709 70
= 11686 10648
spec 66 240 7171
spec 11711 17 11712
refl 11707
law 11714
subst 11710 11706 11697 11713 11715
* 10792 17
* 10793 1
* 17 11686
= 11718 11719
spec 9104 240 9105
spec 11720 17 11721
* 240 5
* 11723 17
* 548 17
* 11725 112
= 11726 3727
spec 11711 5 11712
refl 11724
law 11729
subst 11727 11723 10792 11728 11730
= 1 11726
* 11725 1
* 548 70
= 11733 11734
* 389 5
* 11736 1
* 389 59
= 11737 11738
all 11739
spec 86 240 7171
spec 11740 5 11741
spec 11735 17 11742
subst 11732 11724 11702 11743 11730
subst 11705 11724 11717 11731 11744
subst 11705 11717 11707 11722 11745
subst 11705 11707 11698 11716 11746
= 11699 11686
= 2792 3727
spec 66 17 7171
spec 11749 5 11750
refl 11691
law 11752
subst 11748 69 9078 11751 11753
subst 11701 11702 11698 11747 11754
subst 11700 11691 11698 11755 11753
* 9078 240
* 11703 1
* 17 2792
= 11758 11759
spec 9104 17 9105
spec 11760 240 11761
= 11695 10648
refl 11694
law 11764
subst 11763 69 9078 11751 11765
subst 11696 11757 11698 11762 11766
subst 11696 11698 11691 11756 11767
= 1 11695
imp 9802 10803
imp 11770 89
imp 11771 89
imp 445 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
= 7181 629
imp 11781 89
all 11782
imp 11783 89
+ 634 548
= 17 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11784 11790
imp 11791 89
imp 11792 89
imp 626 11793
imp 11794 89
imp 11795 89
imp 445 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
+ 389 127
= 11805 540
= 2309 540
imp 11807 89
all 11808
imp 11809 89
imp 11810 3768
= 613 393
imp 11812 89
all 11813
imp 11814 89
= 618 398
imp 689 9351
imp 11817 89
imp 11818 89
imp 2343 11819
imp 11820 89
imp 11821 89
imp 11816 11822
imp 11823 89
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11815 11836
imp 11837 89
imp 11811 11838
imp 11839 89
= 879 393
imp 11841 89
all 11842
imp 11843 89
imp 11844 7201
= 1675 743
imp 11846 89
all 11847
imp 11848 89
= 1680 407
imp 927 7216
imp 11851 89
imp 11852 89
imp 11850 11853
imp 11854 89
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11849 11867
imp 11868 89
imp 11845 11869
imp 11870 89
+ 540 240
= 11872 393
= 3314 2141
imp 11874 89
all 11875
imp 11876 89
+ 2146 389
= 17 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 11877 11883
imp 11884 89
imp 11885 89
imp 2139 11886
imp 11887 89
imp 11888 89
imp 445 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
* 2792 548
= 11898 127
imp 11603 11899
imp 11804 11900
imp 11897 11901
imp 11873 11902
imp 11871 11903
= 1841 743
imp 11905 89
all 11906
imp 11907 89
imp 11908 7246
= 1574 405
imp 11910 89
all 11911
imp 11912 89
= 1596 400
imp 1885 7272
imp 11915 89
imp 11916 89
imp 11914 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11913 11931
imp 11932 89
imp 11909 11933
imp 11934 89
+ 393 548
= 11936 743
= 2096 3333
imp 11938 89
all 11939
imp 11940 89
+ 3338 540
= 17 11942
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 11941 11947
imp 11948 89
imp 11949 89
imp 3331 11950
imp 11951 89
imp 11952 89
imp 445 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 3397 3985
imp 11962 89
imp 11963 89
imp 445 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
= 577 240
imp 11972 11973
imp 2166 11974
imp 11961 11975
imp 11937 11976
imp 11935 11977
all 11978
= 1590 405
imp 11980 89
all 11981
imp 11982 89
imp 11983 7254
= 7241 398
imp 11985 89
all 11986
imp 11987 89
= 4965 428
imp 1621 7482
imp 11990 89
imp 11991 89
imp 11989 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 11988 12006
imp 12007 89
imp 11984 12008
imp 12009 89
+ 743 389
= 12011 405
imp 11642 3360
imp 3806 12013
imp 2132 12014
imp 12012 12015
imp 12010 12016
all 12017
all 12018
imp 8965 7439
imp 2007 7660
imp 12021 89
imp 12022 89
imp 8971 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 8970 12037
imp 12038 89
imp 12020 12039
imp 12040 89
imp 576 9347
imp 689 12042
imp 2343 12043
imp 11816 12044
imp 12041 12045
all 12046
all 12047
all 12048
= 421 407
imp 12050 89
all 12051
imp 12052 89
imp 12053 415
= 1101 400
imp 12055 89
all 12056
imp 12057 89
= 1125 430
imp 1199 3364
imp 12060 89
imp 12061 89
imp 503 12062
imp 12063 89
imp 12064 89
imp 12059 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12058 12079
imp 12080 89
imp 12054 12081
imp 12082 89
imp 1715 3454
imp 927 12084
imp 11850 12085
imp 12083 12086
all 12087
all 12088
all 12089
all 12090
= 1119 548
imp 12092 89
all 12093
imp 12094 89
imp 12095 415
= 2102 428
imp 12097 89
all 12098
imp 12099 89
= 2107 511
imp 1163 3367
imp 12102 89
imp 12103 89
imp 12101 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12100 12118
imp 12119 89
imp 12096 12120
imp 12121 89
= 3389 400
imp 1885 3455
imp 12123 12124
imp 12122 12125
all 12126
all 12127
all 12128
all 12129
all 12130
spec 3464 540 7171
spec 12131 389 12132
spec 12091 240 12133
spec 12049 127 12134
spec 12019 112 12135
spec 11979 17 12136
spec 11904 5 12137
mp 11840 12138 7171
mp 11806 12139 7171
mp 11804 12140 7171
mp 3537 12141 7171
mp 11780 12142 7171
subst 11769 11694 112 12143 11765
subst 10002 11694 11691 11768 12144
imp 11810 7201
imp 689 7213
imp 12147 89
imp 12148 89
imp 2343 12149
imp 12150 89
imp 12151 89
imp 11816 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 11815 12166
imp 12167 89
imp 12146 12168
imp 12169 89
imp 11844 7246
imp 1715 7269
imp 12172 89
imp 12173 89
imp 927 12174
imp 12175 89
imp 12176 89
imp 11850 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 11849 12191
imp 12192 89
imp 12171 12193
imp 12194 89
* 2792 389
= 12196 127
imp 11603 12197
imp 11804 12198
imp 11897 12199
imp 11873 12200
imp 12195 12201
imp 11908 7254
imp 1645 7479
imp 12204 89
imp 12205 89
imp 1885 12206
imp 12207 89
imp 12208 89
imp 11914 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
imp 11913 12223
imp 12224 89
imp 12203 12225
imp 12226 89
= 3359 240
imp 11972 12228
imp 2166 12229
imp 11961 12230
imp 11937 12231
imp 12227 12232
all 12233
imp 11983 7439
imp 7473 7657
imp 12236 89
imp 12237 89
imp 1621 12238
imp 12239 89
imp 12240 89
imp 11989 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 11988 12255
imp 12256 89
imp 12235 12257
imp 12258 89
imp 11642 9347
imp 3806 12260
imp 2132 12261
imp 12012 12262
imp 12259 12263
all 12264
all 12265
imp 8965 7642
imp 539 9320
imp 12268 89
imp 12269 89
imp 2007 12270
imp 12271 89
imp 12272 89
imp 8971 12273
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
imp 12284 89
all 12285
imp 12286 89
imp 8970 12287
imp 12288 89
imp 12267 12289
imp 12290 89
imp 576 7209
imp 689 12292
imp 2343 12293
imp 11816 12294
imp 12291 12295
all 12296
all 12297
all 12298
spec 12091 548 12133
spec 12299 127 12300
spec 12266 112 12301
spec 12234 17 12302
spec 12202 5 12303
mp 12170 12304 7171
mp 11806 12305 7171
mp 11804 12306 7171
mp 3537 12307 7171
mp 11780 12308 7171
subst 11693 112 11691 12145 12309
* 5 10793
= 1 11692
* 9078 548
spec 11760 548 11761
= 11692 10777
refl 11690
law 12316
subst 12315 69 9078 11751 12317
subst 11693 12313 12311 12314 12318
subst 12312 11690 12311 12319 12317
* 548 9078
* 389 11703
= 12322 1
* 5 11725
* 17 5614
= 12325 70
= 11685 10777
spec 66 548 7171
spec 12327 17 12328
refl 12324
law 12330
subst 12326 11725 10793 12329 12331
* 3634 17
* 17 389
* 12334 1
* 17 11685
= 12335 12336
spec 9104 548 9105
spec 12337 17 12338
* 548 5
* 12340 17
* 389 17
* 12342 112
= 12343 3727
spec 12327 5 12328
refl 12341
law 12346
subst 12344 12340 3634 12345 12347
= 1 12343
* 12342 1
* 389 70
= 12350 12351
* 540 5
* 12353 1
* 540 59
= 12354 12355
all 12356
spec 86 548 7171
spec 12357 5 12358
spec 12352 17 12359
subst 12349 12341 12321 12360 12347
subst 12323 12341 12333 12348 12361
subst 12323 12333 12324 12339 12362
subst 12323 12324 12311 12332 12363
= 11688 11685
* 548 69
refl 12366
law 12367
subst 12365 69 9078 11751 12368
subst 11689 12321 12311 12364 12369
subst 11689 12311 11690 12320 12370
subst 11689 11690 11691 12310 12371
subst 11687 69 193 7171 12372
mp 11672 11684 12373
mp 11669 7171 12374
intro 12375
gen 12376
mp 11614 11668 12377
intro 12378
dne 12379
mp 11611 7171 12380
intro 12381
gen 12382
mp 11609 11610 12383
intro 12384
dne 12385
mp 11607 7171 12386
intro 12387
gen 12388
mp 11605 11606 12389
intro 12390
dne 12391
mp 10791 7171 12392
intro 12393
gen 12394
mp 11605 11606 12395
intro 12396
dne 12397
mp 37 7171 12398
intro 12399
gen 12400
mp 3507 11592 12401
intro 12402
dne 12403
mp 104 7171 12404
intro 12405
= 474 127
imp 12407 89
all 12408
imp 12409 89
imp 12410 191
= 128 240
imp 12412 89
all 12413
imp 12414 89
= 390 540
imp 3513 760
imp 12417 89
imp 12418 89
imp 445 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 12427 3474
imp 12428 89
imp 12429 89
imp 654 12430
imp 12431 89
imp 12432 89
imp 12416 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12415 12447
imp 12448 89
imp 12411 12449
imp 12450 89
imp 12451 191
imp 12410 12452
= 7181 17
imp 12454 89
all 12455
imp 12456 89
imp 12457 191
= 25 548
imp 12459 89
all 12460
imp 12461 89
= 3389 393
= 474 2141
imp 12464 89
all 12465
imp 12466 89
+ 2146 240
= 17 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12467 12473
imp 12474 89
imp 12475 89
imp 2139 12476
imp 12477 89
imp 12478 89
imp 445 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12487 3477
imp 12488 89
imp 12489 89
imp 12463 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
imp 12462 12504
imp 12505 89
imp 12458 12506
imp 12507 89
imp 12508 191
imp 12457 12509
all 12510
spec 3502 112 7171
spec 12511 17 12512
spec 12453 1 12513
mp 2735 12514 7171
mp 3610 12515 7171
subst 10482 1 0 12516 10502
spec 12453 5 12513
mp 2735 12518 7171
mp 3585 12519 7171
subst 10481 0 1 12517 12520
mp 104 7171 12521
intro 12522
mp 11583 12406 12523
intro 12524
dne 12525
intro 12526
intro 12527
gen 12528
gen 12529
gen 12530
gen 12531
mp 3616 11582 12532
intro 12533
mp 3470 7171 7171
intro 12535
intro 12536
mp 3497 7171 12537
intro 12538
dne 12539
mp 3469 12540 7171
intro 12541
intro 12542
gen 12543
gen 12544
gen 12545
mp 3503 12534 12546
intro 12547
mp 3385 7171 7171
intro 12549
intro 12550
mp 3387 7171 12551
intro 12552
dne 12553
spec 3321 112 7171
mp 3390 12555 7171
intro 12556
mp 3323 12554 12557
= 11694 112
= 11695 127
* 2715 389
= 12561 240
* 2390 540
= 12563 548
* 4888 393
= 12565 1
= 2309 3333
imp 12567 89
all 12568
imp 12569 89
+ 3338 393
= 17 12571
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 12570 12576
imp 12577 89
imp 12578 89
imp 3331 12579
imp 12580 89
imp 12581 89
imp 445 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
= 879 664
imp 12591 89
all 12592
imp 12593 89
+ 669 743
= 17 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12594 12600
imp 12601 89
imp 12602 89
imp 662 12603
imp 12604 89
imp 12605 89
imp 445 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 662 9011
imp 12615 89
imp 12616 89
imp 445 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 12625 9871
imp 12614 12626
imp 1688 9990
imp 12628 89
imp 12629 89
imp 445 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 104
imp 1715 12639
all 12640
spec 3312 743 7171
spec 12641 548 12642
spec 12627 17 12643
mp 12590 12644 7171
mp 3358 12645 7171
subst 9851 548 17 12646 9916
* 9309 393
= 12648 112
= 2096 2141
imp 12650 89
all 12651
imp 12652 89
+ 2146 540
= 17 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 12653 12659
imp 12660 89
imp 12661 89
imp 2139 12662
imp 12663 89
imp 12664 89
imp 445 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
= 372 3333
imp 12674 89
all 12675
imp 12676 89
+ 3338 112
= 17 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12677 12683
imp 12684 89
imp 12685 89
imp 3331 12686
imp 12687 89
imp 12688 89
imp 445 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 9426
imp 12590 12698
imp 12625 104
imp 689 12700
all 12701
spec 3312 393 7171
spec 12702 240 12703
spec 12699 5 12704
mp 12673 12705 7171
mp 2166 12706 7171
subst 9313 240 5 12707 9546
* 70 393
= 12709 112
= 3314 746
imp 12711 89
all 12712
imp 12713 89
+ 751 389
= 17 12715
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
imp 12714 12720
imp 12721 89
imp 12722 89
imp 3513 12723
imp 12724 89
imp 12725 89
imp 445 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
= 2096 629
imp 12735 89
all 12736
imp 12737 89
+ 634 540
= 17 12739
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
imp 12738 12744
imp 12745 89
imp 12746 89
imp 626 12747
imp 12748 89
imp 12749 89
imp 445 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 626 8019
imp 12759 89
imp 12760 89
imp 445 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 9663
imp 12758 12770
= 372 2141
imp 12772 89
all 12773
imp 12774 89
+ 2146 112
= 17 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 12775 12781
imp 12782 89
imp 12783 89
imp 2139 12784
imp 12785 89
imp 12786 89
imp 445 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12795 104
imp 2166 12796
all 12797
spec 3312 389 7171
spec 12798 127 12799
spec 12771 1 12800
mp 12734 12801 7171
imp 3013 470
all 12803
all 12804
* 261 5
s 12806
= 239 12807
imp 12808 89
all 12809
imp 12810 89
* 1 12807
+ 12812 127
= 17 12813
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 12811 12818
imp 12819 89
imp 12820 89
imp 12805 12821
imp 12822 89
imp 12823 89
imp 445 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
+ 393 389
= 2107 12833
+ 1 127
+ 1 540
= 12835 12836
= 127 540
imp 12837 12838
+ 1 240
= 12840 13
= 240 5
imp 12841 12842
all 12843
spec 46 112 7171
spec 12844 389 12845
spec 12839 393 12846
= 7306 1
+ 743 540
= 1 12849
refl 12833
law 12851
subst 12850 12833 743 7171 12852
subst 12848 743 12833 12853 7171
mp 12834 12847 12854
subst 12832 112 389 12855 7171
mp 11642 12802 12856
subst 9551 127 1 12857 9921
subst 12710 1 127 12858 7171
subst 12649 5 240 12708 12859
subst 12566 17 548 12647 12860
intro 12861
mp 3360 7171 7171
intro 12863
intro 12864
mp 3362 7171 12865
intro 12866
dne 12867
mp 3360 12862 12868
intro 12869
mp 576 7171 7171
intro 12871
intro 12872
mp 3362 7171 12873
intro 12874
dne 12875
mp 576 12870 12876
intro 12877
mp 3363 7171 7171
intro 12879
intro 12880
mp 3365 7171 12881
intro 12882
dne 12883
mp 3363 12878 12884
intro 12885
mp 2166 7171 7171
intro 12887
intro 12888
mp 3365 7171 12889
intro 12890
dne 12891
mp 2166 12886 12892
intro 12893
mp 3366 7171 7171
intro 12895
intro 12896
mp 3368 7171 12897
intro 12898
dne 12899
mp 3366 12894 12900
intro 12901
mp 3358 7171 7171
intro 12903
intro 12904
mp 3368 7171 12905
intro 12906
dne 12907
mp 3358 12902 12908
intro 12909
mp 3369 7171 7171
intro 12911
intro 12912
mp 3371 7171 12913
intro 12914
dne 12915
mp 3369 12910 12916
intro 12917
mp 3324 7171 7171
intro 12919
intro 12920
mp 3371 7171 12921
intro 12922
dne 12923
mp 3324 12918 12924
intro 12925
mp 3372 12926 7171
mp 12564 7171 12927
intro 12928
gen 12929
mp 3374 7171 12930
intro 12931
dne 12932
mp 12562 7171 12933
intro 12934
gen 12935
mp 3377 7171 12936
intro 12937
dne 12938
mp 12560 7171 12939
intro 12940
gen 12941
mp 3380 7171 12942
intro 12943
dne 12944
mp 12559 7171 12945
intro 12946
gen 12947
mp 3383 12558 12948
intro 12949
dne 12950
intro 12951
intro 12952
intro 12953
intro 12954
intro 12955
gen 12956
gen 12957
gen 12958
gen 12959
gen 12960
gen 12961
gen 12962
mp 3465 12548 12963
intro 12964
imp 10376 470
all 12966
all 12967
imp 12968 10396
imp 12969 89
imp 12970 89
imp 445 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12968 10420
imp 12980 89
imp 12981 89
imp 445 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12990 104
imp 12979 12991
all 12992
all 12993
imp 3312 12994
all 12995
imp 2758 10453
imp 12997 89
imp 12998 89
imp 445 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 3248 104
imp 13007 13008
all 13009
all 13010
ind 3312
spec 3250 1 7171
mp 3248 13013 7171
subst 10482 1 51 13014 10502
spec 3250 5 7171
mp 13007 13016 7171
subst 10481 51 1 13015 13017
intro 13018
intro 13019
gen 13020
gen 13021
mp 13011 13012 13022
= 17 266
imp 13024 89
imp 576 13025
imp 13026 89
imp 13027 89
all 13028
imp 10551 470
all 13030
all 13031
imp 13032 10571
imp 13033 89
imp 13034 89
imp 445 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
= 5 249
imp 13044 89
imp 11658 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13043 13050
spec 3292 17 7171
spec 13051 5 13052
mp 12979 13053 7171
= 17 249
imp 13055 89
imp 11658 13056
imp 13057 89
imp 13058 89
all 13059
imp 13032 10680
imp 13061 89
imp 13062 89
imp 445 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 10695 470
all 13072
all 13073
imp 13074 10715
imp 13075 89
imp 13076 89
imp 445 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
* 241 1
= 5 13086
imp 13087 89
imp 11603 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13085 13093
spec 3292 112 7171
spec 13094 5 13095
mp 13071 13096 7171
= 10917 1
mp 13055 7171 7171
intro 13099
intro 13100
mp 13057 7171 13101
intro 13102
dne 13103
subst 10086 17 249 13104 10187
= 10917 13086
imp 3427 10815
imp 13107 89
imp 13108 89
imp 445 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 11603 10481
imp 13117 13118
imp 11972 104
imp 3561 13120
all 13121
spec 13122 5 7171
spec 13119 1 13123
= 112 246
imp 13125 89
imp 11780 13126
mp 11780 7171 7171
intro 13128
intro 13129
mp 13127 7171 13130
intro 13131
dne 13132
mp 11780 13124 13133
mp 11658 7171 7171
intro 13135
intro 13136
mp 13057 7171 13137
intro 13138
dne 13139
mp 11658 13134 13140
refl 246
law 13142
subst 13106 5 1 13141 13143
subst 13098 249 17 13105 13144
mp 13125 7171 7171
intro 13146
intro 13147
mp 13127 7171 13148
intro 13149
dne 13150
subst 10002 246 17 13145 13151
mp 10791 7171 13152
intro 13153
gen 13154
mp 13060 13097 13155
intro 13156
dne 13157
mp 37 7171 13158
intro 13159
gen 13160
mp 13029 13054 13161
intro 13162
dne 13163
intro 13164
intro 13165
gen 13166
gen 13167
intro 13168
gen 13169
mp 12996 13023 13170
mp 3313 12965 13171
intro 13172
imp 3263 2783
all 13174
imp 3295 13175
all 13176
imp 3248 2783
all 13178
ind 3295
spec 2774 0 7171
subst 2783 51 1 13015 13181
intro 13182
gen 13183
mp 13179 13180 13184
= 5 266
imp 13186 89
imp 576 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 12990 13192
spec 3292 5 7171
spec 13193 1 13194
mp 3263 13195 7171
= 1 17
refl 5
law 13198
subst 13197 5 3283 7171 13199
= 356 261
imp 13201 89
all 13202
imp 13203 89
= 356 238
imp 13205 89
all 13206
imp 13207 89
= 356 246
imp 13209 89
all 13210
imp 13211 89
imp 2783 13212
imp 13208 13213
spec 2790 168 7171
spec 13214 1 13215
spec 2774 17 7171
mp 13204 13216 13217
imp 576 2783
spec 13219 1 7171
mp 3282 13220 7171
mp 2783 13218 13221
subst 2783 3283 5 13200 13222
intro 13223
mp 3284 7171 7171
intro 13225
intro 13226
mp 3286 7171 13227
intro 13228
dne 13229
mp 3284 13224 13230
intro 13231
mp 3282 7171 7171
intro 13233
intro 13234
mp 3286 7171 13235
intro 13236
dne 13237
mp 3282 13232 13238
intro 13239
mp 3287 13240 7171
mp 2779 7171 13241
intro 13242
gen 13243
mp 3289 13196 13244
intro 13245
dne 13246
intro 13247
gen 13248
intro 13249
gen 13250
mp 13177 13185 13251
mp 3296 13173 13252
intro 13253
imp 13029 89
= 112 249
imp 13256 89
imp 11658 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
= 127 13086
imp 13263 89
imp 11603 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
spec 13267 1 7171
= 548 462
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
imp 460 13275
imp 13276 89
imp 10969 13277
imp 544 13278
all 13279
all 13280
imp 13281 10993
imp 13282 89
imp 13283 89
imp 10962 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
spec 11656 17 7171
= 453 11019
imp 13291 89
all 13292
imp 13293 89
+ 11024 451
= 240 13295
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 13294 13300
imp 13301 89
imp 3170 13302
imp 3267 13303
all 13304
all 13305
imp 13306 10932
imp 13307 89
imp 13308 89
imp 11017 13309
imp 13310 89
spec 13287 5 7171
+ 12807 1
= 13313 11062
imp 13314 89
all 13315
imp 13316 89
+ 11067 12806
= 548 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13317 13323
imp 13324 89
imp 11060 13325
imp 11047 13326
= 453 11079
imp 13328 89
all 13329
imp 13330 89
+ 11084 451
= 389 13332
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 13331 13337
imp 13338 89
imp 3028 13339
imp 10695 13340
all 13341
spec 13342 5 7171
spec 13327 1 13343
mp 10376 13344 11124
mp 3170 13345 7171
intro 13346
intro 13347
gen 13348
gen 13349
mp 13306 7171 13350
mp 10931 13351 7171
intro 13352
mp 13308 11043 13353
intro 13354
mp 13311 13312 13355
intro 13356
mp 13289 13290 13357
intro 13358
mp 11658 7171 13359
+ 2400 1
= 13361 11142
imp 13362 89
all 13363
imp 13364 89
+ 11147 2399
= 112 13366
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 13365 13371
imp 13372 89
spec 11196 249 11265
mp 11167 13374 7171
+ 551 1
= 13376 11169
imp 13377 89
all 13378
imp 13379 89
+ 11174 550
= 127 13381
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 13380 13386
imp 13387 89
imp 11290 13388
imp 11275 13389
imp 10376 13303
all 13391
spec 13392 127 7171
spec 13390 1 13393
mp 11271 13394 11309
mp 10931 13395 7171
mp 13373 13375 13396
mp 13256 13360 13397
intro 13398
mp 13259 13270 13399
intro 13400
mp 13269 7171 13401
intro 13402
gen 13403
mp 10933 10947 13404
intro 13405
dne 13406
intro 13407
mp 3253 7171 11326
intro 13409
dne 13410
mp 1090 13408 13411
intro 13412
mp 3202 7171 7171
intro 13414
intro 13415
mp 3253 7171 13416
intro 13417
dne 13418
mp 3202 13413 13419
intro 13420
mp 3254 7171 7171
intro 13422
intro 13423
mp 3256 7171 13424
intro 13425
dne 13426
mp 3254 13421 13427
intro 13428
mp 3256 7171 11350
intro 13430
dne 13431
mp 445 13429 13432
intro 13433
mp 3257 13434 7171
mp 13262 7171 13435
intro 13436
gen 13437
mp 3259 7171 13438
intro 13439
dne 13440
mp 13255 7171 13441
intro 13442
gen 13443
mp 3262 7171 13444
intro 13445
dne 13446
intro 13447
gen 13448
gen 13449
mp 3293 13254 13450
intro 13451
mp 3238 7171 11462
intro 13453
dne 13454
mp 384 11459 13455
intro 13456
mp 2758 7171 7171
intro 13458
intro 13459
mp 3238 7171 13460
intro 13461
dne 13462
mp 2758 13457 13463
intro 13464
mp 3239 7171 7171
intro 13466
intro 13467
mp 3241 7171 13468
intro 13469
dne 13470
mp 3239 13465 13471
intro 13472
mp 3241 7171 11350
intro 13474
dne 13475
mp 445 13473 13476
intro 13477
mp 3242 13478 7171
mp 11376 7171 13479
intro 13480
gen 13481
mp 3244 7171 13482
intro 13483
dne 13484
mp 11375 7171 13485
intro 13486
gen 13487
mp 3247 7171 13488
intro 13489
dne 13490
intro 13491
gen 13492
mp 3251 13452 13493
intro 13494
imp 3263 89
all 13496
imp 13497 89
imp 3235 13498
all 13499
imp 3248 89
all 13501
imp 13502 89
ind 3235
spec 13501 51 7171
mp 2770 13505 7171
intro 13506
mp 13503 13504 13507
imp 12990 89
all 13509
imp 13510 89
spec 13509 58 7171
* 241 112
s 13513
+ 13514 1
= 13515 10382
imp 13516 89
all 13517
imp 13518 89
+ 10387 13513
= 17 13520
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
imp 13519 13525
imp 13526 89
imp 13527 89
imp 12968 13528
imp 13529 89
imp 13530 89
imp 445 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 3282 13539
spec 3231 5 7171
spec 13540 1 13541
mp 3195 13542 7171
mp 3229 13512 13543
intro 13544
mp 13511 7171 13545
intro 13546
gen 13547
mp 3234 7171 13548
intro 13549
dne 13550
intro 13551
gen 13552
mp 13500 13508 13553
mp 3236 13495 13554
intro 13555
* 241 127
s 13557
+ 13558 1
= 13559 10382
imp 13560 89
all 13561
imp 13562 89
+ 10387 13557
= 17 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13563 13569
imp 13570 89
imp 13571 89
imp 12968 13572
imp 13573 89
imp 13574 89
imp 445 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
* 549 240
s 13584
+ 13585 1
= 13586 10557
imp 13587 89
all 13588
imp 13589 89
+ 10562 13584
= 17 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13590 13596
imp 13597 89
imp 13598 89
imp 13032 13599
imp 13600 89
imp 13601 89
imp 445 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
= 7 2898
imp 13611 89
all 13612
imp 13613 89
* 1 2898
+ 13615 5
= 548 13616
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
imp 13614 13621
imp 13622 89
imp 13623 307
imp 10551 13624
all 13625
all 13626
imp 13627 89
imp 13598 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
all 13634
imp 3028 307
imp 10695 13636
all 13637
all 13638
imp 13639 89
imp 10714 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
* 261 17
= 393 3116
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 3114 13654
imp 13655 89
imp 13656 307
imp 3108 13657
all 13658
all 13659
imp 13660 89
imp 3104 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
all 13669
all 13670
spec 3139 5 7171
spec 13671 1 13672
spec 3137 261 13673
spec 13648 13649 13674
* 1005 548
s 13676
+ 13677 1
= 13678 10701
imp 13679 89
all 13680
imp 13681 89
+ 10706 13676
= 17 13683
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 13682 13688
imp 13689 89
imp 13690 89
imp 13074 13691
imp 13692 89
imp 13693 89
imp 445 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
= 169 744
imp 13703 89
all 13704
imp 13705 89
imp 13706 470
all 13707
all 13708
* 2095 389
s 13710
+ 13711 1
s 2095
* 13713 5
s 13714
= 13712 13715
imp 13716 89
all 13717
imp 13718 89
* 1 13715
+ 13720 13710
= 17 13721
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 13719 13726
imp 13727 89
imp 13728 89
imp 13709 13729
imp 13730 89
imp 13731 89
imp 445 13732
imp 13733 89
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
= 112 438
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 437 13745
imp 13746 89
= 240 462
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 460 13752
imp 13753 89
imp 10940 13754
imp 10695 13755
all 13756
all 13757
= 112 13683
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13682 13763
imp 13764 89
imp 13765 89
imp 13758 13766
imp 13767 89
imp 13768 89
imp 13747 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
spec 13738 5 7171
spec 13772 1 7171
= 433 11404
imp 13777 89
all 13778
imp 13779 89
+ 11409 51
= 127 13781
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13780 13786
imp 13787 89
= 356 549
imp 13789 89
all 13790
imp 13791 89
= 356 1005
imp 13793 89
all 13794
imp 13795 89
* 51 127
s 13797
= 7 13798
imp 13799 89
all 13800
imp 13801 89
* 1 13798
+ 13803 5
= 240 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 13802 13809
imp 13810 89
imp 13811 11400
imp 13796 13812
spec 13626 0 7171
spec 13813 51 13814
spec 2774 240 7171
mp 13792 13815 13816
mp 13788 13817 7171
mp 445 7171 13818
= 5 389
imp 13820 89
* 454 240
s 13822
= 453 13823
imp 13824 89
all 13825
imp 13826 89
* 1 13823
+ 13828 451
= 548 13829
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
imp 13827 13834
imp 13835 89
+ 454 1
= 13837 2095
imp 13838 89
all 13839
imp 13840 89
+ 830 1
= 13842 2308
imp 13843 89
all 13844
imp 13845 89
* 830 548
s 13847
= 7 13848
imp 13849 89
all 13850
imp 13851 89
* 1 13848
+ 13853 5
= 389 13854
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 13852 13859
imp 13860 89
= 7 832
imp 13862 89
all 13863
imp 13864 89
+ 837 5
= 240 13866
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 13865 13871
imp 13872 89
imp 13861 13873
imp 13846 13874
imp 3123 13623
imp 13706 13876
all 13877
spec 13878 6 7171
spec 13875 58 13879
= 13842 6
imp 13881 89
all 13882
imp 13883 89
imp 11105 13884
spec 175 6 7171
spec 13885 389 13886
mp 544 13887 7171
mp 13841 13880 13888
= 372 393
imp 13890 89
all 13891
imp 13892 89
* 261 548
s 13894
= 7 13895
imp 13896 89
all 13897
imp 13898 89
* 1 13895
+ 13900 5
= 389 13901
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 13899 13906
imp 13907 89
= 13313 13848
imp 13909 89
all 13910
imp 13911 89
+ 13853 12806
= 389 13913
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 13912 13918
imp 13919 89
imp 13908 13920
imp 13893 13921
* 454 389
s 13923
= 453 13924
imp 13925 89
all 13926
imp 13927 89
* 1 13924
+ 13929 451
= 540 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 13928 13935
imp 13936 89
imp 3123 13937
imp 2194 13938
all 13939
spec 13940 5 7171
spec 13922 1 13941
mp 544 13942 7171
all 13878
= 169 627
imp 13945 89
all 13946
imp 13947 89
imp 13948 3156
all 13949
all 13950
= 372 2308
imp 13952 89
all 13953
imp 13954 89
imp 348 13908
imp 13955 13956
imp 13951 13957
= 169 772
imp 13959 89
all 13960
imp 13961 89
* 168 393
s 13963
= 7 13964
imp 13965 89
all 13966
imp 13967 89
* 1 13964
+ 13969 5
= 743 13970
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
imp 13968 13975
imp 13976 89
imp 13977 3123
imp 13962 13978
all 13979
all 13980
imp 13623 3123
imp 13706 13982
imp 13981 13983
all 13984
* 168 743
s 13986
= 7 13987
imp 13988 89
all 13989
imp 13990 89
* 1 13987
+ 13992 5
= 405 13993
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
imp 13991 13998
imp 13999 89
imp 14000 3155
imp 3013 14001
all 14002
all 14003
imp 3028 3155
imp 3163 14005
imp 14004 14006
all 14007
all 14008
* 168 405
s 14010
= 7 14011
imp 14012 89
all 14013
imp 14014 89
* 1 14011
+ 14016 5
= 398 14017
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 14015 14022
imp 14023 89
= 743 3021
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 3019 14029
imp 14030 89
imp 14024 14031
imp 3013 14032
all 14033
all 14034
= 540 3069
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 3067 14040
imp 14041 89
imp 14042 13977
imp 3163 14043
imp 14035 14044
all 14045
all 14046
all 14047
* 168 398
s 14049
= 7 14050
imp 14051 89
all 14052
imp 14053 89
* 1 14050
+ 14055 5
= 407 14056
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
imp 14054 14061
imp 14062 89
imp 14063 3028
imp 3013 14064
all 14065
all 14066
imp 3170 14000
imp 3163 14068
imp 14067 14069
all 14070
all 14071
all 14072
all 14073
= 400 3148
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
imp 3146 14079
imp 14080 89
imp 14081 3028
imp 3013 14082
all 14083
all 14084
= 398 3021
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
imp 3019 14090
imp 14091 89
imp 3170 14092
imp 3163 14093
imp 14085 14094
all 14095
all 14096
all 14097
all 14098
all 14099
spec 3179 240 7171
spec 14100 127 14101
spec 14074 112 14102
spec 14048 17 14103
spec 14009 1005 14104
spec 13985 5 14105
spec 13958 1 14106
mp 13944 14107 7171
mp 10551 14108 7171
mp 307 14109 7171
mp 13623 13943 14110
mp 13836 13889 14111
intro 14112
= 25 540
imp 14114 89
all 14115
imp 14116 89
imp 10481 89
imp 14118 11105
imp 121 14119
spec 210 5 7171
spec 14120 389 14121
= 372 6
imp 14123 89
all 14124
imp 14125 89
imp 14126 121
spec 2806 5 7171
spec 14127 389 14128
mp 10551 14129 7171
mp 14117 14122 14130
mp 13821 14131 7171
mp 544 14113 14132
mp 469 7171 14133
intro 14134
* 6 17
s 14136
+ 14137 1
s 6
* 14139 127
s 14140
= 14138 14141
imp 14142 89
all 14143
imp 14144 89
* 1 14141
+ 14146 14136
= 240 14147
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
imp 14145 14152
imp 14153 89
subst 13197 5 389 7171 13199
+ 3399 1
s 2308
* 14157 127
s 14158
= 14156 14159
imp 14160 89
all 14161
imp 14162 89
* 1 14159
+ 14164 3398
= 240 14165
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 14163 14170
imp 14171 89
* 2095 112
s 14173
= 7 14174
imp 14175 89
all 14176
imp 14177 89
* 1 14174
+ 14179 5
= 127 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14178 14185
imp 14186 89
= 3314 14174
imp 14188 89
all 14189
imp 14190 89
+ 14179 389
= 127 14192
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 14191 14197
imp 14198 89
* 2308 127
s 14200
= 2096 14201
imp 14202 89
all 14203
imp 14204 89
* 1 14201
+ 14206 540
= 240 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14205 14212
imp 14213 89
= 7 14201
imp 14215 89
all 14216
imp 14217 89
+ 14206 5
= 240 14219
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 14218 14224
imp 14225 89
imp 14226 9871
imp 14214 14227
* 744 240
s 14229
= 169 14230
imp 14231 89
all 14232
imp 14233 89
* 1 14230
+ 14235 17
= 548 14236
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 14234 14241
imp 14242 89
= 7 14230
imp 14244 89
all 14245
imp 14246 89
+ 14235 5
= 548 14248
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
imp 14247 14253
imp 14254 89
imp 14255 104
imp 14243 14256
all 14257
= 169 13895
imp 14259 89
all 14260
imp 14261 89
+ 13900 17
= 389 14263
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
imp 14262 14268
imp 14269 89
imp 13908 104
imp 14270 14271
all 14272
all 14273
= 540 329
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
imp 327 14279
imp 14280 89
= 540 341
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 340 14286
imp 14287 89
imp 14288 104
imp 14281 14289
all 14290
all 14291
all 14292
spec 354 112 7171
spec 14293 17 14294
spec 14274 389 14295
spec 14258 548 14296
spec 14228 1 14297
* 2095 240
s 14299
= 3314 14300
imp 14301 89
all 14302
imp 14303 89
* 1 14300
+ 14305 389
= 548 14306
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 14304 14311
imp 14312 89
= 2096 2095
imp 14314 89
all 14315
imp 14316 89
= 2309 2308
imp 14318 89
all 14319
imp 14320 89
* 2308 548
s 14322
= 7 14323
imp 14324 89
all 14325
imp 14326 89
* 1 14323
+ 14328 5
= 389 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14327 14334
imp 14335 89
imp 14336 14226
imp 14321 14337
spec 13878 389 7171
spec 14338 548 14339
spec 92 1005 7171
mp 14317 14340 14341
mp 14313 14342 7171
mp 14199 14298 14343
= 169 2942
imp 14345 89
all 14346
imp 14347 89
* 1 2942
+ 14349 17
= 240 14350
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 14348 14355
imp 14356 89
subst 14357 5 389 7171 7171
mp 14187 14344 14358
subst 14172 548 1 14359 7171
subst 14154 389 5 14155 14360
mp 469 7171 14361
intro 14362
mp 13821 14135 14363
intro 14364
dne 14365
intro 14366
intro 14367
gen 14368
gen 14369
mp 13032 7171 14370
mp 13598 14371 7171
intro 14372
mp 13601 13819 14373
intro 14374
mp 13604 13776 14375
intro 14376
mp 13774 13775 14377
intro 14378
intro 14379
mp 13627 7171 7171
intro 14381
intro 14382
mp 13629 7171 14383
intro 14384
dne 14385
mp 13627 14380 14386
intro 14387
mp 13598 7171 7171
intro 14389
intro 14390
mp 13629 7171 14391
intro 14392
dne 14393
mp 13598 14388 14394
intro 14395
mp 13630 14396 7171
mp 13740 7171 14397
intro 14398
gen 14399
mp 13632 7171 14400
intro 14401
dne 14402
mp 13702 7171 14403
intro 14404
gen 14405
mp 13635 13675 14406
intro 14407
dne 14408
intro 14409
mp 3104 7171 7171
intro 14411
intro 14412
mp 3185 7171 14413
intro 14414
dne 14415
mp 3104 14410 14416
intro 14417
mp 3183 7171 7171
intro 14419
intro 14420
mp 3185 7171 14421
intro 14422
dne 14423
mp 3183 14418 14424
intro 14425
mp 3186 7171 7171
intro 14427
intro 14428
mp 3188 7171 14429
intro 14430
dne 14431
mp 3186 14426 14432
intro 14433
mp 3188 7171 11350
intro 14435
dne 14436
mp 445 14434 14437
intro 14438
mp 3189 14439 7171
mp 13610 7171 14440
intro 14441
gen 14442
mp 3191 7171 14443
intro 14444
dne 14445
mp 13583 7171 14446
intro 14447
gen 14448
mp 3194 7171 14449
intro 14450
dne 14451
intro 14452
gen 14453
gen 14454
mp 3232 13556 14455
intro 14456
* 261 389
s 14458
= 7 14459
imp 14460 89
all 14461
imp 14462 89
* 1 14459
+ 14464 5
= 540 14465
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 14463 14470
imp 14471 89
imp 14472 89
all 14473
imp 3155 89
all 14475
imp 14476 89
= 743 300
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 298 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
all 14487
spec 2858 548 7171
spec 14488 240 14489
spec 14477 5 14490
= 169 14459
imp 14492 89
all 14493
imp 14494 89
+ 14464 17
= 540 14496
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
imp 14495 14501
imp 14502 89
* 238 540
s 14504
= 7 14505
imp 14506 89
all 14507
imp 14508 89
* 1 14505
+ 14510 5
= 393 14511
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 14509 14516
imp 14517 89
* 238 548
s 14519
= 169 14520
imp 14521 89
all 14522
imp 14523 89
* 1 14520
+ 14525 17
= 389 14526
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
imp 14524 14531
imp 14532 89
= 7 14520
imp 14534 89
all 14535
imp 14536 89
+ 14525 5
= 389 14538
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 14537 14543
imp 14544 89
imp 14545 104
imp 14533 14546
* 241 389
s 14548
= 169 14549
imp 14550 89
all 14551
imp 14552 89
* 1 14549
+ 14554 17
= 540 14555
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
imp 14553 14560
imp 14561 89
= 7 14549
imp 14563 89
all 14564
imp 14565 89
+ 14554 5
= 540 14567
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
imp 14566 14572
imp 14573 89
imp 14574 104
imp 14562 14575
all 14576
* 261 540
s 14578
= 169 14579
imp 14580 89
all 14581
imp 14582 89
* 1 14579
+ 14584 17
= 393 14585
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 14583 14590
imp 14591 89
= 7 14579
imp 14593 89
all 14594
imp 14595 89
+ 14584 5
= 393 14597
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 14596 14602
imp 14603 89
imp 14604 104
imp 14592 14605
all 14606
all 14607
= 743 329
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
imp 327 14613
imp 14614 89
= 743 341
imp 14616 89
all 14617
imp 14618 89
imp 14619 89
imp 340 14620
imp 14621 89
imp 14622 104
imp 14615 14623
all 14624
all 14625
all 14626
spec 354 240 7171
spec 14627 127 14628
spec 14608 17 14629
spec 14577 1 14630
spec 14547 5 14631
= 239 240
imp 14633 89
all 14634
imp 14635 89
imp 14518 14545
imp 14636 14637
imp 3108 13978
all 14639
spec 14640 17 7171
spec 14638 1 14641
mp 2271 14642 7171
mp 14472 14643 7171
mp 11060 14632 14644
mp 11238 14645 7171
subst 14518 1 5 14646 7171
mp 14503 7171 14647
intro 14648
gen 14649
mp 14474 14491 14650
intro 14651
dne 14652
intro 14653
intro 14654
intro 14655
gen 14656
gen 14657
gen 14658
gen 14659
gen 14660
gen 14661
gen 14662
mp 3180 14457 14663
intro 14664
imp 2885 2822
imp 2783 14666
all 14667
+ 240 17
+ 14669 1
= 14670 5
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
imp 14668 14675
imp 14676 89
imp 14677 89
imp 2783 14678
imp 14679 89
imp 14680 89
all 14681
+ 3509 1
= 14683 5
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 2825 14688
imp 14689 89
imp 14690 89
imp 2783 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
spec 2835 113 7171
spec 14696 5 14697
imp 3155 307
imp 3267 14699
all 14700
all 14701
imp 14702 89
imp 2413 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 3123 3076
imp 3108 14712
all 14713
all 14714
imp 14715 89
all 14716
imp 11534 2822
imp 2783 14718
all 14719
= 2102 5
imp 14721 89
all 14722
imp 14723 89
imp 3155 3076
imp 3267 14725
all 14726
all 14727
imp 14728 89
all 14729
imp 14730 89
imp 14724 14731
imp 14720 14732
imp 2783 14733
= 3758 5
imp 14735 89
all 14736
imp 14737 89
imp 13977 3076
imp 3013 14739
all 14740
all 14741
imp 14742 89
all 14743
imp 14744 89
imp 14738 14745
imp 2825 14746
imp 2783 14747
all 14748
= 405 3021
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 3019 14754
imp 14755 89
imp 14756 3076
imp 3013 14757
all 14758
all 14759
imp 14760 89
all 14761
imp 14762 89
imp 8904 14763
imp 2825 14764
imp 2783 14765
all 14766
all 14767
spec 3089 127 7171
spec 14768 112 14769
spec 14749 17 14770
spec 14734 1 14771
mp 2783 14772 7171
mp 14668 14773 7171
= 886 14669
imp 14775 89
all 14776
imp 14777 89
= 2102 3509
imp 14779 89
all 14780
imp 14781 89
imp 14687 14724
imp 14782 14783
= 3758 17
imp 14785 89
all 14786
imp 14787 89
imp 108 14738
imp 14788 14789
all 14790
+ 127 5
spec 125 127 7171
spec 14791 14792 14793
spec 14784 1 14794
= 14792 14792
spec 14776 5 7171
refl 14792
law 14798
mp 14796 14797 14799
intro 14800
mp 14778 14795 14801
mp 14674 14802 7171
mp 11529 14774 14803
= 474 551
imp 14805 89
all 14806
imp 14807 89
+ 556 240
= 17 14809
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
imp 14808 14814
imp 14815 89
imp 13977 307
imp 544 14817
all 14818
all 14819
imp 14820 89
imp 14816 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
= 239 13514
imp 14830 89
all 14831
imp 14832 89
* 1 13514
+ 14834 127
= 5 14835
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
imp 14833 14840
imp 14841 89
= 127 13616
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 13614 14847
imp 14848 89
= 112 13616
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
imp 13614 14854
imp 14855 89
imp 14849 14856
imp 3267 14857
all 14858
all 14859
imp 14860 89
imp 14842 14861
imp 14862 89
imp 14863 89
all 14864
imp 11534 2933
imp 2783 14866
all 14867
= 8 548
imp 14869 89
all 14870
imp 14871 89
imp 14872 2999
imp 2783 14873
all 14874
* 549 127
s 14876
= 169 14877
imp 14878 89
all 14879
imp 14880 89
* 1 14877
+ 14882 17
= 5 14883
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 14881 14888
imp 14889 89
= 240 3021
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
imp 3019 14895
imp 14896 89
imp 14897 3035
imp 544 14898
all 14899
all 14900
imp 14901 89
imp 14890 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 2818 14907
imp 14875 14908
imp 2995 14909
imp 2818 2889
imp 2783 14911
all 14912
= 5 11231
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
imp 11230 14918
imp 14919 89
= 548 3116
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
imp 3114 14925
imp 14926 89
= 112 3116
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 3114 14932
imp 14933 89
imp 14927 14934
imp 3013 14935
all 14936
all 14937
imp 14938 89
imp 14920 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 2885 14944
imp 14913 14945
imp 2881 14946
all 14947
spec 3051 1 7171
spec 3050 5 14949
spec 14948 112 14950
spec 14910 17 14951
mp 2779 14952 7171
mp 14868 14953 7171
= 14683 17
imp 14955 89
all 14956
imp 14957 89
= 113 3509
imp 14959 89
all 14960
imp 14961 89
= 128 11805
imp 14963 89
all 14964
imp 14965 89
+ 11805 1
= 14967 5
imp 14968 89
all 14969
imp 14970 89
imp 14971 3061
imp 14966 14972
= 886 17
imp 14974 89
all 14975
imp 14976 89
imp 108 11529
imp 14977 14978
all 14979
spec 125 17 7171
spec 14980 14669 14981
spec 14973 5 14982
+ 17 240
= 14984 14669
spec 14960 240 7171
= 113 11509
spec 15 17 7171
spec 14987 240 14988
mp 14985 14986 14989
intro 14990
mp 14962 14983 14991
mp 14958 14992 7171
mp 117 14954 14993
= 7181 1007
imp 14995 89
all 14996
imp 14997 89
+ 1012 548
= 17 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14998 15004
imp 15005 89
imp 14000 307
imp 985 15007
all 15008
all 15009
imp 15010 89
imp 15006 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
spec 15017 1 7171
imp 3155 14856
imp 3267 15021
all 15022
all 15023
imp 15024 89
imp 14842 15025
imp 15026 89
spec 14824 17 7171
mp 14842 7171 7171
= 240 13901
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 13899 15034
imp 15035 89
= 127 13901
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 13899 15041
imp 15042 89
imp 15036 15043
imp 4714 15044
= 240 3116
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
imp 3114 15050
imp 15051 89
imp 14927 15052
imp 985 15053
all 15054
spec 15055 5 7171
spec 15045 1 15056
mp 3267 15057 7171
* 261 393
s 15059
= 7 15060
imp 15061 89
all 15062
imp 15063 89
* 1 15060
+ 15065 5
= 743 15066
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
imp 15064 15071
imp 15072 89
imp 15073 15036
imp 4714 15074
imp 14000 14927
imp 985 15076
all 15077
spec 15078 5 7171
spec 15075 1 15079
mp 3267 15080 7171
mp 3155 15081 7171
mp 14849 15058 15082
intro 15083
intro 15084
gen 15085
gen 15086
mp 15024 15029 15087
intro 15088
mp 15027 15028 15089
intro 15090
mp 14826 15020 15091
intro 15092
intro 15093
mp 14860 7171 7171
intro 15095
intro 15096
mp 14862 7171 15097
intro 15098
dne 15099
mp 14860 15094 15100
intro 15101
intro 15029
intro 15103
mp 14862 7171 15104
intro 15105
dne 15106
mp 14842 15102 15107
intro 15108
mp 14863 15109 7171
mp 15019 7171 15110
intro 15111
gen 15112
mp 14865 14994 15113
intro 15114
dne 15115
mp 14829 7171 15116
intro 15117
gen 15118
mp 14717 14804 15119
intro 15120
dne 15121
intro 15122
mp 14674 7171 7171
intro 15124
intro 15125
mp 14676 7171 15126
intro 15127
dne 15128
mp 14674 15123 15129
intro 15130
mp 14668 7171 7171
intro 15132
intro 15133
mp 14676 7171 15134
intro 15135
dne 15136
mp 14668 15131 15137
intro 15138
mp 14677 7171 7171
intro 15140
intro 15141
mp 14679 7171 15142
intro 15143
dne 15144
mp 14677 15139 15145
intro 15146
mp 2783 7171 7171
intro 15148
intro 15149
mp 14679 7171 15150
intro 15151
dne 15152
mp 2783 15147 15153
intro 15154
mp 14680 15155 7171
mp 14711 7171 15156
intro 15157
gen 15158
mp 14682 14698 15159
intro 15160
dne 15161
gen 15162
gen 15163
gen 15164
gen 15165
mp 3140 14665 15166
intro 15167
= 169 127
imp 15169 89
all 15170
imp 15171 89
imp 3123 14856
imp 15172 15173
all 15174
all 15175
imp 15176 89
all 15177
imp 15178 89
imp 2818 15179
all 15180
= 25 17
imp 15182 89
all 15183
imp 15184 89
spec 15180 5 7171
spec 92 5 7171
mp 15185 15186 15187
intro 15188
= 169 238
imp 15190 89
all 15191
imp 15192 89
imp 15193 15173
all 15194
all 15195
imp 15196 89
all 15197
imp 15198 89
imp 2940 15199
imp 15180 15200
all 15201
= 2 17
imp 15203 89
all 15204
imp 15205 89
imp 2755 3077
all 15207
all 15208
imp 15209 89
all 15210
imp 15211 89
imp 15206 15212
ind 15180
= 0 300
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 298 15219
imp 15220 89
imp 13623 15221
imp 2755 15222
all 15223
all 15224
spec 15210 0 7171
= 169 17
imp 15227 89
all 15228
imp 15229 89
spec 181 5 7171
= 372 0
imp 15232 89
all 15233
imp 15234 89
imp 97 11105
imp 15235 15236
spec 11118 0 11119
spec 15237 5 15238
mp 2755 15239 7171
spec 97 5 7171
mp 15206 15240 15241
mp 15230 15231 15242
intro 15243
dne 15244
intro 15245
intro 15246
gen 15247
gen 15248
mp 15225 15226 15249
intro 15250
intro 15251
mp 15213 15214 15252
mp 2818 7171 7171
= 169 241
imp 15255 89
all 15256
imp 15257 89
imp 3155 3035
imp 15258 15259
all 15260
all 15261
imp 15262 89
all 15263
imp 15264 89
imp 13908 89
all 15266
imp 3123 89
all 15268
imp 15269 89
= 393 300
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 298 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
all 15280
spec 2858 240 7171
spec 15281 127 15282
spec 15270 5 15283
imp 13977 14934
imp 3199 15285
all 15286
all 15287
imp 15288 89
all 15289
imp 15290 89
* 238 240
s 15292
= 169 15293
imp 15294 89
all 15295
imp 15296 89
* 1 15293
+ 15298 17
= 5 15299
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
imp 15297 15304
imp 15305 89
imp 15052 14934
imp 3108 15307
all 15308
all 15309
imp 15310 89
imp 15306 15311
imp 15312 89
imp 15313 89
all 15314
= 356 240
imp 15316 89
all 15317
imp 15318 89
= 59 548
imp 15320 89
all 15321
imp 15322 89
imp 11534 15323
imp 2783 15324
all 15325
* 241 548
s 15327
= 169 15328
imp 15329 89
all 15330
imp 15331 89
* 1 15328
+ 15333 17
= 5 15334
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
imp 15332 15339
imp 15340 89
= 548 3148
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
imp 3146 15346
imp 15347 89
= 112 3148
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
imp 3146 15353
imp 15354 89
imp 15348 15355
imp 3267 15356
all 15357
all 15358
imp 15359 89
imp 15341 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 11534 15365
imp 15326 15366
imp 15319 15367
= 356 548
imp 15369 89
all 15370
imp 15371 89
= 59 389
imp 15373 89
all 15374
imp 15375 89
imp 2818 15376
imp 2783 15377
all 15378
= 5 14496
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
imp 14495 15384
imp 15385 89
= 389 13970
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 13968 15391
imp 15392 89
= 112 13970
imp 15394 89
all 15395
imp 15396 89
imp 15397 89
imp 13968 15398
imp 15399 89
imp 15393 15400
imp 3013 15401
all 15402
all 15403
imp 15404 89
imp 15386 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
imp 14872 15410
imp 15379 15411
imp 15372 15412
all 15413
= 540 3021
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 3019 15419
imp 15420 89
imp 15421 3035
imp 3013 15422
all 15423
all 15424
imp 15425 89
imp 3009 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 2818 15431
imp 3002 15432
imp 2995 15433
all 15434
all 15435
spec 3051 5 7171
spec 15436 112 15437
spec 15414 17 15438
spec 15368 1 15439
mp 2881 15440 7171
= 8 389
imp 15442 89
all 15443
imp 15444 89
imp 15445 15323
imp 2783 15446
spec 15447 1 7171
mp 2783 15448 7171
= 128 548
imp 15450 89
all 15451
imp 15452 89
= 25 240
imp 15454 89
all 15455
imp 15456 89
imp 11529 108
imp 15457 15458
spec 125 1 7171
spec 124 112 15460
spec 15459 240 15461
mp 2885 15462 7171
mp 15453 15463 7171
mp 14872 15449 15464
intro 15465
intro 15466
gen 15467
mp 2892 15441 15468
= 3758 127
imp 15470 89
all 15471
imp 15472 89
imp 8904 108
imp 14117 15474
spec 124 548 15460
spec 15475 112 15476
* 238 389
s 15478
= 7 15479
imp 15480 89
all 15481
imp 15482 89
* 1 15479
+ 15484 5
= 540 15485
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
imp 15483 15490
imp 15491 89
= 8 540
imp 15493 89
all 15494
imp 15495 89
imp 15492 15496
= 8 393
imp 15498 89
all 15499
imp 15500 89
imp 3155 15501
all 15502
= 8 743
imp 15504 89
all 15505
imp 15506 89
imp 14484 15507
all 15508
all 15509
spec 3056 548 7171
spec 15510 240 15511
spec 15503 17 15512
spec 15497 1 15513
mp 13908 15514 7171
mp 15445 15477 15515
mp 15473 15516 7171
mp 2885 15469 15517
imp 14000 15355
imp 10376 15519
all 15520
all 15521
imp 15522 89
all 15523
imp 15524 89
spec 15523 1 7171
= 5 240
imp 15527 89
= 372 389
imp 15529 89
all 15530
imp 15531 89
= 548 14597
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 14596 15537
imp 15538 89
= 127 14597
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 14596 15544
imp 15545 89
imp 15539 15546
imp 15532 15547
= 240 13970
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
imp 13968 15553
imp 15554 89
imp 15393 15555
imp 544 15556
all 15557
spec 15558 5 7171
spec 15548 1 15559
mp 3108 15560 7171
* 261 743
s 15562
= 7 15563
imp 15564 89
all 15565
imp 15566 89
* 1 15563
+ 15568 5
= 405 15569
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 15567 15574
imp 15575 89
imp 15576 15539
imp 15532 15577
imp 14024 15393
imp 544 15579
all 15580
spec 15581 5 7171
spec 15578 1 15582
mp 3108 15583 7171
mp 13977 15584 7171
mp 15052 15561 15585
intro 15586
spec 14120 240 14121
spec 14127 240 14128
mp 3199 15589 7171
mp 12462 15588 15590
mp 15528 15591 7171
mp 3108 15587 15592
mp 14934 7171 15593
intro 15594
* 6 540
s 15596
= 169 15597
imp 15598 89
all 15599
imp 15600 89
* 1 15597
+ 15602 17
= 127 15603
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
imp 15601 15608
imp 15609 89
subst 13197 5 240 7171 13199
* 549 393
s 15612
= 7 15613
imp 15614 89
all 15615
imp 15616 89
* 1 15613
+ 15618 5
= 743 15619
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
imp 15617 15624
imp 15625 89
* 1005 540
s 15627
= 7 15628
imp 15629 89
all 15630
imp 15631 89
* 1 15628
+ 15633 5
= 127 15634
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
imp 15632 15639
imp 15640 89
= 239 15613
imp 15642 89
all 15643
imp 15644 89
+ 15618 127
= 743 15646
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
imp 15645 15651
imp 15652 89
= 474 3832
imp 15654 89
all 15655
imp 15656 89
+ 3837 240
= 405 15658
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
imp 15657 15663
imp 15664 89
= 7 3832
imp 15666 89
all 15667
imp 15668 89
+ 3837 5
= 405 15670
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 15669 15675
imp 15676 89
imp 15677 10002
imp 15665 15678
* 2095 405
s 15680
= 169 15681
imp 15682 89
all 15683
imp 15684 89
* 1 15681
+ 15686 17
= 398 15687
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
imp 15685 15692
imp 15693 89
= 7 15681
imp 15695 89
all 15696
imp 15697 89
+ 15686 5
= 398 15699
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
imp 15698 15704
imp 15705 89
imp 15706 104
imp 15694 15707
all 15708
* 261 398
s 15710
= 169 15711
imp 15712 89
all 15713
imp 15714 89
* 1 15711
+ 15716 17
= 407 15717
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 15715 15722
imp 15723 89
= 7 15711
imp 15725 89
all 15726
imp 15727 89
+ 15716 5
= 407 15729
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
imp 15728 15734
imp 15735 89
imp 15736 104
imp 15724 15737
all 15738
all 15739
= 400 329
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 327 15745
imp 15746 89
= 400 341
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
imp 340 15752
imp 15753 89
imp 15754 104
imp 15747 15755
all 15756
all 15757
all 15758
spec 354 393 7171
spec 15759 540 15760
spec 15740 240 15761
spec 15709 112 15762
spec 15679 1 15763
mp 15653 15764 7171
mp 15626 15765 7171
subst 15641 112 1 15766 7171
intro 15767
* 6 743
s 15769
= 169 15770
imp 15771 89
all 15772
imp 15773 89
* 1 15770
+ 15775 17
= 405 15776
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
imp 15774 15781
imp 15782 89
subst 9313 240 5 15611 9546
subst 15783 5 240 15784 7171
mp 15626 15768 15785
subst 15610 240 5 15611 15786
mp 14934 7171 15787
intro 15788
mp 15528 15595 15789
intro 15790
dne 15791
intro 15792
intro 15793
gen 15794
gen 15795
mp 15288 15526 15796
intro 15797
intro 15798
mp 15310 7171 7171
intro 15800
intro 15801
mp 15312 7171 15802
intro 15803
dne 15804
mp 15310 15799 15805
intro 15806
mp 15306 7171 7171
intro 15808
intro 15809
mp 15312 7171 15810
intro 15811
dne 15812
mp 15306 15807 15813
intro 15814
mp 15313 15815 7171
mp 15525 7171 15816
intro 15817
gen 15818
mp 15315 15518 15819
intro 15820
dne 15821
mp 15291 7171 15822
intro 15823
gen 15824
mp 15267 15284 15825
intro 15826
dne 15827
mp 15265 7171 15828
intro 15829
gen 15830
mp 15178 15254 15831
intro 15832
dne 15833
intro 15834
= 25 168
imp 15836 89
all 15837
imp 15838 89
imp 186 108
imp 15839 15840
spec 124 193 15460
spec 15841 17 15842
spec 102 1 7171
mp 102 15843 15844
mp 2940 15845 7171
mp 2818 15835 15846
intro 15847
intro 15848
gen 15849
mp 15202 15253 15850
mp 15181 15189 15851
intro 15852
intro 15853
intro 15854
gen 15855
gen 15856
gen 15857
gen 15858
mp 3090 15168 15859
intro 15860
mp 304 7171 7171
intro 15862
intro 15863
mp 306 7171 15864
intro 15865
dne 15866
+ 5 299
= 15868 127
spec 15455 299 7171
* 5 323
+ 17 15871
= 15872 1
subst 9551 127 300 7171 9921
= 25 42
spec 15 5 7171
spec 15875 299 15876
subst 15873 300 127 15874 15877
mp 15869 15870 15878
intro 15879
mp 15457 7171 15880
intro 15881
gen 15882
mp 303 15867 15883
intro 15884
dne 15885
intro 15886
gen 15887
gen 15888
gen 15889
gen 15890
mp 3057 15861 15891
intro 15892
= 7 127
imp 15894 89
all 15895
imp 15896 89
* 6 240
s 15898
* 15899 1
* 15293 17
s 15901
= 15900 15902
imp 15903 89
all 15904
imp 15905 89
imp 15897 15906
all 15907
imp 15908 89
all 15909
imp 204 2889
imp 2783 15911
all 15912
* 6 548
s 15914
* 15915 1
* 13895 17
s 15917
= 15916 15918
imp 15919 89
all 15920
imp 15921 89
imp 2940 15922
all 15923
imp 15924 89
all 15925
imp 15926 89
imp 15913 15927
imp 2881 15928
spec 2957 17 7171
spec 15929 5 15930
mp 2995 15931 7171
mp 3002 15932 7171
= 372 15293
imp 15934 89
all 15935
imp 15936 89
+ 15298 112
= 5 15938
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
imp 15937 15943
imp 15944 89
imp 3123 14934
imp 3108 15946
all 15947
all 15948
imp 15949 89
imp 15945 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
* 323 5
s 15956
* 322 240
+ 15958 17
* 15957 15959
+ 240 15960
= 15961 329
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
imp 327 15966
imp 15967 89
* 15328 112
s 15969
* 15327 389
+ 15971 127
* 15970 15972
+ 389 15973
= 15974 3021
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 3019 15979
imp 15980 89
imp 3028 15981
imp 3013 15982
all 15983
all 15984
imp 15985 89
imp 15968 15986
imp 15987 89
s 308
* 293 127
+ 15990 5
* 15989 15991
+ 127 15992
spec 15953 15993 7171
= 25 322
imp 15995 89
all 15996
imp 15997 89
imp 121 14126
spec 175 5 7171
spec 15999 293 16000
= 128 322
imp 16002 89
all 16003
imp 16004 89
= 25 127
imp 16006 89
all 16007
imp 16008 89
= 113 240
imp 16010 89
all 16011
imp 16012 89
imp 11529 121
imp 16013 16014
= 128 17
imp 16016 89
all 16017
imp 16018 89
imp 108 3061
imp 16019 16020
all 16021
spec 125 5 7171
spec 16022 112 16023
spec 16015 293 16024
mp 16009 16025 7171
+ 13797 1
= 16027 322
imp 16028 89
all 16029
imp 16030 89
= 128 13797
imp 16032 89
all 16033
imp 16034 89
* 51 240
= 886 16036
imp 16037 89
all 16038
imp 16039 89
+ 16036 1
= 16041 5
imp 16042 89
all 16043
imp 16044 89
imp 16045 11529
imp 16040 16046
= 2102 17
imp 16048 89
all 16049
imp 16050 89
imp 108 14724
imp 16051 16052
all 16053
spec 125 112 7171
spec 16054 11403 16055
spec 16047 293 16056
= 112 11403
imp 10002 11529
spec 110 112 7171
spec 16059 11403 16060
= 1 13797
spec 56 112 7171
refl 11403
law 16064
subst 16062 11403 112 16063 16065
mp 16058 16061 16066
mp 16035 16057 16067
= 128 127
imp 16069 89
all 16070
imp 16071 89
= 16041 246
imp 16073 89
all 16074
imp 16075 89
imp 11529 16076
imp 13208 16077
= 356 241
imp 16079 89
all 16080
imp 16081 89
+ 11003 1
= 16083 2399
imp 16084 89
all 16085
imp 16086 89
imp 108 16087
imp 16082 16088
all 16089
= 16083 148
imp 16091 89
all 16092
imp 16093 89
imp 108 16094
imp 2995 16095
all 16096
all 16097
spec 157 51 7171
spec 16098 168 16099
spec 16090 112 16100
spec 16078 112 16101
mp 13204 16102 13217
spec 92 112 7171
mp 16072 16103 16104
mp 16031 16068 16105
mp 16005 16026 16106
mp 15998 16001 16107
mp 327 7171 16108
* 1 15991
+ 16110 127
* 16111 294
+ 16112 5
= 15993 16113
spec 15963 16111 7171
s 2972
* 16116 15959
+ 240 16117
* 1 15959
+ 16119 240
* 16120 323
+ 16121 17
= 16118 16122
* 15293 1
s 16124
* 15292 548
+ 16126 5
* 16125 16127
+ 548 16128
* 1 16127
+ 16130 548
* 16131 15293
+ 16132 5
= 16129 16133
all 16134
* 15328 1
s 16136
* 15327 17
+ 16138 5
* 16137 16139
+ 17 16140
* 1 16139
+ 16142 17
* 16143 15328
+ 16144 5
= 16141 16145
all 16146
all 16147
spec 2970 293 7171
spec 16148 127 16149
spec 16135 5 16150
spec 16123 1 16151
mp 16114 16115 16152
intro 16153
mp 15965 16109 16154
intro 16155
mp 15968 7171 16156
* 3015 1
= 16158 15973
imp 16159 89
all 16160
imp 16161 89
* 14459 1
= 16163 5
imp 16164 89
all 16165
imp 16166 89
= 8919 14496
imp 16168 89
all 16169
imp 16170 89
imp 16171 89
imp 14495 16172
imp 16173 89
imp 16167 16174
imp 14503 16175
+ 16126 112
* 15902 16177
= 169 14505
imp 16179 89
all 16180
imp 16181 89
+ 14510 17
= 393 16183
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
imp 16182 16188
imp 16189 89
* 14505 1
= 16191 5
imp 16192 89
all 16193
imp 16194 89
+ 393 5
= 16196 16183
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
imp 16182 16201
imp 16202 89
imp 16195 16203
imp 16190 16204
all 16205
= 169 15060
imp 16207 89
all 16208
imp 16209 89
+ 15065 17
= 743 16211
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
imp 16210 16216
imp 16217 89
* 15060 1
= 16219 5
imp 16220 89
all 16221
imp 16222 89
+ 743 5
= 16224 16211
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
imp 16210 16229
imp 16230 89
imp 16223 16231
imp 16218 16232
all 16233
all 16234
= 405 329
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 327 16240
imp 16241 89
+ 405 5
= 16243 329
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
imp 327 16248
imp 16249 89
imp 2976 16250
imp 16242 16251
all 16252
all 16253
all 16254
spec 2990 548 7171
spec 16255 240 16256
spec 16235 5 16257
spec 16206 1 16258
spec 16176 16178 16259
mp 3028 16260 7171
= 16158 15970
imp 16262 89
all 16263
imp 16264 89
* 549 389
s 16266
* 16267 127
s 16268
= 16163 16269
imp 16270 89
all 16271
imp 16272 89
* 16269 5
= 16163 16274
imp 16275 89
all 16276
imp 16277 89
imp 16273 16278
= 16191 17
imp 16280 89
all 16281
imp 16282 89
= 16191 69
imp 16284 89
all 16285
imp 16286 89
imp 16283 16287
all 16288
spec 2803 15899 7171
spec 16289 15902 16290
spec 16279 16177 16291
* 6 389
s 16293
* 16294 1
= 16295 16269
imp 16296 89
all 16297
imp 16298 89
imp 2417 16299
spec 16300 5 7171
mp 3013 16301 7171
mp 16265 16292 16302
mp 16162 16261 16303
intro 16304
intro 16305
gen 16306
gen 16307
mp 15985 16157 16308
intro 16309
mp 15988 15994 16310
intro 16311
mp 15955 7171 16312
intro 16313
gen 16314
mp 15910 15933 16315
intro 16316
dne 16317
intro 16318
intro 16319
intro 16320
gen 16321
gen 16322
gen 16323
gen 16324
mp 3052 15893 16325
intro 16326
mp 327 7171 7171
intro 16328
intro 16329
mp 335 7171 16330
intro 16331
dne 16332
mp 327 7171 16333
mp 333 7171 7171
intro 16335
intro 16336
mp 335 7171 16337
intro 16338
dne 16339
+ 548 17
= 16341 15938
imp 16342 89
all 16343
imp 16344 89
= 16124 17
imp 16346 89
all 16347
+ 15333 127
= 390 16349
imp 16350 89
all 16351
imp 16352 89
* 8 15293
+ 16354 112
= 16341 16355
spec 16351 8 7171
* 18 15328
+ 16358 127
= 11509 16359
* 5 15293
+ 16361 112
subst 9851 548 16362 7171 9916
* 17 15328
+ 16364 127
+ 16365 1
= 16366 16359
* 15328 5
= 1 16368
refl 16124
law 16370
subst 16369 16124 17 7171 16371
subst 10086 17 16124 16372 10187
+ 16365 16368
= 16374 1
* 127 240
* 1 16376
* 5 16376
+ 10792 112
+ 16378 16379
+ 5 16380
+ 9309 16381
+ 16377 16382
+ 1 16383
= 1 16359
= 16359 1
+ 16378 10792
+ 5 16387
+ 9309 16388
+ 16377 16389
+ 1 16390
+ 16391 112
* 240 548
* 5 16393
* 17 16393
+ 16395 10793
+ 17 16396
+ 3634 16397
+ 16394 16398
+ 5 16399
+ 16400 127
= 16401 1
+ 16390 112
+ 1 16403
+ 16399 127
+ 5 16405
= 16406 8
= 16405 1
+ 16389 112
+ 16377 16409
+ 16398 127
+ 16394 16411
+ 16394 1
= 16412 16413
= 16411 1
+ 16388 112
+ 9309 16416
+ 16397 127
+ 3634 16418
+ 3634 1
= 16419 16420
= 16418 1
+ 16387 112
+ 5 16423
+ 16396 127
+ 17 16425
= 16426 25
+ 16396 1
+ 10793 1
+ 16395 16429
= 16428 16430
* 548 389
* 112 16432
+ 16433 5
+ 16434 1
+ 16433 8
= 16435 16436
all 16437
spec 23 16378 7171
spec 16438 10792 16439
spec 16431 112 16440
refl 16424
law 16442
subst 16427 16423 16380 16441 16443
+ 16397 1
+ 17 16428
= 16445 16446
+ 112 8
= 159 16448
all 16449
spec 23 5 7171
spec 16450 16387 16451
spec 16447 112 16452
subst 16422 16424 16381 16444 16453
refl 16417
law 16455
subst 16421 16416 16381 16454 16456
+ 16398 1
+ 3634 16445
= 16458 16459
+ 12334 5
+ 16461 1
+ 12334 8
= 16462 16463
all 16464
spec 23 9309 7171
spec 16465 16388 16466
spec 16460 112 16467
subst 16415 16417 16382 16457 16468
refl 16410
law 16470
subst 16414 16409 16382 16469 16471
+ 16399 1
+ 16394 16458
= 16473 16474
* 17 16432
+ 16476 5
+ 16477 1
+ 16476 8
= 16478 16479
all 16480
spec 23 16377 7171
spec 16481 16389 16482
spec 16475 112 16483
subst 16408 16410 16383 16472 16484
refl 16404
law 16486
subst 16407 16403 16383 16485 16487
+ 16400 1
+ 5 16473
= 16489 16490
spec 23 1 7171
spec 22 16390 16492
spec 16491 112 16493
subst 16402 16404 16384 16488 16494
= 16359 12835
= 16358 1
+ 16376 240
+ 51 16498
* 13 16499
+ 5 17
+ 16393 548
+ 51 16502
* 16501 16503
= 16504 1
+ 16377 9309
+ 1 16506
+ 16507 16388
+ 16394 3634
+ 5 16509
+ 16510 16397
= 16511 1
+ 16506 16388
+ 1 16513
+ 16509 16397
+ 5 16515
= 16516 8
+ 16509 1
+ 16394 16420
= 16518 16519
spec 16481 9309 16482
spec 16520 16388 16521
refl 16514
law 16523
subst 16517 16513 16390 16522 16524
+ 16510 1
+ 5 16518
= 16526 16527
spec 22 16506 16492
spec 16528 16388 16529
subst 16512 16514 16391 16525 16530
* 1 16499
* 5 16499
+ 16532 16533
* 5 16503
* 17 16503
+ 16535 16536
= 16537 1
+ 16507 16533
+ 16510 16536
= 16540 16526
= 16536 1
* 5 51
* 5 16498
+ 16543 16544
* 17 51
* 17 16502
+ 16546 16547
= 16548 1
+ 5 16544
+ 17 16547
= 16551 25
+ 16393 1
* 17 16553
+ 16395 70
= 16554 16555
* 112 8
+ 148 2792
= 16557 16558
all 16559
spec 74 5 7171
spec 16560 16376 16561
spec 16556 240 16562
refl 16550
law 16564
subst 16552 16544 16387 16563 16565
+ 1 16547
= 16548 16567
spec 53 5 7171
refl 16545
law 16570
subst 16568 16543 5 16569 16571
subst 16549 16550 16388 16566 16572
* 17 356
+ 16546 70
= 16574 16575
spec 16560 51 16561
spec 16576 16498 16577
subst 16542 16545 16388 16573 16578
refl 16539
law 16580
subst 16541 16533 16388 16579 16581
+ 1 16536
= 16537 16583
= 16535 1
* 1 16498
+ 52 16586
* 5 16502
+ 16543 16588
= 16589 1
+ 1 16586
+ 5 16588
= 16592 8
* 5 16553
+ 16394 59
= 16594 16595
spec 74 1 7171
spec 73 16376 16597
spec 16596 240 16598
refl 16591
law 16600
subst 16593 16586 16506 16599 16601
+ 1 16588
= 16589 16603
spec 53 1 7171
refl 16587
law 16606
subst 16604 52 1 16605 16607
subst 16590 16591 16507 16602 16608
* 5 356
+ 16543 59
= 16610 16611
spec 73 51 16597
spec 16612 16498 16613
subst 16585 16587 16507 16609 16614
refl 16534
law 16616
subst 16584 16532 16507 16615 16617
subst 16538 16539 16508 16582 16618
* 16501 1
+ 59 70
= 16620 16621
spec 80 1 7171
spec 79 5 16623
spec 16622 16499 16624
subst 16505 16534 16508 16619 16625
subst 16505 16508 16391 16531 16626
* 13 15293
* 16501 15328
= 16629 16620
= 15328 1
+ 16498 51
+ 16502 51
= 16633 1
+ 51 240
+ 16376 16635
+ 16393 356
+ 51 16553
= 16637 16638
+ 16432 8
+ 16432 1
+ 5 16641
= 16640 16642
all 16643
spec 34 16376 7171
spec 16644 51 16645
spec 16639 240 16646
+ 240 51
+ 16376 16648
+ 548 51
+ 16393 16650
= 16651 16553
+ 1 548
= 2102 16653
spec 15 240 7171
spec 16654 51 16655
refl 16649
law 16657
subst 16652 16648 16635 16656 16658
+ 16502 1
+ 16393 2102
= 16660 16661
+ 16432 5
+ 16663 1
= 16664 16640
all 16665
spec 23 16376 7171
spec 16666 240 16667
spec 16662 51 16668
subst 16634 16649 16636 16659 16669
subst 16634 16636 16499 16647 16670
s 16498
= 1 16633
+ 16498 0
s 16674
+ 16502 0
s 16676
= 16677 193
add0 16498
law 16679
refl 16675
law 16681
subst 16678 16674 16498 16680 16682
addS 16498 0
law 16684
subst 16634 16675 16672 16683 16685
refl 16632
law 16687
subst 16673 16632 16672 16686 16688
= 15328 193
= 15327 1
+ 51 127
* 16692 240
* 16635 548
= 16694 1
+ 240 16376
spec 16654 16376 16655
+ 16036 16376
* 51 548
+ 16699 16393
+ 1 16393
= 16700 16701
spec 56 240 7171
refl 16698
law 16704
subst 16702 16036 240 16703 16705
* 16635 1
* 240 1
+ 55 16708
= 16707 16709
+ 51 5
* 16711 1
+ 55 59
= 16712 16713
all 16714
spec 80 51 7171
spec 16715 127 16716
spec 16710 240 16717
subst 16695 16698 16696 16706 16718
subst 16695 16696 16498 16697 16719
= 15327 10648
= 241 1
+ 127 51
= 886 12840
spec 15 127 7171
spec 16724 51 16725
= 1 16648
= 16648 1
+ 127 0
s 16729
+ 240 0
s 16731
= 16732 193
add0 127
law 16734
refl 16730
law 16736
subst 16733 16729 127 16735 16737
addS 127 0
law 16739
subst 16728 16730 238 16738 16740
refl 16723
law 16742
subst 16727 16723 238 16741 16743
subst 16722 16723 16692 16726 16744
refl 15292
law 16746
subst 16721 238 16692 16745 16747
subst 16691 16693 16498 16720 16748
refl 15293
law 16750
subst 16690 15292 16498 16749 16751
subst 16631 16672 16632 16689 16752
subst 16631 16632 16499 16671 16753
refl 16628
law 16755
subst 16630 15293 16499 16754 16756
= 16358 15333
spec 15875 1 15876
refl 16354
law 16760
subst 16758 8 13 16759 16761
subst 16497 16628 16500 16757 16762
subst 16497 16500 16391 16627 16763
refl 16355
law 16765
subst 16496 16354 16391 16764 16766
subst 16386 16392 16384 16495 16767
subst 16385 16355 16384 16768 16766
+ 16381 16507
+ 10793 127
+ 16395 16771
+ 17 16772
+ 16773 16510
= 16774 1
+ 9309 16380
+ 16377 16776
+ 1 16777
+ 5 16778
+ 3634 16772
+ 16394 16780
+ 5 16781
+ 17 16782
= 16783 1
+ 5 16777
+ 1 16785
+ 17 16781
+ 5 16787
= 16788 8
= 16787 1
+ 5 16776
+ 16377 16791
+ 17 16780
+ 16394 16793
= 16794 16413
+ 17 16420
+ 3634 25
= 16796 16797
+ 5 113
= 16448 16799
all 16800
spec 34 5 7171
spec 16801 9309 16802
spec 16798 16380 16803
refl 16792
law 16805
subst 16795 16791 16382 16804 16806
+ 17 16413
+ 16394 25
= 16808 16809
spec 16801 16377 16802
spec 16810 16776 16811
subst 16790 16792 16383 16807 16812
refl 16786
law 16814
subst 16789 16785 16383 16813 16815
spec 16801 1 16802
spec 32 16777 16817
subst 16784 16786 16384 16816 16818
+ 16380 16507
+ 5 16820
+ 16772 16510
+ 17 16822
= 16823 25
= 16822 1
+ 9309 16379
+ 16377 16826
+ 1 16827
+ 16378 16828
+ 3634 16771
+ 16394 16830
+ 5 16831
+ 16395 16832
= 16833 1
+ 16378 16827
+ 1 16835
+ 16395 16831
+ 5 16837
= 16838 8
= 16837 1
+ 16378 16826
+ 16377 16841
+ 16395 16830
+ 16394 16843
= 16844 16413
+ 16395 16420
+ 16395 1
+ 3634 16847
= 16846 16848
+ 16433 1
+ 5 16850
= 16436 16851
all 16852
spec 34 16378 7171
spec 16853 9309 16854
spec 16849 16379 16855
refl 16842
law 16857
subst 16845 16841 16776 16856 16858
+ 16395 16413
+ 16394 16847
= 16860 16861
spec 16853 16377 16854
spec 16862 16826 16863
subst 16840 16842 16777 16859 16864
refl 16836
law 16866
subst 16839 16835 16777 16865 16867
+ 16395 8
+ 5 16847
= 16869 16870
spec 16853 1 16854
spec 16871 16827 16872
subst 16834 16836 16778 16868 16873
+ 16379 16507
+ 16378 16875
+ 16771 16510
+ 16395 16877
= 16878 16847
= 16877 1
+ 9309 112
+ 16377 16881
+ 1 16882
+ 10792 16883
+ 3634 127
+ 16394 16885
+ 5 16886
+ 10793 16887
= 16888 1
+ 10792 16882
+ 1 16890
+ 10793 16886
+ 5 16892
= 16893 8
= 16892 1
+ 10792 16881
+ 16377 16896
+ 10793 16885
+ 16394 16898
= 16899 16413
+ 10793 16420
+ 3634 16429
= 16901 16902
* 112 389
+ 16904 8
+ 16904 1
+ 5 16906
= 16905 16907
all 16908
spec 34 10792 7171
spec 16909 9309 16910
spec 16903 112 16911
refl 16897
law 16913
subst 16900 16896 16826 16912 16914
+ 10793 16413
+ 16394 16429
= 16916 16917
spec 16909 16377 16910
spec 16918 16881 16919
subst 16895 16897 16827 16915 16920
refl 16891
law 16922
subst 16894 16890 16827 16921 16923
+ 10793 8
+ 5 16429
= 16925 16926
spec 16909 1 16910
spec 16927 16882 16928
subst 16889 16891 16828 16924 16929
+ 112 16507
+ 10792 16931
+ 127 16510
+ 10793 16933
= 16934 16429
= 16933 1
+ 112 16506
+ 1 16937
+ 127 16509
+ 5 16939
= 16940 8
= 16939 1
+ 112 9309
+ 16377 16943
+ 127 3634
+ 16394 16945
= 16946 16413
= 128 12835
spec 15 112 7171
spec 16948 9309 16949
refl 16944
law 16951
subst 16947 16943 16881 16950 16952
+ 127 16413
+ 16394 128
= 16954 16955
+ 240 8
+ 5 886
= 16957 16958
all 16959
spec 34 112 7171
spec 16960 16377 16961
spec 16956 9309 16962
subst 16942 16944 16882 16953 16963
refl 16938
law 16965
subst 16941 16937 16882 16964 16966
+ 127 8
+ 5 128
= 16968 16969
spec 16960 1 16961
spec 16970 16506 16971
subst 16936 16938 16883 16967 16972
refl 16932
law 16974
subst 16935 16931 16883 16973 16975
+ 16771 1
+ 10793 128
= 16977 16978
+ 16904 5
+ 16980 1
= 16981 16905
all 16982
spec 23 10792 7171
spec 16983 112 16984
spec 16979 16507 16985
subst 16880 16932 16884 16976 16986
subst 16880 16884 16828 16930 16987
refl 16876
law 16989
subst 16879 16875 16828 16988 16990
+ 16772 1
+ 16395 16977
= 16992 16993
spec 16438 16379 16439
spec 16994 16507 16995
subst 16825 16876 16829 16991 16996
subst 16825 16829 16778 16874 16997
refl 16821
law 16999
subst 16824 16820 16778 16998 17000
+ 16773 1
+ 17 16992
= 17002 17003
spec 16450 16380 16451
spec 17004 16507 17005
subst 16775 16821 16779 17001 17006
subst 16775 16779 16384 16819 17007
+ 16381 16124
+ 16773 16368
= 17010 17002
= 16368 1
* 16499 1
* 16503 5
= 17014 1
* 16498 1
+ 55 17016
* 16502 5
+ 357 17018
= 17019 1
+ 1 17016
+ 5 17018
= 17022 8
= 17018 1
* 16376 1
+ 17025 16708
* 16393 5
+ 17027 12340
= 17028 1
+ 16377 16708
+ 16394 12340
= 17031 16413
spec 11711 1 11712
refl 17030
law 17034
subst 17032 16708 9309 17033 17035
+ 1 12340
= 17028 17037
= 17027 1
* 127 9309
* 240 3634
= 17041 1
* 10541 240
* 10792 1
* 5 16708
= 17044 17045
spec 85 127 9144
spec 17046 240 17047
* 127 1
* 17049 240
* 11723 548
= 17051 10648
= 16708 9309
spec 66 127 7171
spec 17053 1 17054
refl 17050
law 17056
subst 17052 17049 10541 17055 17057
= 1 17051
* 11723 1
* 240 59
= 17060 17061
* 12340 1
* 548 59
= 17063 17064
all 17065
spec 86 127 7171
spec 17066 1 17067
spec 17062 240 17068
subst 17059 17050 17040 17069 17057
subst 17042 17050 17043 17058 17070
subst 17042 17043 16377 17048 17071
* 127 16708
* 240 12340
= 17074 16708
refl 17073
law 17076
subst 17075 16708 9309 17033 17077
* 16393 1
* 240 11686
= 17079 17080
spec 17066 240 17067
spec 17081 1 17082
subst 17039 17073 17040 17078 17083
subst 17039 17040 16377 17072 17084
refl 17026
law 17086
subst 17038 17025 16377 17085 17087
subst 17029 17030 16506 17036 17088
* 16502 1
+ 17079 11686
= 17090 17091
* 16663 1
* 16432 1
+ 17094 59
= 17093 17095
all 17096
spec 80 16376 7171
spec 17097 240 17098
spec 17092 1 17099
subst 17024 17026 16506 17089 17100
refl 17021
law 17102
subst 17023 17016 16506 17101 17103
+ 1 17018
= 17019 17105
spec 56 1 7171
refl 17017
law 17108
subst 17106 55 1 17107 17109
subst 17020 17021 16507 17104 17110
* 16503 1
+ 55 17090
= 17112 17113
spec 16715 16498 16716
spec 17114 1 17115
subst 17015 17017 16507 17111 17116
= 16368 64
subst 17118 15293 16499 16754 16371
subst 17012 17013 16507 17117 17119
refl 17009
law 17121
subst 17011 16124 16507 17120 17122
+ 1 16368
= 16374 17124
= 16365 1
= 16365 12835
= 16364 1
= 16364 70
refl 16361
law 17130
subst 17129 15293 16499 16754 17131
subst 17128 16533 16388 16579 17132
refl 16362
law 17134
subst 17127 16361 16388 17133 17135
subst 17126 16416 16381 16454 17136
+ 16362 16124
refl 17138
law 17139
subst 17125 16362 16381 17137 17140
subst 16375 17009 16770 17123 17141
subst 16375 16770 16384 17008 17142
subst 16375 16384 16355 16769 17143
subst 16367 16124 17 16373 17144
subst 16360 16362 548 16363 17145
mp 16356 16357 17146
intro 17147
mp 16353 7171 17148
intro 17149
gen 17150
mp 16348 7171 17151
intro 17152
dne 17153
mp 16345 7171 17154
intro 17155
gen 17156
mp 332 16340 17157
intro 17158
dne 17159
mp 2981 16334 17160
intro 17161
intro 17162
intro 17163
gen 17164
gen 17165
gen 17166
gen 17167
gen 17168
mp 2991 16327 17169
intro 17170
+ 2715 17
* 3091 17172
+ 112 17173
= 17174 1
* 5 112
* 1 17176
* 1 11703
* 112 112
* 17 17179
* 1 17180
+ 17 11703
+ 5 17182
+ 17181 17183
+ 17178 17184
+ 17177 17185
+ 64 17186
* 5 17172
+ 17188 112
* 17189 238
+ 17190 17
= 1 17191
= 17191 1
+ 17181 17182
+ 17178 17194
+ 17177 17195
+ 64 17196
+ 17197 5
* 17 127
* 5 17199
* 112 127
* 5 17201
* 127 127
* 112 17203
* 5 17204
+ 112 17201
+ 17205 17206
+ 17202 17207
+ 17200 17208
+ 9078 17209
+ 17210 17
= 17211 1
+ 17196 5
+ 64 17213
+ 17209 17
+ 9078 17215
+ 9078 1
= 17216 17217
= 17215 1
+ 17195 5
+ 17177 17220
+ 17208 17
+ 17200 17222
+ 17200 1
= 17223 17224
= 17222 1
+ 17194 5
+ 17178 17227
+ 17207 17
+ 17202 17229
+ 17202 1
= 17230 17231
= 17229 1
+ 17182 5
+ 17181 17234
+ 17206 17
+ 17205 17236
+ 17205 1
= 17237 17238
= 17236 1
+ 5 11703
+ 17 17241
+ 112 25
+ 17 113
= 17243 17244
all 16970
spec 34 17 7171
spec 17246 5 17247
spec 17245 11703 17248
+ 11703 5
+ 17 17250
+ 17201 17
+ 112 17252
= 17253 113
+ 17201 1
+ 1 17201
= 17255 17256
spec 15 11703 7171
spec 17257 5 17258
refl 17251
law 17260
subst 17254 17250 17241 17259 17261
+ 17206 1
+ 112 17255
= 17263 17264
+ 14792 1
= 17266 16968
all 17267
spec 23 17 7171
spec 17268 11703 17269
spec 17265 5 17270
subst 17240 17251 17242 17262 17271
subst 17240 17242 17183 17249 17272
refl 17235
law 17274
subst 17239 17234 17183 17273 17275
+ 17207 1
+ 17205 17263
= 17277 17278
* 240 240
* 127 17280
* 17 17281
+ 17282 5
+ 17283 1
+ 17282 8
= 17284 17285
all 17286
spec 23 17181 7171
spec 17287 17182 17288
spec 17279 5 17289
subst 17233 17235 17184 17276 17290
refl 17228
law 17292
subst 17232 17227 17184 17291 17293
+ 17208 1
+ 17202 17277
= 17295 17296
* 17 16376
+ 17298 5
+ 17299 1
+ 17298 8
= 17300 17301
all 17302
spec 23 17178 7171
spec 17303 17194 17304
spec 17297 5 17305
subst 17226 17228 17185 17294 17306
refl 17221
law 17308
subst 17225 17220 17185 17307 17309
+ 17209 1
+ 17200 17295
= 17311 17312
* 112 240
* 17 17314
+ 17315 5
+ 17316 1
+ 17315 8
= 17317 17318
all 17319
spec 23 17177 7171
spec 17320 17195 17321
spec 17313 5 17322
subst 17219 17221 17186 17310 17323
refl 17214
law 17325
subst 17218 17213 17186 17324 17326
+ 17210 1
+ 9078 17311
= 17328 17329
+ 17250 1
+ 11703 8
= 17331 17332
all 17333
spec 23 64 7171
spec 17334 17196 17335
spec 17330 5 17336
subst 17212 17214 17187 17327 17337
= 17191 42
= 17190 1
+ 17178 17
+ 64 17341
+ 51 112
* 17342 17343
+ 17202 112
+ 9078 17345
* 17346 16692
= 17347 1
+ 64 17177
+ 17349 17195
+ 9078 17200
+ 17351 1
+ 9078 17224
= 17352 17353
spec 17334 17177 17335
spec 17354 17195 17355
* 64 17343
* 17341 17343
+ 17357 17358
* 9078 16692
* 17345 16692
+ 17360 17361
= 17362 1
+ 17349 17358
+ 17351 17361
= 17365 17352
= 17361 1
+ 17178 17181
+ 17368 17182
+ 17202 17205
+ 17370 1
+ 17202 17238
= 17371 17372
spec 17303 17181 17304
spec 17373 17182 17374
* 17178 17343
* 17 17343
+ 17376 17377
* 17202 16692
* 112 16692
+ 17379 17380
= 17381 1
+ 17368 17377
+ 17370 17380
= 17384 17371
= 17380 1
+ 16546 11703
* 112 51
+ 17388 17201
= 17389 17256
spec 53 17 7171
refl 17387
law 17392
subst 17390 16546 17 17391 17393
* 112 356
+ 17388 2792
= 17395 17396
* 127 8
* 127 5
+ 17399 17049
= 17398 17400
all 17401
spec 74 17 7171
spec 17402 51 17403
spec 17397 112 17404
subst 17386 17387 17182 17394 17405
refl 17383
law 17407
subst 17385 17377 17182 17406 17408
+ 1 17380
= 17381 17410
= 17379 1
* 17178 51
* 17178 112
+ 17413 17414
* 17202 51
* 17202 127
+ 17416 17417
= 17418 1
+ 17178 17414
+ 17202 17417
= 17421 17231
= 17417 1
* 11703 112
* 1 17424
* 17201 127
* 5 17426
= 17427 59
* 17201 1
* 112 17049
= 17429 17430
* 17399 1
* 127 59
= 17432 17433
all 17434
spec 86 17 7171
spec 17435 112 17436
spec 17431 112 17437
refl 17425
law 17439
subst 17428 17424 17180 17438 17440
* 17202 1
* 5 17429
= 17442 17443
spec 85 11703 9144
spec 17444 112 17445
subst 17423 17425 17181 17441 17446
refl 17420
law 17448
subst 17422 17414 17181 17447 17449
+ 1 17417
= 17418 17451
spec 53 17178 7171
refl 17415
law 17454
subst 17452 17413 17178 17453 17455
subst 17419 17420 17368 17450 17456
* 17202 356
+ 17416 17442
= 17458 17459
* 17298 8
* 17298 5
* 17298 1
+ 17462 17463
= 17461 17464
all 17465
spec 74 17178 7171
spec 17466 51 17467
spec 17460 112 17468
subst 17412 17415 17368 17457 17469
refl 17378
law 17471
subst 17411 17376 17368 17470 17472
subst 17382 17383 17369 17409 17473
* 17345 1
+ 17442 2792
= 17475 17476
* 17299 1
+ 17463 59
= 17478 17479
all 17480
spec 80 17178 7171
spec 17481 17 17482
spec 17477 17343 17483
subst 17367 17378 17369 17474 17484
subst 17367 17369 17195 17375 17485
refl 17364
law 17487
subst 17366 17358 17195 17486 17488
+ 1 17361
= 17362 17490
= 17360 1
* 64 51
* 64 112
+ 17493 17494
* 9078 51
* 9078 127
+ 17496 17497
= 17498 1
+ 64 17494
+ 9078 17497
= 17501 17217
spec 9276 112 9277
refl 17500
law 17504
subst 17502 17494 17177 17503 17505
+ 1 17497
= 17498 17507
spec 53 64 7171
refl 17495
law 17510
subst 17508 17493 64 17509 17511
subst 17499 17500 17349 17506 17512
* 9078 356
+ 17496 9274
= 17514 17515
* 11703 8
* 11703 5
+ 17518 11758
= 17517 17519
all 17520
spec 74 64 7171
spec 17521 51 17522
spec 17516 112 17523
subst 17492 17495 17349 17513 17524
refl 17359
law 17526
subst 17491 17357 17349 17525 17527
subst 17363 17364 17350 17489 17528
* 17346 1
+ 9274 17475
= 17530 17531
* 17250 1
+ 11758 59
= 17533 17534
all 17535
spec 80 64 7171
spec 17536 17341 17537
spec 17532 17343 17538
subst 17348 17359 17350 17529 17539
subst 17348 17350 17197 17356 17540
* 17342 261
* 17346 238
= 17543 17530
= 238 1
+ 112 51
spec 16948 51 16949
= 1 16723
= 16723 1
+ 112 0
s 17550
= 16730 193
add0 112
law 17553
refl 17551
law 17555
subst 17552 17550 112 17554 17556
addS 112 0
law 17558
subst 17549 17551 261 17557 17559
refl 17546
law 17561
subst 17548 17546 261 17560 17562
subst 17545 17546 17343 17547 17563
refl 17542
law 17565
subst 17544 261 17343 17564 17566
* 1 238
= 17190 17568
= 17189 1
+ 64 17178
+ 17571 17
+ 9078 17202
+ 17573 1
+ 9078 17231
= 17574 17575
spec 17334 17178 17335
spec 17576 17 17577
= 17189 11509
= 17188 1
* 1 17241
* 5 25
+ 9078 59
= 17582 17583
spec 73 5 16597
spec 17584 11703 17585
= 17188 59
= 17172 1
= 17172 42
= 17049 10541
spec 66 112 7171
spec 17590 17 17591
refl 2960
law 17593
subst 17589 788 11703 17592 17594
subst 17588 17250 17241 17259 17595
refl 2963
law 17597
subst 17587 2960 17241 17596 17598
subst 17580 17581 17571 17586 17599
refl 2964
law 17601
subst 17579 2963 17571 17600 17602
subst 17570 17572 17342 17578 17603
refl 2965
law 17605
subst 17569 2964 17342 17604 17606
subst 17340 17542 17344 17567 17607
subst 17340 17344 17197 17541 17608
refl 2966
law 17610
subst 17339 2965 17197 17609 17611
subst 17193 17198 17187 17338 17612
subst 17192 2966 17187 17613 17611
+ 17181 17241
+ 17178 17615
+ 17177 17616
+ 64 17617
+ 17 17618
+ 17 17201
+ 17205 17620
+ 17202 17621
+ 17200 17622
+ 9078 17623
+ 112 17624
= 17625 1
+ 17 17617
+ 64 17627
+ 112 17623
+ 9078 17629
= 17630 17217
= 17629 1
+ 17 17616
+ 17177 17633
+ 112 17622
+ 17200 17635
= 17636 17224
= 17635 1
+ 17 17615
+ 17178 17639
+ 112 17621
+ 17202 17641
= 17642 17231
= 17641 1
+ 17181 17242
+ 112 17620
+ 17205 17646
= 17647 17238
refl 17645
law 17649
subst 17648 17242 17183 17249 17650
+ 112 17238
+ 17205 113
= 17652 17653
spec 17246 17181 17247
spec 17654 17241 17655
subst 17644 17645 17184 17651 17656
refl 17640
law 17658
subst 17643 17639 17184 17657 17659
+ 112 17231
+ 17202 113
= 17661 17662
spec 17246 17178 17247
spec 17663 17615 17664
subst 17638 17640 17185 17660 17665
refl 17634
law 17667
subst 17637 17633 17185 17666 17668
+ 112 17224
+ 17200 113
= 17670 17671
spec 17246 17177 17247
spec 17672 17616 17673
subst 17632 17634 17186 17669 17674
refl 17628
law 17676
subst 17631 17627 17186 17675 17677
+ 112 17217
+ 9078 113
= 17679 17680
spec 17246 64 17247
spec 17681 17617 17682
subst 17626 17628 17187 17678 17683
= 17174 113
= 17173 1
+ 1 3727
+ 51 17687
* 17688 17241
* 5 127
+ 5 17690
+ 51 17691
* 17692 17620
= 17693 1
+ 17177 17368
+ 64 17695
+ 17241 17696
+ 17200 17370
+ 9078 17698
+ 17620 17699
= 17700 1
+ 17181 11703
+ 17178 17702
+ 17177 17703
+ 64 17704
+ 5 17705
+ 17205 17201
+ 17202 17707
+ 17200 17708
+ 9078 17709
+ 17 17710
= 17711 1
+ 5 17704
+ 64 17713
+ 17 17709
+ 9078 17715
= 17716 17217
= 17715 1
+ 5 17703
+ 17177 17719
+ 17 17708
+ 17200 17721
= 17722 17224
= 17721 1
+ 5 17702
+ 17178 17725
+ 17 17707
+ 17202 17727
= 17728 17231
+ 17 17238
+ 17205 25
= 17730 17731
spec 16801 17181 16802
spec 17732 11703 17733
refl 17726
law 17735
subst 17729 17725 17615 17734 17736
+ 17 17231
+ 17202 25
= 17738 17739
spec 16801 17178 16802
spec 17740 17702 17741
subst 17724 17726 17616 17737 17742
refl 17720
law 17744
subst 17723 17719 17616 17743 17745
+ 17 17224
+ 17200 25
= 17747 17748
spec 16801 17177 16802
spec 17749 17703 17750
subst 17718 17720 17617 17746 17751
refl 17714
law 17753
subst 17717 17713 17617 17752 17754
+ 17 17217
+ 9078 25
= 17756 17757
spec 16801 64 16802
spec 17758 17704 17759
subst 17712 17714 17618 17755 17760
+ 11703 17696
+ 5 17762
+ 17201 17699
+ 17 17764
= 17765 25
= 17764 1
+ 11703 17695
+ 64 17768
+ 17201 17698
+ 9078 17770
= 17771 17217
= 17770 1
+ 11703 17368
+ 17177 17774
+ 17201 17370
+ 17200 17776
= 17777 17224
= 17776 1
+ 11703 17181
+ 17178 17780
+ 17201 17205
+ 17202 17782
= 17783 17231
spec 17257 17181 17258
refl 17781
law 17786
subst 17784 17780 17702 17785 17787
+ 17201 17231
+ 17202 17255
= 17789 17790
+ 16376 8
+ 16376 1
+ 5 17793
= 17792 17794
all 17795
spec 34 11703 7171
spec 17796 17178 17797
spec 17791 17181 17798
subst 17779 17781 17703 17788 17799
refl 17775
law 17801
subst 17778 17774 17703 17800 17802
+ 17201 17224
+ 17200 17255
= 17804 17805
spec 17796 17177 17797
spec 17806 17368 17807
subst 17773 17775 17704 17803 17808
refl 17769
law 17810
subst 17772 17768 17704 17809 17811
+ 17201 17217
+ 9078 17255
= 17813 17814
spec 17796 64 17797
spec 17815 17695 17816
subst 17767 17769 17705 17812 17817
refl 17763
law 17819
subst 17766 17762 17705 17818 17820
+ 17620 1
+ 17 17255
= 17822 17823
spec 16450 11703 16451
spec 17824 17696 17825
subst 17701 17763 17706 17821 17826
subst 17701 17706 17618 17761 17827
* 51 17241
* 17687 17241
+ 17829 17830
* 51 17620
* 17691 17620
+ 17832 17833
= 17834 1
+ 17241 17830
+ 17620 17833
= 17837 17822
= 17833 1
+ 17177 17181
+ 17571 17840
+ 17200 17205
+ 17573 17842
= 17843 1
+ 17178 17840
+ 64 17845
+ 17202 17842
+ 9078 17847
= 17848 17217
+ 17202 17224
+ 17200 17231
= 17850 17851
+ 17298 1
+ 5 17853
= 17301 17854
all 17855
spec 34 17178 7171
spec 17856 17177 17857
spec 17852 17181 17858
refl 17846
law 17860
subst 17849 17845 17695 17859 17861
spec 17576 17840 17577
subst 17844 17846 17696 17862 17863
* 3727 17241
+ 17581 17865
* 5 17620
* 17690 17620
+ 17867 17868
= 17869 1
+ 17571 17865
+ 17573 17868
= 17872 17574
= 17868 1
* 3727 5
* 3727 11703
+ 17875 17876
* 17690 17
* 17690 17201
+ 17878 17879
= 17880 1
+ 17177 17876
+ 17200 17879
= 17883 17224
= 17879 1
* 112 11703
* 1 17886
* 127 17201
* 5 17888
= 17889 59
= 17888 1
* 788 112
* 2715 127
= 17893 10541
refl 17892
law 17895
subst 17894 788 11703 17592 17896
= 1 17893
* 127 2792
= 2716 17899
all 17062
spec 86 112 7171
spec 17901 17 17902
spec 17900 112 17903
subst 17898 17892 17886 17904 17896
subst 17891 17892 17424 17897 17905
subst 17891 17424 17180 17438 17906
refl 17887
law 17908
subst 17890 17886 17180 17907 17909
* 17690 1
* 5 17049
= 17911 17912
spec 85 112 9144
spec 17913 11703 17914
subst 17885 17887 17181 17910 17915
refl 17882
law 17917
subst 17884 17876 17181 17916 17918
+ 1 17879
= 17880 17920
= 17878 1
* 1 148
* 5 146
= 17924 59
spec 17590 5 17591
refl 17923
law 17927
subst 17925 148 17176 17926 17928
spec 17913 5 17914
subst 17922 17923 17177 17929 17930
refl 17877
law 17932
subst 17921 17875 17177 17931 17933
subst 17881 17882 17840 17919 17934
* 17690 25
+ 17878 17911
= 17936 17937
* 11697 8
* 11697 5
* 11697 1
+ 17940 17941
= 17939 17942
all 17943
spec 74 3727 7171
spec 17944 5 17945
spec 17938 11703 17946
subst 17874 17877 17840 17935 17947
refl 17871
law 17949
subst 17873 17865 17840 17948 17950
+ 1 17868
= 17869 17952
refl 17866
law 17954
subst 17953 17581 17571 17586 17955
subst 17870 17871 17841 17951 17956
* 17691 1
+ 59 17911
= 17958 17959
spec 79 3727 16623
spec 17960 17241 17961
subst 17839 17866 17841 17957 17962
subst 17839 17841 17696 17864 17963
refl 17836
law 17965
subst 17838 17830 17696 17964 17966
+ 1 17833
= 17834 17968
= 17832 1
* 51 11703
+ 357 17971
* 51 17201
+ 11003 17973
= 17974 1
+ 5 17971
+ 17 17973
= 17977 25
spec 56 11703 7171
refl 17976
law 17980
subst 17978 17971 11703 17979 17981
+ 1 17973
= 17974 17983
spec 56 5 7171
refl 17972
law 17986
subst 17984 357 5 17985 17987
subst 17975 17976 17241 17982 17988
* 51 25
+ 11003 55
= 17990 17991
* 51 8
+ 357 55
= 17993 17994
all 17995
spec 74 51 7171
spec 17996 5 17997
spec 17992 11703 17998
subst 17970 17972 17241 17989 17999
refl 17831
law 18001
subst 17969 17829 17241 18000 18002
subst 17835 17836 17697 17967 18003
* 17692 1
+ 55 17958
= 18005 18006
spec 16715 17687 16716
spec 18007 17241 18008
subst 17694 17831 17697 18004 18009
subst 17694 17697 17618 17828 18010
* 17688 2960
* 17692 17172
= 18013 18005
refl 18012
law 18015
subst 18014 2960 17241 17596 18016
* 1 17172
= 17173 18018
= 3091 1
+ 17687 51
+ 17691 51
= 18022 1
+ 51 3727
+ 1 18024
+ 5 356
+ 51 8
= 18026 18027
spec 34 1 7171
spec 33 51 18029
spec 18028 3727 18030
+ 3727 51
+ 1 18032
+ 17690 51
+ 5 18034
= 18035 8
+ 17690 1
+ 1 17690
= 18037 18038
spec 15 3727 7171
spec 18039 51 18040
refl 18033
law 18042
subst 18036 18032 18024 18041 18043
+ 17691 1
+ 5 18037
= 18045 18046
spec 22 3727 16492
spec 18047 51 18048
subst 18023 18033 18025 18044 18049
subst 18023 18025 17688 18031 18050
s 17687
= 1 18022
+ 17687 0
s 18054
+ 17691 0
s 18056
= 18057 193
add0 17687
law 18059
refl 18055
law 18061
subst 18058 18054 17687 18060 18062
addS 17687 0
law 18064
subst 18023 18055 18052 18063 18065
refl 18021
law 18067
subst 18053 18021 18052 18066 18068
= 3091 193
= 246 1
* 17343 1
* 16692 5
= 18073 1
+ 55 2792
+ 357 17399
= 18076 1
+ 1 2792
+ 5 17399
= 18079 8
spec 17590 1 17591
refl 18078
law 18082
subst 18080 2792 3727 18081 18083
+ 1 17399
= 18076 18085
refl 18075
law 18087
subst 18086 55 1 17107 18088
subst 18077 18078 17687 18084 18089
* 16692 1
+ 55 17049
= 18091 18092
spec 16715 112 16716
spec 18093 1 18094
subst 18074 18075 17687 18090 18095
= 246 64
refl 266
law 18098
subst 18097 261 17343 17564 18099
subst 18071 18072 17687 18096 18100
refl 2959
law 18102
subst 18070 266 17687 18101 18103
subst 18020 18052 18021 18069 18104
subst 18020 18021 17688 18051 18105
refl 2961
law 18107
subst 18019 2959 17688 18106 18108
subst 17686 18012 17689 18017 18109
subst 17686 17689 17618 18011 18110
refl 2962
law 18112
subst 17685 2961 17618 18111 18113
subst 17175 17619 17187 17684 18114
subst 17175 17187 2966 17614 18115
gen 18116
gen 18117
gen 18118
gen 18119
mp 2971 17171 18120
intro 18121
imp 2940 15906
all 18123
imp 18124 89
all 18125
imp 18126 89
imp 204 18127
all 18128
spec 18128 1 7171
spec 92 1 7171
mp 92 18130 18131
intro 18132
imp 278 15906
all 18134
imp 18135 89
all 18136
imp 18137 89
imp 234 18138
imp 18128 18139
all 18140
imp 388 2949
all 18142
imp 18143 89
all 18144
imp 18145 89
imp 97 18146
ind 18128
* 6 112
s 18149
* 18150 1
* 294 0
s 18152
= 18151 18153
imp 18154 89
all 18155
imp 18156 89
imp 388 18157
all 18158
spec 18144 0 7171
spec 181 1 7171
imp 97 186
imp 2755 18162
imp 108 11105
imp 3469 18164
all 18165
spec 125 193 7171
spec 18166 0 18167
spec 18163 1 18168
mp 388 18169 7171
spec 97 1 7171
mp 97 18170 18171
mp 180 18161 18172
intro 18173
dne 18174
intro 18175
gen 18176
mp 18159 18160 18177
intro 18178
intro 18179
mp 18147 18148 18180
spec 15841 5 15842
mp 102 18182 15844
mp 234 18183 7171
mp 204 7171 18184
= 7 238
imp 18186 89
all 18187
imp 18188 89
* 15328 17
s 18190
= 15916 18191
imp 18192 89
all 18193
imp 18194 89
imp 18189 18195
all 18196
imp 18197 89
all 18198
imp 18199 89
* 2901 5
= 18201 16125
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
all 18206
= 113 112
imp 18208 89
all 18209
imp 18210 89
* 3015 5
= 18212 16137
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 15897 18219
imp 16072 18220
imp 15326 18221
imp 15319 18222
imp 14872 15376
imp 2783 18224
all 18225
* 3110 5
s 16163
= 18227 18228
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
all 18233
imp 18234 89
imp 234 18235
imp 15457 18236
imp 18226 18237
imp 15372 18238
all 18239
= 356 389
imp 18241 89
all 18242
imp 18243 89
= 59 540
imp 18245 89
all 18246
imp 18247 89
imp 2885 18248
imp 2783 18249
all 18250
* 3142 5
* 14579 1
s 18253
= 18252 18254
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 234 18261
imp 2896 18262
imp 18251 18263
imp 18244 18264
all 18265
all 18266
spec 2917 112 7171
spec 18267 17 18268
spec 18240 17 18269
spec 18223 5 18270
mp 2881 18271 7171
mp 2892 18272 7171
spec 92 17 7171
mp 18211 18273 18274
mp 3163 18275 7171
* 16267 17
s 18277
= 16295 18278
imp 18279 89
all 18280
imp 18281 89
imp 1094 18282
all 18283
imp 18284 89
all 18285
imp 18286 89
= 7 549
imp 18288 89
all 18289
imp 18290 89
* 15597 1
* 15628 17
s 18293
= 18292 18294
imp 18295 89
all 18296
imp 18297 89
imp 18291 18298
all 18299
imp 18300 89
all 18301
imp 18302 89
* 127 18278
+ 18304 17
* 16267 18305
s 18306
= 16295 18307
imp 18308 89
all 18309
imp 18310 89
imp 1094 18311
all 18312
* 17 16125
+ 18314 1
spec 18301 18315 7171
* 3142 1
= 18317 5
imp 18318 89
all 18319
imp 18320 89
s 16368
* 15970 18322
* 112 18322
+ 18324 5
* 15328 18325
s 18326
= 1 18307
* 16267 1
s 18329
* 127 18330
+ 18331 1
* 16267 18332
s 18333
* 16269 18330
= 18334 18335
* 15628 1
s 18337
* 5 18338
+ 18339 1
* 15628 18340
s 18341
* 15628 5
s 18343
* 18344 18338
= 18342 18345
all 18346
spec 2928 15328 7171
spec 18347 112 18348
spec 18336 5 18349
refl 18327
law 18351
subst 18328 18327 18323 18350 18352
imp 9926 89
* 16269 18278
= 16295 18355
imp 18356 89
all 18357
imp 18358 89
* 15628 240
s 18360
= 18317 18361
imp 18362 89
all 18363
imp 18364 89
* 18361 5
= 18317 18366
imp 18367 89
all 18368
imp 18369 89
imp 18365 18370
= 16219 17
imp 18372 89
all 18373
imp 18374 89
= 16219 69
imp 18376 89
all 18377
imp 18378 89
imp 18375 18379
all 18380
* 193 548
s 18382
spec 2803 18383 7171
spec 18381 15970 18384
spec 18371 18322 18385
= 7 240
imp 18387 89
all 18388
imp 18389 89
= 18292 18361
imp 18391 89
all 18392
imp 18393 89
imp 2417 18394
spec 18395 1 7171
spec 210 1 7171
spec 209 127 18397
spec 2806 1 7171
spec 2805 127 18399
mp 1094 18400 7171
mp 11534 18398 18401
mp 18354 18402 7171
mp 18390 18396 18403
mp 16299 18386 18404
mp 18359 7171 18405
intro 18406
* 15628 112
s 18408
* 18361 18409
= 18292 18410
imp 18411 89
all 18412
imp 18413 89
subst 10482 1 127 7171 10502
* 549 540
s 18416
* 18417 1
= 18418 5
imp 18419 89
all 18420
imp 18421 89
* 18322 15970
= 1 18355
* 16269 1
* 1 16269
= 18425 18426
spec 66 15970 7171
spec 18427 18322 18428
refl 18323
law 18430
subst 18424 18323 18423 18429 18431
* 14549 1
= 18433 18278
imp 18434 89
all 18435
imp 18436 89
= 18418 18409
imp 18438 89
all 18439
imp 18440 89
* 18409 5
= 18418 18442
imp 18443 89
all 18444
imp 18445 89
imp 18441 18446
* 1005 393
s 18448
* 18449 1
= 18450 17
imp 18451 89
all 18452
imp 18453 89
= 18450 69
imp 18455 89
all 18456
imp 18457 89
imp 18454 18458
all 18459
spec 2803 14520 7171
spec 18460 18322 18461
spec 18447 15970 18462
* 14520 17
= 18464 18322
spec 18435 17 7171
mp 18465 18466 7171
intro 18467
mp 18437 18463 18468
subst 18422 18423 18323 18432 18469
subst 18414 127 1 18415 18470
mp 18359 7171 18471
intro 18472
mp 18354 18407 18473
intro 18474
dne 18475
subst 18321 18323 18327 18353 18476
intro 18477
gen 18478
mp 18313 18316 18479
intro 18480
mp 18303 7171 18481
intro 18482
gen 18483
mp 18204 7171 18484
intro 18485
dne 18486
mp 18287 7171 18487
intro 18488
gen 18489
mp 18207 18276 18490
intro 18491
dne 18492
mp 18200 7171 18493
intro 18494
gen 18495
mp 18126 18185 18496
intro 18497
dne 18498
intro 18499
intro 18500
gen 18501
mp 18141 18181 18502
mp 18129 18133 18503
intro 18504
intro 18505
gen 18506
gen 18507
mp 2958 18122 18508
intro 18509
s 148
* 17 18511
+ 18512 5
* 112 18513
s 18514
= 18515 1
* 17 17
* 5 18517
* 1 18518
+ 9189 9078
+ 18519 18520
+ 51 18521
s 788
* 18523 18511
= 1 18524
= 18524 1
+ 51 9078
+ 51 9189
* 18527 18528
+ 51 11703
+ 51 17176
* 18530 18531
= 18532 1
+ 18519 9078
+ 18528 18534
* 5 17180
+ 18536 11703
+ 18531 18537
= 18538 1
+ 9189 18534
+ 51 18540
+ 17176 18537
+ 51 18542
= 18543 356
+ 18536 1
+ 17176 18545
+ 17176 1
+ 18536 18547
= 18546 18548
+ 17199 8
+ 17199 1
+ 5 18551
= 18550 18552
all 18553
spec 34 9189 7171
spec 18554 18519 18555
spec 18549 9078 18556
refl 18541
law 18558
subst 18544 18540 18521 18557 18559
+ 18531 1
+ 51 18547
= 18561 18562
+ 16711 1
= 18564 18027
all 18565
spec 23 51 7171
spec 18566 9189 18567
spec 18563 18534 18568
subst 18539 18541 18522 18560 18569
* 51 18528
* 9078 18528
+ 18571 18572
* 51 18531
* 11703 18531
+ 18574 18575
= 18576 1
+ 18528 18572
+ 18531 18575
= 18579 18561
= 18575 1
+ 9078 18519
+ 11703 1
+ 1 11703
= 18583 18584
spec 15 9078 7171
spec 18585 18519 18586
* 9078 9189
+ 17496 18588
* 11703 51
* 11703 17176
+ 18590 18591
= 18592 1
+ 9078 18588
+ 11703 18591
= 18595 18583
= 18591 1
* 1 18517
* 5 18598
* 5 17179
* 17 18600
= 18601 1
* 64 18517
spec 9276 18517 9277
* 59 18517
* 69 17179
* 1 17179
= 18606 18607
refl 18605
law 18609
subst 18608 59 64 9223 18610
= 1 18606
spec 84 18517 9285
subst 18612 18605 18599 18613 18610
subst 18602 18605 18603 18611 18614
subst 18602 18603 18519 18604 18615
* 17 9189
* 5 18617
* 112 17176
* 17 18619
= 18620 70
= 18619 1
* 9189 17
* 17176 1
* 5 2792
= 18624 18625
spec 85 17 9144
spec 18626 17 18627
* 70 17
* 148 112
= 18630 3727
spec 11749 1 11750
refl 18629
law 18633
subst 18631 70 9189 18632 18634
= 1 18630
spec 17435 1 17436
spec 9103 17 18637
subst 18636 18629 18617 18638 18634
subst 18622 18629 18623 18635 18639
subst 18622 18623 18598 18628 18640
refl 18618
law 18642
subst 18621 18617 18598 18641 18643
spec 11760 9189 11761
subst 18597 18618 18599 18644 18645
subst 18597 18599 18519 18616 18646
refl 18594
law 18648
subst 18596 18588 18519 18647 18649
+ 1 18591
= 18592 18651
spec 53 9078 7171
refl 18589
law 18654
subst 18652 17496 9078 18653 18655
subst 18593 18594 18582 18650 18656
* 11703 356
+ 18590 11758
= 18658 18659
* 17201 8
* 17201 5
+ 18662 17429
= 18661 18663
all 18664
spec 74 9078 7171
spec 18665 51 18666
spec 18660 9189 18667
subst 18581 18589 18582 18657 18668
subst 18581 18582 18534 18587 18669
refl 18578
law 18671
subst 18580 18572 18534 18670 18672
+ 1 18575
= 18576 18674
= 18574 1
* 51 51
* 51 9189
+ 18677 18678
* 51 17176
+ 18677 18680
= 18681 1
+ 51 18678
+ 51 18680
= 18684 356
spec 56 9189 7171
refl 18683
law 18687
subst 18685 18678 9189 18686 18688
+ 1 18680
= 18681 18690
spec 56 51 7171
refl 18679
law 18693
subst 18691 18677 51 18692 18694
subst 18682 18683 18528 18689 18695
* 51 356
+ 18677 55
= 18697 18698
spec 17996 51 17997
spec 18699 9189 18700
subst 18676 18679 18528 18696 18701
refl 18573
law 18703
subst 18675 18571 18528 18702 18704
subst 18577 18578 18535 18673 18705
* 18530 1
+ 55 11758
= 18707 18708
spec 16715 9078 16716
spec 18709 18528 18710
subst 18533 18573 18535 18706 18711
subst 18533 18535 18522 18570 18712
* 18527 2919
* 18530 18511
= 18715 18707
= 18511 1
+ 9189 51
+ 1 17176
= 18547 18719
spec 15 9189 7171
spec 18720 51 18721
s 9189
+ 17176 51
= 1 18724
= 18724 1
+ 9189 0
s 18727
+ 17176 0
s 18729
= 18730 193
add0 9189
law 18732
refl 18728
law 18734
subst 18731 18727 9189 18733 18735
addS 9189 0
law 18737
subst 18726 18728 18723 18736 18738
refl 18718
law 18740
subst 18725 18718 18723 18739 18741
= 18511 193
refl 2919
law 18744
subst 18743 70 9189 18632 18745
subst 18717 18723 18718 18742 18746
subst 18717 18718 18528 18722 18747
refl 18714
law 18749
subst 18716 2919 18528 18748 18750
* 1 18511
= 18524 18752
= 18523 1
+ 9078 51
spec 18585 51 18586
s 9078
+ 11703 51
= 1 18758
= 18758 1
+ 9078 0
s 18761
+ 11703 0
s 18763
= 18764 193
add0 9078
law 18766
refl 18762
law 18768
subst 18765 18761 9078 18767 18769
addS 9078 0
law 18771
subst 18760 18762 18757 18770 18772
refl 18755
law 18774
subst 18759 18755 18757 18773 18775
= 18523 193
refl 2924
law 18778
subst 18777 69 9078 11751 18779
subst 18754 18757 18755 18776 18780
subst 18754 18755 18527 18756 18781
refl 2925
law 18783
subst 18753 2924 18527 18782 18784
subst 18526 18714 18529 18751 18785
subst 18526 18529 18522 18713 18786
subst 18525 2925 18522 18787 18784
+ 18521 51
+ 17176 11703
+ 18536 18790
+ 18791 51
= 18792 1
+ 51 18520
+ 18519 18794
+ 18536 356
+ 51 18545
= 18796 18797
* 17 17204
+ 18799 8
+ 18799 1
+ 5 18801
= 18800 18802
all 18803
spec 34 18519 7171
spec 18804 51 18805
spec 18798 18520 18806
+ 18520 51
+ 18519 18808
+ 18790 51
+ 18536 18810
= 18811 18545
= 18810 1
+ 9189 18527
+ 17176 356
= 18815 18562
spec 18554 51 18555
spec 18816 9078 18817
+ 9189 18755
+ 17176 18758
= 18820 18547
refl 18819
law 18822
subst 18821 18755 18527 18756 18823
+ 18790 1
+ 17176 18583
= 18825 18826
+ 17199 5
+ 18828 1
= 18829 18550
all 18830
spec 23 9189 7171
spec 18831 9078 18832
spec 18827 51 18833
subst 18813 18819 18814 18824 18834
subst 18813 18814 18794 18818 18835
refl 18809
law 18837
subst 18812 18808 18794 18836 18838
+ 18791 1
+ 18536 18825
= 18840 18841
+ 18799 5
+ 18843 1
= 18844 18800
all 18845
spec 23 18519 7171
spec 18846 18520 18847
spec 18842 51 18848
subst 18793 18809 18795 18839 18849
subst 18793 18795 18522 18807 18850
s 18521
= 1 18792
+ 18521 0
s 18854
+ 18791 0
s 18856
= 18857 193
add0 18521
law 18859
refl 18855
law 18861
subst 18858 18854 18521 18860 18862
addS 18521 0
law 18864
subst 18793 18855 18852 18863 18865
refl 18789
law 18867
subst 18853 18789 18852 18866 18868
= 18515 193
= 18514 1
* 1 9078
+ 18872 5
+ 1 18873
* 17 18874
* 5 11703
+ 18876 17
+ 5 18877
* 112 18878
= 18879 1
* 17 18873
+ 70 18881
* 112 18877
+ 148 18883
= 18884 1
+ 9189 18881
+ 17176 18883
= 18887 18547
= 18883 1
* 17 18872
+ 18890 69
* 112 18876
+ 18892 788
= 18893 1
+ 18519 69
+ 18536 788
= 18896 18545
refl 18895
law 18898
subst 18897 69 9078 11751 18899
+ 1 788
= 18893 18901
= 18892 1
* 17 9078
* 1 18904
* 5 17886
= 18906 59
= 17886 1
* 9078 17
spec 11760 17 11761
* 69 17
= 17892 3727
refl 18911
law 18913
subst 18912 69 9078 11751 18914
= 1 17892
* 112 70
= 4008 18917
spec 17435 5 17436
spec 18918 17 18919
subst 18916 18911 18904 18920 18914
subst 18908 18911 18909 18915 18921
subst 18908 18909 18518 18910 18922
refl 18905
law 18924
subst 18907 18904 18518 18923 18925
* 9189 9078
spec 18626 9078 18627
* 70 9078
* 148 11703
= 18930 17178
refl 18929
law 18932
subst 18931 70 9189 18632 18933
= 1 18930
spec 9103 9078 18637
subst 18935 18929 18890 18936 18933
subst 18903 18929 18927 18934 18937
subst 18903 18927 18905 18928 18938
subst 18903 18905 18519 18926 18939
refl 18891
law 18941
subst 18902 18890 18519 18940 18942
subst 18894 18895 18534 18900 18943
+ 18876 1
* 112 18945
+ 18892 2792
= 18946 18947
spec 17402 18872 17403
spec 18948 5 18949
subst 18889 18891 18534 18944 18950
refl 18886
law 18952
subst 18888 18881 18534 18951 18953
+ 1 18883
= 18884 18955
refl 18882
law 18957
subst 18956 70 9189 18632 18958
subst 18885 18886 18540 18954 18959
spec 17402 1 17403
spec 16559 18873 18961
subst 18880 18882 18540 18960 18962
subst 18880 18540 18521 18557 18963
= 18514 2792
= 18513 1
+ 18873 1
+ 18877 5
= 18968 1
+ 18872 13
+ 18876 8
+ 5 18945
= 18971 18972
* 17 17201
+ 18974 8
+ 18974 1
+ 5 18976
= 18975 18977
all 18978
spec 34 18872 7171
spec 18979 1 18980
spec 18973 5 18981
+ 18872 8
+ 18876 18
= 18984 18945
refl 18983
law 18986
subst 18985 8 13 16759 18987
+ 18877 1
+ 18876 25
= 18989 18990
+ 18974 5
+ 18992 1
= 18993 18975
all 18994
spec 23 18872 7171
spec 18995 5 18996
spec 18991 1 18997
subst 18969 18983 18970 18988 18998
subst 18969 18970 18874 18982 18999
= 18513 13
= 18512 1
* 5 18528
* 17 18531
= 19004 1
+ 5 18872
spec 15875 18872 15876
* 5 9189
+ 16543 19008
* 17 17176
+ 16546 19010
= 19011 1
+ 5 19008
+ 17 19010
= 19014 25
= 19010 1
* 64 17
spec 9276 17 9277
* 59 17
* 69 112
= 19020 3727
refl 19019
law 19022
subst 19021 59 64 9223 19023
= 1 19020
spec 84 17 9285
subst 19025 19019 19008 19026 19023
subst 19016 19019 19017 19024 19027
subst 19016 19017 18872 19018 19028
refl 19013
law 19030
subst 19015 19008 18872 19029 19031
+ 1 19010
= 19011 19033
refl 19009
law 19035
subst 19034 16543 5 16569 19036
subst 19012 19013 19006 19032 19037
spec 16576 9189 16577
subst 19005 19009 19006 19038 19039
subst 19005 19006 18873 19007 19040
= 18512 70
refl 2920
law 19043
subst 19042 2919 18528 18748 19044
subst 19002 19003 18873 19041 19045
refl 2921
law 19047
subst 19001 2920 18873 19046 19048
subst 18966 18967 18874 19000 19049
refl 2922
law 19051
subst 18965 2921 18874 19050 19052
subst 18871 18875 18521 18964 19053
refl 2923
law 19055
subst 18870 2922 18521 19054 19056
subst 18516 18852 18789 18869 19057
subst 18516 18789 18522 18851 19058
subst 18516 18522 2925 18788 19059
gen 19060
gen 19061
gen 19062
mp 2929 18510 19063
intro 19064
* 13895 5
* 14520 1
s 19067
= 19066 19068
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
= 58 240
imp 19076 89
all 19077
spec 15325 193 7171
spec 2774 1 7171
mp 2774 19079 19080
imp 3061 186
imp 15172 19082
spec 18166 17 18167
spec 19083 112 19084
+ 193 5
= 19086 17
spec 2938 5 7171
+ 6 17
= 19089 1
+ 51 13
+ 168 5
= 1 19092
= 19092 1
+ 51 17
+ 19095 5
= 19096 1
+ 51 18
= 19098 356
refl 18027
law 19100
subst 19099 8 13 16759 19101
+ 19095 1
+ 51 25
= 19103 19104
spec 18566 5 18567
spec 19105 1 19106
subst 19097 18027 19091 19102 19107
= 19092 13
= 168 1
+ 5 51
spec 15875 51 15876
+ 17 51
= 1 19113
= 19113 1
+ 5 0
s 19116
+ 17 0
s 19118
= 19119 193
add0 5
law 19121
refl 19117
law 19123
subst 19120 19116 5 19122 19124
addS 5 0
law 19126
subst 19115 19117 6 19125 19127
refl 19111
law 19129
subst 19114 19111 6 19128 19130
subst 19110 19111 16711 19112 19131
refl 7
law 19133
subst 19109 6 16711 19132 19134
subst 19094 18564 19091 19108 19135
subst 19093 7 19091 19136 19134
+ 356 5
spec 18566 1 18567
spec 18565 5 19139
= 19089 42
= 6 1
+ 1 51
spec 15 1 7171
spec 14 51 19144
= 1 19111
= 19111 1
+ 1 0
s 19148
= 19117 193
add0 1
law 19151
refl 19149
law 19153
subst 19150 19148 1 19152 19154
addS 1 0
law 19156
subst 19147 19149 193 19155 19157
refl 19143
law 19159
subst 19146 19143 193 19158 19160
subst 19142 19143 356 19145 19161
refl 19086
law 19163
subst 19141 193 356 19162 19164
subst 19090 19138 19091 19140 19165
subst 19090 19091 7 19137 19166
subst 19090 7 17 7171 19167
mp 19087 19088 19168
intro 19169
mp 2940 19085 19170
mp 3508 19171 7171
mp 15897 19081 19172
* 15479 5
s 18433
= 19174 19175
imp 19176 89
all 19177
imp 19178 89
imp 19179 89
all 19180
imp 19181 89
* 13895 1
* 13894 13894
* 13894 19184
s 19185
= 19183 19186
imp 19187 89
all 19188
= 356 13894
imp 19190 89
all 19191
imp 19192 89
spec 2869 2897 7171
spec 13214 240 13215
mp 13204 19195 13217
mp 15372 19196 7171
mp 19193 19194 19197
* 241 540
s 19199
* 19200 5
s 18418
= 19201 19202
imp 19203 89
all 19204
imp 19205 89
imp 19206 89
all 19207
imp 19208 89
* 238 17
* 238 15478
* 19210 19211
+ 19212 5
* 15479 19213
= 19214 19175
imp 19215 89
all 19216
imp 19217 89
* 261 13894
* 12806 19219
+ 19220 1
spec 19207 19221 7171
* 13895 19221
* 14520 19220
s 19224
= 19223 19225
spec 19216 19220 7171
= 19214 1
* 13895 19220
+ 19229 19183
* 15479 19212
+ 19231 19174
= 19232 1
+ 19229 19186
* 15478 15478
* 15478 19235
s 19236
+ 19231 19237
= 19238 1
* 3014 19220
s 19240
+ 19229 19241
* 14458 19212
s 19243
+ 19231 19244
= 19245 1
+ 13895 3014
* 19247 19220
s 19248
+ 15479 14458
* 19250 19212
s 19251
* 1 19212
s 19253
= 19252 19254
= 1 14549
= 14549 1
+ 261 168
* 19258 548
s 19259
+ 238 261
* 19261 389
s 19262
= 19263 1
+ 13894 3014
s 19265
= 1 19250
+ 15479 1
+ 15478 1
s 19269
= 19268 19270
spec 11 13894 7171
spec 19271 3014 19272
refl 19247
law 19274
subst 19267 19247 19266 19273 19275
= 19263 193
* 19261 1
+ 249 266
= 19278 19279
+ 241 5
* 19281 1
+ 13086 59
= 19282 19283
all 19284
spec 80 261 7171
spec 19285 168 19286
spec 19280 548 19287
refl 19260
law 19289
subst 19277 19259 19265 19288 19290
subst 19264 19266 19247 19276 19291
s 10777
= 14549 19293
+ 261 17
s 19295
= 1 19261
addS 261 17
law 19298
refl 19258
law 19300
subst 19297 19258 19296 19299 19301
= 241 193
+ 238 112
= 1 19304
refl 19295
law 19306
subst 19305 19295 127 7171 19307
refl 238
law 19309
subst 19303 127 19295 19308 19310
subst 16722 19296 19258 19302 19311
refl 14520
law 19313
subst 19294 238 19258 19312 19314
subst 19257 19260 19247 19292 19315
subst 19256 14520 19247 19316 19314
refl 19249
law 19318
subst 19255 19247 14520 19317 19319
+ 19229 19240
s 19321
+ 19231 19243
s 19323
= 19324 193
= 1 19251
* 19250 1
* 15479 1
* 14458 1
+ 19328 19329
= 19327 19330
+ 19200 5
* 19332 1
* 19200 1
+ 19334 59
= 19333 19335
all 19336
spec 80 13895 7171
spec 19337 3014 19338
spec 19331 19220 19339
refl 19248
law 19341
subst 19326 19248 19321 19340 19342
refl 19322
law 19344
subst 19325 19321 19248 19343 19345
addS 19229 19240
law 19347
subst 19246 19322 19249 19346 19348
subst 19246 19249 19225 19320 19349
+ 19231 193
= 19238 19351
= 1 19243
= 19243 1
* 168 12806
* 548 19219
* 19355 19356
* 389 19211
* 1 19358
= 19359 19236
* 261 19210
= 1 19361
= 19361 1
* 261 451
* 238 13649
= 19365 249
refl 19364
law 19367
subst 19366 451 548 7171 19368
+ 18876 17176
+ 9078 19370
+ 5 19371
= 1 19365
= 19365 1
+ 5 9078
* 17343 19375
* 16692 17182
= 19377 1
+ 19375 19370
+ 17182 1
+ 17 18583
= 19380 19381
spec 16450 9078 16451
spec 19382 19370 19383
* 51 19375
* 112 19375
+ 19385 19386
* 51 17182
* 127 17182
+ 19388 19389
= 19390 1
+ 19375 19386
+ 17182 19389
= 19393 19380
= 19389 1
+ 17176 18876
+ 1 17199
= 18551 19397
spec 15 17176 7171
spec 19398 18876 19399
* 112 9078
+ 148 19401
* 127 11703
+ 146 19403
= 19404 1
+ 17176 19401
+ 17199 19403
= 19407 18551
= 19403 1
* 5 788
* 17 2715
= 19411 70
refl 19410
law 19413
subst 19412 788 11703 17592 19414
* 17176 17
* 17199 1
* 17 17049
= 19417 19418
spec 9104 112 9105
spec 19419 17 19420
* 148 17
* 146 112
= 19423 3727
refl 19422
law 19425
subst 19424 148 17176 17926 19426
= 1 19423
* 146 1
* 127 70
= 19429 19430
spec 17901 5 17902
spec 19431 17 19432
subst 19428 19422 19401 19433 19426
subst 19409 19422 19416 19427 19434
subst 19409 19416 19410 19421 19435
subst 19409 19410 18876 19415 19436
refl 19406
law 19438
subst 19408 19401 18876 19437 19439
+ 1 19403
= 19404 19441
refl 19402
law 19443
subst 19442 148 17176 17926 19444
subst 19405 19406 19396 19440 19445
* 127 25
+ 146 17049
= 19447 19448
* 240 8
+ 11723 16708
= 19450 19451
all 19452
spec 74 112 7171
spec 19453 5 19454
spec 19449 9078 19455
subst 19395 19402 19396 19446 19456
subst 19395 19396 19370 19400 19457
refl 19392
law 19459
subst 19394 19386 19370 19458 19460
+ 1 19389
= 19390 19462
= 19388 1
* 51 9078
+ 357 19465
+ 11003 17971
= 19467 1
+ 5 19465
+ 17 17971
= 19470 25
spec 56 9078 7171
refl 19469
law 19473
subst 19471 19465 9078 19472 19474
+ 1 17971
= 19467 19476
refl 19466
law 19478
subst 19477 357 5 17985 19479
subst 19468 19469 19375 19475 19480
spec 17992 9078 17998
subst 19464 19466 19375 19481 19482
refl 19387
law 19484
subst 19463 19385 19375 19483 19485
subst 19391 19392 19379 19461 19486
spec 18093 19375 18094
subst 19378 19387 19379 19487 19488
subst 19378 19379 19372 19384 19489
* 17343 451
* 16692 13649
= 19492 18091
= 13649 1
* 19095 5
* 17343 17
= 19496 1
+ 357 69
+ 11003 788
= 19499 1
+ 5 69
+ 17 788
= 19502 25
refl 19501
law 19504
subst 19503 69 9078 11751 19505
= 19499 18901
refl 19498
law 19508
subst 19507 357 5 17985 19509
subst 19500 19501 19375 19506 19510
= 18072 18075
spec 16715 17 16716
spec 19512 5 19513
subst 19497 19498 19375 19511 19514
= 13649 9189
= 261 1
spec 14987 51 14988
= 1 17546
= 17546 1
= 17551 193
add0 17
law 19522
refl 19119
law 19524
subst 19521 19118 17 19523 19525
addS 17 0
law 19527
subst 19520 19119 168 19526 19528
refl 19113
law 19530
subst 19519 19113 168 19529 19531
subst 19517 19113 19095 19518 19532
refl 451
law 19534
subst 19516 168 19095 19533 19535
subst 19494 19495 19375 19515 19536
refl 19491
law 19538
subst 19493 451 19375 19537 19539
* 1 13649
= 19365 19541
subst 19542 261 17343 17564 19368
subst 19374 19491 19376 19540 19543
subst 19374 19376 19372 19490 19544
subst 19373 19364 19372 19545 19368
+ 5 17176
* 19095 19547
+ 17 17199
* 17343 19549
= 19550 1
+ 9078 18876
+ 19547 19552
+ 11703 18974
+ 19549 19554
= 19555 1
+ 17176 19552
+ 5 19557
+ 17199 19554
+ 17 19559
= 19560 25
= 19559 1
+ 9078 19396
+ 17199 18974
+ 11703 19564
= 19565 18583
refl 19563
law 19567
subst 19566 19396 19370 19400 19568
+ 17199 18583
+ 11703 18551
= 19570 19571
+ 17314 8
+ 17314 1
+ 5 19574
= 19573 19575
all 19576
spec 34 17176 7171
spec 19577 9078 19578
spec 19572 18876 19579
subst 19562 19563 19371 19569 19580
refl 19558
law 19582
subst 19561 19557 19371 19581 19583
+ 19549 1
+ 17 18551
= 19585 19586
spec 16450 17176 16451
spec 19587 19552 19588
subst 19556 19558 19372 19584 19589
* 51 19547
* 17 19547
+ 19591 19592
* 51 19549
* 112 19549
+ 19594 19595
= 19596 1
+ 19547 19592
+ 19549 19595
= 19599 19585
= 19595 1
+ 69 19010
* 112 17199
+ 788 19603
= 19604 1
+ 9078 19010
+ 11703 19603
= 19607 18583
= 19603 1
* 9078 112
spec 11760 112 11761
* 788 127
= 19612 10541
refl 19020
law 19614
subst 19613 69 9078 11751 19615
= 1 19612
spec 18918 112 18919
subst 19617 19020 19010 19618 19615
subst 19609 19020 19610 19616 19619
subst 19609 19610 18876 19611 19620
refl 19606
law 19622
subst 19608 19010 18876 19621 19623
+ 1 19603
= 19604 19625
refl 19602
law 19627
subst 19626 69 9078 11751 19628
subst 19605 19606 19552 19624 19629
* 112 25
+ 788 2792
= 19631 19632
spec 17402 5 17403
spec 19633 17176 19634
subst 19601 19602 19552 19630 19635
refl 19598
law 19637
subst 19600 19592 19552 19636 19638
+ 1 19595
= 19596 19640
= 19594 1
+ 357 18680
* 51 17199
+ 11003 19644
= 19645 1
+ 5 18680
+ 17 19644
= 19648 25
spec 56 17176 7171
refl 19647
law 19651
subst 19649 18680 17176 19650 19652
+ 1 19644
= 19645 19654
refl 19643
law 19656
subst 19655 357 5 17985 19657
subst 19646 19647 19547 19653 19658
spec 17992 17176 17998
subst 19642 19643 19547 19659 19660
refl 19593
law 19662
subst 19641 19591 19547 19661 19663
subst 19597 19598 19553 19639 19664
spec 19512 19547 19513
subst 19551 19593 19553 19665 19666
subst 19551 19553 19372 19590 19667
* 19095 12806
* 17343 19210
= 19670 18072
= 19210 1
* 17343 5
* 16692 17
= 19674 1
+ 357 148
+ 11003 146
= 19677 1
+ 5 148
+ 17 146
= 19680 25
refl 19679
law 19682
subst 19681 148 17176 17926 19683
+ 1 146
= 19677 19685
refl 19676
law 19687
subst 19686 357 5 17985 19688
subst 19678 19679 19547 19684 19689
spec 18093 5 18094
subst 19675 19676 19547 19690 19691
= 19210 9189
refl 12806
law 19694
subst 19693 261 17343 17564 19695
subst 19672 19673 19547 19692 19696
refl 19669
law 19698
subst 19671 12806 19547 19697 19699
* 1 19210
= 19361 19701
refl 19355
law 19703
subst 19702 168 19095 19533 19704
subst 19363 19669 19548 19700 19705
subst 19363 19548 19372 19668 19706
subst 19363 19372 19364 19546 19707
subst 19363 19364 13894 19369 19708
subst 19362 19355 13894 19709 19704
* 15478 1
= 19711 19236
= 1 19358
= 19358 1
* 548 261
* 19715 13894
* 389 238
* 19717 15478
* 1 15478
= 19718 19719
spec 12327 261 12328
refl 19716
law 19722
subst 19720 19715 13894 19721 19723
= 1 19718
* 19717 1
* 389 249
= 19726 19727
spec 12357 261 12358
spec 19728 13894 19729
subst 19725 19716 19356 19730 19723
subst 19714 19716 19184 19724 19731
refl 19356
law 19733
subst 19713 19356 19184 19732 19734
refl 19185
law 19736
subst 19712 19184 19356 19735 19737
subst 19360 13894 19355 19710 19738
* 19210 1
* 14458 19740
* 19361 11685
= 19741 19742
* 14504 59
* 540 1
* 246 19745
= 19744 19746
all 19747
* 10917 59
* 2399 70
= 19749 19750
all 19751
all 19752
spec 2876 168 7171
spec 19753 548 19754
spec 19748 12806 19755
spec 19743 19219 19756
subst 19354 19357 19185 19739 19757
refl 19240
law 19759
subst 19353 19240 19185 19758 19760
refl 19234
law 19762
subst 19352 19185 19240 19761 19763
subst 19239 19242 19225 19350 19764
+ 19231 1
= 19232 19766
refl 19230
law 19768
subst 19767 19183 19186 7171 19769
subst 19233 19234 19225 19765 19770
+ 19212 1
* 15479 19772
+ 19231 19328
= 19773 19774
* 19200 8
+ 19201 19334
= 19776 19777
all 19778
spec 74 13895 7171
spec 19779 19220 19780
spec 19775 1 19781
subst 19228 19230 19225 19771 19782
mp 19226 19227 19783
intro 19784
mp 19218 19222 19785
intro 19786
mp 19209 7171 19787
intro 19788
gen 19789
mp 19189 19198 19790
intro 19791
dne 19792
mp 19182 7171 19793
intro 19794
gen 19795
mp 19078 19173 19796
intro 19797
dne 19798
mp 19075 7171 19799
intro 19800
gen 19801
mp 233 7171 19802
intro 19803
dne 19804
intro 19805
intro 19806
intro 19807
intro 19808
gen 19809
gen 19810
gen 19811
gen 19812
mp 2918 19065 19813
intro 19814
* 2715 69
= 19816 1
* 112 83
* 112 69
* 127 19819
= 19820 1
* 112 9275
* 146 148
= 1 19823
spec 19431 70 19432
refl 2872
law 19826
subst 19824 2872 19822 19825 19827
= 19820 17049
= 19819 1
* 17 148
= 1 19831
= 19831 1
= 19831 70
refl 9275
law 19835
subst 19834 70 9189 18632 19836
subst 19833 19008 18872 19029 19837
subst 19832 9275 18872 19838 19836
* 17 64
= 19401 1
= 19410 59
refl 9227
law 19843
subst 19842 69 9078 11751 19844
* 9189 5
spec 18626 5 18627
* 70 5
= 19422 9189
refl 19848
law 19850
subst 19849 70 9189 18632 19851
= 1 19422
spec 9103 5 18637
subst 19853 19848 19840 19854 19851
subst 19841 19848 19846 19852 19855
subst 19841 19846 9227 19847 19856
subst 19841 9227 18872 19845 19857
= 19819 2792
refl 83
law 19860
subst 19859 59 64 9223 19861
subst 19830 19840 18872 19858 19862
subst 19830 18872 9275 19839 19863
refl 19818
law 19865
subst 19829 83 9275 19864 19866
subst 19821 19822 2872 19828 19867
spec 17900 59 17903
subst 19817 19818 2872 19868 19869
gen 19870
gen 19871
gen 19872
gen 19873
mp 2877 19815 19874
intro 19875
spec 2860 1 7171
mp 2783 19877 7171
* 17 18517
s 19879
= 3283 19880
imp 19881 89
all 19882
imp 19883 89
s 59
* 6 19885
= 19886 2864
spec 19882 19885 7171
s 64
* 193 19889
* 1 1
* 1 19891
s 19892
= 19890 19893
subst 13197 5 193 7171 13199
* 6 5
s 19896
* 14139 19897
= 19898 1
+ 19891 19892
+ 19891 19900
+ 19891 19901
+ 1 19902
+ 1 19903
+ 1 19904
+ 51 19905
+ 51 19906
* 193 193
* 193 19908
s 19909
* 6 6
* 6 19911
s 19912
= 1 19913
= 19913 1
+ 19906 51
+ 2862 2863
+ 2862 19917
+ 2862 19918
+ 5 19919
+ 5 19920
+ 5 19921
+ 51 19922
+ 19923 51
= 19924 1
+ 19905 51
+ 51 19926
+ 19922 51
+ 51 19928
= 19929 356
= 19928 1
+ 51 19904
+ 1 19932
spec 18028 19904 18030
+ 19904 51
+ 1 19935
+ 19921 51
+ 5 19937
= 19938 8
= 19937 1
+ 51 19903
+ 1 19941
spec 18028 19903 18030
+ 19903 51
+ 1 19944
+ 19920 51
+ 5 19946
= 19947 8
= 19946 1
+ 51 19902
+ 1 19950
spec 18028 19902 18030
+ 19902 51
+ 1 19953
+ 19919 51
+ 5 19955
= 19956 8
= 19955 1
+ 51 19901
+ 19891 19959
+ 2862 356
+ 2862 1
+ 51 19962
= 19961 19963
+ 18517 8
+ 18517 1
+ 5 19966
= 19965 19967
all 19968
spec 34 19891 7171
spec 19969 51 19970
spec 19964 19901 19971
+ 19901 51
+ 19891 19973
+ 19918 51
+ 2862 19975
= 19976 19962
= 19975 1
+ 51 19900
+ 19891 19979
spec 19964 19900 19971
+ 19900 51
+ 19891 19982
+ 19917 51
+ 2862 19984
= 19985 19962
= 19984 1
+ 51 19892
+ 19891 19988
spec 19964 19892 19971
+ 19892 51
+ 19891 19991
+ 2863 51
+ 2862 19993
= 19994 19962
+ 2863 1
+ 1 2863
= 19996 19997
spec 15 19892 7171
spec 19998 51 19999
refl 19992
law 20001
subst 19995 19991 19988 20000 20002
+ 19917 1
+ 2862 19996
= 20004 20005
+ 18517 5
+ 20007 1
= 20008 19965
all 20009
spec 23 19891 7171
spec 20010 19892 20011
spec 20006 51 20012
subst 19987 19992 19989 20003 20013
subst 19987 19989 19979 19990 20014
refl 19983
law 20016
subst 19986 19982 19979 20015 20017
+ 19918 1
+ 2862 20004
= 20019 20020
spec 20010 19900 20011
spec 20021 51 20022
subst 19978 19983 19980 20018 20023
subst 19978 19980 19959 19981 20024
refl 19974
law 20026
subst 19977 19973 19959 20025 20027
+ 19919 1
+ 2862 20019
= 20029 20030
spec 20010 19901 20011
spec 20031 51 20032
subst 19958 19974 19960 20028 20033
subst 19958 19960 19950 19972 20034
refl 19954
law 20036
subst 19957 19953 19950 20035 20037
+ 19920 1
+ 5 20029
= 20039 20040
spec 22 19902 16492
spec 20041 51 20042
subst 19949 19954 19951 20038 20043
subst 19949 19951 19941 19952 20044
refl 19945
law 20046
subst 19948 19944 19941 20045 20047
+ 19921 1
+ 5 20039
= 20049 20050
spec 22 19903 16492
spec 20051 51 20052
subst 19940 19945 19942 20048 20053
subst 19940 19942 19932 19943 20054
refl 19936
law 20056
subst 19939 19935 19932 20055 20057
+ 19922 1
+ 5 20049
= 20059 20060
spec 22 19904 16492
spec 20061 51 20062
subst 19931 19936 19933 20058 20063
subst 19931 19933 19906 19934 20064
refl 19927
law 20066
subst 19930 19926 19906 20065 20067
+ 19923 1
+ 51 20059
= 20069 20070
spec 18566 19905 18567
spec 20071 51 20072
subst 19925 19927 19907 20068 20073
s 19906
= 1 19924
+ 19906 0
s 20077
+ 19923 0
s 20079
= 20080 193
add0 19906
law 20082
refl 20078
law 20084
subst 20081 20077 19906 20083 20085
addS 19906 0
law 20087
subst 19925 20078 20075 20086 20088
refl 19916
law 20090
subst 20076 19916 20075 20089 20091
= 19913 193
= 19912 1
+ 1 19891
+ 1 20095
+ 51 20096
* 356 20097
+ 5 2862
+ 5 20099
+ 51 20100
* 16711 20101
= 20102 1
+ 1 19901
+ 20097 20104
+ 5 19918
+ 20101 20106
= 20107 1
+ 20096 20104
+ 51 20109
+ 20100 20106
+ 51 20111
= 20112 356
= 20111 1
+ 20095 20104
+ 1 20115
+ 20099 20106
+ 5 20117
= 20118 8
= 20117 1
+ 19891 20104
+ 1 20121
+ 2862 20106
+ 5 20123
= 20124 8
+ 2862 8
+ 5 19962
= 20126 20127
spec 19969 1 19970
spec 20128 19901 20129
refl 20122
law 20131
subst 20125 20121 19903 20130 20132
+ 20099 1
= 20134 20127
spec 22 19891 16492
spec 20135 20104 20136
subst 20120 20122 19904 20133 20137
refl 20116
law 20139
subst 20119 20115 19904 20138 20140
+ 20100 1
+ 5 20134
= 20142 20143
spec 22 20095 16492
spec 20144 20104 20145
subst 20114 20116 19905 20141 20146
refl 20110
law 20148
subst 20113 20109 19905 20147 20149
+ 20101 1
+ 51 20142
= 20151 20152
spec 18566 20096 18567
spec 20153 20104 20154
subst 20108 20110 19906 20150 20155
* 51 20097
* 1 20097
+ 20157 20158
* 51 20101
* 5 20101
+ 20160 20161
= 20162 1
+ 20097 20158
+ 20101 20161
= 20165 20151
= 20161 1
* 1 20096
+ 52 20168
* 5 20100
+ 16543 20170
= 20171 1
+ 1 20168
+ 5 20170
= 20174 8
= 20170 1
* 1 20095
+ 19891 20177
* 5 20099
+ 2862 20179
= 20180 19962
* 5 8
+ 2862 59
= 20182 20183
spec 73 1 16597
spec 20184 19891 20185
refl 20178
law 20187
subst 20181 20177 19900 20186 20188
spec 20184 20095 20185
subst 20176 20178 19901 20189 20190
refl 20173
law 20192
subst 20175 20168 19901 20191 20193
+ 1 20170
= 20171 20195
refl 20169
law 20197
subst 20196 52 1 16605 20198
subst 20172 20173 20104 20194 20199
spec 16612 20096 16613
subst 20167 20169 20104 20200 20201
refl 20164
law 20203
subst 20166 20158 20104 20202 20204
+ 1 20161
= 20162 20206
= 20160 1
* 51 20096
+ 18677 20209
* 51 20100
+ 18677 20211
= 20212 1
+ 51 20209
+ 51 20211
= 20215 356
= 20211 1
* 51 20095
+ 55 20218
* 51 20099
+ 357 20220
= 20221 1
+ 1 20218
+ 5 20220
= 20224 8
= 20220 1
* 51 19891
+ 55 20227
* 51 2862
+ 357 20229
= 20230 1
+ 1 20227
+ 5 20229
= 20233 8
spec 56 19891 7171
refl 20232
law 20236
subst 20234 20227 19891 20235 20237
+ 1 20229
= 20230 20239
refl 20228
law 20241
subst 20240 55 1 17107 20242
subst 20231 20232 20095 20238 20243
spec 17996 1 17997
spec 17995 19891 20245
subst 20226 20228 20095 20244 20246
refl 20223
law 20248
subst 20225 20218 20095 20247 20249
+ 1 20220
= 20221 20251
refl 20219
law 20253
subst 20252 55 1 17107 20254
subst 20222 20223 20096 20250 20255
spec 17995 20095 20245
subst 20217 20219 20096 20256 20257
refl 20214
law 20259
subst 20216 20209 20096 20258 20260
+ 1 20211
= 20212 20262
refl 20210
law 20264
subst 20263 18677 51 18692 20265
subst 20213 20214 20097 20261 20266
spec 18699 20096 18700
subst 20208 20210 20097 20267 20268
refl 20159
law 20270
subst 20207 20157 20097 20269 20271
subst 20163 20164 20105 20205 20272
spec 16715 1 16716
spec 16714 20097 20274
subst 20103 20159 20105 20273 20275
subst 20103 20105 19906 20156 20276
* 356 19908
* 16711 19911
= 20279 16712
= 19911 1
* 356 356
* 16711 16711
= 20283 1
+ 356 20095
spec 18565 20095 19139
* 1 356
+ 18697 20287
* 51 16711
* 5 16711
+ 20289 20290
= 20291 1
+ 356 20287
+ 16711 20290
= 20294 18564
= 20290 1
+ 52 19891
+ 16543 2862
+ 1 2862
= 20298 20299
refl 20297
law 20301
subst 20300 52 1 16605 20302
spec 16612 1 16613
subst 20296 20297 20095 20303 20304
refl 20293
law 20306
subst 20295 20287 20095 20305 20307
+ 1 20290
= 20291 20309
= 20289 1
+ 18677 357
= 20312 1
+ 51 55
+ 51 357
= 20315 356
refl 20314
law 20317
subst 20316 55 1 17107 20318
+ 1 357
= 20312 20320
refl 18698
law 20322
subst 20321 18677 51 18692 20323
subst 20313 20314 356 20319 20324
spec 18699 1 18700
subst 20311 18698 356 20325 20326
refl 20288
law 20328
subst 20310 18697 356 20327 20329
subst 20292 20293 20285 20308 20330
spec 16714 356 20274
subst 20284 20288 20285 20331 20332
subst 20284 20285 20097 20286 20333
* 356 193
* 16711 6
= 20336 16712
refl 20335
law 20338
subst 20337 193 356 19162 20339
* 1 6
= 19911 20341
refl 19908
law 20343
subst 20342 193 356 19162 20344
subst 20281 20335 20282 20340 20345
subst 20281 20282 20097 20334 20346
refl 20278
law 20348
subst 20280 19908 20097 20347 20349
* 1 19911
= 19912 20351
refl 19909
law 20353
subst 20352 193 356 19162 20354
subst 20094 20278 20098 20350 20355
subst 20094 20098 19906 20277 20356
refl 19910
law 20358
subst 20093 19909 19906 20357 20359
subst 19915 20075 19916 20092 20360
subst 19915 19916 19907 20074 20361
subst 19914 19910 19907 20362 20359
+ 51 356
+ 51 20095
* 20364 20365
+ 51 16711
+ 51 20099
* 20367 20368
= 20369 1
+ 1 20104
+ 51 20371
+ 20365 20372
+ 5 20106
+ 51 20374
+ 20368 20375
= 20376 1
+ 20095 20372
+ 51 20378
+ 20099 20375
+ 51 20380
= 20381 356
= 20380 1
+ 19891 20372
+ 1 20384
+ 2862 20375
+ 5 20386
= 20387 8
= 20386 1
+ 19891 20371
+ 51 20390
+ 2862 20374
+ 51 20392
= 20393 356
= 20392 1
spec 20128 20104 20129
subst 20395 20122 19904 20133 20396
refl 20391
law 20398
subst 20394 20390 19904 20397 20399
spec 19964 20371 19971
subst 20389 20391 19932 20400 20401
refl 20385
law 20403
subst 20388 20384 19932 20402 20404
spec 20135 20372 20136
subst 20383 20385 19933 20405 20406
subst 20383 19933 19906 19934 20407
refl 20379
law 20409
subst 20382 20378 19906 20408 20410
+ 20368 1
+ 51 20134
= 20412 20413
spec 18566 20095 18567
spec 20414 20372 20415
subst 20377 20379 19907 20411 20416
* 51 20365
* 356 20365
+ 20418 20419
* 51 20368
* 16711 20368
+ 20421 20422
= 20423 1
+ 20365 20419
+ 20368 20422
= 20426 20412
= 20422 1
+ 1 19900
+ 20365 20429
+ 5 19917
+ 20368 20431
= 20432 1
+ 20095 20429
+ 51 20434
+ 20099 20431
+ 51 20436
= 20437 356
= 20436 1
+ 19891 20429
+ 1 20440
+ 2862 20431
+ 5 20442
= 20443 8
spec 20128 19900 20129
refl 20441
law 20446
subst 20444 20440 20104 20445 20447
spec 20135 20429 20136
subst 20439 20441 20371 20448 20449
refl 20435
law 20451
subst 20438 20434 20371 20450 20452
spec 20414 20429 20415
subst 20433 20435 20372 20453 20454
* 1 20365
+ 20418 20456
* 5 20368
+ 20421 20458
= 20459 1
+ 20365 20456
+ 20368 20458
= 20462 20412
= 20458 1
+ 52 20177
+ 16543 20179
= 20466 1
+ 1 20177
+ 5 20179
= 20469 8
refl 20468
law 20471
subst 20470 20177 19900 20186 20472
+ 1 20179
= 20466 20474
refl 20465
law 20476
subst 20475 52 1 16605 20477
subst 20467 20468 20429 20473 20478
spec 16612 20095 16613
subst 20464 20465 20429 20479 20480
refl 20461
law 20482
subst 20463 20456 20429 20481 20483
+ 1 20458
= 20459 20485
= 20421 1
+ 18677 20218
+ 18677 20220
= 20489 1
+ 51 20218
+ 51 20220
= 20492 356
refl 20491
law 20494
subst 20493 20218 20095 20247 20495
= 20489 20251
refl 20488
law 20498
subst 20497 18677 51 18692 20499
subst 20490 20491 20365 20496 20500
spec 18699 20095 18700
subst 20487 20488 20365 20501 20502
refl 20457
law 20504
subst 20486 20418 20365 20503 20505
subst 20460 20461 20430 20484 20506
spec 16714 20365 20274
subst 20428 20457 20430 20507 20508
subst 20428 20430 20372 20455 20509
refl 20425
law 20511
subst 20427 20419 20372 20510 20512
+ 1 20422
= 20423 20514
refl 20420
law 20516
subst 20515 20418 20365 20503 20517
subst 20424 20425 20373 20513 20518
* 20367 1
+ 55 16712
= 20520 20521
spec 16715 356 16716
spec 20522 20365 20523
subst 20370 20420 20373 20519 20524
subst 20370 20373 19907 20417 20525
* 193 1
s 20527
* 20364 20528
* 20367 19897
= 20530 20520
= 19897 1
+ 20095 51
+ 20099 51
= 20534 1
+ 51 19891
+ 1 20536
spec 18028 19891 18030
+ 19891 51
+ 1 20539
+ 2862 51
+ 5 20541
= 20542 8
= 19962 20299
spec 15 19891 7171
spec 20544 51 20545
refl 20540
law 20547
subst 20543 20539 20536 20546 20548
spec 20135 51 20136
subst 20535 20540 20537 20549 20550
subst 20535 20537 20365 20538 20551
s 20095
= 1 20534
+ 20095 0
s 20555
+ 20099 0
s 20557
= 20558 193
add0 20095
law 20560
refl 20556
law 20562
subst 20559 20555 20095 20561 20563
addS 20095 0
law 20565
subst 20535 20556 20553 20564 20566
refl 20533
law 20568
subst 20554 20533 20553 20567 20569
= 19897 193
= 19896 1
* 356 1
* 16711 5
= 20574 1
+ 55 19891
+ 357 2862
= 20577 20299
refl 20576
law 20579
subst 20578 55 1 17107 20580
spec 16714 1 20274
subst 20575 20576 20095 20581 20582
= 19896 64
refl 20527
law 20585
subst 20584 193 356 19162 20586
subst 20572 20573 20095 20583 20587
refl 20528
law 20589
subst 20571 20527 20095 20588 20590
subst 20532 20553 20533 20570 20591
subst 20532 20533 20365 20552 20592
refl 20529
law 20594
subst 20531 20528 20365 20593 20595
* 1 19897
= 19898 20597
s 193
= 14139 1
+ 356 51
+ 16711 51
= 20602 1
+ 51 19143
+ 51 19111
= 20605 356
refl 20604
law 20607
subst 20606 19143 356 19145 20608
spec 18565 51 19139
subst 20603 20604 20364 20609 20610
s 356
= 1 20602
+ 356 0
s 20614
+ 16711 0
s 20616
= 20617 193
add0 356
law 20619
refl 20615
law 20621
subst 20618 20614 356 20620 20622
addS 356 0
law 20624
subst 20603 20615 20612 20623 20625
refl 20601
law 20627
subst 20613 20601 20612 20626 20628
= 14139 193
refl 20599
law 20631
subst 20630 193 356 19162 20632
subst 20600 20612 20601 20629 20633
subst 20600 20601 20364 20611 20634
* 20599 20528
refl 20636
law 20637
subst 20598 20599 20364 20635 20638
subst 19899 20529 20366 20596 20639
subst 19899 20366 19907 20526 20640
subst 19899 19907 19910 20363 20641
subst 19894 193 5 19895 20642
mp 19887 19888 20643
intro 20644
mp 19884 7171 20645
intro 20646
gen 20647
mp 196 19878 20648
intro 20649
dne 20650
intro 20651
gen 20652
mp 2870 19876 20653
intro 20654
spec 198 1 7171
spec 11621 1 11622
mp 2783 20657 7171
subst 10482 1 0 7171 10502
mp 11619 20658 20659
intro 20660
mp 192 20656 20661
intro 20662
gen 20663
mp 2861 20655 20664
intro 20665
imp 316 89
all 20667
+ 2972 5
= 20669 17
imp 20670 89
all 20671
imp 20672 89
imp 20673 89
imp 340 20674
imp 20675 89
imp 20676 89
all 20677
imp 20678 89
* 193 5
spec 2847 20680 7171
spec 20679 17 20681
imp 348 89
all 20683
imp 20684 89
spec 20683 1 7171
= 20669 240
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
imp 340 20691
imp 20692 89
imp 20693 348
* 2898 1
+ 20695 5
= 20696 548
imp 20697 89
all 20698
imp 20699 89
imp 20700 89
imp 13614 20701
imp 20702 89
imp 20703 13623
all 20704
= 309 389
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
imp 298 20710
imp 20711 89
= 389 300
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
imp 298 20717
imp 20718 89
imp 20712 20719
all 20720
all 20721
spec 2852 112 7171
spec 20722 17 20723
spec 20705 5 20724
spec 20694 1 20725
mp 316 20726 7171
mp 307 20686 20727
intro 20728
mp 20685 7171 20729
intro 20730
gen 20731
mp 20668 20682 20732
intro 20733
dne 20734
gen 20735
gen 20736
gen 20737
mp 2859 20666 20738
intro 20739
mp 298 7171 7171
intro 20741
intro 20742
mp 315 7171 20743
intro 20744
dne 20745
mp 298 7171 20746
mp 313 7171 7171
intro 20748
intro 20749
mp 315 7171 20750
intro 20751
dne 20752
spec 331 1 7171
+ 15956 17
= 20755 42
= 2972 328
spec 66 294 7171
spec 20757 1 20758
refl 309
law 20760
subst 20756 308 299 20759 20761
= 1 20755
subst 20763 309 127 7171 20761
subst 9663 309 300 20762 20764
mp 301 20754 20765
intro 20766
mp 333 7171 20767
intro 20768
gen 20769
mp 312 20753 20770
intro 20771
dne 20772
mp 304 20747 20773
intro 20774
intro 20775
gen 20776
gen 20777
gen 20778
gen 20779
mp 2853 20740 20780
intro 20781
= 279 168
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
imp 278 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
imp 2846 20792
all 20793
= 7 168
imp 20795 89
all 20796
imp 20797 89
+ 3283 5
= 20799 0
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
imp 20798 20804
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
ind 2846
+ 58 0
= 20811 0
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
imp 2774 20816
imp 20817 89
spec 20807 0 7171
mp 2774 7171 19080
* 193 0
+ 20821 0
= 20822 0
spec 20813 0 7171
* 6 0
+ 20825 0
= 20826 1
mul0 193
law 20828
add0 20821
law 20830
subst 20827 20821 0 20829 20831
mp 20823 20824 20832
intro 20833
mp 20815 20820 20834
intro 20835
mp 20818 20819 20836
intro 20837
mp 20809 20810 20838
+ 249 5
= 20840 261
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
imp 18189 20845
imp 20846 89
imp 20847 89
all 20848
imp 20849 89
mp 2840 7171 7171
intro 20851
intro 20852
mp 2842 7171 20853
intro 20854
dne 20855
+ 13086 5
= 20857 238
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
imp 1094 20862
imp 20863 89
imp 20864 89
all 20865
imp 20866 89
= 6 261
imp 20868 89
= 13837 238
imp 20870 89
all 20871
imp 20872 89
+ 249 168
= 20874 261
imp 20875 89
all 20876
imp 20877 89
imp 20878 89
imp 20873 20879
imp 20880 89
spec 20865 6 7171
imp 19110 89
= 13842 5
imp 20884 89
all 20885
imp 20886 89
imp 20883 20887
imp 11105 20888
spec 210 6 7171
spec 20889 261 20890
mp 15193 20891 7171
mp 20869 20892 7171
mp 20873 7171 20893
+ 266 6
= 20895 168
spec 20876 1 7171
+ 246 168
= 20898 1
s 279
+ 246 17
s 20901
= 20902 193
refl 20900
law 20904
subst 20903 279 17 7171 20905
addS 266 5
law 20907
subst 20899 20900 168 20906 20908
mp 20896 20897 20909
intro 20910
mp 20878 20894 20911
intro 20912
mp 20881 20882 20913
intro 20914
mp 20867 7171 20915
intro 20916
+ 249 0
= 20918 261
imp 20919 89
all 20920
imp 20921 89
imp 20922 89
imp 13208 20923
imp 20924 89
spec 20865 0 7171
spec 2774 112 7171
mp 13208 7171 20927
* 261 193
+ 20929 0
= 20930 168
spec 20920 193 7171
* 238 6
+ 20933 0
= 20934 1
+ 266 261
+ 246 238
= 20937 1
+ 64 1
+ 64 168
= 20939 20940
= 1 238
= 1 168
refl 6
law 20944
subst 20943 6 261 7171 20945
refl 261
law 20947
subst 20942 261 6 20946 20948
+ 58 6
refl 20950
law 20951
subst 20941 6 261 20949 20952
subst 20938 20895 168 20909 20953
mulS 261 1
law 20955
add0 20929
law 20957
subst 20935 20929 20936 20956 20958
subst 20935 20936 168 20954 20959
mp 20931 20932 20960
intro 20961
mp 20922 20928 20962
intro 20963
mp 20925 20926 20964
intro 20965
mp 20867 7171 20966
intro 20967
mp 20869 20917 20968
intro 20969
dne 20970
mp 20867 7171 20971
intro 20972
gen 20973
mp 2839 20856 20974
intro 20975
dne 20976
intro 20977
mp 278 7171 7171
intro 20979
intro 20980
mp 2842 7171 20981
intro 20982
dne 20983
mp 278 20978 20984
mp 20850 7171 20985
intro 20986
gen 20987
mp 2845 7171 20988
intro 20989
dne 20990
intro 20991
gen 20992
mp 20794 20839 20993
gen 20994
mp 2848 20782 20995
intro 20996
= 8 261
imp 20998 89
all 20999
imp 21000 89
imp 21001 2822
imp 2783 21002
all 21003
imp 21004 2826
imp 21005 89
imp 21006 89
imp 2783 21007
imp 21008 89
imp 21009 89
all 21010
imp 21011 89
imp 2834 21012
all 21013
imp 216 89
all 21015
imp 21016 89
imp 21017 2822
imp 2783 21018
all 21019
imp 21020 200
imp 21021 89
imp 21022 89
imp 2783 21023
imp 21024 89
imp 21025 89
all 21026
imp 21027 89
ind 2834
= 59 168
imp 21030 89
all 21031
imp 21032 89
imp 21017 21033
imp 2783 21034
all 21035
imp 102 89
imp 21036 21037
imp 21038 89
imp 21039 89
imp 2774 21040
imp 21041 89
spec 21026 193 7171
= 356 0
imp 21044 89
all 21045
imp 21046 89
spec 181 0 7171
imp 108 2783
imp 2779 21049
all 21050
spec 125 51 7171
spec 21051 1 21052
spec 21050 0 21053
mp 2783 21054 7171
mp 21017 21055 7171
mp 21047 21048 21056
intro 21057
dne 21058
intro 21059
intro 21060
gen 21061
mp 21036 7171 21062
mp 102 21063 15844
intro 21064
mp 21039 20820 21065
intro 21066
mp 21042 21043 21067
intro 21068
mp 21028 21029 21069
= 8 238
imp 21071 89
all 21072
imp 21073 89
imp 21074 2822
imp 2783 21075
all 21076
imp 3061 89
imp 21077 21078
imp 21079 89
imp 21080 89
imp 2783 21081
imp 21082 89
imp 21083 89
all 21084
imp 21085 89
* 5 168
= 356 21087
imp 21088 89
all 21089
imp 21090 89
* 17 261
= 59 21092
imp 21093 89
all 21094
imp 21095 89
imp 21001 21096
imp 2783 21097
all 21098
= 113 21087
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
imp 21099 21104
imp 21105 89
imp 21106 89
imp 21091 21107
imp 21108 89
spec 21084 20341 7171
= 356 168
imp 21111 89
all 21112
imp 21113 89
spec 2790 1 7171
spec 2789 6 21115
mp 2783 21116 7171
spec 2774 5 7171
mp 21114 21117 21118
mp 21091 7171 21119
imp 20943 89
= 70 112
imp 21122 89
all 21123
imp 21124 89
= 70 148
imp 21126 89
all 21127
imp 21128 89
imp 21125 21129
spec 2803 1 7171
spec 2802 5 21131
spec 21130 168 21132
imp 2885 2933
imp 2783 21134
spec 21135 1 7171
mp 2783 21136 7171
spec 2805 17 18399
spec 209 168 18397
mp 21001 21139 7171
mp 21121 21140 7171
mp 278 21138 21141
mp 2818 21137 21142
mp 2822 21133 21143
mp 21096 7171 21144
intro 21145
= 64 21087
spec 21094 5 7171
= 9189 21092
subst 10482 1 168 7171 10502
* 1 261
= 266 21151
spec 66 168 7171
spec 21152 5 21153
subst 21149 168 1 21150 21154
mp 21147 21148 21155
intro 21156
mp 21096 7171 21157
intro 21158
mp 21121 21146 21159
intro 21160
dne 21161
intro 21162
intro 21163
gen 21164
mp 21099 7171 21165
= 8 21087
imp 21167 89
all 21168
imp 21169 89
spec 14980 1 14981
spec 16021 20341 21171
mp 121 21172 7171
spec 2813 1 7171
spec 2812 6 21174
mp 21114 21175 21118
mp 21170 21173 21176
mp 21103 21166 21177
intro 21178
mp 21106 21120 21179
intro 21180
mp 21109 21110 21181
intro 21182
intro 21183
mp 121 7171 7171
intro 21185
intro 21186
mp 2827 7171 21187
intro 21188
dne 21189
mp 121 21184 21190
intro 21191
mp 2825 7171 7171
intro 21193
intro 21194
mp 2827 7171 21195
intro 21196
dne 21197
mp 2825 21192 21198
intro 21199
mp 2828 7171 7171
intro 21201
intro 21202
mp 2830 7171 21203
intro 21204
dne 21205
mp 2828 21200 21206
intro 21207
mp 2830 7171 15150
intro 21209
dne 21210
mp 2783 21208 21211
intro 21212
mp 2831 21213 7171
mp 21086 7171 21214
intro 21215
gen 21216
mp 2833 7171 21217
intro 21218
dne 21219
intro 21220
gen 21221
mp 21014 21070 21222
gen 21223
mp 2836 20997 21224
intro 21225
+ 16546 1
= 21227 69
imp 21228 89
all 21229
imp 21230 89
= 25 16546
imp 21232 89
all 21233
imp 21234 89
= 113 17388
imp 21236 89
all 21237
imp 21238 89
+ 17388 1
= 21240 5
imp 21241 89
all 21242
imp 21243 89
imp 21244 121
imp 21239 21245
spec 16022 16543 16023
spec 21246 59 21247
= 5 16543
imp 10481 121
spec 110 5 7171
spec 21250 16543 21251
= 1 16546
refl 16543
law 21254
subst 21253 16543 5 16569 21255
mp 21249 21252 21256
mp 21235 21248 21257
= 21240 148
imp 21259 89
all 21260
imp 21261 89
imp 2783 21262
imp 18211 21263
= 147 17399
imp 21265 89
all 21266
imp 21267 89
imp 108 21268
imp 16072 21269
all 21270
= 886 112
imp 21272 89
all 21273
imp 21274 89
+ 11706 1
= 21276 148
imp 21277 89
all 21278
imp 21279 89
imp 108 21280
imp 21275 21281
all 21282
all 21283
spec 157 5 7171
spec 21284 5 21285
spec 21271 51 21286
spec 21264 1 21287
mp 15185 21288 15187
mp 2783 21289 7171
mp 21231 21258 21290
intro 21291
gen 21292
gen 21293
mp 2814 21226 21294
intro 21295
+ 19113 1
= 21297 19111
imp 21298 89
all 21299
imp 21300 89
= 17266 18
imp 21302 89
all 21303
imp 21304 89
imp 21305 16019
all 21306
spec 166 5 7171
spec 21307 1 21308
spec 164 51 21309
= 169 19111
imp 21311 89
all 21312
imp 21313 89
= 21297 168
imp 21315 89
all 21316
imp 21317 89
+ 17546 1
= 21319 261
imp 21320 89
all 21321
imp 21322 89
= 21319 5
imp 21324 89
all 21325
imp 21326 89
imp 11105 21327
imp 21323 21328
+ 16723 1
= 21330 17
imp 21331 89
all 21332
imp 21333 89
= 21330 5
imp 21335 89
all 21336
imp 21337 89
imp 108 21338
imp 21334 21339
all 21340
spec 125 19111 7171
spec 21341 6 21342
spec 21329 19143 21343
= 19111 6
imp 19115 21327
spec 110 19111 7171
spec 21346 6 21347
subst 20943 6 16711 19132 20945
subst 19115 16711 6 21349 19112
mp 21345 21348 21350
mp 21318 21344 21351
= 7 19111
imp 21353 89
all 21354
imp 21355 89
= 372 168
imp 21357 89
all 21358
imp 21359 89
imp 186 11105
imp 21360 21361
spec 11118 193 11119
spec 21362 19143 21363
mp 173 21364 7171
= 193 19143
imp 19142 186
spec 110 193 7171
spec 21367 19143 21368
subst 19146 19143 356 19145 19160
subst 19142 356 19143 21370 19162
mp 21366 21369 21371
mp 21356 21365 21372
mp 21314 21352 21373
mp 21301 21310 21374
intro 21375
gen 21376
gen 21377
mp 2807 21296 21378
intro 21379
= 17049 788
imp 21381 89
all 21382
imp 21383 89
* 112 64
= 21385 69
spec 21382 64 7171
* 127 9078
= 21388 1
* 2792 5
* 17399 17
= 21391 9189
refl 21390
law 21393
subst 21392 2792 17 7171 21394
= 1 21391
spec 17901 1 17902
spec 17434 5 21397
subst 21396 21390 21385 21398 21394
subst 21389 21390 69 21395 21399
mp 21386 21387 21400
intro 21401
mp 21384 7171 21402
intro 21403
gen 21404
mp 2795 7171 21405
intro 21406
dne 21407
intro 21408
gen 21409
gen 21410
gen 21411
mp 2804 21380 21412
intro 21413
+ 18677 1
= 21415 69
imp 21416 89
all 21417
imp 21418 89
= 356 18677
imp 21420 89
all 21421
imp 21422 89
= 21415 5
imp 21424 89
all 21425
imp 21426 89
imp 21427 2783
imp 21423 21428
spec 21051 18677 21052
spec 21429 59 21430
= 51 18677
= 51 1
imp 21433 2783
spec 110 51 7171
spec 21434 18677 21435
= 1 18677
refl 18677
law 21438
subst 21437 18677 51 18692 21439
mp 21432 21436 21440
mp 21423 21431 21441
= 21415 148
imp 21443 89
all 21444
imp 21445 89
imp 2783 21446
imp 2995 21447
= 16083 17399
imp 21449 89
all 21450
imp 21451 89
imp 108 21452
imp 2881 21453
all 21454
spec 16098 5 16099
spec 21455 51 21456
spec 21448 1 21457
mp 2779 21458 7171
mp 2783 21459 7171
mp 21419 21442 21460
intro 21461
intro 21462
gen 21463
gen 21464
mp 2791 21414 21465
intro 21466
imp 97 2774
spec 175 0 7171
spec 21468 1 21469
mp 97 21470 18171
gen 21471
mp 2775 21467 21472
intro 21473
= 51 438
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 437 21479
imp 21480 89
= 51 300
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
imp 298 21486
imp 21487 89
= 51 462
imp 21489 89
all 21490
imp 21491 89
imp 21492 89
imp 460 21493
imp 21494 89
imp 21488 21495
imp 2755 21496
all 21497
all 21498
imp 21481 89
imp 21499 21500
imp 21501 89
imp 21502 89
imp 21481 21503
imp 21504 89
imp 21505 89
all 21506
imp 21507 89
spec 2768 51 7171
s 18677
= 433 21510
imp 21511 89
all 21512
imp 21513 89
* 1 21510
+ 21515 51
= 51 21516
imp 21517 89
all 21518
imp 21519 89
imp 21520 89
imp 21514 21521
imp 21522 89
* 168 51
s 21524
= 7 21525
imp 21526 89
all 21527
imp 21528 89
* 1 21525
+ 21530 5
= 51 21531
imp 21532 89
all 21533
imp 21534 89
imp 21535 89
imp 21529 21536
imp 21537 89
* 454 51
s 21539
= 453 21540
imp 21541 89
all 21542
imp 21543 89
* 1 21540
+ 21545 451
= 51 21546
imp 21547 89
all 21548
imp 21549 89
imp 21550 89
imp 21544 21551
imp 21552 89
imp 21538 21553
imp 2755 21554
all 21555
all 21556
imp 21523 89
imp 21557 21558
imp 21559 89
imp 21560 89
imp 21523 21561
imp 21562 89
spec 21506 51 7171
+ 432 0
= 21565 21510
spec 21512 0 7171
= 21565 1
+ 51 51
= 1 21510
= 21510 1
= 1 21569
= 21569 1
+ 51 0
s 21574
= 21575 193
add0 51
law 21577
refl 21575
law 21579
subst 21576 21574 51 21578 21580
addS 51 0
law 21582
subst 21573 21575 432 21581 21583
refl 21569
law 21585
subst 21572 21569 432 21584 21586
= 21510 193
refl 21510
law 21589
subst 21588 18677 51 18692 21590
subst 21571 432 21569 21587 21591
subst 21570 21510 21569 21592 21590
+ 21569 0
add0 21569
law 21595
= 21565 19148
refl 21565
law 21598
subst 21597 432 21569 21587 21599
subst 21568 21594 21569 21596 21600
subst 21568 21569 21510 21593 21601
mp 21566 21567 21602
intro 21603
mp 21514 7171 21604
* 0 21510
+ 21606 51
= 51 21607
spec 21518 0 7171
= 1 21607
= 21607 1
+ 0 51
spec 3 51 7171
= 21607 19143
= 21606 1
* 0 21569
spec 49 21569 7171
= 21606 48
refl 21606
law 21619
subst 21618 21510 21569 21592 21620
subst 21615 21616 0 21617 21621
refl 21607
law 21623
subst 21614 21606 0 21622 21624
subst 21611 21612 51 21613 21625
subst 21610 21607 51 21626 21624
mp 21608 21609 21627
intro 21628
mp 21520 21605 21629
intro 21630
mp 21523 7171 21631
mp 21557 7171 15249
mp 21523 21633 21631
intro 21634
mp 21560 21632 21635
intro 21636
mp 21563 21564 21637
intro 21638
mp 21508 21509 21639
intro 21640
mp 2770 21474 21641
intro 21642
imp 204 89
spec 236 1 7171
spec 235 5 21645
mp 21644 21646 7171
mp 186 7171 21647
intro 21648
dne 21649
intro 21650
gen 21651
gen 21652
mp 2751 21643 21653
intro 21654
+ 238 17
+ 21656 1
= 21657 135
imp 21658 89
all 21659
imp 21660 89
= 2737 21656
imp 21662 89
all 21663
imp 21664 89
s 3389
+ 21666 1
+ 241 112
= 21667 21668
imp 21669 89
all 21670
imp 21671 89
+ 21668 1
= 21673 5
imp 21674 89
all 21675
imp 21676 89
= 21667 5
imp 21678 89
all 21679
imp 21680 89
imp 21677 21681
imp 21672 21682
s 8867
+ 21684 1
= 21685 17
imp 21686 89
all 21687
imp 21688 89
= 21685 5
imp 21690 89
all 21691
imp 21692 89
imp 108 21693
imp 21689 21694
all 21695
+ 261 5
s 135
spec 125 21698 7171
spec 21696 21697 21699
spec 21683 25 21700
= 21698 21697
= 2736 1
imp 21703 21681
spec 110 21698 7171
spec 21704 21697 21705
= 1 21656
s 128
= 239 21708
spec 11 112 7171
spec 21709 5 21710
refl 21697
law 21712
subst 21707 21697 21698 21711 21713
mp 21702 21706 21714
mp 21665 21701 21715
= 21673 14792
imp 21717 89
all 21718
imp 21719 89
imp 121 21720
imp 12410 21721
= 7181 240
imp 21723 89
all 21724
imp 21725 89
+ 549 17
+ 21727 1
= 21728 2977
imp 21729 89
all 21730
imp 21731 89
imp 108 21732
imp 21726 21733
all 21734
= 3314 112
imp 21736 89
all 21737
imp 21738 89
+ 1005 17
+ 21740 1
= 21741 135
imp 21742 89
all 21743
imp 21744 89
imp 108 21745
imp 21739 21746
all 21747
all 21748
spec 144 261 7171
spec 21749 17 21750
spec 21735 5 21751
spec 21722 1 21752
mp 2735 21753 7171
mp 108 21754 7171
mp 21661 21716 21755
intro 21756
intro 21757
gen 21758
gen 21759
gen 21760
gen 21761
mp 2747 21655 21762
intro 21763
= 372 238
imp 21765 89
all 21766
imp 21767 89
imp 21768 2394
all 21769
all 21770
all 21771
imp 18291 2622
all 21773
imp 21774 89
imp 10395 21775
imp 21776 89
imp 21777 89
imp 371 21778
imp 21779 89
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
imp 18291 2700
all 21787
imp 21788 89
imp 10419 21789
imp 21790 89
imp 21791 89
imp 371 21792
imp 21793 89
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
all 21798
imp 21799 89
imp 21800 2717
imp 21786 21801
all 21802
all 21803
imp 21772 21804
imp 2722 21805
all 21806
imp 771 3903
imp 21808 89
imp 21809 89
imp 719 21810
imp 21811 89
imp 21812 89
imp 606 21813
imp 21814 89
imp 21815 89
imp 419 21816
imp 21817 89
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
all 21822
imp 21823 89
imp 21824 89
all 21825
imp 21826 89
imp 21827 89
all 21828
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
imp 397 21833
imp 823 884
imp 21835 89
imp 21834 21836
imp 21837 89
= 2096 240
imp 21839 89
all 21840
imp 21841 89
imp 21842 884
= 886 540
imp 21844 89
all 21845
imp 21846 89
= 891 405
imp 2132 960
imp 21849 89
imp 21850 89
imp 21848 21851
imp 21852 89
imp 21853 89
all 21854
imp 21855 89
imp 21856 89
all 21857
imp 21858 89
imp 21859 89
all 21860
imp 21861 89
imp 21862 89
all 21863
imp 21864 89
imp 21847 21865
imp 21866 89
imp 21843 21867
imp 21868 89
imp 21869 1939
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21877 2717
imp 21838 21878
imp 15235 21879
all 21880
all 21881
all 21882
imp 388 4342
all 21884
imp 21885 89
imp 10452 21886
imp 21887 89
imp 21888 89
imp 371 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
imp 388 4098
all 21898
imp 21899 89
imp 384 21900
imp 21901 89
imp 21902 89
imp 371 21903
imp 21904 89
imp 21905 89
all 21906
imp 21907 89
imp 21908 89
all 21909
imp 21910 89
imp 21911 4009
imp 21897 21912
all 21913
all 21914
imp 21883 21915
ind 2722
= 1 8952
imp 388 2622
all 21919
imp 21920 89
imp 384 21921
imp 21922 89
imp 21923 89
imp 371 21924
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
all 21930
imp 21931 89
imp 21932 191
= 392 428
imp 21934 89
all 21935
imp 21936 89
= 399 475
imp 21938 89
all 21939
imp 21940 89
= 406 1171
imp 21941 21942
= 4421 398
imp 21944 89
all 21945
imp 21946 89
imp 21947 415
imp 21948 89
imp 21943 21949
imp 21950 89
= 4430 398
imp 21952 89
all 21953
imp 21954 89
imp 21955 426
= 429 1127
imp 4473 585
imp 21958 89
imp 21959 89
imp 21957 21960
imp 21961 89
imp 21962 89
all 21963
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
imp 21941 21974
imp 21975 89
imp 21956 21976
imp 21977 89
* 772 1135
s 21979
= 7 21980
imp 21981 89
all 21982
imp 21983 89
* 1 21980
+ 21985 5
= 446 21986
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
imp 21984 21991
imp 21992 89
imp 21993 792
imp 21994 89
imp 21995 89
imp 4551 21996
imp 21997 89
imp 21998 89
imp 719 21999
imp 22000 89
imp 22001 89
imp 21978 22002
imp 22003 89
imp 22004 89
imp 21951 22005
imp 22006 89
imp 22007 89
all 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
imp 22013 89
all 22014
imp 22015 89
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
imp 21937 22022
imp 21937 89
imp 22024 191
imp 22025 89
imp 22023 22026
imp 22027 89
imp 22028 846
imp 22029 89
imp 22030 89
imp 336 22031
imp 22032 89
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
imp 388 22039
all 22040
imp 22041 89
imp 384 22042
imp 22043 89
imp 22044 89
imp 371 22045
imp 22046 89
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
all 22051
imp 22052 89
imp 22053 191
all 22054
= 392 655
imp 22056 89
all 22057
imp 22058 89
= 399 1135
imp 22060 89
all 22061
imp 22062 89
= 406 475
imp 22063 22064
= 4979 398
imp 22066 89
all 22067
imp 22068 89
imp 22069 415
imp 22070 89
imp 22065 22071
imp 22072 89
= 4988 398
imp 22074 89
all 22075
imp 22076 89
imp 22077 426
= 429 4164
imp 5031 585
imp 22080 89
imp 22081 89
imp 22079 22082
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
imp 22087 89
all 22088
imp 22089 89
imp 22090 89
all 22091
imp 22092 89
imp 22093 89
all 22094
imp 22095 89
imp 22063 22096
imp 22097 89
imp 22078 22098
imp 22099 89
* 772 446
s 22101
= 7 22102
imp 22103 89
all 22104
imp 22105 89
* 1 22102
+ 22107 5
= 1127 22108
imp 22109 89
all 22110
imp 22111 89
imp 22112 89
imp 22106 22113
imp 22114 89
imp 22115 792
imp 22116 89
imp 22117 89
imp 771 22118
imp 22119 89
imp 22120 89
imp 719 22121
imp 22122 89
imp 22123 89
imp 22100 22124
imp 22125 89
imp 22126 89
imp 22073 22127
imp 22128 89
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
all 22133
imp 22134 89
imp 22135 89
all 22136
imp 22137 89
imp 22138 89
all 22139
imp 22140 89
imp 22141 89
all 22142
imp 22143 89
imp 22059 22144
imp 22059 89
imp 22146 191
imp 22147 89
imp 22145 22148
imp 22149 89
imp 22150 846
imp 22151 89
imp 22152 89
imp 336 22153
imp 22154 89
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 388 22161
all 22162
imp 22163 89
imp 384 22164
imp 22165 89
imp 22166 89
imp 371 22167
imp 22168 89
imp 22169 89
all 22170
imp 22171 89
imp 22172 89
all 22173
imp 22174 89
imp 22175 191
all 22176
all 22177
* 772 1127
s 22179
= 7 22180
imp 22181 89
all 22182
imp 22183 89
* 1 22180
+ 22185 5
= 4164 22186
imp 22187 89
all 22188
imp 22189 89
imp 22190 89
imp 22184 22191
imp 22192 89
imp 22193 792
imp 22194 89
imp 22195 89
imp 771 22196
imp 22197 89
imp 22198 89
imp 719 22199
imp 22200 89
imp 22201 89
imp 606 22202
imp 22203 89
imp 22204 89
imp 419 22205
imp 22206 89
imp 22207 89
all 22208
imp 22209 89
imp 22210 89
all 22211
imp 22212 89
imp 22213 89
all 22214
imp 22215 89
imp 22216 89
all 22217
imp 22218 89
imp 22219 89
all 22220
imp 22221 89
imp 397 22222
imp 22223 825
imp 22224 89
imp 22225 846
imp 22226 89
imp 22227 89
imp 336 22228
imp 22229 89
imp 22230 89
all 22231
imp 22232 89
imp 22233 89
all 22234
imp 22235 89
imp 388 22236
all 22237
imp 22238 89
imp 384 22239
imp 22240 89
imp 22241 89
imp 371 22242
imp 22243 89
imp 22244 89
all 22245
imp 22246 89
imp 22247 89
all 22248
imp 22249 89
imp 22250 191
all 22251
all 22252
all 22253
= 1378 780
imp 22255 89
all 22256
imp 22257 89
imp 22258 89
imp 778 22259
imp 22260 89
imp 22261 792
imp 22262 89
imp 22263 89
imp 771 22264
imp 22265 89
imp 22266 89
imp 719 22267
imp 22268 89
imp 22269 89
imp 606 22270
imp 22271 89
imp 22272 89
imp 419 22273
imp 22274 89
imp 22275 89
all 22276
imp 22277 89
imp 22278 89
all 22279
imp 22280 89
imp 22281 89
all 22282
imp 22283 89
imp 22284 89
all 22285
imp 22286 89
imp 22287 89
all 22288
imp 22289 89
imp 397 22290
imp 22291 825
imp 22292 89
imp 22293 846
imp 22294 89
imp 22295 89
imp 336 22296
imp 22297 89
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
all 22302
imp 22303 89
imp 388 22304
all 22305
imp 22306 89
imp 384 22307
imp 22308 89
imp 22309 89
imp 371 22310
imp 22311 89
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 22318 191
all 22319
all 22320
all 22321
all 22322
spec 877 393 7171
spec 22323 540 22324
spec 22254 389 22325
spec 22178 548 22326
spec 22055 240 22327
spec 21933 5 22328
mp 21897 22329 7171
subst 13197 5 0 22330 13199
= 0 2716
imp 388 2700
all 22333
imp 22334 89
imp 384 22335
imp 22336 89
imp 22337 89
imp 371 22338
imp 22339 89
imp 22340 89
all 22341
imp 22342 89
imp 22343 89
all 22344
imp 22345 89
imp 22346 191
imp 4657 1037
imp 22348 89
imp 22349 89
all 22350
imp 22351 89
imp 22352 89
all 22353
imp 22354 89
imp 22355 846
imp 22356 89
imp 22357 89
imp 336 22358
imp 22359 89
imp 22360 89
all 22361
imp 22362 89
imp 22363 89
all 22364
imp 22365 89
imp 388 22366
all 22367
imp 22368 89
imp 384 22369
imp 22370 89
imp 22371 89
imp 371 22372
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 22380 191
all 22381
spec 1073 127 7171
spec 22382 548 22383
spec 22347 1 22384
mp 21911 22385 7171
subst 10482 1 0 22386 10502
* 2715 0
= 1 22388
* 788 0
= 22388 1
* 11703 0
mul0 11703
law 22393
* 1 0
= 22388 22395
refl 22390
law 22397
subst 22396 788 11703 17592 22398
subst 22391 22392 0 22394 22399
subst 22389 22390 0 22400 22398
subst 22332 0 1 22387 22401
subst 21918 0 5 22331 22402
intro 22403
intro 22404
gen 22405
gen 22406
intro 22407
mp 21916 21917 22408
imp 4031 5170
all 22410
imp 22411 89
imp 4124 22412
imp 22413 89
imp 22414 89
imp 371 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
all 22421
imp 22422 89
+ 393 240
s 22424
+ 22425 1
= 22426 405
imp 22427 89
all 22428
imp 22429 89
imp 2136 2664
all 22431
all 22432
imp 22433 2155
imp 22434 89
imp 22435 89
imp 445 22436
imp 22437 89
imp 22438 89
all 22439
imp 22440 89
imp 22441 89
all 22442
imp 22443 89
imp 4844 792
imp 22445 89
imp 22446 89
imp 22444 22447
imp 22448 89
imp 22449 89
imp 3886 22450
imp 22451 89
imp 22452 89
imp 4815 22453
imp 22454 89
imp 22455 89
imp 4735 22456
imp 22457 89
imp 22458 89
all 22459
imp 22460 89
imp 22461 89
all 22462
imp 22463 89
imp 22464 89
all 22465
imp 22466 89
imp 22467 89
all 22468
imp 22469 89
imp 22470 89
all 22471
imp 22472 89
imp 22430 22473
imp 22430 89
imp 22475 191
imp 22476 89
imp 22474 22477
imp 22478 89
= 112 8
imp 22480 89
imp 22479 22481
imp 22482 89
imp 22483 89
imp 22423 22484
imp 22485 89
imp 22486 89
all 22487
imp 22488 89
imp 22489 89
all 22490
= 7 1005
imp 22492 89
all 22493
imp 22494 89
imp 22495 4612
all 22496
imp 22497 89
imp 10570 22498
imp 22499 89
imp 22500 89
imp 371 22501
imp 22502 89
imp 22503 89
all 22504
imp 22505 89
imp 22506 89
all 22507
imp 22508 89
imp 4372 5518
all 22510
imp 22511 89
imp 3439 22512
imp 22513 89
imp 22514 89
imp 371 22515
imp 22516 89
imp 22517 89
all 22518
imp 22519 89
imp 22520 89
all 22521
imp 22522 89
+ 743 548
s 22524
+ 22525 1
= 22526 398
imp 22527 89
all 22528
imp 22529 89
imp 3328 1477
all 22531
all 22532
imp 22533 3795
imp 22534 89
imp 22535 89
imp 445 22536
imp 22537 89
imp 22538 89
all 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
imp 22544 1509
imp 22545 89
imp 22546 89
imp 7734 22547
imp 22548 89
imp 22549 89
imp 1461 22550
imp 22551 89
imp 22552 89
imp 1368 22553
imp 22554 89
imp 22555 89
all 22556
imp 22557 89
imp 22558 89
all 22559
imp 22560 89
imp 22561 89
all 22562
imp 22563 89
imp 22564 89
all 22565
imp 22566 89
imp 22567 89
all 22568
imp 22569 89
imp 22530 22570
imp 22530 89
imp 22572 191
imp 22573 89
imp 22571 22574
imp 22575 89
imp 22576 1821
imp 22577 89
imp 22578 89
imp 22523 22579
imp 22580 89
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
all 22585
imp 22586 89
imp 22509 22587
imp 1094 5170
all 22589
imp 22590 89
imp 1090 22591
imp 22592 89
imp 22593 89
imp 371 22594
imp 22595 89
imp 22596 89
all 22597
imp 22598 89
imp 22599 89
all 22600
imp 22601 89
imp 1345 5867
all 22603
imp 22604 89
imp 1341 22605
imp 22606 89
imp 22607 89
imp 371 22608
imp 22609 89
imp 22610 89
all 22611
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
s 406
+ 22617 1
= 22618 407
imp 22619 89
all 22620
imp 22621 89
imp 623 4267
all 22623
all 22624
imp 22625 940
imp 22626 89
imp 22627 89
imp 445 22628
imp 22629 89
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 22636 4299
imp 22637 89
imp 22638 89
imp 1739 22639
imp 22640 89
imp 22641 89
imp 4251 22642
imp 22643 89
imp 22644 89
imp 4147 22645
imp 22646 89
imp 22647 89
all 22648
imp 22649 89
imp 22650 89
all 22651
imp 22652 89
imp 22653 89
all 22654
imp 22655 89
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
all 22660
imp 22661 89
imp 22622 22662
imp 22622 89
imp 22664 191
imp 22665 89
imp 22663 22666
imp 22667 89
imp 22668 1821
imp 22669 89
imp 22670 89
imp 22616 22671
imp 22672 89
imp 22673 89
all 22674
imp 22675 89
imp 22676 89
all 22677
imp 22678 89
imp 22602 22679
all 22680
imp 6710 792
imp 22682 89
imp 22683 89
imp 5457 22684
imp 22685 89
imp 22686 89
imp 719 22687
imp 22688 89
imp 22689 89
imp 6695 22690
imp 22691 89
imp 22692 89
imp 6668 22693
imp 22694 89
imp 22695 89
all 22696
imp 22697 89
imp 22698 89
all 22699
imp 22700 89
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
all 22708
imp 22709 89
imp 6654 22710
imp 6741 191
imp 22712 89
imp 22711 22713
imp 22714 89
imp 22715 846
imp 22716 89
imp 22717 89
imp 336 22718
imp 22719 89
imp 22720 89
all 22721
imp 22722 89
imp 22723 89
all 22724
imp 22725 89
imp 1094 22726
all 22727
imp 22728 89
imp 1090 22729
imp 22730 89
imp 22731 89
imp 371 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
= 1348 1171
imp 22741 89
all 22742
imp 22743 89
= 1109 4164
imp 22745 89
all 22746
imp 22747 89
= 1357 1127
imp 22748 22749
= 6031 428
imp 22751 89
all 22752
imp 22753 89
imp 22754 415
imp 22755 89
imp 22750 22756
imp 22757 89
= 6040 428
imp 22759 89
all 22760
imp 22761 89
imp 22762 426
= 1376 2448
imp 6083 1440
imp 22765 89
imp 22766 89
imp 22764 22767
imp 22768 89
imp 22769 89
all 22770
imp 22771 89
imp 22772 89
all 22773
imp 22774 89
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
all 22779
imp 22780 89
imp 22748 22781
imp 22782 89
imp 22763 22783
imp 22784 89
* 1118 1378
s 22786
= 7 22787
imp 22788 89
all 22789
imp 22790 89
* 1 22787
+ 22792 5
= 4156 22793
imp 22794 89
all 22795
imp 22796 89
imp 22797 89
imp 22791 22798
imp 22799 89
imp 22800 792
imp 22801 89
imp 22802 89
imp 6161 22803
imp 22804 89
imp 22805 89
imp 719 22806
imp 22807 89
imp 22808 89
imp 22785 22809
imp 22810 89
imp 22811 89
imp 22758 22812
imp 22813 89
imp 22814 89
all 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
imp 22823 89
all 22824
imp 22825 89
imp 22826 89
all 22827
imp 22828 89
imp 22744 22829
imp 22744 89
imp 22831 191
imp 22832 89
imp 22830 22833
imp 22834 89
imp 22835 846
imp 22836 89
imp 22837 89
imp 336 22838
imp 22839 89
imp 22840 89
all 22841
imp 22842 89
imp 22843 89
all 22844
imp 22845 89
imp 1345 22846
all 22847
imp 22848 89
imp 1341 22849
imp 22850 89
imp 22851 89
imp 371 22852
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
all 22858
imp 22859 89
= 1569 400
imp 22861 89
all 22862
imp 22863 89
= 1574 1171
imp 22865 89
all 22866
imp 22867 89
= 1579 511
imp 22868 22869
= 2431 743
imp 22871 89
all 22872
imp 22873 89
imp 22874 415
imp 22875 89
imp 22870 22876
imp 22877 89
= 2440 743
imp 22879 89
all 22880
imp 22881 89
imp 22882 426
= 1596 446
imp 2483 1648
imp 22885 89
imp 22886 89
imp 22884 22887
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
all 22893
imp 22894 89
imp 22895 89
all 22896
imp 22897 89
imp 22898 89
all 22899
imp 22900 89
imp 22868 22901
imp 22902 89
imp 22883 22903
imp 22904 89
imp 623 2547
all 22906
all 22907
imp 22908 940
imp 22909 89
imp 22910 89
imp 445 22911
imp 22912 89
imp 22913 89
all 22914
imp 22915 89
imp 22916 89
all 22917
imp 22918 89
* 744 475
s 22920
= 7 22921
imp 22922 89
all 22923
imp 22924 89
* 1 22921
+ 22926 5
= 1135 22927
imp 22928 89
all 22929
imp 22930 89
imp 22931 89
imp 22925 22932
imp 22933 89
imp 22934 792
imp 22935 89
imp 22936 89
imp 22919 22937
imp 22938 89
imp 22939 89
imp 1739 22940
imp 22941 89
imp 22942 89
imp 22905 22943
imp 22944 89
imp 22945 89
imp 22878 22946
imp 22947 89
imp 22948 89
all 22949
imp 22950 89
imp 22951 89
all 22952
imp 22953 89
imp 22954 89
all 22955
imp 22956 89
imp 22957 89
all 22958
imp 22959 89
imp 22960 89
all 22961
imp 22962 89
imp 22864 22963
imp 22864 89
imp 22965 191
imp 22966 89
imp 22964 22967
imp 22968 89
imp 22969 1821
imp 22970 89
imp 22971 89
imp 22860 22972
imp 22973 89
imp 22974 89
all 22975
imp 22976 89
imp 22977 89
all 22978
imp 22979 89
imp 22740 22980
all 22981
all 22982
= 1096 511
imp 22984 89
all 22985
imp 22986 89
= 1101 1127
imp 22988 89
all 22989
imp 22990 89
= 1106 446
imp 22991 22992
= 5676 407
imp 22994 89
all 22995
imp 22996 89
imp 22997 415
imp 22998 89
imp 22993 22999
imp 23000 89
= 5685 407
imp 23002 89
all 23003
imp 23004 89
imp 23005 426
= 1125 4156
imp 5728 1202
imp 23008 89
imp 23009 89
imp 23007 23010
imp 23011 89
imp 23012 89
all 23013
imp 23014 89
imp 23015 89
all 23016
imp 23017 89
imp 23018 89
all 23019
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 22991 23024
imp 23025 89
imp 23006 23026
imp 23027 89
imp 6932 792
imp 23029 89
imp 23030 89
imp 1253 23031
imp 23032 89
imp 23033 89
imp 719 23034
imp 23035 89
imp 23036 89
imp 23028 23037
imp 23038 89
imp 23039 89
imp 23001 23040
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
imp 23045 89
all 23046
imp 23047 89
imp 23048 89
all 23049
imp 23050 89
imp 23051 89
all 23052
imp 23053 89
imp 23054 89
all 23055
imp 23056 89
imp 22987 23057
imp 22987 89
imp 23059 191
imp 23060 89
imp 23058 23061
imp 23062 89
imp 23063 846
imp 23064 89
imp 23065 89
imp 336 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
imp 1094 23074
all 23075
imp 23076 89
imp 1090 23077
imp 23078 89
imp 23079 89
imp 371 23080
imp 23081 89
imp 23082 89
all 23083
imp 23084 89
imp 23085 89
all 23086
imp 23087 89
= 1348 475
imp 23089 89
all 23090
imp 23091 89
= 1109 1378
imp 23093 89
all 23094
imp 23095 89
= 1357 4164
imp 23096 23097
= 6414 428
imp 23099 89
all 23100
imp 23101 89
imp 23102 415
imp 23103 89
imp 23098 23104
imp 23105 89
= 6423 428
imp 23107 89
all 23108
imp 23109 89
imp 23110 426
= 1376 4438
imp 6465 1440
imp 23113 89
imp 23114 89
imp 23112 23115
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
all 23124
imp 23125 89
imp 23126 89
all 23127
imp 23128 89
imp 23096 23129
imp 23130 89
imp 23111 23131
imp 23132 89
* 1118 4156
s 23134
= 7 23135
imp 23136 89
all 23137
imp 23138 89
* 1 23135
+ 23140 5
= 2448 23141
imp 23142 89
all 23143
imp 23144 89
imp 23145 89
imp 23139 23146
imp 23147 89
imp 23148 792
imp 23149 89
imp 23150 89
imp 1491 23151
imp 23152 89
imp 23153 89
imp 719 23154
imp 23155 89
imp 23156 89
imp 23133 23157
imp 23158 89
imp 23159 89
imp 23106 23160
imp 23161 89
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
all 23166
imp 23167 89
imp 23168 89
all 23169
imp 23170 89
imp 23171 89
all 23172
imp 23173 89
imp 23174 89
all 23175
imp 23176 89
imp 23092 23177
imp 23092 89
imp 23179 191
imp 23180 89
imp 23178 23181
imp 23182 89
imp 23183 846
imp 23184 89
imp 23185 89
imp 336 23186
imp 23187 89
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
all 23192
imp 23193 89
imp 1345 23194
all 23195
imp 23196 89
imp 1341 23197
imp 23198 89
imp 23199 89
imp 371 23200
imp 23201 89
imp 23202 89
all 23203
imp 23204 89
imp 23205 89
all 23206
imp 23207 89
= 1569 428
imp 23209 89
all 23210
imp 23211 89
= 1574 475
imp 23213 89
all 23214
imp 23215 89
= 1579 1171
imp 23216 23217
= 4421 743
imp 23219 89
all 23220
imp 23221 89
imp 23222 415
imp 23223 89
imp 23218 23224
imp 23225 89
= 4430 743
imp 23227 89
all 23228
imp 23229 89
imp 23230 426
= 1596 1127
imp 4473 1648
imp 23233 89
imp 23234 89
imp 23232 23235
imp 23236 89
imp 23237 89
all 23238
imp 23239 89
imp 23240 89
all 23241
imp 23242 89
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
all 23247
imp 23248 89
imp 23216 23249
imp 23250 89
imp 23231 23251
imp 23252 89
* 744 1135
s 23254
= 7 23255
imp 23256 89
all 23257
imp 23258 89
* 1 23255
+ 23260 5
= 446 23261
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
imp 23259 23266
imp 23267 89
imp 23268 792
imp 23269 89
imp 23270 89
imp 1769 23271
imp 23272 89
imp 23273 89
imp 1739 23274
imp 23275 89
imp 23276 89
imp 23253 23277
imp 23278 89
imp 23279 89
imp 23226 23280
imp 23281 89
imp 23282 89
all 23283
imp 23284 89
imp 23285 89
all 23286
imp 23287 89
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
all 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
imp 23212 23297
imp 23212 89
imp 23299 191
imp 23300 89
imp 23298 23301
imp 23302 89
imp 23303 1821
imp 23304 89
imp 23305 89
imp 23208 23306
imp 23307 89
imp 23308 89
all 23309
imp 23310 89
imp 23311 89
all 23312
imp 23313 89
imp 23088 23314
all 23315
all 23316
all 23317
* 1254 1378
s 23319
= 7 23320
imp 23321 89
all 23322
imp 23323 89
* 1 23320
+ 23325 5
= 4156 23326
imp 23327 89
all 23328
imp 23329 89
imp 23330 89
imp 23324 23331
imp 23332 89
imp 23333 792
imp 23334 89
imp 23335 89
imp 1253 23336
imp 23337 89
imp 23338 89
imp 719 23339
imp 23340 89
imp 23341 89
imp 1223 23342
imp 23343 89
imp 23344 89
imp 1117 23345
imp 23346 89
imp 23347 89
all 23348
imp 23349 89
imp 23350 89
all 23351
imp 23352 89
imp 23353 89
all 23354
imp 23355 89
imp 23356 89
all 23357
imp 23358 89
imp 23359 89
all 23360
imp 23361 89
imp 1100 23362
imp 23363 1302
imp 23364 89
imp 23365 846
imp 23366 89
imp 23367 89
imp 336 23368
imp 23369 89
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
imp 1094 23376
all 23377
imp 23378 89
imp 1090 23379
imp 23380 89
imp 23381 89
imp 371 23382
imp 23383 89
imp 23384 89
all 23385
imp 23386 89
imp 23387 89
all 23388
imp 23389 89
* 1118 2448
s 23391
= 7 23392
imp 23393 89
all 23394
imp 23395 89
* 1 23392
+ 23397 5
= 4438 23398
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
imp 23396 23403
imp 23404 89
imp 23405 792
imp 23406 89
imp 23407 89
imp 1491 23408
imp 23409 89
imp 23410 89
imp 719 23411
imp 23412 89
imp 23413 89
imp 1461 23414
imp 23415 89
imp 23416 89
imp 1368 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
imp 23422 89
all 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
all 23432
imp 23433 89
imp 1352 23434
imp 23435 1539
imp 23436 89
imp 23437 846
imp 23438 89
imp 23439 89
imp 336 23440
imp 23441 89
imp 23442 89
all 23443
imp 23444 89
imp 23445 89
all 23446
imp 23447 89
imp 1345 23448
all 23449
imp 23450 89
imp 1341 23451
imp 23452 89
imp 23453 89
imp 371 23454
imp 23455 89
imp 23456 89
all 23457
imp 23458 89
imp 23459 89
all 23460
imp 23461 89
* 744 446
s 23463
= 7 23464
imp 23465 89
all 23466
imp 23467 89
* 1 23464
+ 23469 5
= 1127 23470
imp 23471 89
all 23472
imp 23473 89
imp 23474 89
imp 23468 23475
imp 23476 89
imp 23477 792
imp 23478 89
imp 23479 89
imp 1769 23480
imp 23481 89
imp 23482 89
imp 1739 23483
imp 23484 89
imp 23485 89
imp 1669 23486
imp 23487 89
imp 23488 89
imp 1589 23489
imp 23490 89
imp 23491 89
all 23492
imp 23493 89
imp 23494 89
all 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 23500 89
all 23501
imp 23502 89
imp 23503 89
all 23504
imp 23505 89
imp 1573 23506
imp 23507 1817
imp 23508 89
imp 23509 1821
imp 23510 89
imp 23511 89
imp 23462 23512
imp 23513 89
imp 23514 89
all 23515
imp 23516 89
imp 23517 89
all 23518
imp 23519 89
imp 23390 23520
all 23521
all 23522
all 23523
all 23524
= 2448 1262
imp 23526 89
all 23527
imp 23528 89
imp 23529 89
imp 1260 23530
imp 23531 89
imp 23532 792
imp 23533 89
imp 23534 89
imp 1253 23535
imp 23536 89
imp 23537 89
imp 719 23538
imp 23539 89
imp 23540 89
imp 1223 23541
imp 23542 89
imp 23543 89
imp 1117 23544
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
all 23550
imp 23551 89
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
imp 1100 23561
imp 23562 1302
imp 23563 89
imp 23564 846
imp 23565 89
imp 23566 89
imp 336 23567
imp 23568 89
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
all 23573
imp 23574 89
imp 1094 23575
all 23576
imp 23577 89
imp 1090 23578
imp 23579 89
imp 23580 89
imp 371 23581
imp 23582 89
imp 23583 89
all 23584
imp 23585 89
imp 23586 89
all 23587
imp 23588 89
= 4996 1499
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
imp 1497 23594
imp 23595 89
imp 23596 792
imp 23597 89
imp 23598 89
imp 1491 23599
imp 23600 89
imp 23601 89
imp 719 23602
imp 23603 89
imp 23604 89
imp 1461 23605
imp 23606 89
imp 23607 89
imp 1368 23608
imp 23609 89
imp 23610 89
all 23611
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
imp 23616 89
all 23617
imp 23618 89
imp 23619 89
all 23620
imp 23621 89
imp 23622 89
all 23623
imp 23624 89
imp 1352 23625
imp 23626 1539
imp 23627 89
imp 23628 846
imp 23629 89
imp 23630 89
imp 336 23631
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 1345 23639
all 23640
imp 23641 89
imp 1341 23642
imp 23643 89
imp 23644 89
imp 371 23645
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
= 4164 1777
imp 23654 89
all 23655
imp 23656 89
imp 23657 89
imp 1775 23658
imp 23659 89
imp 23660 792
imp 23661 89
imp 23662 89
imp 1769 23663
imp 23664 89
imp 23665 89
imp 1739 23666
imp 23667 89
imp 23668 89
imp 1669 23669
imp 23670 89
imp 23671 89
imp 1589 23672
imp 23673 89
imp 23674 89
all 23675
imp 23676 89
imp 23677 89
all 23678
imp 23679 89
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 1573 23689
imp 23690 1817
imp 23691 89
imp 23692 1821
imp 23693 89
imp 23694 89
imp 23653 23695
imp 23696 89
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
imp 23589 23703
all 23704
all 23705
all 23706
all 23707
all 23708
spec 1839 743 7171
spec 23709 393 23710
spec 23525 540 23711
spec 23318 389 23712
spec 22983 548 23713
spec 22681 17 23714
spec 22588 5 23715
mp 21786 23716 7171
* 2390 5
= 17 23718
* 4888 17
= 112 23720
imp 4407 5948
all 23722
imp 23723 89
imp 3549 23724
imp 23725 89
imp 23726 89
imp 371 23727
imp 23728 89
imp 23729 89
all 23730
imp 23731 89
imp 23732 89
all 23733
imp 23734 89
= 1590 393
imp 23736 89
all 23737
imp 23738 89
imp 23739 884
= 1675 398
imp 23741 89
all 23742
imp 23743 89
= 1680 428
imp 1621 7985
imp 23746 89
imp 23747 89
imp 23745 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
all 23760
imp 23761 89
imp 23744 23762
imp 23763 89
imp 23740 23764
imp 23765 89
imp 623 1239
all 23767
all 23768
imp 23769 8019
imp 23770 89
imp 23771 89
imp 445 23772
imp 23773 89
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 23780 1034
imp 23781 89
imp 23782 89
imp 23766 23783
imp 23784 89
imp 23785 89
all 23786
imp 23787 89
imp 23788 89
all 23789
imp 23790 89
= 127 8
imp 23792 89
imp 23791 23793
imp 23794 89
imp 23795 89
imp 23735 23796
imp 23797 89
imp 23798 89
all 23799
imp 23800 89
imp 23801 89
all 23802
= 474 10701
imp 23804 89
all 23805
imp 23806 89
+ 10706 240
= 17 23808
imp 23809 89
all 23810
imp 23811 89
imp 23812 89
imp 23807 23813
imp 23814 89
= 7 2095
imp 23816 89
all 23817
imp 23818 89
imp 23819 5251
all 23820
imp 23821 89
imp 23815 23822
imp 23823 89
imp 23824 89
imp 371 23825
imp 23826 89
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
= 372 13715
imp 23834 89
all 23835
imp 23836 89
+ 13720 112
= 17 23838
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
imp 23837 23843
imp 23844 89
= 7 2308
imp 23846 89
all 23847
imp 23848 89
imp 23849 5599
all 23850
imp 23851 89
imp 23845 23852
imp 23853 89
imp 23854 89
imp 371 23855
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
all 23861
imp 23862 89
= 7 405
imp 23864 89
all 23865
imp 23866 89
= 4148 240
imp 23868 89
all 23869
imp 23870 89
imp 23871 884
= 886 511
imp 23873 89
all 23874
imp 23875 89
= 891 1135
imp 4192 960
imp 23878 89
imp 23879 89
imp 23877 23880
imp 23881 89
imp 23882 89
all 23883
imp 23884 89
imp 23885 89
all 23886
imp 23887 89
imp 23888 89
all 23889
imp 23890 89
imp 23891 89
all 23892
imp 23893 89
imp 23876 23894
imp 23895 89
imp 23872 23896
imp 23897 89
imp 23898 6253
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
imp 23906 846
imp 23907 89
imp 23908 89
imp 336 23909
imp 23910 89
imp 23911 89
all 23912
imp 23913 89
imp 23914 89
all 23915
imp 23916 89
imp 23867 23917
all 23918
imp 23919 89
imp 759 23920
imp 23921 89
imp 23922 89
imp 371 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
all 23929
imp 23930 89
= 1973 743
imp 23932 89
all 23933
imp 23934 89
imp 23935 884
= 1574 407
imp 23937 89
all 23938
imp 23939 89
= 1596 655
imp 1645 957
imp 23942 89
imp 23943 89
imp 2007 23944
imp 23945 89
imp 23946 89
imp 23941 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 23952 89
all 23953
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
imp 23958 89
all 23959
imp 23960 89
imp 23940 23961
imp 23962 89
imp 23936 23963
imp 23964 89
imp 22433 12784
imp 23966 89
imp 23967 89
imp 445 23968
imp 23969 89
imp 23970 89
all 23971
imp 23972 89
imp 23973 89
all 23974
imp 23975 89
imp 23976 1034
imp 23977 89
imp 23978 89
imp 23965 23979
imp 23980 89
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
all 23985
imp 23986 89
imp 23987 1821
imp 23988 89
imp 23989 89
imp 23931 23990
imp 23991 89
imp 23992 89
all 23993
imp 23994 89
imp 23995 89
all 23996
imp 23997 89
imp 23863 23998
imp 1094 5948
all 24000
imp 24001 89
imp 1090 24002
imp 24003 89
imp 24004 89
imp 371 24005
imp 24006 89
imp 24007 89
all 24008
imp 24009 89
imp 24010 89
all 24011
imp 24012 89
= 2440 240
imp 24014 89
all 24015
imp 24016 89
imp 24017 884
= 886 1171
imp 24019 89
all 24020
imp 24021 89
= 891 446
imp 2483 960
imp 24024 89
imp 24025 89
imp 24023 24026
imp 24027 89
imp 24028 89
all 24029
imp 24030 89
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
all 24038
imp 24039 89
imp 24022 24040
imp 24041 89
imp 24018 24042
imp 24043 89
imp 24044 6608
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
all 24050
imp 24051 89
imp 24052 846
imp 24053 89
imp 24054 89
imp 336 24055
imp 24056 89
imp 24057 89
all 24058
imp 24059 89
imp 24060 89
all 24061
imp 24062 89
imp 1345 24063
all 24064
imp 24065 89
imp 1341 24066
imp 24067 89
imp 24068 89
imp 371 24069
imp 24070 89
imp 24071 89
all 24072
imp 24073 89
imp 24074 89
all 24075
imp 24076 89
= 421 548
imp 24078 89
all 24079
imp 24080 89
imp 24081 884
= 2102 400
imp 24083 89
all 24084
imp 24085 89
= 2107 430
imp 503 2169
imp 24088 89
imp 24089 89
imp 24087 24090
imp 24091 89
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
imp 24098 89
all 24099
imp 24100 89
imp 24101 89
all 24102
imp 24103 89
imp 24086 24104
imp 24105 89
imp 24082 24106
imp 24107 89
imp 2194 1477
all 24109
all 24110
imp 24111 2229
imp 24112 89
imp 24113 89
imp 445 24114
imp 24115 89
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
all 24120
imp 24121 89
imp 24122 1034
imp 24123 89
imp 24124 89
imp 24108 24125
imp 24126 89
imp 24127 89
all 24128
imp 24129 89
imp 24130 89
all 24131
imp 24132 89
imp 24133 1821
imp 24134 89
imp 24135 89
imp 24077 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
imp 24141 89
all 24142
imp 24143 89
imp 24013 24144
all 24145
imp 23898 1939
imp 24147 89
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
all 24152
imp 24153 89
imp 24154 846
imp 24155 89
imp 24156 89
imp 336 24157
imp 24158 89
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
all 24163
imp 24164 89
imp 1094 24165
all 24166
imp 24167 89
imp 1090 24168
imp 24169 89
imp 24170 89
imp 371 24171
imp 24172 89
imp 24173 89
all 24174
imp 24175 89
imp 24176 89
all 24177
imp 24178 89
= 4430 240
imp 24180 89
all 24181
imp 24182 89
imp 24183 884
= 886 475
imp 24185 89
all 24186
imp 24187 89
= 891 1127
imp 4473 960
imp 24190 89
imp 24191 89
imp 24189 24192
imp 24193 89
imp 24194 89
all 24195
imp 24196 89
imp 24197 89
all 24198
imp 24199 89
imp 24200 89
all 24201
imp 24202 89
imp 24203 89
all 24204
imp 24205 89
imp 24188 24206
imp 24207 89
imp 24184 24208
imp 24209 89
imp 24210 2061
imp 24211 89
imp 24212 89
all 24213
imp 24214 89
imp 24215 89
all 24216
imp 24217 89
imp 24218 846
imp 24219 89
imp 24220 89
imp 336 24221
imp 24222 89
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
imp 1345 24229
all 24230
imp 24231 89
imp 1341 24232
imp 24233 89
imp 24234 89
imp 371 24235
imp 24236 89
imp 24237 89
all 24238
imp 24239 89
imp 24240 89
all 24241
imp 24242 89
imp 12095 884
imp 1163 2169
imp 24245 89
imp 24246 89
imp 12101 24247
imp 24248 89
imp 24249 89
all 24250
imp 24251 89
imp 24252 89
all 24253
imp 24254 89
imp 24255 89
all 24256
imp 24257 89
imp 24258 89
all 24259
imp 24260 89
imp 12100 24261
imp 24262 89
imp 24244 24263
imp 24264 89
imp 24265 2243
imp 24266 89
imp 24267 89
all 24268
imp 24269 89
imp 24270 89
all 24271
imp 24272 89
imp 24273 1821
imp 24274 89
imp 24275 89
imp 24243 24276
imp 24277 89
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
all 24282
imp 24283 89
imp 24179 24284
all 24285
all 24286
spec 2266 389 7171
spec 24287 393 24288
spec 24146 127 24289
spec 23999 17 24290
mp 23833 24291 7171
* 4956 112
= 127 24293
* 7628 127
= 240 24295
* 7628 5
= 112 24297
= 17 7629
* 9035 240
= 1 24300
subst 9313 240 11517 7171 9546
+ 127 112
* 9035 1
= 24303 24304
subst 9551 127 8 7171 9921
= 24303 1
* 7628 8
+ 24297 7629
* 9035 17
* 9035 5
+ 24310 24311
= 24312 1
* 389 540
* 1 24314
* 5 24314
+ 24315 24316
* 9035 18
= 1 24318
= 24318 1
* 24314 13
* 540 393
* 24322 16501
= 24323 1
* 24314 1
* 24314 5
+ 24325 24326
* 24322 5
* 24322 17
+ 24328 24329
= 24330 1
+ 24315 24326
* 5 24322
+ 24333 24329
+ 24333 1
= 24334 24335
= 24329 1
* 389 3697
* 17 393
* 540 24339
= 24340 1
* 3667 540
* 17 540
* 24343 1
* 17 19745
= 24344 24345
spec 9104 389 9105
spec 24346 540 24347
* 11736 540
* 540 17
* 24350 393
= 24351 9139
* 1 540
= 19745 24353
spec 66 389 7171
spec 24354 5 24355
refl 24349
law 24357
subst 24352 11736 3667 24356 24358
= 1 24351
* 24350 1
* 540 70
= 24361 24362
* 9108 1
* 393 59
= 24364 24365
all 24366
spec 86 389 7171
spec 24367 5 24368
spec 24363 540 24369
subst 24360 24349 24338 24370 24358
subst 24341 24349 24342 24359 24371
subst 24341 24342 24316 24348 24372
* 389 12353
* 540 7850
= 24375 19745
= 9147 9139
spec 66 540 7171
spec 24377 5 24378
refl 24374
law 24380
subst 24376 12353 3697 24379 24381
* 24322 1
* 540 9147
= 24383 24384
spec 24367 540 24368
spec 24385 5 24386
subst 24337 24374 24338 24382 24387
subst 24337 24338 24316 24373 24388
refl 24332
law 24390
subst 24336 24326 24316 24389 24391
+ 1 24329
= 24330 24393
= 24328 1
* 389 24353
* 540 9094
= 24397 1
* 10777 540
* 3697 1
* 5 19745
= 24400 24401
spec 85 389 9144
spec 24402 540 24403
* 11685 540
* 12353 393
= 24406 9139
spec 24354 1 24355
refl 24405
law 24409
subst 24407 11685 10777 24408 24410
= 1 24406
spec 24367 1 24368
spec 12356 540 24413
subst 24412 24405 24396 24414 24410
subst 24398 24405 24399 24411 24415
subst 24398 24399 24315 24404 24416
* 389 19745
* 540 9108
= 24419 19745
spec 24377 1 24378
refl 24418
law 24422
subst 24420 19745 24353 24421 24423
spec 24385 1 24386
subst 24395 24418 24396 24424 24425
subst 24395 24396 24315 24417 24426
refl 24327
law 24428
subst 24394 24325 24315 24427 24429
subst 24331 24332 24317 24392 24430
* 24322 8
+ 24328 24383
= 24432 24433
* 9070 8
* 9070 5
* 9070 1
+ 24436 24437
= 24435 24438
all 24439
spec 74 24314 7171
spec 24440 1 24441
spec 24434 5 24442
subst 24324 24327 24317 24431 24443
* 24314 8
* 24322 18
= 24446 24383
refl 24445
law 24448
subst 24447 8 13 16759 24449
* 1 18
= 24318 24451
spec 24377 389 24378
refl 24308
law 24454
subst 24452 7628 24314 24453 24455
subst 24320 24445 24321 24450 24456
subst 24320 24321 24317 24444 24457
subst 24319 24308 24317 24458 24455
+ 24316 24315
* 17 24322
+ 24461 1
+ 1 24461
= 24462 24463
spec 15 24316 7171
spec 24464 24315 24465
+ 24316 7629
+ 24461 24311
= 24468 24462
= 24311 1
= 24311 64
refl 7629
law 24472
subst 24471 7628 24314 24453 24473
subst 24470 24325 24315 24427 24474
refl 24467
law 24476
subst 24469 7629 24315 24475 24477
+ 1 24311
= 24312 24479
= 24310 1
= 24310 9189
refl 24297
law 24483
subst 24482 7628 24314 24453 24484
subst 24481 24326 24316 24389 24485
refl 24309
law 24487
subst 24480 24297 24316 24486 24488
subst 24313 24467 24460 24478 24489
subst 24313 24460 24317 24466 24490
subst 24313 24317 24308 24459 24491
= 11509 24312
subst 9926 112 24297 7171 10082
+ 24310 1
= 24495 24312
subst 10086 17 7629 7171 10187
subst 24496 7629 17 24497 24488
subst 24493 24297 112 24494 24498
subst 24307 24309 24308 24492 24499
refl 11517
law 24501
subst 24307 11517 24308 24500 24502
subst 24305 8 127 24306 24503
subst 24301 11517 240 24302 24504
intro 24505
+ 405 389
s 24507
+ 24508 1
= 24509 407
imp 24510 89
all 24511
imp 24512 89
imp 659 4267
all 24514
all 24515
imp 24516 678
imp 24517 89
imp 24518 89
imp 445 24519
imp 24520 89
imp 24521 89
all 24522
imp 24523 89
imp 24524 89
all 24525
imp 24526 89
imp 4296 7328
imp 24528 89
imp 24529 89
imp 24527 24530
imp 24531 89
imp 24532 89
imp 7926 24533
imp 24534 89
imp 24535 89
imp 4251 24536
imp 24537 89
imp 24538 89
imp 4147 24539
imp 24540 89
imp 24541 89
all 24542
imp 24543 89
imp 24544 89
all 24545
imp 24546 89
imp 24547 89
all 24548
imp 24549 89
imp 24550 89
all 24551
imp 24552 89
imp 24553 89
all 24554
imp 24555 89
imp 24513 24556
imp 24513 89
imp 24558 611
imp 24559 89
imp 24557 24560
imp 24561 89
= 3314 1005
imp 24563 89
all 24564
imp 24565 89
+ 398 540
s 24567
+ 24568 1
= 24569 400
imp 24570 89
all 24571
imp 24572 89
imp 8063 611
= 1101 240
imp 24575 89
all 24576
imp 24577 89
= 1125 540
imp 654 9829
imp 24580 89
imp 24581 89
imp 24579 24582
imp 24583 89
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 24593 89
all 24594
imp 24595 89
imp 24578 24596
imp 24597 89
imp 24574 24598
imp 24599 89
imp 1685 2547
all 24601
all 24602
imp 24603 1704
imp 24604 89
imp 24605 89
imp 445 24606
imp 24607 89
imp 24608 89
all 24609
imp 24610 89
imp 24611 89
all 24612
imp 24613 89
= 540 790
imp 24615 89
imp 2576 24616
imp 24617 89
imp 24618 89
imp 24614 24619
imp 24620 89
imp 24621 89
imp 24600 24622
imp 24623 89
imp 24624 89
imp 2531 24625
imp 24626 89
imp 24627 89
imp 2439 24628
imp 24629 89
imp 24630 89
all 24631
imp 24632 89
imp 24633 89
all 24634
imp 24635 89
imp 24636 89
all 24637
imp 24638 89
imp 24639 89
all 24640
imp 24641 89
imp 24642 89
all 24643
imp 24644 89
imp 24573 24645
imp 24573 89
imp 24647 426
imp 24648 89
imp 24646 24649
imp 24650 89
= 112 24304
imp 23987 24652
imp 24651 24653
imp 14317 24654
+ 407 393
s 24656
+ 24657 1
= 24658 428
imp 24659 89
all 24660
imp 24661 89
= 474 400
imp 24663 89
all 24664
imp 24665 89
imp 24666 611
= 410 240
imp 24668 89
all 24669
imp 24670 89
= 4742 540
imp 4791 695
imp 24673 89
imp 24674 89
imp 654 24675
imp 24676 89
imp 24677 89
imp 24672 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
imp 24683 89
all 24684
imp 24685 89
imp 24686 89
all 24687
imp 24688 89
imp 24689 89
all 24690
imp 24691 89
imp 24671 24692
imp 24693 89
imp 24667 24694
imp 24695 89
imp 896 4537
all 24697
all 24698
imp 24699 1634
imp 24700 89
imp 24701 89
imp 445 24702
imp 24703 89
imp 24704 89
all 24705
imp 24706 89
imp 24707 89
all 24708
imp 24709 89
imp 24710 5972
imp 24711 89
imp 24712 89
imp 24696 24713
imp 24714 89
imp 24715 89
imp 4521 24716
imp 24717 89
imp 24718 89
imp 4429 24719
imp 24720 89
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
all 24725
imp 24726 89
imp 24727 89
all 24728
imp 24729 89
imp 24730 89
all 24731
imp 24732 89
imp 24733 89
all 24734
imp 24735 89
imp 24662 24736
imp 24662 89
imp 24738 884
imp 24739 89
imp 24737 24740
imp 24741 89
= 421 405
imp 24743 89
all 24744
imp 24745 89
imp 24746 884
= 7241 400
imp 24748 89
all 24749
imp 24750 89
= 4965 430
imp 7473 957
imp 24753 89
imp 24754 89
imp 503 24755
imp 24756 89
imp 24757 89
imp 24752 24758
imp 24759 89
imp 24760 89
all 24761
imp 24762 89
imp 24763 89
all 24764
imp 24765 89
imp 24766 89
all 24767
imp 24768 89
imp 24769 89
all 24770
imp 24771 89
imp 24751 24772
imp 24773 89
imp 24747 24774
imp 24775 89
imp 22533 12686
imp 24777 89
imp 24778 89
imp 445 24779
imp 24780 89
imp 24781 89
all 24782
imp 24783 89
imp 24784 89
all 24785
imp 24786 89
imp 24787 1034
imp 24788 89
imp 24789 89
imp 24776 24790
imp 24791 89
imp 24792 89
all 24793
imp 24794 89
imp 24795 89
all 24796
imp 24797 89
* 9038 1
= 5 24799
imp 24798 24800
imp 24742 24801
imp 14321 24802
all 24803
= 372 744
imp 24805 89
all 24806
imp 24807 89
imp 5109 8099
imp 24809 89
imp 24810 89
imp 719 24811
imp 24812 89
imp 24813 89
imp 5079 24814
imp 24815 89
imp 24816 89
imp 4987 24817
imp 24818 89
imp 24819 89
all 24820
imp 24821 89
imp 24822 89
all 24823
imp 24824 89
imp 24825 89
all 24826
imp 24827 89
imp 24828 89
all 24829
imp 24830 89
imp 24831 89
all 24832
imp 24833 89
imp 4971 24834
imp 5155 884
imp 24836 89
imp 24835 24837
imp 24838 89
= 5 9056
imp 5240 24840
imp 24839 24841
imp 24808 24842
all 24843
all 24844
spec 24845 548 7171
spec 24804 17 24846
spec 24655 1 24847
spec 92 549 7171
mp 24566 24848 24849
mp 24562 24850 7171
mp 23791 24851 7171
mp 24299 24506 24852
intro 24853
= 7181 3399
imp 24855 89
all 24856
imp 24857 89
+ 3404 548
= 17 24859
imp 24860 89
all 24861
imp 24862 89
imp 24863 89
imp 24858 24864
imp 24865 89
imp 4407 5867
all 24867
imp 24868 89
imp 24866 24869
imp 24870 89
imp 24871 89
imp 371 24872
imp 24873 89
imp 24874 89
all 24875
imp 24876 89
imp 24877 89
all 24878
imp 24879 89
imp 23867 6222
all 24881
imp 24882 89
imp 12722 24883
imp 24884 89
imp 24885 89
imp 371 24886
imp 24887 89
imp 24888 89
all 24889
imp 24890 89
imp 24891 89
all 24892
imp 24893 89
imp 7826 23920
imp 24895 89
imp 24896 89
imp 371 24897
imp 24898 89
imp 24899 89
all 24900
imp 24901 89
imp 24902 89
all 24903
imp 24904 89
= 127 24304
imp 24905 24906
imp 24894 24907
= 7 398
imp 24909 89
all 24910
imp 24911 89
s 1376
+ 24913 1
= 24914 475
imp 24915 89
all 24916
imp 24917 89
= 5676 1378
imp 24919 89
all 24920
imp 24921 89
+ 446 127
= 24923 4164
imp 24922 24924
= 6414 1127
imp 24926 89
all 24927
imp 24928 89
imp 24929 415
imp 24930 89
imp 24925 24931
imp 24932 89
= 6423 1127
imp 24934 89
all 24935
imp 24936 89
imp 24937 426
+ 4156 112
= 24939 4438
= 239 5703
imp 24941 89
all 24942
imp 24943 89
+ 5708 127
= 17 24945
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
imp 24944 24950
imp 24951 89
imp 24952 89
imp 5700 24953
imp 24954 89
imp 24955 89
imp 445 24956
imp 24957 89
imp 24958 89
all 24959
imp 24960 89
imp 24961 89
all 24962
imp 24963 89
imp 24964 582
imp 24965 89
imp 24966 89
imp 6465 24967
imp 24968 89
imp 24969 89
imp 24940 24970
imp 24971 89
imp 24972 89
all 24973
imp 24974 89
imp 24975 89
all 24976
imp 24977 89
imp 24978 89
all 24979
imp 24980 89
imp 24981 89
all 24982
imp 24983 89
imp 24922 24984
imp 24985 89
imp 24938 24986
imp 24987 89
* 1386 4156
s 24989
= 7 24990
imp 24991 89
all 24992
imp 24993 89
* 1 24990
+ 24995 5
= 2448 24996
imp 24997 89
all 24998
imp 24999 89
imp 25000 89
imp 24994 25001
imp 25002 89
imp 25003 792
imp 25004 89
imp 25005 89
imp 6516 25006
imp 25007 89
imp 25008 89
imp 719 25009
imp 25010 89
imp 25011 89
imp 24988 25012
imp 25013 89
imp 25014 89
imp 24933 25015
imp 25016 89
imp 25017 89
all 25018
imp 25019 89
imp 25020 89
all 25021
imp 25022 89
imp 25023 89
all 25024
imp 25025 89
imp 25026 89
all 25027
imp 25028 89
imp 25029 89
all 25030
imp 25031 89
imp 24918 25032
imp 24918 89
imp 25034 191
imp 25035 89
imp 25033 25036
imp 25037 89
imp 25038 846
imp 25039 89
imp 25040 89
imp 336 25041
imp 25042 89
imp 25043 89
all 25044
imp 25045 89
imp 25046 89
all 25047
imp 25048 89
imp 24912 25049
all 25050
imp 25051 89
imp 939 25052
imp 25053 89
imp 25054 89
imp 371 25055
imp 25056 89
imp 25057 89
all 25058
imp 25059 89
imp 25060 89
all 25061
imp 25062 89
imp 24912 24063
all 25064
imp 25065 89
imp 8018 25066
imp 25067 89
imp 25068 89
imp 371 25069
imp 25070 89
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
imp 25077 24800
imp 25063 25078
all 25079
= 372 743
imp 25081 89
all 25082
imp 25083 89
imp 25084 24842
all 25085
all 25086
all 25087
= 239 627
imp 25089 89
all 25090
imp 25091 89
s 4136
+ 25093 1
= 25094 430
imp 25095 89
all 25096
imp 25097 89
imp 623 5443
all 25099
all 25100
imp 25101 940
imp 25102 89
imp 25103 89
imp 445 25104
imp 25105 89
imp 25106 89
all 25107
imp 25108 89
imp 25109 89
all 25110
imp 25111 89
imp 5472 7328
imp 25113 89
imp 25114 89
imp 25112 25115
imp 25116 89
imp 25117 89
imp 1739 25118
imp 25119 89
imp 25120 89
imp 5427 25121
imp 25122 89
imp 25123 89
imp 5335 25124
imp 25125 89
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
all 25130
imp 25131 89
imp 25132 89
all 25133
imp 25134 89
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
all 25139
imp 25140 89
imp 25098 25141
imp 25098 89
imp 25143 611
imp 25144 89
imp 25142 25145
imp 25146 89
= 4736 548
imp 25148 89
all 25149
imp 25150 89
imp 25151 884
= 2102 655
imp 25153 89
all 25154
imp 25155 89
= 2107 1171
imp 4767 2169
imp 25158 89
imp 25159 89
imp 25157 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
all 25172
imp 25173 89
imp 25156 25174
imp 25175 89
imp 25152 25176
imp 25177 89
imp 2194 2547
all 25179
all 25180
imp 25181 2229
imp 25182 89
imp 25183 89
imp 445 25184
imp 25185 89
imp 25186 89
all 25187
imp 25188 89
imp 25189 89
all 25190
imp 25191 89
imp 25192 1034
imp 25193 89
imp 25194 89
imp 25178 25195
imp 25196 89
imp 25197 89
all 25198
imp 25199 89
imp 25200 89
all 25201
imp 25202 89
* 398 405
* 25204 1
= 17 25205
imp 25203 25206
imp 25147 25207
imp 25092 25208
= 474 772
imp 25210 89
all 25211
imp 25212 89
+ 655 240
s 25214
+ 25215 1
= 25216 511
imp 25217 89
all 25218
imp 25219 89
imp 5821 2273
imp 25221 89
imp 25222 89
imp 8424 25223
imp 25224 89
imp 25225 89
imp 3886 25226
imp 25227 89
imp 25228 89
imp 5776 25229
imp 25230 89
imp 25231 89
imp 5684 25232
imp 25233 89
imp 25234 89
all 25235
imp 25236 89
imp 25237 89
all 25238
imp 25239 89
imp 25240 89
all 25241
imp 25242 89
imp 25243 89
all 25244
imp 25245 89
imp 25246 89
all 25247
imp 25248 89
imp 25220 25249
imp 25220 89
imp 25251 884
imp 25252 89
imp 25250 25253
imp 25254 89
= 1370 389
imp 25256 89
all 25257
imp 25258 89
imp 25259 884
= 3758 430
imp 25261 89
all 25262
imp 25263 89
= 1346 475
imp 1413 3948
imp 25266 89
imp 25267 89
imp 25265 25268
imp 25269 89
imp 25270 89
all 25271
imp 25272 89
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
all 25280
imp 25281 89
imp 25264 25282
imp 25283 89
imp 25260 25284
imp 25285 89
imp 25286 8491
imp 25287 89
imp 25288 89
all 25289
imp 25290 89
imp 25291 89
all 25292
imp 25293 89
* 407 398
* 25295 1
= 5 25296
imp 25294 25297
imp 25255 25298
imp 25213 25299
all 25300
= 372 1254
imp 25302 89
all 25303
imp 25304 89
imp 6176 2273
imp 25306 89
imp 25307 89
imp 6161 25308
imp 25309 89
imp 25310 89
imp 719 25311
imp 25312 89
imp 25313 89
imp 6131 25314
imp 25315 89
imp 25316 89
imp 6039 25317
imp 25318 89
imp 25319 89
all 25320
imp 25321 89
imp 25322 89
all 25323
imp 25324 89
imp 25325 89
all 25326
imp 25327 89
imp 25328 89
all 25329
imp 25330 89
imp 25331 89
all 25332
imp 25333 89
imp 6023 25334
imp 6207 884
imp 25336 89
imp 25335 25337
imp 25338 89
* 400 407
* 25340 1
= 5 25341
imp 23906 25342
imp 25339 25343
imp 25305 25344
all 25345
all 25346
spec 25347 17 7171
spec 25301 5 25348
spec 25209 1 25349
= 1574 744
imp 25351 89
all 25352
imp 25353 89
= 239 405
imp 25355 89
all 25356
imp 25357 89
= 7241 5
imp 25359 89
all 25360
imp 25361 89
imp 25362 11115
imp 25358 25363
= 474 17
imp 25365 89
all 25366
imp 25367 89
imp 108 11587
imp 25368 25369
all 25370
spec 125 168 7171
spec 25371 393 25372
spec 25364 2308 25373
mp 25084 25374 7171
spec 102 393 7171
mp 25354 25375 25376
mp 24808 25350 25377
mp 24839 25378 7171
mp 5240 25379 7171
intro 25380
intro 25381
intro 25382
gen 25383
gen 25384
gen 25385
mp 25088 7171 25386
spec 25080 112 25387
spec 24908 5 25388
mp 24880 25389 7171
mp 23735 25390 7171
mp 24298 24854 25391
intro 25392
mp 23792 7171 7171
intro 25394
intro 25395
mp 23794 7171 25396
intro 25397
dne 25398
mp 23792 25393 25399
intro 25400
mp 23791 7171 7171
intro 25402
intro 25403
mp 23794 7171 25404
intro 25405
dne 25406
mp 23791 25401 25407
intro 25408
mp 23795 7171 7171
intro 25410
intro 25411
mp 23797 7171 25412
intro 25413
dne 25414
mp 23795 25409 25415
intro 25416
mp 23735 7171 7171
intro 25418
intro 25419
mp 23797 7171 25420
intro 25421
dne 25422
mp 23735 25417 25423
intro 25424
mp 23798 25425 7171
mp 24296 7171 25426
intro 25427
gen 25428
mp 23800 7171 25429
intro 25430
dne 25431
mp 24294 7171 25432
intro 25433
gen 25434
mp 23803 24292 25435
intro 25436
dne 25437
intro 25438
mp 22480 7171 7171
intro 25440
intro 25441
mp 22482 7171 25442
intro 25443
dne 25444
mp 22480 25439 25445
intro 25446
mp 22479 7171 7171
intro 25448
intro 25449
mp 22482 7171 25450
intro 25451
dne 25452
mp 22479 25447 25453
intro 25454
mp 22483 7171 7171
intro 25456
intro 25457
mp 22485 7171 25458
intro 25459
dne 25460
mp 22483 25455 25461
intro 25462
mp 22423 7171 7171
intro 25464
intro 25465
mp 22485 7171 25466
intro 25467
dne 25468
mp 22423 25463 25469
intro 25470
mp 22486 25471 7171
mp 23721 7171 25472
intro 25473
gen 25474
mp 22488 7171 25475
intro 25476
dne 25477
mp 23719 7171 25478
intro 25479
gen 25480
mp 22491 23717 25481
intro 25482
dne 25483
intro 25484
intro 25485
gen 25486
gen 25487
intro 25488
intro 25489
gen 25490
mp 21807 22409 25491
gen 25492
gen 25493
gen 25494
gen 25495
gen 25496
gen 25497
gen 25498
gen 25499
mp 2731 21764 25500
intro 25501
imp 4657 4947
imp 25503 89
imp 25504 89
all 25505
imp 25506 89
imp 25507 89
all 25508
imp 25509 89
imp 25510 846
imp 25511 89
imp 25512 89
imp 336 25513
imp 25514 89
imp 25515 89
all 25516
imp 25517 89
imp 25518 89
all 25519
imp 25520 89
imp 4031 25521
all 25522
imp 25523 89
imp 4124 25524
imp 25525 89
imp 25526 89
imp 371 25527
imp 25528 89
imp 25529 89
all 25530
imp 25531 89
imp 25532 89
all 25533
imp 25534 89
imp 3780 884
imp 2343 3948
imp 25537 89
imp 25538 89
imp 3782 25539
imp 25540 89
imp 25541 89
all 25542
imp 25543 89
imp 25544 89
all 25545
imp 25546 89
imp 25547 89
all 25548
imp 25549 89
imp 25550 89
all 25551
imp 25552 89
imp 3762 25553
imp 25554 89
imp 25536 25555
imp 25556 89
imp 10853 1034
imp 25558 89
imp 25559 89
imp 25557 25560
imp 25561 89
imp 25562 89
all 25563
imp 25564 89
imp 25565 89
all 25566
imp 25567 89
imp 25568 22481
imp 25569 89
imp 25570 89
imp 25535 25571
imp 25572 89
imp 25573 89
all 25574
imp 25575 89
imp 25576 89
all 25577
imp 25578 89
imp 5215 4079
imp 25580 89
imp 25581 89
all 25582
imp 25583 89
imp 25584 89
all 25585
imp 25586 89
imp 25587 846
imp 25588 89
imp 25589 89
imp 336 25590
imp 25591 89
imp 25592 89
all 25593
imp 25594 89
imp 25595 89
all 25596
imp 25597 89
imp 4372 25598
all 25599
imp 25600 89
imp 3439 25601
imp 25602 89
imp 25603 89
imp 371 25604
imp 25605 89
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
all 25610
imp 25611 89
= 879 540
imp 25613 89
all 25614
imp 25615 89
imp 25616 884
= 613 743
imp 25618 89
all 25619
imp 25620 89
= 618 407
imp 927 7793
imp 25623 89
imp 25624 89
imp 25622 25625
imp 25626 89
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
all 25634
imp 25635 89
imp 25636 89
all 25637
imp 25638 89
imp 25621 25639
imp 25640 89
imp 25617 25641
imp 25642 89
imp 723 1001
all 25644
all 25645
imp 25646 7827
imp 25647 89
imp 25648 89
imp 445 25649
imp 25650 89
imp 25651 89
all 25652
imp 25653 89
imp 25654 89
all 25655
imp 25656 89
imp 25657 1034
imp 25658 89
imp 25659 89
imp 25643 25660
imp 25661 89
imp 25662 89
all 25663
imp 25664 89
imp 25665 89
all 25666
imp 25667 89
imp 25668 23793
imp 25669 89
imp 25670 89
imp 25612 25671
imp 25672 89
imp 25673 89
all 25674
imp 25675 89
imp 25676 89
all 25677
imp 25678 89
= 169 11277
imp 25680 89
all 25681
imp 25682 89
+ 11282 17
= 127 25684
imp 25685 89
all 25686
imp 25687 89
imp 25688 89
imp 25683 25689
imp 25690 89
= 829 11169
imp 25692 89
all 25693
imp 25694 89
+ 11174 18
= 127 25696
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
imp 25695 25701
imp 25702 89
imp 25703 89
imp 25668 25704
imp 25705 89
imp 25706 89
imp 25691 25707
imp 25708 89
imp 25709 89
all 25710
imp 25711 89
imp 25712 89
all 25713
= 239 238
imp 25715 89
all 25716
imp 25717 89
spec 1959 112 7171
spec 92 261 7171
mp 25718 25719 25720
imp 5563 2681
imp 25722 89
imp 25723 89
all 25724
imp 25725 89
imp 25726 89
all 25727
imp 25728 89
imp 25729 846
imp 25730 89
imp 25731 89
imp 336 25732
imp 25733 89
imp 25734 89
all 25735
imp 25736 89
imp 25737 89
all 25738
imp 25739 89
imp 4407 25740
all 25741
imp 25742 89
imp 3549 25743
imp 25744 89
imp 25745 89
imp 371 25746
imp 25747 89
imp 25748 89
all 25749
imp 25750 89
imp 25751 89
all 25752
imp 25753 89
imp 7200 884
imp 1885 7985
imp 25756 89
imp 25757 89
imp 7207 25758
imp 25759 89
imp 25760 89
all 25761
imp 25762 89
imp 25763 89
all 25764
imp 25765 89
imp 25766 89
all 25767
imp 25768 89
imp 25769 89
all 25770
imp 25771 89
imp 7206 25772
imp 25773 89
imp 25755 25774
imp 25775 89
imp 623 1922
all 25777
all 25778
imp 25779 8019
imp 25780 89
imp 25781 89
imp 445 25782
imp 25783 89
imp 25784 89
all 25785
imp 25786 89
imp 25787 89
all 25788
imp 25789 89
imp 25790 1034
imp 25791 89
imp 25792 89
imp 25776 25793
imp 25794 89
imp 25795 89
all 25796
imp 25797 89
imp 25798 89
all 25799
imp 25800 89
= 240 8
imp 25802 89
imp 25801 25803
imp 25804 89
imp 25805 89
imp 25754 25806
imp 25807 89
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
all 25812
imp 25813 89
imp 5912 4674
imp 25815 89
imp 25816 89
all 25817
imp 25818 89
imp 25819 89
all 25820
imp 25821 89
imp 25822 846
imp 25823 89
imp 25824 89
imp 336 25825
imp 25826 89
imp 25827 89
all 25828
imp 25829 89
imp 25830 89
all 25831
imp 25832 89
imp 23867 25833
all 25834
imp 25835 89
imp 759 25836
imp 25837 89
imp 25838 89
imp 371 25839
imp 25840 89
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
all 25845
imp 25846 89
imp 1594 884
imp 1621 23944
imp 25849 89
imp 25850 89
imp 1597 25851
imp 25852 89
imp 25853 89
all 25854
imp 25855 89
imp 25856 89
all 25857
imp 25858 89
imp 25859 89
all 25860
imp 25861 89
imp 25862 89
all 25863
imp 25864 89
imp 1578 25865
imp 25866 89
imp 25848 25867
imp 25868 89
imp 2136 1755
all 25870
all 25871
imp 25872 12784
imp 25873 89
imp 25874 89
imp 445 25875
imp 25876 89
imp 25877 89
all 25878
imp 25879 89
imp 25880 89
all 25881
imp 25882 89
imp 25883 1034
imp 25884 89
imp 25885 89
imp 25869 25886
imp 25887 89
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
all 25892
imp 25893 89
= 548 8
imp 25895 89
imp 25894 25896
imp 25897 89
imp 25898 89
imp 25847 25899
imp 25900 89
imp 25901 89
all 25902
imp 25903 89
imp 25904 89
all 25905
imp 25906 89
imp 3412 25743
imp 25908 89
imp 25909 89
imp 371 25910
imp 25911 89
imp 25912 89
all 25913
imp 25914 89
imp 25915 89
all 25916
imp 25917 89
= 240 25
imp 25919 89
imp 25801 25920
imp 25921 89
imp 25922 89
imp 25918 25923
imp 25924 89
imp 25925 89
all 25926
imp 25927 89
spec 25905 5 7171
spec 25926 1 7171
= 240 364
imp 25931 89
all 25932
imp 25933 89
imp 25934 89
imp 362 25935
imp 25936 89
= 240 1013
imp 25938 89
all 25939
imp 25940 89
imp 25941 89
imp 1011 25942
imp 25943 89
= 540 838
imp 25945 89
all 25946
imp 25947 89
imp 25948 89
imp 836 25949
imp 25950 89
imp 25951 89
imp 25510 25952
imp 25953 89
imp 25954 89
imp 14281 25955
imp 25956 89
imp 25957 89
all 25958
imp 25959 89
imp 25960 89
all 25961
imp 25962 89
imp 4031 25963
all 25964
imp 25965 89
imp 25944 25966
imp 25967 89
imp 25968 89
imp 25937 25969
imp 25970 89
imp 25971 89
all 25972
imp 25973 89
spec 25610 112 7171
= 356 11404
imp 25976 89
all 25977
imp 25978 89
+ 11409 0
= 127 25980
imp 25981 89
all 25982
imp 25983 89
imp 25984 89
imp 25979 25985
imp 25986 89
= 829 13848
imp 25988 89
all 25989
imp 25990 89
+ 13853 18
= 389 25992
imp 25993 89
all 25994
imp 25995 89
imp 25996 89
imp 25991 25997
imp 25998 89
imp 25999 89
imp 2069 26000
imp 26001 89
imp 26002 89
imp 14270 26003
imp 26004 89
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
all 26009
imp 26010 89
imp 1345 26011
all 26012
imp 26013 89
imp 25691 26014
imp 26015 89
imp 26016 89
imp 25987 26017
imp 26018 89
spec 25972 17 7171
mp 25987 7171 7171
mp 25691 7171 7171
* 830 389
s 26023
= 829 26024
imp 26025 89
all 26026
imp 26027 89
* 1 26024
+ 26029 18
= 540 26030
imp 26031 89
all 26032
imp 26033 89
imp 26034 89
imp 26028 26035
imp 26036 89
imp 26037 89
imp 25510 26038
imp 26039 89
imp 26040 89
imp 14503 26041
imp 26042 89
imp 26043 89
all 26044
imp 26045 89
imp 26046 89
all 26047
imp 26048 89
imp 23819 26049
spec 26050 1 7171
imp 8904 186
imp 544 26052
spec 18166 548 18167
spec 26053 549 26054
mp 1345 26055 7171
mp 11101 26056 11123
mp 22495 26051 26057
intro 26058
gen 26059
mp 26013 26022 26060
intro 26061
mp 26016 26021 26062
intro 26063
mp 26019 26020 26064
intro 26065
mp 25974 25975 26066
intro 26067
mp 25612 7171 26068
mp 25668 7171 7171
= 7181 11198
imp 26071 89
all 26072
imp 26073 89
+ 11203 548
= 240 26075
imp 26076 89
all 26077
imp 26078 89
imp 26079 89
imp 26074 26080
imp 26081 89
imp 11223 9663
imp 26082 26083
* 13713 240
s 26085
= 169 26086
imp 26087 89
all 26088
imp 26089 89
* 1 26086
+ 26091 17
= 548 26092
imp 26093 89
all 26094
imp 26095 89
imp 26096 89
imp 26090 26097
imp 26098 89
= 7 26086
imp 26100 89
all 26101
imp 26102 89
+ 26091 5
= 548 26104
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
imp 26103 26109
imp 26110 89
imp 26111 104
imp 26099 26112
all 26113
spec 14274 241 14295
spec 26114 127 26115
spec 26084 8 26116
mp 11182 26117 7171
mp 25703 26118 7171
mp 23792 26070 26119
intro 26120
mp 25670 26069 26121
intro 26122
mp 25673 25930 26123
intro 26124
mp 25928 25929 26125
intro 26126
intro 26127
mp 25703 7171 7171
intro 26129
intro 26130
mp 25705 7171 26131
intro 26132
dne 26133
mp 25703 26128 26134
intro 26135
intro 26070
intro 26137
mp 25705 7171 26138
intro 26139
dne 26140
mp 25668 26136 26141
intro 26142
mp 25706 7171 7171
intro 26144
intro 26145
mp 25708 7171 26146
intro 26147
dne 26148
mp 25706 26143 26149
intro 26150
intro 26022
intro 26152
mp 25708 7171 26153
intro 26154
dne 26155
mp 25691 26151 26156
intro 26157
mp 25709 26158 7171
mp 25907 7171 26159
intro 26160
gen 26161
mp 25711 7171 26162
intro 26163
dne 26164
mp 25814 7171 26165
intro 26166
gen 26167
mp 25714 25721 26168
intro 26169
dne 26170
intro 26171
mp 1960 7171 7171
intro 26173
intro 26174
mp 1962 7171 26175
intro 26176
dne 26177
mp 1960 26172 26178
intro 26179
mp 1962 7171 11326
intro 26181
dne 26182
mp 1090 26180 26183
intro 26184
mp 1963 7171 7171
intro 26186
intro 26187
mp 1965 7171 26188
intro 26189
dne 26190
mp 1963 26185 26191
intro 26192
mp 371 7171 7171
intro 26194
intro 26195
mp 1965 7171 26196
intro 26197
dne 26198
mp 371 26193 26199
intro 26200
mp 1966 26201 7171
mp 25679 7171 26202
intro 26203
gen 26204
mp 1968 7171 26205
intro 26206
dne 26207
mp 25579 7171 26208
intro 26209
gen 26210
mp 1971 7171 26211
intro 26212
dne 26213
intro 26214
gen 26215
gen 26216
gen 26217
gen 26218
mp 2267 25502 26219
intro 26220
s 3756
+ 26222 1
= 26223 540
imp 26224 89
all 26225
imp 26226 89
= 7306 398
imp 7433 26228
imp 7438 415
imp 26230 89
imp 26229 26231
imp 26232 89
imp 7447 426
imp 7473 582
imp 26235 89
imp 26236 89
imp 2007 26237
imp 26238 89
imp 26239 89
imp 7449 26240
imp 26241 89
imp 26242 89
all 26243
imp 26244 89
imp 26245 89
all 26246
imp 26247 89
imp 26248 89
all 26249
imp 26250 89
imp 26251 89
all 26252
imp 26253 89
imp 7433 26254
imp 26255 89
imp 26234 26256
imp 26257 89
imp 2136 2044
all 26259
all 26260
imp 26261 2155
imp 26262 89
imp 26263 89
imp 445 26264
imp 26265 89
imp 26266 89
all 26267
imp 26268 89
imp 26269 89
all 26270
imp 26271 89
= 7 7505
imp 26273 89
all 26274
imp 26275 89
+ 7510 5
= 428 26277
imp 26278 89
all 26279
imp 26280 89
imp 26281 89
imp 26276 26282
imp 26283 89
imp 26284 792
imp 26285 89
imp 26286 89
imp 26272 26287
imp 26288 89
imp 26289 89
imp 3886 26290
imp 26291 89
imp 26292 89
imp 26258 26293
imp 26294 89
imp 26295 89
imp 26233 26296
imp 26297 89
imp 26298 89
all 26299
imp 26300 89
imp 26301 89
all 26302
imp 26303 89
imp 26304 89
all 26305
imp 26306 89
imp 26307 89
all 26308
imp 26309 89
imp 26310 89
all 26311
imp 26312 89
imp 26227 26313
imp 26227 89
imp 26315 191
imp 26316 89
imp 26314 26317
imp 26318 89
imp 26319 22481
imp 26320 89
imp 26321 89
imp 4356 26322
imp 26323 89
imp 26324 89
all 26325
imp 26326 89
imp 26327 89
all 26328
imp 26329 89
imp 3439 4375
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
s 8886
+ 26342 1
= 26343 393
imp 26344 89
all 26345
imp 26346 89
imp 3328 739
all 26348
all 26349
imp 26350 3795
imp 26351 89
imp 26352 89
imp 445 26353
imp 26354 89
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
all 26359
imp 26360 89
imp 26361 795
imp 26362 89
imp 26363 89
imp 7734 26364
imp 26365 89
imp 26366 89
imp 606 26367
imp 26368 89
imp 26369 89
imp 419 26370
imp 26371 89
imp 26372 89
all 26373
imp 26374 89
imp 26375 89
all 26376
imp 26377 89
imp 26378 89
all 26379
imp 26380 89
imp 26381 89
all 26382
imp 26383 89
imp 26384 89
all 26385
imp 26386 89
imp 26347 26387
imp 26347 89
imp 26389 191
imp 26390 89
imp 26388 26391
imp 26392 89
imp 26393 23793
imp 26394 89
imp 26395 89
imp 26341 26396
imp 26397 89
imp 26398 89
all 26399
imp 26400 89
imp 26401 89
all 26402
imp 26403 89
imp 26393 25704
imp 26405 89
imp 26406 89
imp 25691 26407
imp 26408 89
imp 26409 89
all 26410
imp 26411 89
imp 26412 89
all 26413
spec 1316 112 7171
mp 25718 26415 25720
s 7238
+ 26417 1
= 26418 743
imp 26419 89
all 26420
imp 26421 89
imp 659 1239
all 26423
all 26424
imp 26425 678
imp 26426 89
imp 26427 89
imp 445 26428
imp 26429 89
imp 26430 89
all 26431
imp 26432 89
imp 26433 89
all 26434
imp 26435 89
imp 26436 1272
imp 26437 89
imp 26438 89
imp 7926 26439
imp 26440 89
imp 26441 89
imp 1223 26442
imp 26443 89
imp 26444 89
imp 1117 26445
imp 26446 89
imp 26447 89
all 26448
imp 26449 89
imp 26450 89
all 26451
imp 26452 89
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
all 26457
imp 26458 89
imp 26459 89
all 26460
imp 26461 89
imp 26422 26462
imp 26422 89
imp 26464 191
imp 26465 89
imp 26463 26466
imp 26467 89
imp 26468 25803
imp 26469 89
imp 26470 89
imp 4626 26471
imp 26472 89
imp 26473 89
all 26474
imp 26475 89
imp 26476 89
all 26477
imp 26478 89
imp 23867 5170
all 26480
imp 26481 89
imp 759 26482
imp 26483 89
imp 26484 89
imp 371 26485
imp 26486 89
imp 26487 89
all 26488
imp 26489 89
imp 26490 89
all 26491
imp 26492 89
s 7251
+ 26494 1
= 26495 405
imp 26496 89
all 26497
imp 26498 89
imp 1685 2664
all 26500
all 26501
imp 26502 1704
imp 26503 89
imp 26504 89
imp 445 26505
imp 26506 89
imp 26507 89
all 26508
imp 26509 89
imp 26510 89
all 26511
imp 26512 89
imp 26513 22447
imp 26514 89
imp 26515 89
imp 24600 26516
imp 26517 89
imp 26518 89
imp 4815 26519
imp 26520 89
imp 26521 89
imp 4735 26522
imp 26523 89
imp 26524 89
all 26525
imp 26526 89
imp 26527 89
all 26528
imp 26529 89
imp 26530 89
all 26531
imp 26532 89
imp 26533 89
all 26534
imp 26535 89
imp 26536 89
all 26537
imp 26538 89
imp 26499 26539
imp 26499 89
imp 26541 191
imp 26542 89
imp 26540 26543
imp 26544 89
imp 26545 25896
imp 26546 89
imp 26547 89
imp 26493 26548
imp 26549 89
imp 26550 89
all 26551
imp 26552 89
imp 26553 89
all 26554
imp 26555 89
imp 3412 4615
imp 26557 89
imp 26558 89
imp 371 26559
imp 26560 89
imp 26561 89
all 26562
imp 26563 89
imp 26564 89
all 26565
imp 26566 89
imp 26468 25920
imp 26568 89
imp 26569 89
imp 26567 26570
imp 26571 89
imp 26572 89
all 26573
imp 26574 89
spec 26554 5 7171
spec 26573 1 7171
imp 4331 25952
imp 26578 89
imp 26579 89
imp 14281 26580
imp 26581 89
imp 26582 89
all 26583
imp 26584 89
imp 26585 89
all 26586
imp 26587 89
imp 4031 26588
all 26589
imp 26590 89
imp 25944 26591
imp 26592 89
imp 26593 89
imp 25937 26594
imp 26595 89
imp 26596 89
all 26597
imp 26598 89
spec 26339 112 7171
imp 1541 26000
imp 26601 89
imp 26602 89
imp 14270 26603
imp 26604 89
imp 26605 89
all 26606
imp 26607 89
imp 26608 89
all 26609
imp 26610 89
imp 1345 26611
all 26612
imp 26613 89
imp 25691 26614
imp 26615 89
imp 26616 89
imp 25987 26617
imp 26618 89
spec 26597 17 7171
imp 4331 26038
imp 26621 89
imp 26622 89
imp 14503 26623
imp 26624 89
imp 26625 89
all 26626
imp 26627 89
imp 26628 89
all 26629
imp 26630 89
imp 23819 26631
spec 26632 1 7171
mp 22495 26633 26057
intro 26634
gen 26635
mp 26613 26022 26636
intro 26637
mp 26616 26021 26638
intro 26639
mp 26619 26620 26640
intro 26641
mp 26599 26600 26642
intro 26643
mp 26341 7171 26644
mp 26393 7171 7171
mp 23792 26646 26119
intro 26647
mp 26395 26645 26648
intro 26649
mp 26398 26577 26650
intro 26651
mp 26575 26576 26652
intro 26653
intro 26654
mp 26405 7171 26131
intro 26656
dne 26657
mp 25703 26655 26658
intro 26659
intro 26646
intro 26661
mp 26405 7171 26662
intro 26663
dne 26664
mp 26393 26660 26665
intro 26666
mp 26406 7171 7171
intro 26668
intro 26669
mp 26408 7171 26670
intro 26671
dne 26672
mp 26406 26667 26673
intro 26674
mp 26408 7171 26153
intro 26676
dne 26677
mp 25691 26675 26678
intro 26679
mp 26409 26680 7171
mp 26556 7171 26681
intro 26682
gen 26683
mp 26411 7171 26684
intro 26685
dne 26686
mp 26479 7171 26687
intro 26688
gen 26689
mp 26414 26416 26690
intro 26691
dne 26692
intro 26693
mp 1317 7171 7171
intro 26695
intro 26696
mp 1319 7171 26697
intro 26698
dne 26699
mp 1317 26694 26700
intro 26701
mp 1319 7171 11326
intro 26703
dne 26704
mp 1090 26702 26705
intro 26706
mp 1320 7171 7171
intro 26708
intro 26709
mp 1322 7171 26710
intro 26711
dne 26712
mp 1320 26707 26713
intro 26714
mp 1322 7171 26196
intro 26716
dne 26717
mp 371 26715 26718
intro 26719
mp 1323 26720 7171
mp 26404 7171 26721
intro 26722
gen 26723
mp 1325 7171 26724
intro 26725
dne 26726
mp 26330 7171 26727
intro 26728
gen 26729
mp 1328 7171 26730
intro 26731
dne 26732
intro 26733
gen 26734
gen 26735
gen 26736
gen 26737
gen 26738
gen 26739
gen 26740
mp 1840 26221 26741
intro 26742
spec 11402 0 11455
mp 384 26744 7171
mp 371 26745 7171
intro 26746
mp 1058 7171 7171
intro 26748
intro 26749
mp 1060 7171 26750
intro 26751
dne 26752
mp 1058 26747 26753
intro 26754
mp 1060 7171 11462
intro 26756
dne 26757
mp 384 26755 26758
intro 26759
mp 1061 7171 7171
intro 26761
intro 26762
mp 1063 7171 26763
intro 26764
dne 26765
mp 1061 26760 26766
intro 26767
mp 1063 7171 26196
intro 26769
dne 26770
mp 371 26768 26771
intro 26772
mp 1064 26773 7171
mp 611 7171 26774
intro 26775
gen 26776
mp 1066 7171 26777
intro 26778
dne 26779
mp 884 7171 26780
intro 26781
gen 26782
mp 1069 7171 26783
intro 26784
dne 26785
intro 26786
gen 26787
gen 26788
gen 26789
mp 1074 26743 26790
intro 26791
mp 859 7171 7171
intro 26793
intro 26794
mp 861 7171 26795
intro 26796
dne 26797
mp 859 26747 26798
intro 26799
mp 861 7171 11462
intro 26801
dne 26802
mp 384 26800 26803
intro 26804
mp 862 7171 7171
intro 26806
intro 26807
mp 864 7171 26808
intro 26809
dne 26810
mp 862 26805 26811
intro 26812
mp 864 7171 26196
intro 26814
dne 26815
mp 371 26813 26816
intro 26817
mp 865 26818 7171
mp 611 7171 26819
intro 26820
gen 26821
mp 867 7171 26822
intro 26823
dne 26824
mp 884 7171 26825
intro 26826
gen 26827
mp 870 7171 26828
intro 26829
dne 26830
intro 26831
gen 26832
gen 26833
gen 26834
gen 26835
gen 26836
gen 26837
mp 878 26792 26838
intro 26839
+ 2972 17
= 26841 240
imp 26842 89
all 26843
imp 26844 89
imp 26845 89
imp 327 26846
imp 26847 89
+ 16124 112
= 26849 548
imp 26850 89
all 26851
imp 26852 89
imp 26853 89
imp 15937 26854
imp 26855 89
= 7 15293
imp 26857 89
all 26858
imp 26859 89
+ 16124 5
= 26861 548
imp 26862 89
all 26863
imp 26864 89
imp 26865 89
imp 26860 26866
imp 26867 89
imp 26868 10481
imp 26856 26869
+ 16136 17
= 26871 389
imp 26872 89
all 26873
imp 26874 89
imp 26875 89
imp 15332 26876
imp 26877 89
= 7 15328
imp 26879 89
all 26880
imp 26881 89
+ 16136 5
= 26883 389
imp 26884 89
all 26885
imp 26886 89
imp 26887 89
imp 26882 26888
imp 26889 89
imp 26890 104
imp 26878 26891
all 26892
= 267 540
imp 26894 89
all 26895
imp 26896 89
imp 26897 89
imp 265 26898
imp 26899 89
= 279 540
imp 26901 89
all 26902
imp 26903 89
imp 26904 89
imp 278 26905
imp 26906 89
imp 26907 104
imp 26900 26908
all 26909
all 26910
spec 291 127 7171
spec 26911 293 26912
spec 26893 5 26913
spec 26870 1 26914
+ 15298 5
= 548 26916
imp 26917 89
all 26918
imp 26919 89
imp 26920 89
imp 26860 26921
imp 26922 89
imp 26923 26868
+ 16158 5
= 26925 389
imp 26926 89
all 26927
imp 26928 89
imp 26929 89
imp 3019 26930
imp 26931 89
imp 3028 26932
all 26933
= 540 300
imp 26935 89
all 26936
imp 26937 89
imp 26938 89
imp 298 26939
imp 26940 89
= 309 540
imp 26942 89
all 26943
imp 26944 89
imp 26945 89
imp 298 26946
imp 26947 89
imp 26941 26948
all 26949
all 26950
spec 320 127 7171
spec 26951 112 26952
spec 26934 17 26953
spec 26924 5 26954
mp 336 26955 7171
mp 26848 26915 26956
spec 26924 1 26954
mp 348 26958 7171
mp 20693 26957 26959
intro 26960
intro 26961
gen 26962
gen 26963
gen 26964
gen 26965
gen 26966
mp 355 26840 26967
intro 26968
mp 306 7171 20743
intro 26970
dne 26971
mp 298 7171 26972
spec 26843 1 7171
= 20755 1
subst 26975 300 127 15874 20762
mp 310 26974 26976
intro 26977
mp 26845 7171 26978
intro 26979
gen 26980
mp 303 15867 26981
intro 26982
dne 26983
mp 313 26973 26984
intro 26985
intro 26986
gen 26987
gen 26988
gen 26989
gen 26990
mp 321 26969 26991
intro 26992
imp 251 89
all 26994
= 247 20901
= 12835 11509
imp 26997 11607
spec 12844 17 12845
spec 26998 246 26999
+ 10917 127
= 27001 1
+ 13086 112
+ 10917 112
= 27003 27004
imp 2818 10481
imp 121 27006
spec 214 5 7171
spec 27007 1 27008
= 372 241
imp 27010 89
all 27011
imp 27012 89
= 239 549
imp 27014 89
all 27015
imp 27016 89
+ 2399 112
= 27018 548
+ 13086 127
= 27020 548
imp 27021 204
imp 27019 27022
imp 27017 27023
= 474 1005
imp 27025 89
all 27026
imp 27027 89
+ 550 127
= 27029 389
* 549 1
+ 27031 240
= 27032 389
imp 27033 204
imp 27030 27034
imp 27028 27035
all 27036
= 7181 2095
imp 27038 89
all 27039
imp 27040 89
+ 1006 240
= 27042 540
* 1005 1
+ 27044 17
= 27045 540
imp 27046 204
imp 27043 27047
imp 27041 27048
all 27049
all 27050
= 239 2308
imp 27052 89
all 27053
imp 27054 89
+ 2214 112
= 27056 393
* 2095 1
+ 27058 17
= 27059 393
imp 27060 204
imp 27057 27061
imp 27055 27062
all 27063
all 27064
all 27065
= 247 743
= 250 743
imp 27068 204
imp 27067 27069
imp 245 27070
all 27071
all 27072
all 27073
all 27074
spec 259 240 7171
spec 27075 127 27076
spec 27066 17 27077
spec 27051 112 27078
spec 27037 1 27079
spec 27024 5 27080
mp 27013 27081 7171
mp 251 27082 7171
mp 248 27083 7171
mp 108 27009 27084
= 474 549
imp 27086 89
all 27087
imp 27088 89
= 27001 548
= 27003 548
imp 27091 2818
imp 27090 27092
imp 27089 27093
= 7181 1005
imp 27095 89
all 27096
imp 27097 89
+ 550 240
= 27099 389
+ 27031 127
= 27101 389
imp 27102 204
imp 27100 27103
imp 27098 27104
all 27105
= 3314 2095
imp 27107 89
all 27108
imp 27109 89
+ 1006 548
= 27111 540
imp 27112 27047
imp 27110 27113
all 27114
all 27115
spec 27066 112 27077
spec 27116 17 27117
spec 27106 5 27118
spec 27094 1 27119
mp 245 27120 7171
mp 248 27121 7171
mp 251 27122 7171
mp 204 27085 27123
subst 13197 5 1 27124 13199
subst 10482 1 5 27125 10502
refl 20901
law 27127
subst 27005 5 1 27126 27128
= 1 27018
refl 250
law 27131
subst 27130 250 240 7171 27132
subst 9426 250 20901 27129 27133
subst 27002 240 20901 27134 7171
mp 26996 27000 27135
mp 10791 7171 27136
intro 27137
gen 27138
mp 26995 7171 27139
intro 27140
dne 27141
mp 37 7171 27142
intro 27143
gen 27144
mp 270 7171 27145
intro 27146
dne 27147
intro 27148
mp 283 7171 7171
intro 27150
intro 27151
mp 285 7171 27152
intro 27153
dne 27154
mp 283 27149 27155
intro 27156
mp 285 7171 20981
intro 27158
dne 27159
mp 278 27157 27160
intro 27161
mp 286 27162 7171
intro 27163
mp 271 7171 7171
intro 27165
intro 27166
mp 273 7171 27167
intro 27168
dne 27169
mp 271 27164 27170
intro 27171
mp 265 7171 7171
intro 27173
intro 27174
mp 273 7171 27175
intro 27176
dne 27177
mp 265 27172 27178
intro 27179
mp 274 27180 7171
intro 27181
intro 27182
gen 27183
gen 27184
gen 27185
gen 27186
mp 292 26993 27187
intro 27188
s 27001
+ 27190 1
= 27191 27001
imp 27192 89
all 27193
imp 27194 89
spec 181 247 7171
+ 27018 1
= 27197 27001
imp 27198 89
all 27199
imp 27200 89
= 27191 27018
imp 27202 89
all 27203
imp 27204 89
+ 11276 240
s 27206
+ 27207 1
* 549 17
+ 27209 127
= 27208 27210
imp 27211 89
all 27212
imp 27213 89
+ 27210 1
= 27215 5
imp 27216 89
all 27217
imp 27218 89
= 27208 5
imp 27220 89
all 27221
imp 27222 89
imp 27219 27223
imp 27214 27224
* 1005 127
+ 27226 548
s 27227
+ 27228 1
= 27229 17
imp 27230 89
all 27231
imp 27232 89
= 27229 5
imp 27234 89
all 27235
imp 27236 89
imp 108 27237
imp 27233 27238
all 27239
s 247
spec 125 27241 7171
spec 27240 250 27242
spec 27225 247 27243
+ 10917 241
+ 27245 1
= 27246 27018
imp 27247 89
all 27248
imp 27249 89
= 27191 27245
imp 27251 89
all 27252
imp 27253 89
+ 11276 549
= 27208 27255
imp 27256 89
all 27257
imp 27258 89
+ 27255 1
= 27260 5
imp 27261 89
all 27262
imp 27263 89
imp 27264 27223
imp 27259 27265
spec 27240 20937 27242
spec 27266 250 27267
+ 10917 238
+ 27269 1
= 27270 27245
imp 27271 89
all 27272
imp 27273 89
= 27191 27269
imp 27275 89
all 27276
imp 27277 89
+ 11276 241
= 27208 27279
imp 27280 89
all 27281
imp 27282 89
+ 27279 1
= 27284 5
imp 27285 89
all 27286
imp 27287 89
imp 27288 27223
imp 27283 27289
+ 246 261
spec 27240 27291 27242
spec 27290 20937 27292
= 27241 27291
= 27190 1
imp 27295 27223
spec 110 27241 7171
spec 27296 27291 27297
= 1 27269
addS 246 112
law 27300
refl 27291
law 27302
subst 27299 27291 27241 27301 27303
mp 27294 27298 27304
mp 27278 27293 27305
+ 10917 1
= 27307 10917
imp 27308 89
all 27309
imp 27310 89
+ 11276 1
= 27312 11276
imp 27313 89
all 27314
imp 27315 89
+ 11276 5
= 27284 27317
imp 27318 89
all 27319
imp 27320 89
imp 11587 27321
imp 27316 27322
+ 27226 1
= 27324 27226
imp 27325 89
all 27326
imp 27327 89
+ 27226 17
+ 27329 1
+ 27226 5
= 27330 27331
imp 27332 89
all 27333
imp 27334 89
imp 108 27335
imp 27328 27336
all 27337
+ 14299 1
= 27339 112
imp 27340 89
all 27341
imp 27342 89
+ 14299 17
+ 27344 1
= 27345 135
imp 27346 89
all 27347
imp 27348 89
imp 108 27349
imp 27343 27350
all 27351
all 27352
spec 144 246 7171
spec 27353 246 27354
spec 27338 261 27355
spec 27323 238 27356
spec 92 246 7171
mp 27311 27357 27358
mp 245 27359 7171
mp 27274 27306 27360
mp 27254 27268 27361
+ 2399 1
= 27363 27018
imp 27364 89
all 27365
imp 27366 89
= 27246 2399
imp 27368 89
all 27369
imp 27370 89
= 27260 27209
imp 27372 89
all 27373
imp 27374 89
+ 27209 1
= 27376 5
imp 27377 89
all 27378
imp 27379 89
imp 27380 27264
imp 27375 27381
+ 27226 1005
+ 27383 1
= 27384 17
imp 27385 89
all 27386
imp 27387 89
= 27384 5
imp 27389 89
all 27390
imp 27391 89
imp 108 27392
imp 27388 27393
all 27394
spec 125 20937 7171
spec 27395 249 27396
spec 27382 250 27397
* 241 168
+ 27399 1
= 27400 2399
imp 27401 89
all 27402
imp 27403 89
= 27246 27399
imp 27405 89
all 27406
imp 27407 89
* 549 261
= 27260 27409
imp 27410 89
all 27411
imp 27412 89
+ 27409 1
= 27414 5
imp 27415 89
all 27416
imp 27417 89
imp 27418 27264
imp 27413 27419
spec 27395 20933 27396
spec 27420 249 27421
= 20937 20933
= 27245 1
imp 27424 27264
spec 110 20937 7171
spec 27425 20933 27426
= 1 27399
mulS 238 5
law 27429
refl 20933
law 27431
subst 27428 20933 20937 27430 27432
mp 27423 27427 27433
mp 27408 27422 27434
= 27414 550
imp 27436 89
all 27437
imp 27438 89
imp 11105 27439
imp 11275 27440
* 1005 17
+ 27442 1
= 27443 1006
imp 27444 89
all 27445
imp 27446 89
imp 108 27447
imp 24566 27448
all 27449
* 2095 17
+ 27451 1
= 27452 148
imp 27453 89
all 27454
imp 27455 89
imp 108 27456
imp 8930 27457
all 27458
all 27459
spec 157 238 7171
spec 27460 238 27461
spec 27450 6 27462
spec 27441 1 27463
mp 11271 27464 11309
mp 186 27465 7171
mp 27404 27435 27466
mp 27371 27398 27467
= 250 250
spec 27365 17 7171
mp 27469 27470 27132
intro 27471
mp 27367 27468 27472
mp 27250 27362 27473
mp 27205 27244 27474
= 250 247
= 27018 1
imp 27477 27219
spec 110 250 7171
spec 27478 247 27479
= 1 27001
refl 247
law 27482
subst 27481 247 240 7171 27483
subst 27477 240 247 27484 7171
mp 27476 27480 27485
mp 27201 27475 27486
mp 27195 27196 27487
intro 27488
mp 186 27489 21647
intro 27490
dne 27491
intro 27492
intro 27493
intro 27494
gen 27495
gen 27496
gen 27497
gen 27498
gen 27499
gen 27500
mp 260 27189 27501
intro 27502
imp 10482 89
spec 209 5 18397
imp 2826 2818
spec 206 5 7171
spec 27506 1 27507
mp 200 27508 7171
mp 204 27505 27509
spec 21250 1 21251
subst 10482 1 5 7171 10502
mp 104 27511 27512
mp 108 7171 27513
intro 27514
mp 27504 27510 27515
intro 27516
gen 27517
gen 27518
mp 237 27503 27519
intro 27520
imp 117 89
= 221 220
* 112 193
= 220 27524
= 17 112
imp 27525 27526
imp 3508 27527
= 27524 221
imp 27529 11511
imp 16019 27530
all 27531
spec 226 5 7171
spec 27532 17 27533
spec 27528 1 27534
imp 21078 2885
spec 206 17 7171
spec 27536 5 27537
mp 27522 27538 7171
mp 2896 27535 27539
* 112 6
= 1 27541
refl 220
law 27543
subst 27542 220 221 7171 27544
mp 27523 27540 27545
subst 13197 5 17 27546 13199
mp 37 7171 27547
intro 27548
= 27524 220
imp 27550 10791
imp 132 27551
* 127 193
= 27553 221
= 127 5
imp 27554 27555
imp 14977 27556
all 27557
spec 226 17 7171
spec 27558 5 27559
spec 27552 1 27560
mp 117 27561 7171
mp 222 27562 7171
mp 37 7171 27563
intro 27564
mp 27522 27549 27565
intro 27566
dne 27567
intro 27568
gen 27569
gen 27570
gen 27571
mp 230 27521 27572
intro 27573
= 20341 0
= 127 128
= 1 16729
refl 17550
law 27578
subst 27577 17550 112 17554 27579
subst 27576 0 1 20659 27580
subst 10002 113 17 7171 27581
intro 27582
= 20939 0
= 17217 0
imp 27585 191
spec 218 64 7171
spec 27586 1 27587
+ 9078 5
= 27589 1
= 1 21087
mulS 1 5
law 27592
refl 20341
law 27594
subst 27591 20341 20939 27593 27595
subst 27590 20341 0 7171 27596
mp 27584 27588 27597
mp 191 27583 27598
intro 27599
+ 27541 20341
+ 27541 0
= 27601 27602
+ 1 21087
= 27604 19148
= 21087 0
imp 27605 27606
+ 1 21092
= 27608 13
= 21092 5
imp 27609 27610
all 27611
spec 46 20341 7171
spec 27612 0 27613
spec 27607 27541 27614
* 127 168
+ 27616 21087
= 27617 1
* 113 6
* 14792 168
= 27620 1
* 17 6
* 112 168
= 27623 1
+ 27616 0
= 1 27625
add0 27541
law 27627
refl 27602
law 27629
subst 27626 27602 27541 27628 27630
= 1 27616
refl 27541
law 27633
subst 27632 27541 27622 7171 27634
subst 27624 27541 27602 27631 27635
* 1 168
= 27620 27637
refl 27619
law 27639
subst 27638 113 17 7171 27640
subst 27621 27622 27602 27636 27641
+ 17176 112
+ 64 27643
+ 1 27644
= 1 27620
* 11509 16711
+ 5 127
* 27648 19095
= 27649 1
+ 1 64
+ 27651 27643
+ 19375 1
+ 5 17217
= 27653 27654
spec 22 64 16492
spec 27655 27643 27656
* 1 16711
* 112 16711
+ 27658 27659
* 5 19095
* 127 19095
+ 27661 27662
= 27663 1
+ 27651 27659
+ 19375 27662
= 27666 27653
= 27662 1
+ 112 17176
spec 16948 17176 16949
+ 17388 148
* 127 51
+ 27672 146
= 27673 1
+ 112 148
+ 127 146
= 27676 128
refl 27675
law 27678
subst 27677 148 17176 17926 27679
= 27673 19685
spec 53 112 7171
refl 27671
law 27683
subst 27681 17388 112 27682 27684
subst 27674 27675 27669 27680 27685
* 127 356
+ 27672 17049
= 27687 27688
spec 19453 51 19454
spec 27689 5 27690
subst 27668 27671 27669 27686 27691
subst 27668 27669 27643 27670 27692
refl 27665
law 27694
subst 27667 27659 27643 27693 27695
+ 1 27662
= 27663 27697
= 27661 1
+ 52 64
+ 16543 9078
+ 1 9078
= 27701 27702
refl 27700
law 27704
subst 27703 52 1 16605 27705
spec 16612 5 16613
subst 27699 27700 27651 27706 27707
refl 27660
law 27709
subst 27698 27658 27651 27708 27710
subst 27664 27665 27652 27696 27711
* 27648 1
+ 59 17049
= 27713 27714
spec 79 112 16623
spec 27715 16711 27716
subst 27650 27660 27652 27712 27717
subst 27650 27652 27645 27657 27718
* 11509 6
* 27648 168
= 27721 27713
refl 27720
law 27723
subst 27722 6 16711 19132 27724
spec 16948 1 16949
subst 27638 113 11509 27726 27640
subst 27621 27720 27647 27725 27727
subst 27621 27647 27645 27719 27728
subst 27646 27619 27645 27729 27640
+ 27643 27651
+ 17199 127
+ 27732 19375
= 27733 1
+ 64 112
+ 1 27735
+ 17176 27736
+ 9078 127
+ 5 27738
+ 17199 27739
= 27740 1
+ 17176 27735
+ 1 27742
+ 17199 27738
+ 5 27744
= 27745 8
+ 17199 17217
+ 9078 18551
= 27747 27748
spec 19577 64 19578
spec 27749 112 27750
refl 27743
law 27752
subst 27746 27742 27644 27751 27753
spec 19577 1 19578
spec 18553 27735 27755
subst 27741 27743 27645 27754 27756
+ 112 27651
+ 17176 27758
+ 127 19375
+ 17199 27760
= 27761 18551
= 27760 1
+ 112 64
+ 1 27764
+ 127 9078
+ 5 27766
= 27767 8
spec 16948 64 16949
refl 27765
law 27770
subst 27768 27764 27735 27769 27771
spec 16970 64 16971
subst 27763 27765 27736 27772 27773
refl 27759
law 27775
subst 27762 27758 27736 27774 27776
+ 27732 1
+ 17199 128
= 27778 27779
+ 17314 5
+ 27781 1
= 27782 19573
all 27783
spec 23 17176 7171
spec 27784 112 27785
spec 27780 27651 27786
subst 27734 27759 27737 27777 27787
subst 27734 27737 27645 27757 27788
+ 27643 20341
+ 27732 21087
= 27791 27778
= 21087 1
= 21087 59
subst 27794 6 16711 19132 27595
subst 27793 27658 27651 27708 27795
refl 27790
law 27797
subst 27792 20341 27651 27796 27798
= 27617 27604
= 27616 1
= 27616 17049
subst 27802 6 16711 19132 27634
subst 27801 27659 27643 27693 27803
refl 27601
law 27805
subst 27800 27541 27643 27804 27806
subst 27618 27790 27731 27799 27807
subst 27618 27731 27645 27789 27808
subst 27618 27645 27619 27730 27809
subst 27618 27619 27602 27642 27810
mp 27603 27615 27811
mp 27575 27600 27812
mp 10791 7171 27813
intro 27814
gen 27815
mp 116 7171 27816
intro 27817
dne 27818
intro 27819
intro 27820
gen 27821
gen 27822
gen 27823
mp 227 27574 27824
intro 27825
+ 5 193
= 27827 0
= 193 0
imp 27828 27829
imp 217 27830
all 27831
= 19148 0
= 0 0
imp 27833 27834
ind 217
refl 0
law 27837
intro 27838
mp 27835 27836 27839
= 9 0
nz 8
law 27842
= 828 1
+ 17 6
= 1 27845
addS 5 1
law 27847
refl 27827
law 27849
subst 27846 27827 9 27848 27850
subst 27844 27827 0 7171 27851
mp 27841 27843 27852
intro 27853
dne 27854
intro 27855
intro 27856
gen 27857
mp 27832 27840 27858
gen 27859
mp 219 27826 27860
intro 27861
spec 11118 1 11119
spec 18165 5 27863
spec 14120 1 14121
mp 108 27865 7171
mp 187 27866 7171
mp 186 27864 27867
mp 204 27868 7171
mp 15230 15231 27869
intro 27870
dne 27871
intro 27872
intro 27873
gen 27874
gen 27875
mp 215 27862 27876
intro 27877
mp 192 20656 7171
spec 2733 1 7171
+ 238 5
= 27881 1
= 1 133
refl 135
law 27884
subst 27883 135 17 7171 27885
subst 10086 17 135 27886 10187
= 27881 128
+ 51 11509
+ 112 193
+ 127 6
= 1 27891
= 27891 1
+ 112 356
+ 127 16711
= 27895 1
+ 51 113
+ 51 14792
= 27898 356
refl 27897
law 27900
subst 27899 113 11509 27726 27901
+ 127 356
+ 51 128
= 27903 27904
spec 16960 51 16961
spec 27905 1 27906
subst 27896 27897 27889 27902 27907
= 27891 128
refl 27890
law 27910
subst 27909 193 356 19162 27911
subst 27893 27894 27889 27908 27912
subst 27892 27890 27889 27913 27911
+ 17343 1
+ 16692 5
= 27916 1
+ 16692 1
= 27918 27904
spec 18566 112 18567
spec 27919 1 27920
subst 27917 27897 27889 27902 27921
= 27881 13
refl 372
law 27924
subst 27923 261 17343 17564 27925
subst 27882 27915 27889 27922 27926
subst 27882 27889 27890 27914 27927
subst 27888 193 5 19895 27928
subst 27882 135 17 27887 27929
mp 3466 27880 27930
intro 27931
mp 2735 7171 27932
intro 27933
gen 27934
mp 196 27879 27935
intro 27936
dne 27937
mp 3469 7171 27938
intro 27939
= 112 113
= 1 17550
refl 19118
law 27943
subst 27942 19118 17 19523 27944
subst 27941 0 1 20659 27945
subst 10111 25 5 7171 27946
mp 37 7171 27947
intro 27948
dne 27949
mp 3469 7171 27950
intro 27951
mp 192 27940 27952
intro 27953
dne 27954
mp 3469 7171 27955
intro 27956
gen 27957
mp 107 7171 27958
intro 27959
dne 27960
intro 27961
intro 27962
gen 27963
gen 27964
mp 211 27878 27965
intro 27966
= 8 168
imp 27968 89
all 27969
imp 27970 89
imp 2748 27971
all 27972
imp 206 27973
all 27974
imp 97 89
imp 27976 21017
all 27977
ind 206
mp 97 7171 18171
intro 27980
dne 27981
intro 27982
gen 27983
mp 27978 27979 27984
= 25 261
imp 27986 89
all 27987
imp 27988 89
spec 175 1 7171
spec 174 17 27990
spec 27536 1 7171
= 239 6
imp 27993 89
all 27994
imp 27995 89
imp 3061 27996
spec 175 17 7171
spec 27997 1 27998
mp 121 27999 7171
subst 11115 193 5 19895 28000
mp 3469 7171 28001
intro 28002
mp 2826 27992 28003
mp 2818 27991 28004
subst 21074 193 5 19895 28005
mp 27989 7171 28006
intro 28007
gen 28008
mp 196 27879 28009
intro 28010
dne 28011
mp 27971 7171 28012
intro 28013
spec 97 6 7171
subst 21001 0 1 20659 28015
mp 27971 7171 28016
intro 28017
mp 192 28014 28018
intro 28019
dne 28020
intro 28021
gen 28022
intro 28023
gen 28024
mp 27975 27985 28025
mp 207 27967 28026
intro 28027
imp 27829 89
= 6 193
imp 28030 89
all 28031
imp 28032 89
imp 28029 28033
imp 198 28034
all 28035
imp 27834 89
= 0 193
imp 28038 89
all 28039
imp 28040 89
imp 28037 28041
ind 198
mp 27834 7171 27838
intro 28044
dne 28045
intro 28046
mp 28042 28043 28047
= 193 193
spec 28031 1 7171
refl 193
law 28051
mp 28049 28050 28052
intro 28053
intro 28054
intro 28055
gen 28056
mp 28036 28048 28057
mp 199 28028 28058
intro 28059
mp 186 27864 7171
spec 110 1 7171
spec 109 5 28062
subst 13197 5 1 7171 13199
mp 10482 28063 28064
mp 204 28061 28065
mp 15230 15231 28066
intro 28067
intro 28068
gen 28069
gen 28070
mp 190 28060 28071
intro 28072
nz 1
law 28074
= 27827 19116
+ 1 6
= 28077 19148
= 6 0
imp 28078 28079
+ 1 168
= 28081 13
= 168 5
imp 28082 28083
all 28084
spec 46 193 7171
spec 28085 0 28086
spec 28080 5 28087
= 27845 1
= 1 19118
refl 19116
law 28091
subst 28090 19116 5 19122 28092
subst 19094 5 19116 28093 7171
+ 17 16711
= 28095 1
+ 17 356
= 28097 19104
spec 16801 51 16802
spec 28098 1 28099
subst 28096 18027 19091 19102 28100
= 27845 25
subst 28102 193 356 19162 27850
subst 28089 18026 19091 28101 28103
subst 28089 19091 7 19137 28104
subst 28089 7 19116 28094 28105
mp 28076 28088 28106
mp 27829 28075 28107
mp 89 7171 28108
intro 28109
gen 28110
mp 179 7171 28111
intro 28112
dne 28113
intro 28114
gen 28115
mp 182 28073 28116
intro 28117
spec 21358 1 7171
= 21697 193
subst 11519 25 5 7171 11541
subst 13197 5 25 28121 13199
= 21697 1
+ 51 42
s 25
= 1 21698
= 21698 1
+ 42 51
+ 5 112
+ 28129 51
= 28130 1
+ 1 19095
spec 18028 17 18030
+ 1 19113
+ 5 17546
= 28135 8
refl 28134
law 28137
subst 28136 19113 19095 19518 28138
+ 28129 1
= 28140 16799
spec 22 17 16492
spec 28141 51 28142
subst 28131 28134 28132 28139 28143
subst 28131 28132 28124 28133 28144
s 42
= 1 28130
+ 42 0
s 28148
+ 28129 0
s 28150
= 28151 193
add0 42
law 28153
refl 28149
law 28155
subst 28152 28148 42 28154 28156
addS 42 0
law 28158
subst 28131 28149 28146 28157 28159
refl 28128
law 28161
subst 28147 28128 28146 28160 28162
= 21698 193
spec 14987 1 14988
refl 28125
law 28166
subst 28164 25 42 28165 28167
subst 28127 28146 28128 28163 28168
subst 28127 28128 28124 28145 28169
subst 28126 28125 28124 28170 28167
+ 17343 5
= 28172 1
+ 51 135
= 28174 356
refl 19104
law 28176
subst 28175 25 42 28165 28177
= 27915 27897
spec 18566 17 18567
spec 28179 1 28180
subst 28173 19104 28124 28178 28181
= 21697 13
refl 169
law 28184
subst 28183 168 19095 19533 28185
subst 28123 19103 28124 28182 28186
subst 28123 28124 28125 28171 28187
subst 28120 25 5 28122 28188
mp 170 28119 28189
intro 28190
mp 21360 7171 28191
intro 28192
gen 28193
mp 107 7171 28194
intro 28195
dne 28196
intro 28197
gen 28198
gen 28199
mp 176 28118 28200
intro 28201
spec 130 1 7171
+ 113 5
= 28204 18
= 17266 113
= 14792 112
imp 28206 28207
= 14670 8
= 14669 5
imp 28209 28210
all 28211
spec 40 113 7171
spec 28212 17 28213
spec 28208 5 28214
+ 14792 17
= 28216 1
+ 1 28129
+ 133 5
= 1 28219
= 28219 1
+ 17 127
+ 28222 5
= 28223 1
+ 5 11509
spec 32 112 16817
+ 17 14792
= 28227 25
refl 16799
law 28229
subst 28228 113 11509 27726 28230
+ 28222 1
+ 17 128
= 28232 28233
spec 16450 112 16451
spec 28234 1 28235
subst 28224 16799 28225 28231 28236
subst 28224 28225 28218 28226 28237
= 28219 13
spec 16948 5 16949
refl 159
law 28241
subst 28239 135 28129 28240 28242
subst 28221 28140 28218 28238 28243
subst 28220 159 28218 28244 28242
+ 11509 5
+ 27648 17
= 28247 1
+ 1 135
+ 5 133
= 28250 8
refl 28249
law 28252
subst 28251 135 28129 28240 28253
+ 27648 1
= 28255 16969
spec 22 112 16492
spec 28256 5 28257
subst 28248 28249 28218 28254 28258
= 28216 42
refl 28204
law 28261
subst 28260 113 11509 27726 28262
subst 28217 28246 28218 28259 28263
subst 28217 28218 159 28245 28264
subst 28217 159 18 7171 28265
mp 28205 28215 28266
mp 114 28203 28267
intro 28268
mp 132 7171 28269
intro 28270
gen 28271
mp 162 7171 28272
intro 28273
dne 28274
intro 28275
gen 28276
gen 28277
gen 28278
mp 167 28202 28279
intro 28280
* 240 112
+ 28282 1
= 28283 146
imp 28284 89
all 28285
imp 28286 89
* 548 127
+ 28288 1
= 28289 28282
imp 28290 89
all 28291
imp 28292 89
+ 17176 17049
+ 28282 28294
= 28295 146
spec 28291 28294 7171
+ 17199 64
+ 28288 28298
= 28299 3727
= 1 16341
refl 2977
law 28302
subst 28301 2977 127 7171 28303
subst 9551 127 2977 28304 9921
* 16341 5
+ 17199 28306
+ 28288 28307
* 16341 1
= 28308 28309
= 1 14792
refl 113
law 28312
subst 28311 113 17 7171 28313
subst 10086 17 113 28314 10187
= 28308 1
+ 17176 17314
+ 9309 28317
+ 64 28318
* 2977 113
* 16341 14792
= 1 28321
= 28321 1
+ 5 240
* 28324 11509
+ 17 548
* 28326 27648
= 28327 1
+ 64 17176
+ 9309 17314
+ 28329 28330
+ 9078 17199
* 127 548
+ 3634 28333
+ 28332 28334
= 28335 1
+ 17176 28330
+ 64 28337
+ 17199 28334
+ 9078 28339
= 28340 17217
+ 17199 16420
+ 3634 18551
= 28342 28343
spec 19577 9309 19578
spec 28344 17314 28345
refl 28338
law 28347
subst 28341 28337 28318 28346 28348
+ 28332 1
= 28350 27748
spec 17334 17176 17335
spec 28351 28330 28352
subst 28336 28338 28319 28349 28353
* 5 11509
* 240 11509
+ 28355 28356
* 17 27648
* 548 27648
+ 28358 28359
= 28360 1
+ 28329 28356
+ 28332 28359
= 28363 28350
= 28359 1
+ 16708 28282
+ 12340 28288
= 28367 1
+ 9309 28282
+ 3634 28288
= 28370 16420
spec 11711 112 11712
refl 28369
law 28373
subst 28371 28282 17314 28372 28374
+ 1 28288
= 28367 28376
refl 28366
law 28378
subst 28377 16708 9309 17033 28379
subst 28368 28369 28330 28375 28380
* 548 8
+ 12340 11686
= 28382 28383
* 389 8
+ 11736 11685
= 28385 28386
all 28387
spec 74 240 7171
spec 28388 1 28389
spec 28384 112 28390
subst 28365 28366 28330 28381 28391
refl 28362
law 28393
subst 28364 28356 28330 28392 28394
+ 1 28359
= 28360 28396
= 28358 1
+ 59 17176
+ 69 17199
= 28400 19397
refl 28399
law 28402
subst 28401 59 64 9223 28403
spec 16560 1 16561
spec 72 112 28405
subst 28398 28399 28329 28404 28406
refl 28357
law 28408
subst 28397 28355 28329 28407 28409
subst 28361 28362 28331 28395 28410
* 28326 1
+ 70 11686
= 28412 28413
* 135 1
+ 2792 59
= 28415 28416
all 28417
spec 80 5 7171
spec 28418 240 28419
spec 28414 11509 28420
subst 28328 28357 28331 28411 28421
subst 28328 28331 28319 28354 28422
* 28324 113
* 28326 14792
= 28425 28412
refl 28424
law 28427
subst 28426 113 11509 27726 28428
* 1 14792
= 28321 28430
spec 16654 5 16655
refl 28320
law 28433
subst 28431 2977 28324 28432 28434
subst 28323 28424 28325 28429 28435
subst 28323 28325 28319 28423 28436
subst 28322 28320 28319 28437 28434
+ 9309 17176
+ 64 28439
+ 17314 28440
+ 3634 17199
+ 9078 28442
+ 28333 28443
= 28444 1
+ 17314 28439
+ 64 28446
+ 28333 28442
+ 9078 28448
= 28449 17217
= 28448 1
+ 17314 17176
+ 9309 28452
+ 28333 17199
+ 3634 28454
= 28455 16420
+ 28333 1
+ 1 28333
= 28457 28458
spec 15 17314 7171
spec 28459 17176 28460
refl 28453
law 28462
subst 28456 28452 28317 28461 28463
+ 28333 16420
+ 3634 28457
= 28465 28466
* 240 389
+ 28468 8
+ 28468 1
+ 5 28470
= 28469 28471
all 28472
spec 34 17314 7171
spec 28473 9309 28474
spec 28467 17176 28475
subst 28451 28453 28318 28464 28476
refl 28447
law 28478
subst 28450 28446 28318 28477 28479
+ 28333 17217
+ 9078 28457
= 28481 28482
spec 28473 64 28474
spec 28483 28439 28484
subst 28445 28447 28319 28480 28485
* 2977 1
+ 17176 28487
+ 17314 28488
+ 28333 28307
= 28490 28457
= 28307 1
+ 64 9309
+ 17176 28493
+ 9078 3634
+ 17199 28495
= 28496 1
+ 17176 9309
+ 64 28498
+ 17199 3634
+ 9078 28500
= 28501 17217
spec 19398 9309 19399
refl 28499
law 28504
subst 28502 28498 28439 28503 28505
spec 27749 9309 27750
subst 28497 28499 28440 28506 28507
= 28307 18551
= 28306 1
* 28324 1
* 28326 5
= 28512 1
+ 59 16708
+ 69 12340
= 28515 1
+ 64 16708
+ 9078 12340
= 28518 17217
refl 28517
law 28520
subst 28519 16708 9309 17033 28521
= 28515 17037
refl 28514
law 28524
subst 28523 59 64 9223 28525
subst 28516 28517 28493 28522 28526
spec 28414 1 28420
subst 28513 28514 28493 28527 28528
= 28306 64
refl 28487
law 28531
subst 28530 2977 28324 28432 28532
subst 28510 28511 28493 28529 28533
refl 28488
law 28535
subst 28509 28487 28493 28534 28536
subst 28492 28494 28440 28508 28537
refl 28489
law 28539
subst 28491 28488 28440 28538 28540
+ 1 28307
= 28308 28542
+ 28282 28488
refl 28544
law 28545
subst 28543 28282 17314 28372 28546
subst 28316 28489 28441 28541 28547
subst 28316 28441 28319 28486 28548
subst 28316 28319 28320 28438 28549
subst 28310 113 17 28315 28550
subst 28300 2977 127 28305 28551
mp 28296 28297 28552
intro 28553
mp 28293 7171 28554
intro 28555
gen 28556
mp 116 7171 28557
intro 28558
dne 28559
mp 28287 7171 28560
intro 28561
gen 28562
mp 131 7171 28563
intro 28564
dne 28565
intro 28566
intro 28567
gen 28568
gen 28569
gen 28570
gen 28571
mp 158 28281 28572
intro 28573
+ 3389 1
= 28575 133
imp 28576 89
all 28577
imp 28578 89
+ 8867 1
= 28580 3389
imp 28581 89
all 28582
imp 28583 89
+ 3389 8
= 28585 133
spec 28582 8 7171
+ 8867 18
= 28588 11509
+ 16341 1
= 28588 28590
= 28588 1
+ 112 240
+ 5 28593
+ 1 28594
+ 2977 113
+ 16341 14792
= 1 28597
= 28597 1
+ 28324 11509
+ 28326 27648
= 28601 1
+ 1 28593
+ 5 28603
spec 32 28593 16817
+ 240 11509
+ 5 28606
+ 548 27648
+ 17 28608
= 28609 25
= 28608 1
+ 1 3389
+ 5 8867
= 28613 8
spec 16654 112 16655
refl 28612
law 28616
subst 28614 3389 28593 28615 28617
+ 548 8
+ 5 2102
= 28619 28620
+ 389 8
+ 5 3758
= 28622 28623
all 28624
spec 34 240 7171
spec 28625 1 28626
spec 28621 112 28627
subst 28611 28612 28603 28618 28628
refl 28607
law 28630
subst 28610 28606 28603 28629 28631
+ 28326 1
+ 17 2102
= 28633 28634
spec 16450 240 16451
spec 28635 11509 28636
subst 28602 28607 28604 28632 28637
subst 28602 28604 28595 28605 28638
+ 28324 113
+ 28326 14792
= 28641 28633
refl 28640
law 28643
subst 28642 113 11509 27726 28644
+ 1 14792
= 28597 28646
refl 28596
law 28648
subst 28647 2977 28324 28432 28649
subst 28599 28640 28600 28645 28650
subst 28599 28600 28595 28639 28651
subst 28598 28596 28595 28652 28649
+ 28593 13
+ 8866 16501
= 28655 1
+ 1 28324
+ 112 28657
+ 5 28326
+ 127 28659
= 28660 1
+ 112 28324
+ 1 28662
+ 127 28326
+ 5 28664
= 28665 8
+ 127 25
= 28667 28233
spec 16960 5 16961
spec 28668 240 28669
refl 28663
law 28671
subst 28666 28662 28594 28670 28672
spec 16970 28324 16971
subst 28661 28663 28595 28673 28674
+ 240 13
+ 112 28676
+ 548 16501
+ 127 28678
= 28679 128
= 28678 1
+ 1 2977
+ 5 16341
= 28683 8
refl 28682
law 28685
subst 28684 2977 28324 28432 28686
spec 28621 5 28627
subst 28681 28682 28657 28687 28688
refl 28677
law 28690
subst 28680 28676 28657 28689 28691
+ 8866 1
+ 127 2102
= 28693 28694
+ 2977 1
= 28696 16957
all 28697
spec 23 112 7171
spec 28698 240 28699
spec 28695 13 28700
subst 28656 28677 28658 28692 28701
subst 28656 28658 28595 28675 28702
+ 28593 8
+ 8866 18
= 28705 28693
refl 28704
law 28707
subst 28706 8 13 16759 28708
+ 1 18
= 28588 28710
refl 28585
law 28712
subst 28711 3389 28593 28615 28713
subst 28592 28704 28654 28709 28714
subst 28592 28654 28595 28703 28715
subst 28592 28595 28596 28653 28716
subst 28591 113 17 28315 28717
subst 28589 2977 127 28305 28718
mp 28586 28587 28719
intro 28720
mp 28584 7171 28721
intro 28722
gen 28723
mp 116 7171 28724
intro 28725
dne 28726
mp 28579 7171 28727
intro 28728
gen 28729
mp 131 7171 28730
intro 28731
dne 28732
intro 28733
intro 28734
gen 28735
gen 28736
gen 28737
gen 28738
mp 145 28574 28739
intro 28740
= 16968 17
spec 21273 8 7171
+ 240 18
= 28744 1
= 28744 13
= 1 14669
subst 28747 14792 112 7171 14799
subst 9926 112 14792 28748 10082
+ 1 27648
+ 14669 5
= 1 28751
= 28751 1
+ 14984 5
= 28754 1
+ 5 12835
spec 32 127 16817
+ 17 2977
= 28758 25
spec 16724 1 16725
refl 16969
law 28761
subst 28759 128 12835 28760 28762
+ 14984 1
+ 17 886
= 28764 28765
spec 16450 127 16451
spec 28766 1 28767
subst 28755 16969 28756 28763 28768
subst 28755 28756 28750 28757 28769
= 28751 13
spec 16724 5 16725
refl 17266
law 28773
subst 28771 14792 27648 28772 28774
subst 28753 28255 28750 28770 28775
subst 28752 17266 28750 28776 28774
+ 127 13
+ 240 16501
= 28779 1
+ 5 14669
= 28781 8
refl 28646
law 28783
subst 28782 14792 27648 28772 28784
all 28621
spec 34 127 7171
spec 28786 1 28787
spec 16959 5 28788
subst 28780 28646 28750 28785 28789
= 28744 886
refl 16968
law 28792
subst 28791 8 13 16759 28793
subst 28745 28778 28750 28790 28794
subst 28745 28750 17266 28777 28795
subst 28746 14792 112 28749 28796
subst 28745 113 17 28315 28797
mp 28742 28743 28798
intro 28799
mp 21275 7171 28800
intro 28801
gen 28802
mp 116 7171 28803
intro 28804
dne 28805
mp 16019 7171 28806
intro 28807
gen 28808
mp 116 7171 28809
intro 28810
dne 28811
intro 28812
intro 28813
gen 28814
gen 28815
gen 28816
mp 126 28741 28817
intro 28818
= 19116 1
spec 106 0 7171
= 19118 1
subst 28822 5 1 7171 19122
mp 28820 28821 28823
intro 28824
intro 28825
gen 28826
gen 28827
mp 111 28819 28828
intro 28829
= 19143 193
spec 100 51 7171
= 1 6
subst 28833 193 356 19162 28052
subst 19147 356 193 28834 19145
mp 28831 28832 28835
intro 28836
gen 28837
mp 103 28830 28838
intro 28839
spec 95 1 7171
spec 3 1 7171
mp 3 28841 28842
intro 28843
gen 28844
mp 98 28840 28845
intro 28846
= 19148 1
spec 90 0 7171
mp 28848 28849 19152
intro 28850
gen 28851
mp 93 28847 28852
intro 28853
* 69 193
* 17 221
= 28855 28856
imp 84 28857
all 28858
* 59 0
* 5 22395
= 28860 28861
ind 84
* 69 0
= 28864 1
* 5 0
* 17 0
= 28867 70
= 1 28866
mul0 1
law 28870
refl 22395
law 28872
subst 28869 22395 0 28871 28873
refl 28866
law 28875
subst 28868 0 22395 28874 28876
= 1 28867
mul0 5
law 28879
subst 28878 28866 0 28880 28876
subst 11619 28866 28861 28877 28881
mul0 59
law 28883
subst 28865 0 28861 28882 28884
mp 28862 28863 28885
* 788 6
= 28887 1
+ 82 69
+ 789 788
= 28890 1
+ 83 69
+ 19819 788
= 28893 1
+ 59 5
* 17 28895
+ 69 17
* 112 28897
= 28898 2792
= 1 27622
mulS 5 1
law 28901
refl 221
law 28903
subst 28900 221 28895 28902 28904
refl 28896
law 28906
subst 28899 28895 221 28905 28907
= 1 28898
+ 69 1
* 112 28910
+ 19819 2792
= 28911 28912
spec 17402 59 17403
spec 28913 5 28914
subst 28909 28896 28892 28915 28907
subst 28894 28896 28856 28908 28916
= 28890 18901
refl 28889
law 28919
subst 28918 82 83 7171 28920
subst 28891 28892 28856 28917 28921
mulS 69 1
law 28923
subst 28888 28889 28856 28922 28924
intro 28925
gen 28926
mp 28859 28886 28927
gen 28928
gen 28929
mp 87 28854 28930
intro 28931
* 11517 5
= 28933 1
* 5 11517
= 28935 1
+ 9189 64
+ 17176 9078
= 28938 1
+ 70 64
+ 148 9078
+ 148 1
= 28941 28942
spec 66 1 7171
spec 65 5 28944
refl 28940
law 28946
subst 28943 64 59 28945 28947
= 28938 27702
spec 65 17 28944
refl 28937
law 28951
subst 28949 9189 70 28950 28952
subst 28939 28940 77 28948 28953
* 5 113
+ 17176 59
= 28955 28956
spec 73 17 16597
spec 28957 5 28958
subst 28936 28937 77 28954 28959
* 11517 1
* 1 11517
= 28961 28962
spec 66 18 7171
spec 28963 1 28964
subst 28934 24451 77 28960 28965
gen 28966
gen 28967
gen 28968
mp 81 28932 28969
intro 28970
* 17 27827
+ 69 220
= 28972 28973
imp 72 28974
all 28975
* 5 19148
+ 59 28866
= 28977 28978
ind 72
* 17 19116
= 28981 1
= 69 1
+ 59 0
+ 69 0
= 28985 28910
refl 28984
law 28987
subst 28986 0 28866 28881 28988
= 1 28985
add0 59
law 28991
subst 28990 28984 59 28992 28988
subst 28983 28984 28978 28989 28993
= 28981 70
refl 28977
law 28996
subst 28995 19148 1 19152 28997
subst 28982 59 28978 28994 28998
mp 28979 28980 28999
* 112 27845
= 29001 1
* 17 9
* 112 828
= 29004 1
+ 68 17
* 112 18
+ 29007 112
= 29008 1
+ 71 17
+ 788 148
+ 29011 112
= 29012 1
+ 70 17
+ 69 29014
+ 148 112
+ 788 29016
+ 788 1
= 29017 29018
mulS 17 1
law 29020
subst 27542 220 29014 29021 27544
refl 29015
law 29023
subst 29019 29014 220 29022 29024
+ 29011 1
+ 788 28942
= 29026 29027
+ 2715 5
+ 29029 1
+ 2715 8
= 29030 29031
all 29032
spec 23 69 7171
spec 29033 70 29034
spec 29028 17 29035
subst 29013 29015 28973 29025 29036
= 29008 11509
refl 29006
law 29039
subst 29038 68 71 7171 29040
subst 29009 29010 28973 29037 29041
mulS 17 8
law 29043
subst 29005 29006 28973 29042 29044
= 29001 2792
refl 28972
law 29047
subst 29046 27827 9 27848 29048
subst 29002 29003 28973 29045 29049
intro 29050
gen 29051
mp 28976 29000 29052
gen 29053
gen 29054
mp 75 28971 29055
intro 29056
= 221 20680
imp 65 29058
all 29059
= 22395 48
ind 65
= 28866 1
* 0 5
= 1 29064
spec 49 1 7171
refl 48
law 29067
subst 29065 48 0 29066 29068
subst 29063 0 48 29069 28871
mp 29061 29062 29070
= 27622 1
= 28897 1
+ 64 5
= 1 14136
spec 62 1 7171
spec 61 5 29076
refl 20680
law 29078
subst 29075 20680 29074 29077 29079
= 28897 42
refl 28895
law 29082
subst 29081 59 64 7171 29083
subst 29073 29074 20680 29080 29084
subst 29072 28895 20680 29085 28902
intro 29086
gen 29087
mp 29060 29071 29088
gen 29089
mp 67 29057 29090
intro 29091
* 6 193
+ 221 193
= 29093 29094
imp 61 29095
all 29096
+ 22395 0
= 20821 29098
ind 61
= 20825 1
+ 28866 0
= 1 29102
add0 22395
law 29104
refl 29098
law 29106
subst 29103 29098 22395 29105 29107
subst 11619 22395 29098 29108 28874
subst 29101 0 29098 29109 20829
mp 29099 29100 29110
* 168 6
= 29112 1
+ 451 168
= 29114 1
+ 60 6
+ 69 5
+ 29117 168
= 29118 1
+ 60 5
s 29120
+ 29117 17
s 29122
= 29123 1
+ 28895 1
s 29125
+ 28897 5
s 29127
= 29128 1
+ 28895 193
+ 28897 6
= 29131 28077
refl 29130
law 29133
subst 29132 28895 221 28905 29134
= 1 29131
addS 28895 1
law 29137
subst 29136 29130 29126 29138 29134
subst 29129 29130 29094 29135 29139
= 29123 193
+ 29117 1
+ 28910 5
= 29142 29143
+ 2960 1
+ 29018 5
= 29145 29146
all 29147
spec 29 59 7171
spec 29148 1 29149
spec 29144 5 29150
refl 29121
law 29152
subst 29141 29120 29125 29151 29153
subst 29124 29126 29094 29140 29154
addS 60 5
law 29156
subst 29119 29121 29094 29155 29157
= 29114 28081
subst 29159 58 60 7171 20952
subst 29115 29116 29094 29158 29160
mulS 6 1
law 29162
subst 29113 20950 29094 29161 29163
intro 29164
gen 29165
mp 29097 29111 29166
gen 29167
mp 63 29092 29168
intro 29169
* 51 193
= 29171 193
imp 56 29172
all 29173
* 51 0
= 29175 0
ind 56
mul0 51
law 29178
mp 29176 29177 29179
* 51 6
= 29181 1
+ 55 51
+ 357 51
= 29184 1
+ 55 0
s 29186
+ 357 0
s 29188
= 29189 1
s 55
= 358 193
refl 29191
law 29193
subst 29192 55 1 7171 29194
= 29189 193
add0 55
law 29197
refl 29187
law 29199
subst 29196 29186 55 29198 29200
subst 29190 29191 193 29195 29201
addS 55 0
law 29203
subst 29185 29187 193 29202 29204
mulS 51 1
law 29206
subst 29182 29183 193 29205 29207
intro 29208
gen 29209
mp 29174 29180 29210
mp 57 29170 29211
intro 29212
= 16543 1
+ 22395 1
+ 28866 5
= 29216 1
= 29216 13
refl 29215
law 29219
subst 29218 22395 0 28871 29220
subst 29217 2 1 28842 29221
mulS 1 0
law 29223
subst 29214 29215 1 29222 29224
gen 29225
mp 54 29213 29226
intro 29227
* 0 193
= 29229 0
imp 49 29230
all 29231
* 0 0
= 29233 0
ind 49
mul0 0
law 29236
mp 29234 29235 29237
* 0 6
= 29239 1
+ 48 0
+ 29064 0
= 29242 1
add0 48
law 29244
subst 29243 48 0 7171 29245
mulS 0 1
law 29247
subst 29240 29241 0 29246 29248
intro 29249
gen 29250
mp 29232 29238 29251
mp 50 29228 29252
intro 29253
= 113 25
imp 29255 10791
= 128 8
imp 29257 27555
all 29258
spec 40 17 7171
spec 29259 5 29260
spec 29256 1 29261
= 135 1
= 28129 1
spec 14 5 19144
subst 29264 13 8 29265 7171
subst 29263 42 8 29266 28165
mp 36 29262 29267
intro 29268
gen 29269
gen 29270
gen 29271
mp 47 29254 29272
intro 29273
+ 17 193
= 29275 27827
imp 29276 37
imp 38 29277
all 29278
= 19116 19148
imp 29280 104
ind 38
subst 28822 19148 1 19152 7171
subst 10481 19116 1 29283 28093
intro 29284
mp 29281 29282 29285
= 28125 9
inj 25 8
law 29288
+ 112 6
= 29290 1
subst 29291 27827 9 27848 7171
= 1 29290
addS 17 1
law 29294
refl 29275
law 29296
subst 29293 29275 28125 29295 29297
subst 28127 29275 9 29292 29298
mp 29287 29289 29299
mp 36 7171 29300
intro 29301
intro 29302
gen 29303
mp 29279 29286 29304
gen 29305
gen 29306
mp 41 29274 29307
intro 29308
+ 112 18
= 29310 1
+ 11517 5
= 29312 1
+ 16501 1
+ 17 112
+ 29315 1
= 29316 17244
spec 16450 17 16451
spec 29317 1 29318
= 29312 13
spec 14987 5 14988
refl 19
law 29322
subst 29320 18 16501 29321 29323
subst 29313 29314 31 29319 29324
= 1 29312
+ 11517 1
= 29327 17243
spec 17268 5 17269
spec 29328 1 29329
subst 29326 19 20 29330 29323
subst 29311 19 31 29325 29331
gen 29332
gen 29333
gen 29334
mp 35 29309 29335
intro 29336
+ 17 13
+ 135 17
= 1 29339
spec 17268 1 17269
spec 16449 5 29341
refl 26
law 29343
subst 29340 26 29338 29342 29344
= 29310 113
refl 20
law 29347
subst 29346 8 13 16759 29348
subst 29311 29338 26 29345 29349
subst 29313 20 26 29350 29330
gen 29351
gen 29352
gen 29353
mp 30 29337 29354
intro 29355
+ 18 193
+ 17 27827
= 29357 29358
imp 21 29359
all 29360
+ 8 0
+ 5 19148
= 29362 29363
ind 21
+ 18 0
= 29366 1
= 1 19116
refl 19148
law 29369
subst 29368 19148 1 19152 29370
refl 8
law 29372
subst 11508 1 19148 29371 29373
add0 8
law 29375
subst 29367 8 29363 29374 29376
mp 29364 29365 29377
+ 11517 6
= 29379 1
s 19
s 29312
= 29382 1
s 20
s 29310
= 29385 1
+ 17 9
+ 112 828
= 29388 113
refl 29387
law 29390
subst 29389 9 27827 27851 29391
= 1 29388
addS 17 8
law 29394
subst 29393 29387 29384 29395 29391
subst 29386 29387 29358 29392 29396
= 29382 193
refl 29381
law 29399
subst 29398 19 20 7171 29400
subst 29383 29384 29358 29397 29401
addS 18 1
law 29403
subst 29380 29381 29358 29402 29404
intro 29405
gen 29406
mp 29361 29378 29407
gen 29408
gen 29409
mp 24 29356 29410
intro 29411
= 27827 19086
imp 14 29413
all 29414
= 19148 2
ind 14
+ 0 5
= 1 29418
refl 2
law 29420
subst 29419 2 1 28842 29421
subst 28820 1 2 29422 19152
mp 29416 29417 29423
s 13
= 1 19089
spec 11 1 7171
spec 10 5 29427
subst 29426 19086 29425 29428 19164
= 828 193
refl 9
law 29431
subst 29430 8 13 7171 29432
subst 27844 29425 19086 29429 29433
subst 28089 9 19086 29434 27848
intro 29435
gen 29436
mp 29415 29424 29437
gen 29438
mp 16 29412 29439
intro 29440
+ 6 193
s 27827
= 29442 29443
imp 10 29444
all 29445
+ 193 0
= 29447 19149
ind 10
+ 6 0
= 29450 1
subst 28030 1 19148 29371 28052
add0 193
law 29453
subst 29451 193 19149 29452 29454
mp 29448 29449 29455
+ 168 6
= 29457 1
s 7
s 19092
= 29460 1
s 9
s 828
= 29463 193
refl 29462
law 29465
subst 29464 9 27827 27851 29466
= 29460 193
refl 29459
law 29469
subst 29468 7 9 7171 29470
subst 29461 29462 29443 29467 29471
addS 6 1
law 29473
subst 29458 29459 29443 29472 29474
intro 29475
gen 29476
mp 29446 29456 29477
gen 29478
mp 12 29441 29479
intro 29480
+ 0 193
= 29482 193
imp 3 29483
all 29484
+ 0 0
= 29486 0
ind 3
add0 0
law 29489
mp 29487 29488 29490
+ 0 6
= 29492 1
s 2
s 29418
= 29495 193
refl 29494
law 29497
subst 29496 2 1 7171 29498
addS 0 1
law 29500
subst 29493 29494 193 29499 29501
intro 29502
gen 29503
mp 29485 29491 29504
mp 4 29481 29505"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n4 + n5) = n2) → ((((((∀ n10 : Nat, (((n4 + n10) = n2) → False)) → False) → ((n4 + n5) = n2)) → ((((∀ n10 : Nat, (((n2 + n10) = n4) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = n4) → False)) → False) → (n6 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n2) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n6) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ (n4 + n12)) + n15) = n2) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((((((((∀ n20 : Nat, (((n4 + n20) = n2) → False)) → False) → ((n4 + n15) = n2)) → ((((∀ n20 : Nat, (((n2 + n20) = n4) → False)) → False) → (n15 = 0)) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n2) + n20) = n4) → False)) → False) → (n16 = 0)) → ((((∀ n20 : Nat, (((n4 + n20) = n2) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n4 + n20) = n2) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n2) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n2) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n2) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n4) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n4) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n4) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n16) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = n12) → False)) → False) → (n17 = 0)) → ((((∀ n20 : Nat, (((n12 + n20) = n15) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n12 + n20) = n15) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n15) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n12) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n12) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n12) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n17) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n12) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n12) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n12) * n21))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n4) * n1))) + n19)) → False)) → False) → False)) → False) → ((n14 = (((n16 * n17) * n18) * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n15 : Nat, ((((Nat.succ (n4 + n12)) + n15) = n2) → False)) → False) → False) → (n14 = 0)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = n12) → False)) → False) → (n15 = 0)) → ((((∀ n17 : Nat, (((n12 + n17) = n5) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n12 + n17) = n5) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n5) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n5) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n12) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n12) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n12) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n15) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n12) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * n3)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n12) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n12) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n14 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n8 = ((n6 * n7) * n9)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n4 + n5) = n2) → ((((∃ n10 : Nat, ((n4 + n10) = n2)) → ((n4 + n5) = n2)) ∧ ((∃ n10 : Nat, ((n2 + n10) = n4)) → (n5 = 0))) → ((((∃ n10 : Nat, (((Nat.succ n2) + n10) = n4)) → (n6 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n2)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n2) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n6) = n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((((∃ n15 : Nat, (((Nat.succ (n4 + n12)) + n15) = n2)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((((∃ n20 : Nat, ((n4 + n20) = n2)) → ((n4 + n15) = n2)) ∧ ((∃ n20 : Nat, ((n2 + n20) = n4)) → (n15 = 0))) ∧ ((((∃ n20 : Nat, (((Nat.succ n2) + n20) = n4)) → (n16 = 0)) ∧ ((∃ n20 : Nat, ((n4 + n20) = n2)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n4 + n20) = n2) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n2)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n2) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n2) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n4)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n4) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n4) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n16) = n21))))))))))) ∧ ((((∃ n20 : Nat, (((Nat.succ n15) + n20) = n12)) → (n17 = 0)) ∧ ((∃ n20 : Nat, ((n12 + n20) = n15)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n12 + n20) = n15) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n15)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n12)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n12) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n12) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n17) = n21))))))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n12)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ (n23 * n3)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + (n23 * n3))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n12) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n12) * n21))) + n18)))))))) ∧ (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n4) * n1))) + n19)))) ∧ (n14 = (((n16 * n17) * n18) * n19))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ (n4 + n12)) + n15) = n2)) → False) → (n14 = 0))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, ((((∃ n17 : Nat, (((Nat.succ n5) + n17) = n12)) → (n15 = 0)) ∧ ((∃ n17 : Nat, ((n12 + n17) = n5)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n12 + n17) = n5) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n5)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n5) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n5) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n12)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n12) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n12) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n15) = n18))))))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n12)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * n3)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n3))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n12) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n12) * n18))) + n16)))))))) ∧ (n14 = (n15 * n16)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) → (n8 = ((n6 * n7) * n9)))))))))))))))))) :=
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
