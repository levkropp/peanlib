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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n8
+ 10 2
v n11
= 11 12
imp 13 6
all 14
imp 15 6
v n7
v n3
+ 17 18
v n10
= 19 20
imp 16 21
+ 12 2
= 23 10
imp 24 6
all 25
imp 26 6
z
= 18 28
imp 27 29
imp 30 6
imp 22 31
imp 32 6
s 18
+ 34 2
s 10
v n12
* 36 37
s 38
= 35 39
imp 40 6
all 41
imp 42 6
v n13
* 2 39
+ 45 18
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
s 12
+ 54 2
= 55 10
imp 56 6
all 57
imp 58 6
v n1
= 60 28
imp 59 61
+ 12 18
v n14
= 63 64
s 28
s 66
+ 67 2
* 66 60
s 69
= 68 70
imp 71 6
all 72
imp 73 6
v n2
* 2 70
+ 76 66
= 75 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 74 82
imp 83 6
s 75
+ 85 2
v n19
= 86 87
imp 88 6
all 89
imp 90 6
s 60
+ 92 2
* 85 18
s 94
= 93 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 60
= 0 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
* 85 60
s 109
+ 110 2
s 85
* 112 18
s 113
= 111 114
imp 115 6
all 116
imp 117 6
* 2 114
+ 119 109
= 0 120
imp 121 6
all 122
imp 123 6
imp 124 6
imp 118 125
imp 126 6
imp 108 127
imp 91 128
all 129
all 130
s 4
+ 132 2
v n17
s 134
* 135 60
s 136
= 133 137
imp 138 6
all 139
imp 140 6
* 2 137
+ 142 4
= 75 143
imp 144 6
all 145
imp 146 6
imp 147 6
imp 141 148
imp 149 6
imp 150 6
imp 131 151
imp 152 6
imp 153 6
imp 84 154
imp 155 6
imp 156 6
all 157
imp 158 6
imp 159 6
all 160
imp 161 6
v n16
= 86 163
imp 164 6
all 165
imp 166 6
imp 167 128
all 168
all 169
s 64
* 171 60
s 172
= 3 173
imp 174 6
all 175
imp 176 6
* 2 173
+ 178 0
= 75 179
imp 180 6
all 181
imp 182 6
imp 183 6
imp 177 184
imp 185 6
imp 186 6
imp 170 187
imp 188 6
imp 189 6
imp 84 190
imp 191 6
imp 192 6
all 193
imp 194 6
imp 195 6
all 196
imp 197 6
= 86 10
imp 199 6
all 200
imp 201 6
imp 202 128
all 203
all 204
v n6
s 206
* 207 60
s 208
= 35 209
imp 210 6
all 211
imp 212 6
* 2 209
+ 214 18
= 75 215
imp 216 6
all 217
imp 218 6
imp 219 6
imp 213 220
imp 221 6
imp 222 6
imp 205 223
imp 224 6
imp 225 6
imp 84 226
imp 227 6
imp 228 6
all 229
imp 230 6
imp 231 6
all 232
imp 233 6
* 60 2
* 235 4
= 236 75
imp 237 6
imp 234 238
imp 239 6
imp 240 6
imp 198 241
imp 242 6
imp 243 6
imp 162 244
imp 245 6
imp 246 6
imp 65 247
imp 248 6
imp 249 6
all 250
imp 251 6
imp 252 6
all 253
imp 254 6
imp 255 6
all 256
imp 257 6
imp 258 6
all 259
imp 260 6
imp 16 261
imp 262 6
imp 62 263
imp 264 6
* 60 171
s 266
+ 267 2
= 268 114
imp 269 6
all 270
imp 271 6
+ 119 266
= 0 273
imp 274 6
all 275
imp 276 6
imp 277 6
imp 272 278
imp 279 6
imp 108 280
imp 202 281
all 282
all 283
imp 284 223
imp 285 6
imp 286 6
imp 84 287
imp 288 6
imp 289 6
all 290
imp 291 6
imp 292 6
all 293
imp 294 6
* 75 60
* 296 2
= 206 297
imp 298 6
imp 295 299
imp 300 6
imp 301 6
imp 265 302
imp 303 6
imp 304 6
imp 53 305
imp 306 6
imp 307 6
imp 33 308
imp 309 6
imp 310 6
all 311
imp 312 6
imp 313 6
all 314
imp 315 6
imp 316 6
all 317
imp 318 6
imp 319 6
all 320
imp 321 6
* 60 64
s 323
+ 324 2
= 325 114
imp 326 6
all 327
imp 328 6
+ 119 323
= 0 330
imp 331 6
all 332
imp 333 6
imp 334 6
imp 329 335
imp 336 6
imp 108 337
imp 202 338
all 339
all 340
imp 341 223
imp 342 6
imp 343 6
imp 84 344
imp 345 6
imp 346 6
all 347
imp 348 6
imp 349 6
all 350
imp 351 6
= 4 297
imp 353 6
imp 352 354
imp 355 6
imp 356 6
imp 265 357
imp 358 6
imp 359 6
imp 53 360
imp 361 6
imp 362 6
imp 33 363
imp 364 6
imp 365 6
all 366
imp 367 6
imp 368 6
all 369
imp 370 6
imp 371 6
all 372
imp 373 6
imp 374 6
all 375
imp 376 6
+ 66 2
= 378 70
imp 379 6
all 380
imp 381 6
+ 76 28
= 75 383
imp 384 6
all 385
imp 386 6
imp 387 6
imp 382 388
imp 389 6
v n9
s 391
* 392 60
s 393
= 35 394
imp 395 6
all 396
imp 397 6
* 2 394
+ 399 18
= 75 400
imp 401 6
all 402
imp 403 6
imp 404 6
imp 398 405
imp 406 6
= 93 20
imp 408 6
all 409
imp 410 6
* 34 0
s 412
= 86 413
imp 414 6
all 415
imp 416 6
* 2 413
+ 418 75
= 4 419
imp 420 6
all 421
imp 422 6
imp 423 6
imp 417 424
imp 425 6
+ 391 18
s 427
+ 428 2
= 429 37
imp 430 6
all 431
imp 432 6
+ 64 2
= 434 134
imp 435 6
all 436
imp 437 6
+ 44 0
= 439 163
imp 438 440
+ 134 2
= 442 64
imp 443 6
all 444
imp 445 6
= 0 28
imp 446 447
imp 448 6
imp 441 449
imp 450 6
+ 135 2
= 452 64
imp 453 6
all 454
imp 455 6
imp 456 29
+ 134 18
v n20
= 458 459
v n25
= 86 461
imp 462 6
all 463
imp 464 6
imp 465 128
all 466
all 467
v n23
s 469
* 470 60
s 471
= 133 472
imp 473 6
all 474
imp 475 6
* 2 472
+ 477 4
= 75 478
imp 479 6
all 480
imp 481 6
imp 482 6
imp 476 483
imp 484 6
imp 485 6
imp 468 486
imp 487 6
imp 488 6
imp 84 489
imp 490 6
imp 491 6
all 492
imp 493 6
imp 494 6
all 495
imp 496 6
v n22
= 86 498
imp 499 6
all 500
imp 501 6
imp 502 128
all 503
all 504
s 459
* 506 60
s 507
= 3 508
imp 509 6
all 510
imp 511 6
* 2 508
+ 513 0
= 75 514
imp 515 6
all 516
imp 517 6
imp 518 6
imp 512 519
imp 520 6
imp 521 6
imp 505 522
imp 523 6
imp 524 6
imp 84 525
imp 526 6
imp 527 6
all 528
imp 529 6
imp 530 6
all 531
imp 532 6
* 235 17
= 534 75
imp 535 6
imp 234 536
imp 537 6
imp 538 6
imp 533 539
imp 540 6
imp 541 6
imp 497 542
imp 543 6
imp 544 6
imp 460 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
imp 553 6
all 554
imp 555 6
imp 556 6
all 557
imp 558 6
imp 438 559
imp 560 6
imp 457 561
imp 562 6
= 133 10
imp 564 6
all 565
imp 566 6
= 75 28
imp 567 568
= 11 4
imp 570 6
all 571
imp 572 6
= 63 10
= 86 44
imp 575 6
all 576
imp 577 6
imp 578 128
all 579
all 580
* 54 60
s 582
= 133 583
imp 584 6
all 585
imp 586 6
* 2 583
+ 588 4
= 75 589
imp 590 6
all 591
imp 592 6
imp 593 6
imp 587 594
imp 595 6
imp 596 6
imp 581 597
imp 598 6
imp 599 6
imp 84 600
imp 601 6
imp 602 6
all 603
imp 604 6
imp 605 6
all 606
imp 607 6
* 235 206
= 609 75
imp 610 6
imp 234 611
imp 612 6
imp 613 6
imp 198 614
imp 615 6
imp 616 6
imp 608 617
imp 618 6
imp 619 6
imp 574 620
imp 621 6
imp 622 6
all 623
imp 624 6
imp 625 6
all 626
imp 627 6
imp 628 6
all 629
imp 630 6
imp 631 6
all 632
imp 633 6
imp 573 634
imp 635 6
imp 569 636
imp 637 6
= 86 37
imp 639 6
all 640
imp 641 6
* 60 459
s 643
+ 644 2
= 645 114
imp 646 6
all 647
imp 648 6
+ 119 643
= 0 650
imp 651 6
all 652
imp 653 6
imp 654 6
imp 649 655
imp 656 6
imp 108 657
imp 642 658
all 659
all 660
s 20
* 662 60
s 663
= 3 664
imp 665 6
all 666
imp 667 6
* 2 664
+ 669 0
= 75 670
imp 671 6
all 672
imp 673 6
imp 674 6
imp 668 675
imp 676 6
imp 677 6
imp 661 678
imp 679 6
imp 680 6
imp 84 681
imp 682 6
imp 683 6
all 684
imp 685 6
imp 686 6
all 687
imp 688 6
v n18
* 171 690
s 691
= 93 692
imp 693 6
all 694
imp 695 6
* 2 692
+ 697 60
= 87 698
imp 699 6
all 700
imp 701 6
imp 702 6
imp 696 703
imp 704 6
* 18 75
* 706 60
* 707 2
= 4 708
imp 709 6
imp 705 710
imp 711 6
imp 712 6
imp 689 713
imp 714 6
imp 715 6
imp 638 716
imp 717 6
imp 718 6
imp 563 719
imp 720 6
imp 721 6
imp 451 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 727 6
all 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
imp 736 6
all 737
imp 738 6
imp 433 739
imp 433 6
= 2 28
imp 741 742
imp 743 6
imp 740 744
imp 745 6
+ 75 60
s 747
+ 748 2
s 34
* 750 0
s 751
= 749 752
imp 753 6
all 754
imp 755 6
* 2 752
+ 757 747
= 4 758
imp 759 6
all 760
imp 761 6
imp 762 6
imp 756 763
imp 764 6
imp 765 6
imp 746 766
imp 767 6
imp 768 6
imp 426 769
imp 770 6
imp 771 6
all 772
imp 773 6
imp 774 6
all 775
imp 776 6
imp 411 777
all 778
imp 779 6
imp 407 780
imp 781 6
imp 782 6
imp 390 783
imp 784 6
imp 785 6
all 786
imp 787 6
imp 788 6
all 789
imp 790 6
+ 60 2
= 75 792
imp 791 793
imp 377 794
imp 322 795
imp 9 796
all 797
all 798
all 799
all 800
= 133 209
imp 802 6
all 803
imp 804 6
+ 214 4
= 75 806
imp 807 6
all 808
imp 809 6
imp 810 6
imp 805 811
imp 812 6
= 93 17
imp 814 6
all 815
imp 816 6
+ 17 2
v n15
= 818 819
imp 820 6
all 821
imp 822 6
+ 206 18
= 824 64
imp 823 825
+ 819 2
= 827 17
imp 828 6
all 829
imp 830 6
imp 831 29
imp 832 6
imp 826 833
imp 834 6
s 17
* 836 163
s 837
= 35 838
imp 839 6
all 840
imp 841 6
* 2 838
+ 843 18
= 134 844
imp 845 6
all 846
imp 847 6
imp 848 6
imp 842 849
imp 850 6
s 819
+ 852 2
= 853 17
imp 854 6
all 855
imp 856 6
imp 857 61
+ 20 18
= 859 690
= 86 469
imp 861 6
all 862
imp 863 6
imp 864 128
all 865
all 866
v n21
s 868
* 869 60
s 870
= 133 871
imp 872 6
all 873
imp 874 6
* 2 871
+ 876 4
= 75 877
imp 878 6
all 879
imp 880 6
imp 881 6
imp 875 882
imp 883 6
imp 884 6
imp 867 885
imp 886 6
imp 887 6
imp 84 888
imp 889 6
imp 890 6
all 891
imp 892 6
imp 893 6
all 894
imp 895 6
= 86 819
imp 897 6
all 898
imp 899 6
imp 900 128
all 901
all 902
s 44
* 904 60
s 905
= 3 906
imp 907 6
all 908
imp 909 6
* 2 906
+ 911 0
= 75 912
imp 913 6
all 914
imp 915 6
imp 916 6
imp 910 917
imp 918 6
imp 919 6
imp 903 920
imp 921 6
imp 922 6
imp 84 923
imp 924 6
imp 925 6
all 926
imp 927 6
imp 928 6
all 929
imp 930 6
imp 931 241
imp 932 6
imp 933 6
imp 896 934
imp 935 6
imp 936 6
imp 860 937
imp 938 6
imp 939 6
all 940
imp 941 6
imp 942 6
all 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 823 951
imp 952 6
imp 858 953
imp 954 6
s 690
* 60 956
s 957
+ 958 2
= 959 114
imp 960 6
all 961
imp 962 6
+ 119 957
= 0 964
imp 965 6
all 966
imp 967 6
imp 968 6
imp 963 969
imp 970 6
imp 108 971
imp 202 972
all 973
all 974
imp 975 223
imp 976 6
imp 977 6
imp 84 978
imp 979 6
imp 980 6
all 981
imp 982 6
imp 983 6
all 984
imp 985 6
= 0 297
imp 987 6
imp 986 988
imp 989 6
imp 990 6
imp 955 991
imp 992 6
imp 993 6
imp 851 994
imp 995 6
imp 996 6
imp 835 997
imp 998 6
imp 999 6
all 1000
imp 1001 6
imp 1002 6
all 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
imp 1011 766
imp 1012 6
imp 1013 6
imp 426 1014
imp 1015 6
imp 1016 6
all 1017
imp 1018 6
imp 1019 6
all 1020
imp 1021 6
imp 817 1022
all 1023
imp 1024 6
imp 813 1025
imp 1026 6
imp 1027 6
imp 390 1028
imp 1029 6
imp 1030 6
all 1031
imp 1032 6
imp 1033 6
all 1034
imp 1035 6
= 3 209
imp 1037 6
all 1038
imp 1039 6
+ 214 0
= 75 1041
imp 1042 6
all 1043
imp 1044 6
imp 1045 6
imp 1040 1046
imp 1047 6
* 60 690
s 1049
+ 1050 2
= 1051 114
imp 1052 6
all 1053
imp 1054 6
+ 119 1049
= 0 1056
imp 1057 6
all 1058
imp 1059 6
imp 1060 6
imp 1055 1061
imp 1062 6
imp 108 1063
imp 202 1064
all 1065
all 1066
imp 1067 223
imp 1068 6
imp 1069 6
imp 84 1070
imp 1071 6
imp 1072 6
all 1073
imp 1074 6
imp 1075 6
all 1076
imp 1077 6
imp 1078 988
imp 1079 6
imp 1080 6
imp 955 1081
imp 1082 6
imp 1083 6
imp 851 1084
imp 1085 6
imp 1086 6
imp 835 1087
imp 1088 6
imp 1089 6
all 1090
imp 1091 6
imp 1092 6
all 1093
imp 1094 6
imp 1095 6
all 1096
imp 1097 6
imp 1098 6
all 1099
imp 1100 6
imp 1101 766
imp 1102 6
imp 1103 6
imp 426 1104
imp 1105 6
imp 1106 6
all 1107
imp 1108 6
imp 1109 6
all 1110
imp 1111 6
imp 817 1112
all 1113
imp 1114 6
imp 1048 1115
imp 1116 6
imp 1117 6
imp 390 1118
imp 1119 6
imp 1120 6
all 1121
imp 1122 6
imp 1123 6
all 1124
imp 1125 6
= 35 906
imp 1127 6
all 1128
imp 1129 6
+ 911 18
= 75 1131
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
imp 1130 1136
imp 1137 6
= 93 64
imp 1139 6
all 1140
imp 1141 6
+ 10 18
s 1143
+ 1144 2
= 1145 163
imp 1146 6
all 1147
imp 1148 6
+ 44 2
= 1150 868
imp 1151 6
all 1152
imp 1153 6
+ 37 0
= 1155 459
imp 1154 1156
+ 868 2
= 1158 44
imp 1159 6
all 1160
imp 1161 6
imp 1162 447
imp 1163 6
imp 1157 1164
imp 1165 6
+ 869 2
= 1167 44
imp 1168 6
all 1169
imp 1170 6
imp 1171 29
+ 163 18
v n24
= 1173 1174
v n29
= 86 1176
imp 1177 6
all 1178
imp 1179 6
imp 1180 128
all 1181
all 1182
v n27
s 1184
* 1185 60
s 1186
= 133 1187
imp 1188 6
all 1189
imp 1190 6
* 2 1187
+ 1192 4
= 75 1193
imp 1194 6
all 1195
imp 1196 6
imp 1197 6
imp 1191 1198
imp 1199 6
imp 1200 6
imp 1183 1201
imp 1202 6
imp 1203 6
imp 84 1204
imp 1205 6
imp 1206 6
all 1207
imp 1208 6
imp 1209 6
all 1210
imp 1211 6
= 86 868
imp 1213 6
all 1214
imp 1215 6
imp 1216 128
all 1217
all 1218
s 87
* 1220 60
s 1221
= 3 1222
imp 1223 6
all 1224
imp 1225 6
* 2 1222
+ 1227 0
= 75 1228
imp 1229 6
all 1230
imp 1231 6
imp 1232 6
imp 1226 1233
imp 1234 6
imp 1235 6
imp 1219 1236
imp 1237 6
imp 1238 6
imp 84 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
imp 1244 6
all 1245
imp 1246 6
imp 1247 539
imp 1248 6
imp 1249 6
imp 1212 1250
imp 1251 6
imp 1252 6
imp 1175 1253
imp 1254 6
imp 1255 6
all 1256
imp 1257 6
imp 1258 6
all 1259
imp 1260 6
imp 1261 6
all 1262
imp 1263 6
imp 1264 6
all 1265
imp 1266 6
imp 1154 1267
imp 1268 6
imp 1172 1269
imp 1270 6
* 60 1174
s 1272
+ 1273 2
= 1274 114
imp 1275 6
all 1276
imp 1277 6
+ 119 1272
= 0 1279
imp 1280 6
all 1281
imp 1282 6
imp 1283 6
imp 1278 1284
imp 1285 6
imp 108 1286
imp 642 1287
all 1288
all 1289
imp 1290 678
imp 1291 6
imp 1292 6
imp 84 1293
imp 1294 6
imp 1295 6
all 1296
imp 1297 6
imp 1298 6
all 1299
imp 1300 6
* 904 498
s 1302
= 93 1303
imp 1304 6
all 1305
imp 1306 6
* 2 1303
+ 1308 60
= 469 1309
imp 1310 6
all 1311
imp 1312 6
imp 1313 6
imp 1307 1314
imp 1315 6
imp 1316 710
imp 1317 6
imp 1318 6
imp 1301 1319
imp 1320 6
imp 1321 6
imp 638 1322
imp 1323 6
imp 1324 6
imp 1271 1325
imp 1326 6
imp 1327 6
imp 1166 1328
imp 1329 6
imp 1330 6
all 1331
imp 1332 6
imp 1333 6
all 1334
imp 1335 6
imp 1336 6
all 1337
imp 1338 6
imp 1339 6
all 1340
imp 1341 6
imp 1342 6
all 1343
imp 1344 6
imp 1149 1345
imp 1149 6
imp 1347 742
imp 1348 6
imp 1346 1349
imp 1350 6
imp 1351 766
imp 1352 6
imp 1353 6
imp 426 1354
imp 1355 6
imp 1356 6
all 1357
imp 1358 6
imp 1359 6
all 1360
imp 1361 6
imp 1142 1362
all 1363
imp 1364 6
imp 1138 1365
imp 1366 6
imp 1367 6
imp 390 1368
imp 1369 6
imp 1370 6
all 1371
imp 1372 6
imp 1373 6
all 1374
imp 1375 6
imp 1376 766
imp 1377 6
imp 1378 6
imp 426 1379
imp 1380 6
imp 1381 6
all 1382
imp 1383 6
imp 1384 6
all 1385
imp 1386 6
imp 817 1387
all 1388
imp 1389 6
imp 222 1390
imp 1391 6
imp 1392 6
imp 390 1393
imp 1394 6
imp 1395 6
all 1396
imp 1397 6
imp 1398 6
all 1399
imp 1400 6
imp 1401 793
imp 1126 1402
imp 1036 1403
all 1404
all 1405
all 1406
imp 801 1407
all 1408
all 1409
all 1410
all 1411
all 1412
= 3 206
imp 1414 6
all 1415
imp 1416 6
= 11 20
imp 1418 6
all 1419
imp 1420 6
= 19 391
imp 1421 1422
+ 20 2
= 1424 10
imp 1425 6
all 1426
imp 1427 6
imp 1428 29
imp 1429 6
imp 1423 1430
imp 1431 6
* 36 12
s 1433
= 35 1434
imp 1435 6
all 1436
imp 1437 6
* 2 1434
+ 1439 18
= 37 1440
imp 1441 6
all 1442
imp 1443 6
imp 1444 6
imp 1438 1445
imp 1446 6
+ 662 2
= 1448 10
imp 1449 6
all 1450
imp 1451 6
imp 1452 61
= 63 44
= 86 690
imp 1455 6
all 1456
imp 1457 6
imp 1458 128
all 1459
all 1460
s 163
* 1462 60
s 1463
= 133 1464
imp 1465 6
all 1466
imp 1467 6
* 2 1464
+ 1469 4
= 75 1470
imp 1471 6
all 1472
imp 1473 6
imp 1474 6
imp 1468 1475
imp 1476 6
imp 1477 6
imp 1461 1478
imp 1479 6
imp 1480 6
imp 84 1481
imp 1482 6
imp 1483 6
all 1484
imp 1485 6
imp 1486 6
all 1487
imp 1488 6
imp 1489 244
imp 1490 6
imp 1491 6
imp 1454 1492
imp 1493 6
imp 1494 6
all 1495
imp 1496 6
imp 1497 6
all 1498
imp 1499 6
imp 1500 6
all 1501
imp 1502 6
imp 1503 6
all 1504
imp 1505 6
imp 1421 1506
imp 1507 6
imp 1453 1508
imp 1509 6
* 60 44
s 1511
+ 1512 2
= 1513 114
imp 1514 6
all 1515
imp 1516 6
+ 119 1511
= 0 1518
imp 1519 6
all 1520
imp 1521 6
imp 1522 6
imp 1517 1523
imp 1524 6
imp 108 1525
imp 202 1526
all 1527
all 1528
imp 1529 223
imp 1530 6
imp 1531 6
imp 84 1532
imp 1533 6
imp 1534 6
all 1535
imp 1536 6
imp 1537 6
all 1538
imp 1539 6
imp 1540 299
imp 1541 6
imp 1542 6
imp 1510 1543
imp 1544 6
imp 1545 6
imp 1447 1546
imp 1547 6
imp 1548 6
imp 1432 1549
imp 1550 6
imp 1551 6
all 1552
imp 1553 6
imp 1554 6
all 1555
imp 1556 6
imp 1557 6
all 1558
imp 1559 6
imp 1560 6
all 1561
imp 1562 6
* 60 904
s 1564
+ 1565 2
= 1566 114
imp 1567 6
all 1568
imp 1569 6
+ 119 1564
= 0 1571
imp 1572 6
all 1573
imp 1574 6
imp 1575 6
imp 1570 1576
imp 1577 6
imp 108 1578
imp 202 1579
all 1580
all 1581
imp 1582 223
imp 1583 6
imp 1584 6
imp 84 1585
imp 1586 6
imp 1587 6
all 1588
imp 1589 6
imp 1590 6
all 1591
imp 1592 6
imp 1593 354
imp 1594 6
imp 1595 6
imp 1510 1596
imp 1597 6
imp 1598 6
imp 1447 1599
imp 1600 6
imp 1601 6
imp 1432 1602
imp 1603 6
imp 1604 6
all 1605
imp 1606 6
imp 1607 6
all 1608
imp 1609 6
imp 1610 6
all 1611
imp 1612 6
imp 1613 6
all 1614
imp 1615 6
* 36 60
s 1617
= 35 1618
imp 1619 6
all 1620
imp 1621 6
* 2 1618
+ 1623 18
= 75 1624
imp 1625 6
all 1626
imp 1627 6
imp 1628 6
imp 1622 1629
imp 1630 6
= 93 391
imp 1632 6
all 1633
imp 1634 6
= 429 12
imp 1636 6
all 1637
imp 1638 6
= 434 163
imp 1640 6
all 1641
imp 1642 6
= 439 819
imp 1643 1644
+ 163 2
= 1646 64
imp 1647 6
all 1648
imp 1649 6
imp 1650 447
imp 1651 6
imp 1645 1652
imp 1653 6
+ 1462 2
= 1655 64
imp 1656 6
all 1657
imp 1658 6
imp 1659 29
= 458 87
= 86 1174
imp 1662 6
all 1663
imp 1664 6
imp 1665 128
all 1666
all 1667
s 498
* 1669 60
s 1670
= 133 1671
imp 1672 6
all 1673
imp 1674 6
* 2 1671
+ 1676 4
= 75 1677
imp 1678 6
all 1679
imp 1680 6
imp 1681 6
imp 1675 1682
imp 1683 6
imp 1684 6
imp 1668 1685
imp 1686 6
imp 1687 6
imp 84 1688
imp 1689 6
imp 1690 6
all 1691
imp 1692 6
imp 1693 6
all 1694
imp 1695 6
imp 1696 542
imp 1697 6
imp 1698 6
imp 1661 1699
imp 1700 6
imp 1701 6
all 1702
imp 1703 6
imp 1704 6
all 1705
imp 1706 6
imp 1707 6
all 1708
imp 1709 6
imp 1710 6
all 1711
imp 1712 6
imp 1643 1713
imp 1714 6
imp 1660 1715
imp 1716 6
* 60 87
s 1718
+ 1719 2
= 1720 114
imp 1721 6
all 1722
imp 1723 6
+ 119 1718
= 0 1725
imp 1726 6
all 1727
imp 1728 6
imp 1729 6
imp 1724 1730
imp 1731 6
imp 108 1732
imp 642 1733
all 1734
all 1735
imp 1736 678
imp 1737 6
imp 1738 6
imp 84 1739
imp 1740 6
imp 1741 6
all 1742
imp 1743 6
imp 1744 6
all 1745
imp 1746 6
* 171 134
s 1748
= 93 1749
imp 1750 6
all 1751
imp 1752 6
* 2 1749
+ 1754 60
= 690 1755
imp 1756 6
all 1757
imp 1758 6
imp 1759 6
imp 1753 1760
imp 1761 6
imp 1762 710
imp 1763 6
imp 1764 6
imp 1747 1765
imp 1766 6
imp 1767 6
imp 638 1768
imp 1769 6
imp 1770 6
imp 1717 1771
imp 1772 6
imp 1773 6
imp 1654 1774
imp 1775 6
imp 1776 6
all 1777
imp 1778 6
imp 1779 6
all 1780
imp 1781 6
imp 1782 6
all 1783
imp 1784 6
imp 1785 6
all 1786
imp 1787 6
imp 1788 6
all 1789
imp 1790 6
imp 1639 1791
imp 1639 6
imp 1793 742
imp 1794 6
imp 1792 1795
imp 1796 6
imp 1797 766
imp 1798 6
imp 1799 6
imp 426 1800
imp 1801 6
imp 1802 6
all 1803
imp 1804 6
imp 1805 6
all 1806
imp 1807 6
imp 1635 1808
all 1809
imp 1810 6
imp 1631 1811
imp 1812 6
imp 1813 6
imp 390 1814
imp 1815 6
imp 1816 6
all 1817
imp 1818 6
imp 1819 6
all 1820
imp 1821 6
+ 75 2
= 60 1823
imp 1822 1824
imp 1616 1825
imp 1563 1826
imp 1417 1827
all 1828
all 1829
all 1830
all 1831
all 1832
all 1833
all 1834
all 1835
* 836 60
s 1837
= 133 1838
imp 1839 6
all 1840
imp 1841 6
* 2 1838
+ 1843 4
= 75 1844
imp 1845 6
all 1846
imp 1847 6
imp 1848 6
imp 1842 1849
imp 1850 6
= 93 10
imp 1852 6
all 1853
imp 1854 6
= 818 64
imp 1856 6
all 1857
imp 1858 6
= 824 44
imp 1859 1860
= 434 17
imp 1862 6
all 1863
imp 1864 6
imp 1865 29
imp 1866 6
imp 1861 1867
imp 1868 6
* 836 819
s 1870
= 35 1871
imp 1872 6
all 1873
imp 1874 6
* 2 1871
+ 1876 18
= 163 1877
imp 1878 6
all 1879
imp 1880 6
imp 1881 6
imp 1875 1882
imp 1883 6
+ 171 2
= 1885 17
imp 1886 6
all 1887
imp 1888 6
imp 1889 61
= 859 134
= 133 508
imp 1892 6
all 1893
imp 1894 6
+ 513 4
= 75 1896
imp 1897 6
all 1898
imp 1899 6
imp 1900 6
imp 1895 1901
imp 1902 6
imp 1903 6
imp 505 1904
imp 1905 6
imp 1906 6
imp 84 1907
imp 1908 6
imp 1909 6
all 1910
imp 1911 6
imp 1912 6
all 1913
imp 1914 6
imp 1915 934
imp 1916 6
imp 1917 6
imp 1891 1918
imp 1919 6
imp 1920 6
all 1921
imp 1922 6
imp 1923 6
all 1924
imp 1925 6
imp 1926 6
all 1927
imp 1928 6
imp 1929 6
all 1930
imp 1931 6
imp 1859 1932
imp 1933 6
imp 1890 1934
imp 1935 6
* 60 134
s 1937
+ 1938 2
= 1939 114
imp 1940 6
all 1941
imp 1942 6
+ 119 1937
= 0 1944
imp 1945 6
all 1946
imp 1947 6
imp 1948 6
imp 1943 1949
imp 1950 6
imp 108 1951
imp 202 1952
all 1953
all 1954
imp 1955 223
imp 1956 6
imp 1957 6
imp 84 1958
imp 1959 6
imp 1960 6
all 1961
imp 1962 6
imp 1963 6
all 1964
imp 1965 6
imp 1966 988
imp 1967 6
imp 1968 6
imp 1936 1969
imp 1970 6
imp 1971 6
imp 1884 1972
imp 1973 6
imp 1974 6
imp 1869 1975
imp 1976 6
imp 1977 6
all 1978
imp 1979 6
imp 1980 6
all 1981
imp 1982 6
imp 1983 6
all 1984
imp 1985 6
imp 1986 6
all 1987
imp 1988 6
imp 1989 766
imp 1990 6
imp 1991 6
imp 426 1992
imp 1993 6
imp 1994 6
all 1995
imp 1996 6
imp 1997 6
all 1998
imp 1999 6
imp 1855 2000
all 2001
imp 2002 6
imp 1851 2003
imp 2004 6
imp 2005 6
imp 390 2006
imp 2007 6
imp 2008 6
all 2009
imp 2010 6
imp 2011 6
all 2012
imp 2013 6
= 3 1838
imp 2015 6
all 2016
imp 2017 6
+ 1843 0
= 75 2019
imp 2020 6
all 2021
imp 2022 6
imp 2023 6
imp 2018 2024
imp 2025 6
* 60 135
s 2027
+ 2028 2
= 2029 114
imp 2030 6
all 2031
imp 2032 6
+ 119 2027
= 0 2034
imp 2035 6
all 2036
imp 2037 6
imp 2038 6
imp 2033 2039
imp 2040 6
imp 108 2041
imp 202 2042
all 2043
all 2044
imp 2045 223
imp 2046 6
imp 2047 6
imp 84 2048
imp 2049 6
imp 2050 6
all 2051
imp 2052 6
imp 2053 6
all 2054
imp 2055 6
imp 2056 988
imp 2057 6
imp 2058 6
imp 1936 2059
imp 2060 6
imp 2061 6
imp 1884 2062
imp 2063 6
imp 2064 6
imp 1869 2065
imp 2066 6
imp 2067 6
all 2068
imp 2069 6
imp 2070 6
all 2071
imp 2072 6
imp 2073 6
all 2074
imp 2075 6
imp 2076 6
all 2077
imp 2078 6
imp 2079 766
imp 2080 6
imp 2081 6
imp 426 2082
imp 2083 6
imp 2084 6
all 2085
imp 2086 6
imp 2087 6
all 2088
imp 2089 6
imp 1855 2090
all 2091
imp 2092 6
imp 2026 2093
imp 2094 6
imp 2095 6
imp 390 2096
imp 2097 6
imp 2098 6
all 2099
imp 2100 6
imp 2101 6
all 2102
imp 2103 6
= 35 1838
imp 2105 6
all 2106
imp 2107 6
+ 1843 18
= 75 2109
imp 2110 6
all 2111
imp 2112 6
imp 2113 6
imp 2108 2114
imp 2115 6
s 37
* 2117 60
s 2118
= 35 2119
imp 2120 6
all 2121
imp 2122 6
* 2 2119
+ 2124 18
= 75 2125
imp 2126 6
all 2127
imp 2128 6
imp 2129 6
imp 2123 2130
imp 2131 6
= 93 44
imp 2133 6
all 2134
imp 2135 6
= 1145 819
imp 2137 6
all 2138
imp 2139 6
= 1150 459
imp 2141 6
all 2142
imp 2143 6
= 1155 87
imp 2144 2145
+ 459 2
= 2147 44
imp 2148 6
all 2149
imp 2150 6
imp 2151 447
imp 2152 6
imp 2146 2153
imp 2154 6
+ 506 2
= 2156 44
imp 2157 6
all 2158
imp 2159 6
imp 2160 29
= 1173 469
v n28
= 86 2163
imp 2164 6
all 2165
imp 2166 6
imp 2167 128
all 2168
all 2169
v n26
s 2171
* 2172 60
s 2173
= 133 2174
imp 2175 6
all 2176
imp 2177 6
* 2 2174
+ 2179 4
= 75 2180
imp 2181 6
all 2182
imp 2183 6
imp 2184 6
imp 2178 2185
imp 2186 6
imp 2187 6
imp 2170 2188
imp 2189 6
imp 2190 6
imp 84 2191
imp 2192 6
imp 2193 6
all 2194
imp 2195 6
imp 2196 6
all 2197
imp 2198 6
imp 2199 1250
imp 2200 6
imp 2201 6
imp 2162 2202
imp 2203 6
imp 2204 6
all 2205
imp 2206 6
imp 2207 6
all 2208
imp 2209 6
imp 2210 6
all 2211
imp 2212 6
imp 2213 6
all 2214
imp 2215 6
imp 2144 2216
imp 2217 6
imp 2161 2218
imp 2219 6
* 60 469
s 2221
+ 2222 2
= 2223 114
imp 2224 6
all 2225
imp 2226 6
+ 119 2221
= 0 2228
imp 2229 6
all 2230
imp 2231 6
imp 2232 6
imp 2227 2233
imp 2234 6
imp 108 2235
imp 642 2236
all 2237
all 2238
imp 2239 678
imp 2240 6
imp 2241 6
imp 84 2242
imp 2243 6
imp 2244 6
all 2245
imp 2246 6
imp 2247 6
all 2248
imp 2249 6
* 904 868
s 2251
= 93 2252
imp 2253 6
all 2254
imp 2255 6
* 2 2252
+ 2257 60
= 498 2258
imp 2259 6
all 2260
imp 2261 6
imp 2262 6
imp 2256 2263
imp 2264 6
imp 2265 710
imp 2266 6
imp 2267 6
imp 2250 2268
imp 2269 6
imp 2270 6
imp 638 2271
imp 2272 6
imp 2273 6
imp 2220 2274
imp 2275 6
imp 2276 6
imp 2155 2277
imp 2278 6
imp 2279 6
all 2280
imp 2281 6
imp 2282 6
all 2283
imp 2284 6
imp 2285 6
all 2286
imp 2287 6
imp 2288 6
all 2289
imp 2290 6
imp 2291 6
all 2292
imp 2293 6
imp 2140 2294
imp 2140 6
imp 2296 742
imp 2297 6
imp 2295 2298
imp 2299 6
imp 2300 766
imp 2301 6
imp 2302 6
imp 426 2303
imp 2304 6
imp 2305 6
all 2306
imp 2307 6
imp 2308 6
all 2309
imp 2310 6
imp 2136 2311
all 2312
imp 2313 6
imp 2132 2314
imp 2315 6
imp 2316 6
imp 390 2317
imp 2318 6
imp 2319 6
all 2320
imp 2321 6
imp 2322 6
all 2323
imp 2324 6
imp 2325 766
imp 2326 6
imp 2327 6
imp 426 2328
imp 2329 6
imp 2330 6
all 2331
imp 2332 6
imp 2333 6
all 2334
imp 2335 6
imp 1855 2336
all 2337
imp 2338 6
imp 2116 2339
imp 2340 6
imp 2341 6
imp 390 2342
imp 2343 6
imp 2344 6
all 2345
imp 2346 6
imp 2347 6
all 2348
imp 2349 6
imp 2350 1824
imp 2104 2351
imp 2014 2352
all 2353
all 2354
all 2355
all 2356
all 2357
all 2358
all 2359
imp 1836 2360
imp 1413 2361"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n8
+ 10 2
v n11
= 11 12
imp 13 6
all 14
imp 15 6
v n7
v n3
+ 17 18
v n10
= 19 20
imp 16 21
+ 12 2
= 23 10
imp 24 6
all 25
imp 26 6
z
= 18 28
imp 27 29
imp 30 6
imp 22 31
imp 32 6
s 18
+ 34 2
s 10
v n12
* 36 37
s 38
= 35 39
imp 40 6
all 41
imp 42 6
v n13
* 2 39
+ 45 18
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
s 12
+ 54 2
= 55 10
imp 56 6
all 57
imp 58 6
v n1
= 60 28
imp 59 61
+ 12 18
v n14
= 63 64
s 28
s 66
+ 67 2
* 66 60
s 69
= 68 70
imp 71 6
all 72
imp 73 6
v n2
* 2 70
+ 76 66
= 75 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 74 82
imp 83 6
s 75
+ 85 2
v n19
= 86 87
imp 88 6
all 89
imp 90 6
s 60
+ 92 2
* 85 18
s 94
= 93 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 60
= 0 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
* 85 60
s 109
+ 110 2
s 85
* 112 18
s 113
= 111 114
imp 115 6
all 116
imp 117 6
* 2 114
+ 119 109
= 0 120
imp 121 6
all 122
imp 123 6
imp 124 6
imp 118 125
imp 126 6
imp 108 127
imp 91 128
all 129
all 130
s 4
+ 132 2
v n17
s 134
* 135 60
s 136
= 133 137
imp 138 6
all 139
imp 140 6
* 2 137
+ 142 4
= 75 143
imp 144 6
all 145
imp 146 6
imp 147 6
imp 141 148
imp 149 6
imp 150 6
imp 131 151
imp 152 6
imp 153 6
imp 84 154
imp 155 6
imp 156 6
all 157
imp 158 6
imp 159 6
all 160
imp 161 6
v n16
= 86 163
imp 164 6
all 165
imp 166 6
imp 167 128
all 168
all 169
s 64
* 171 60
s 172
= 3 173
imp 174 6
all 175
imp 176 6
* 2 173
+ 178 0
= 75 179
imp 180 6
all 181
imp 182 6
imp 183 6
imp 177 184
imp 185 6
imp 186 6
imp 170 187
imp 188 6
imp 189 6
imp 84 190
imp 191 6
imp 192 6
all 193
imp 194 6
imp 195 6
all 196
imp 197 6
= 86 10
imp 199 6
all 200
imp 201 6
imp 202 128
all 203
all 204
v n6
s 206
* 207 60
s 208
= 35 209
imp 210 6
all 211
imp 212 6
* 2 209
+ 214 18
= 75 215
imp 216 6
all 217
imp 218 6
imp 219 6
imp 213 220
imp 221 6
imp 222 6
imp 205 223
imp 224 6
imp 225 6
imp 84 226
imp 227 6
imp 228 6
all 229
imp 230 6
imp 231 6
all 232
imp 233 6
* 60 2
* 235 4
= 236 75
imp 237 6
imp 234 238
imp 239 6
imp 240 6
imp 198 241
imp 242 6
imp 243 6
imp 162 244
imp 245 6
imp 246 6
imp 65 247
imp 248 6
imp 249 6
all 250
imp 251 6
imp 252 6
all 253
imp 254 6
imp 255 6
all 256
imp 257 6
imp 258 6
all 259
imp 260 6
imp 16 261
imp 262 6
imp 62 263
imp 264 6
* 60 171
s 266
+ 267 2
= 268 114
imp 269 6
all 270
imp 271 6
+ 119 266
= 0 273
imp 274 6
all 275
imp 276 6
imp 277 6
imp 272 278
imp 279 6
imp 108 280
imp 202 281
all 282
all 283
imp 284 223
imp 285 6
imp 286 6
imp 84 287
imp 288 6
imp 289 6
all 290
imp 291 6
imp 292 6
all 293
imp 294 6
* 75 60
* 296 2
= 206 297
imp 298 6
imp 295 299
imp 300 6
imp 301 6
imp 265 302
imp 303 6
imp 304 6
imp 53 305
imp 306 6
imp 307 6
imp 33 308
imp 309 6
imp 310 6
all 311
imp 312 6
imp 313 6
all 314
imp 315 6
imp 316 6
all 317
imp 318 6
imp 319 6
all 320
imp 321 6
* 60 64
s 323
+ 324 2
= 325 114
imp 326 6
all 327
imp 328 6
+ 119 323
= 0 330
imp 331 6
all 332
imp 333 6
imp 334 6
imp 329 335
imp 336 6
imp 108 337
imp 202 338
all 339
all 340
imp 341 223
imp 342 6
imp 343 6
imp 84 344
imp 345 6
imp 346 6
all 347
imp 348 6
imp 349 6
all 350
imp 351 6
= 4 297
imp 353 6
imp 352 354
imp 355 6
imp 356 6
imp 265 357
imp 358 6
imp 359 6
imp 53 360
imp 361 6
imp 362 6
imp 33 363
imp 364 6
imp 365 6
all 366
imp 367 6
imp 368 6
all 369
imp 370 6
imp 371 6
all 372
imp 373 6
imp 374 6
all 375
imp 376 6
+ 66 2
= 378 70
imp 379 6
all 380
imp 381 6
+ 76 28
= 75 383
imp 384 6
all 385
imp 386 6
imp 387 6
imp 382 388
imp 389 6
v n9
s 391
* 392 60
s 393
= 35 394
imp 395 6
all 396
imp 397 6
* 2 394
+ 399 18
= 75 400
imp 401 6
all 402
imp 403 6
imp 404 6
imp 398 405
imp 406 6
= 93 20
imp 408 6
all 409
imp 410 6
* 34 0
s 412
= 86 413
imp 414 6
all 415
imp 416 6
* 2 413
+ 418 75
= 4 419
imp 420 6
all 421
imp 422 6
imp 423 6
imp 417 424
imp 425 6
+ 391 18
s 427
+ 428 2
= 429 37
imp 430 6
all 431
imp 432 6
+ 64 2
= 434 134
imp 435 6
all 436
imp 437 6
+ 44 0
= 439 163
imp 438 440
+ 134 2
= 442 64
imp 443 6
all 444
imp 445 6
= 0 28
imp 446 447
imp 448 6
imp 441 449
imp 450 6
+ 135 2
= 452 64
imp 453 6
all 454
imp 455 6
imp 456 29
+ 134 18
v n20
= 458 459
v n25
= 86 461
imp 462 6
all 463
imp 464 6
imp 465 128
all 466
all 467
v n23
s 469
* 470 60
s 471
= 133 472
imp 473 6
all 474
imp 475 6
* 2 472
+ 477 4
= 75 478
imp 479 6
all 480
imp 481 6
imp 482 6
imp 476 483
imp 484 6
imp 485 6
imp 468 486
imp 487 6
imp 488 6
imp 84 489
imp 490 6
imp 491 6
all 492
imp 493 6
imp 494 6
all 495
imp 496 6
v n22
= 86 498
imp 499 6
all 500
imp 501 6
imp 502 128
all 503
all 504
s 459
* 506 60
s 507
= 3 508
imp 509 6
all 510
imp 511 6
* 2 508
+ 513 0
= 75 514
imp 515 6
all 516
imp 517 6
imp 518 6
imp 512 519
imp 520 6
imp 521 6
imp 505 522
imp 523 6
imp 524 6
imp 84 525
imp 526 6
imp 527 6
all 528
imp 529 6
imp 530 6
all 531
imp 532 6
* 235 17
= 534 75
imp 535 6
imp 234 536
imp 537 6
imp 538 6
imp 533 539
imp 540 6
imp 541 6
imp 497 542
imp 543 6
imp 544 6
imp 460 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
imp 553 6
all 554
imp 555 6
imp 556 6
all 557
imp 558 6
imp 438 559
imp 560 6
imp 457 561
imp 562 6
= 133 10
imp 564 6
all 565
imp 566 6
= 75 28
imp 567 568
= 11 4
imp 570 6
all 571
imp 572 6
= 63 10
= 86 44
imp 575 6
all 576
imp 577 6
imp 578 128
all 579
all 580
* 54 60
s 582
= 133 583
imp 584 6
all 585
imp 586 6
* 2 583
+ 588 4
= 75 589
imp 590 6
all 591
imp 592 6
imp 593 6
imp 587 594
imp 595 6
imp 596 6
imp 581 597
imp 598 6
imp 599 6
imp 84 600
imp 601 6
imp 602 6
all 603
imp 604 6
imp 605 6
all 606
imp 607 6
* 235 206
= 609 75
imp 610 6
imp 234 611
imp 612 6
imp 613 6
imp 198 614
imp 615 6
imp 616 6
imp 608 617
imp 618 6
imp 619 6
imp 574 620
imp 621 6
imp 622 6
all 623
imp 624 6
imp 625 6
all 626
imp 627 6
imp 628 6
all 629
imp 630 6
imp 631 6
all 632
imp 633 6
imp 573 634
imp 635 6
imp 569 636
imp 637 6
= 86 37
imp 639 6
all 640
imp 641 6
* 60 459
s 643
+ 644 2
= 645 114
imp 646 6
all 647
imp 648 6
+ 119 643
= 0 650
imp 651 6
all 652
imp 653 6
imp 654 6
imp 649 655
imp 656 6
imp 108 657
imp 642 658
all 659
all 660
s 20
* 662 60
s 663
= 3 664
imp 665 6
all 666
imp 667 6
* 2 664
+ 669 0
= 75 670
imp 671 6
all 672
imp 673 6
imp 674 6
imp 668 675
imp 676 6
imp 677 6
imp 661 678
imp 679 6
imp 680 6
imp 84 681
imp 682 6
imp 683 6
all 684
imp 685 6
imp 686 6
all 687
imp 688 6
v n18
* 171 690
s 691
= 93 692
imp 693 6
all 694
imp 695 6
* 2 692
+ 697 60
= 87 698
imp 699 6
all 700
imp 701 6
imp 702 6
imp 696 703
imp 704 6
* 18 75
* 706 60
* 707 2
= 4 708
imp 709 6
imp 705 710
imp 711 6
imp 712 6
imp 689 713
imp 714 6
imp 715 6
imp 638 716
imp 717 6
imp 718 6
imp 563 719
imp 720 6
imp 721 6
imp 451 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 727 6
all 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
imp 736 6
all 737
imp 738 6
imp 433 739
imp 433 6
= 2 28
imp 741 742
imp 743 6
imp 740 744
imp 745 6
+ 75 60
s 747
+ 748 2
s 34
* 750 0
s 751
= 749 752
imp 753 6
all 754
imp 755 6
* 2 752
+ 757 747
= 4 758
imp 759 6
all 760
imp 761 6
imp 762 6
imp 756 763
imp 764 6
imp 765 6
imp 746 766
imp 767 6
imp 768 6
imp 426 769
imp 770 6
imp 771 6
all 772
imp 773 6
imp 774 6
all 775
imp 776 6
imp 411 777
all 778
imp 779 6
imp 407 780
imp 781 6
imp 782 6
imp 390 783
imp 784 6
imp 785 6
all 786
imp 787 6
imp 788 6
all 789
imp 790 6
+ 60 2
= 75 792
imp 791 793
imp 377 794
imp 322 795
imp 9 796
all 797
all 798
all 799
all 800
= 133 209
imp 802 6
all 803
imp 804 6
+ 214 4
= 75 806
imp 807 6
all 808
imp 809 6
imp 810 6
imp 805 811
imp 812 6
= 93 17
imp 814 6
all 815
imp 816 6
+ 17 2
v n15
= 818 819
imp 820 6
all 821
imp 822 6
+ 206 18
= 824 64
imp 823 825
+ 819 2
= 827 17
imp 828 6
all 829
imp 830 6
imp 831 29
imp 832 6
imp 826 833
imp 834 6
s 17
* 836 163
s 837
= 35 838
imp 839 6
all 840
imp 841 6
* 2 838
+ 843 18
= 134 844
imp 845 6
all 846
imp 847 6
imp 848 6
imp 842 849
imp 850 6
s 819
+ 852 2
= 853 17
imp 854 6
all 855
imp 856 6
imp 857 61
+ 20 18
= 859 690
= 86 469
imp 861 6
all 862
imp 863 6
imp 864 128
all 865
all 866
v n21
s 868
* 869 60
s 870
= 133 871
imp 872 6
all 873
imp 874 6
* 2 871
+ 876 4
= 75 877
imp 878 6
all 879
imp 880 6
imp 881 6
imp 875 882
imp 883 6
imp 884 6
imp 867 885
imp 886 6
imp 887 6
imp 84 888
imp 889 6
imp 890 6
all 891
imp 892 6
imp 893 6
all 894
imp 895 6
= 86 819
imp 897 6
all 898
imp 899 6
imp 900 128
all 901
all 902
s 44
* 904 60
s 905
= 3 906
imp 907 6
all 908
imp 909 6
* 2 906
+ 911 0
= 75 912
imp 913 6
all 914
imp 915 6
imp 916 6
imp 910 917
imp 918 6
imp 919 6
imp 903 920
imp 921 6
imp 922 6
imp 84 923
imp 924 6
imp 925 6
all 926
imp 927 6
imp 928 6
all 929
imp 930 6
imp 931 241
imp 932 6
imp 933 6
imp 896 934
imp 935 6
imp 936 6
imp 860 937
imp 938 6
imp 939 6
all 940
imp 941 6
imp 942 6
all 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 823 951
imp 952 6
imp 858 953
imp 954 6
s 690
* 60 956
s 957
+ 958 2
= 959 114
imp 960 6
all 961
imp 962 6
+ 119 957
= 0 964
imp 965 6
all 966
imp 967 6
imp 968 6
imp 963 969
imp 970 6
imp 108 971
imp 202 972
all 973
all 974
imp 975 223
imp 976 6
imp 977 6
imp 84 978
imp 979 6
imp 980 6
all 981
imp 982 6
imp 983 6
all 984
imp 985 6
= 0 297
imp 987 6
imp 986 988
imp 989 6
imp 990 6
imp 955 991
imp 992 6
imp 993 6
imp 851 994
imp 995 6
imp 996 6
imp 835 997
imp 998 6
imp 999 6
all 1000
imp 1001 6
imp 1002 6
all 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
imp 1011 766
imp 1012 6
imp 1013 6
imp 426 1014
imp 1015 6
imp 1016 6
all 1017
imp 1018 6
imp 1019 6
all 1020
imp 1021 6
imp 817 1022
all 1023
imp 1024 6
imp 813 1025
imp 1026 6
imp 1027 6
imp 390 1028
imp 1029 6
imp 1030 6
all 1031
imp 1032 6
imp 1033 6
all 1034
imp 1035 6
= 3 209
imp 1037 6
all 1038
imp 1039 6
+ 214 0
= 75 1041
imp 1042 6
all 1043
imp 1044 6
imp 1045 6
imp 1040 1046
imp 1047 6
* 60 690
s 1049
+ 1050 2
= 1051 114
imp 1052 6
all 1053
imp 1054 6
+ 119 1049
= 0 1056
imp 1057 6
all 1058
imp 1059 6
imp 1060 6
imp 1055 1061
imp 1062 6
imp 108 1063
imp 202 1064
all 1065
all 1066
imp 1067 223
imp 1068 6
imp 1069 6
imp 84 1070
imp 1071 6
imp 1072 6
all 1073
imp 1074 6
imp 1075 6
all 1076
imp 1077 6
imp 1078 988
imp 1079 6
imp 1080 6
imp 955 1081
imp 1082 6
imp 1083 6
imp 851 1084
imp 1085 6
imp 1086 6
imp 835 1087
imp 1088 6
imp 1089 6
all 1090
imp 1091 6
imp 1092 6
all 1093
imp 1094 6
imp 1095 6
all 1096
imp 1097 6
imp 1098 6
all 1099
imp 1100 6
imp 1101 766
imp 1102 6
imp 1103 6
imp 426 1104
imp 1105 6
imp 1106 6
all 1107
imp 1108 6
imp 1109 6
all 1110
imp 1111 6
imp 817 1112
all 1113
imp 1114 6
imp 1048 1115
imp 1116 6
imp 1117 6
imp 390 1118
imp 1119 6
imp 1120 6
all 1121
imp 1122 6
imp 1123 6
all 1124
imp 1125 6
= 35 906
imp 1127 6
all 1128
imp 1129 6
+ 911 18
= 75 1131
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
imp 1130 1136
imp 1137 6
= 93 64
imp 1139 6
all 1140
imp 1141 6
+ 10 18
s 1143
+ 1144 2
= 1145 163
imp 1146 6
all 1147
imp 1148 6
+ 44 2
= 1150 868
imp 1151 6
all 1152
imp 1153 6
+ 37 0
= 1155 459
imp 1154 1156
+ 868 2
= 1158 44
imp 1159 6
all 1160
imp 1161 6
imp 1162 447
imp 1163 6
imp 1157 1164
imp 1165 6
+ 869 2
= 1167 44
imp 1168 6
all 1169
imp 1170 6
imp 1171 29
+ 163 18
v n24
= 1173 1174
v n29
= 86 1176
imp 1177 6
all 1178
imp 1179 6
imp 1180 128
all 1181
all 1182
v n27
s 1184
* 1185 60
s 1186
= 133 1187
imp 1188 6
all 1189
imp 1190 6
* 2 1187
+ 1192 4
= 75 1193
imp 1194 6
all 1195
imp 1196 6
imp 1197 6
imp 1191 1198
imp 1199 6
imp 1200 6
imp 1183 1201
imp 1202 6
imp 1203 6
imp 84 1204
imp 1205 6
imp 1206 6
all 1207
imp 1208 6
imp 1209 6
all 1210
imp 1211 6
= 86 868
imp 1213 6
all 1214
imp 1215 6
imp 1216 128
all 1217
all 1218
s 87
* 1220 60
s 1221
= 3 1222
imp 1223 6
all 1224
imp 1225 6
* 2 1222
+ 1227 0
= 75 1228
imp 1229 6
all 1230
imp 1231 6
imp 1232 6
imp 1226 1233
imp 1234 6
imp 1235 6
imp 1219 1236
imp 1237 6
imp 1238 6
imp 84 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
imp 1244 6
all 1245
imp 1246 6
imp 1247 539
imp 1248 6
imp 1249 6
imp 1212 1250
imp 1251 6
imp 1252 6
imp 1175 1253
imp 1254 6
imp 1255 6
all 1256
imp 1257 6
imp 1258 6
all 1259
imp 1260 6
imp 1261 6
all 1262
imp 1263 6
imp 1264 6
all 1265
imp 1266 6
imp 1154 1267
imp 1268 6
imp 1172 1269
imp 1270 6
* 60 1174
s 1272
+ 1273 2
= 1274 114
imp 1275 6
all 1276
imp 1277 6
+ 119 1272
= 0 1279
imp 1280 6
all 1281
imp 1282 6
imp 1283 6
imp 1278 1284
imp 1285 6
imp 108 1286
imp 642 1287
all 1288
all 1289
imp 1290 678
imp 1291 6
imp 1292 6
imp 84 1293
imp 1294 6
imp 1295 6
all 1296
imp 1297 6
imp 1298 6
all 1299
imp 1300 6
* 904 498
s 1302
= 93 1303
imp 1304 6
all 1305
imp 1306 6
* 2 1303
+ 1308 60
= 469 1309
imp 1310 6
all 1311
imp 1312 6
imp 1313 6
imp 1307 1314
imp 1315 6
imp 1316 710
imp 1317 6
imp 1318 6
imp 1301 1319
imp 1320 6
imp 1321 6
imp 638 1322
imp 1323 6
imp 1324 6
imp 1271 1325
imp 1326 6
imp 1327 6
imp 1166 1328
imp 1329 6
imp 1330 6
all 1331
imp 1332 6
imp 1333 6
all 1334
imp 1335 6
imp 1336 6
all 1337
imp 1338 6
imp 1339 6
all 1340
imp 1341 6
imp 1342 6
all 1343
imp 1344 6
imp 1149 1345
imp 1149 6
imp 1347 742
imp 1348 6
imp 1346 1349
imp 1350 6
imp 1351 766
imp 1352 6
imp 1353 6
imp 426 1354
imp 1355 6
imp 1356 6
all 1357
imp 1358 6
imp 1359 6
all 1360
imp 1361 6
imp 1142 1362
all 1363
imp 1364 6
imp 1138 1365
imp 1366 6
imp 1367 6
imp 390 1368
imp 1369 6
imp 1370 6
all 1371
imp 1372 6
imp 1373 6
all 1374
imp 1375 6
imp 1376 766
imp 1377 6
imp 1378 6
imp 426 1379
imp 1380 6
imp 1381 6
all 1382
imp 1383 6
imp 1384 6
all 1385
imp 1386 6
imp 817 1387
all 1388
imp 1389 6
imp 222 1390
imp 1391 6
imp 1392 6
imp 390 1393
imp 1394 6
imp 1395 6
all 1396
imp 1397 6
imp 1398 6
all 1399
imp 1400 6
imp 1401 793
imp 1126 1402
imp 1036 1403
all 1404
all 1405
all 1406
imp 801 1407
all 1408
all 1409
all 1410
all 1411
all 1412
imp 1413 1413
= 3 206
imp 1415 6
all 1416
imp 1417 6
= 11 20
imp 1419 6
all 1420
imp 1421 6
= 19 391
imp 1422 1423
+ 20 2
= 1425 10
imp 1426 6
all 1427
imp 1428 6
imp 1429 29
imp 1430 6
imp 1424 1431
imp 1432 6
* 36 12
s 1434
= 35 1435
imp 1436 6
all 1437
imp 1438 6
* 2 1435
+ 1440 18
= 37 1441
imp 1442 6
all 1443
imp 1444 6
imp 1445 6
imp 1439 1446
imp 1447 6
+ 662 2
= 1449 10
imp 1450 6
all 1451
imp 1452 6
imp 1453 61
= 63 44
= 86 690
imp 1456 6
all 1457
imp 1458 6
imp 1459 128
all 1460
all 1461
s 163
* 1463 60
s 1464
= 133 1465
imp 1466 6
all 1467
imp 1468 6
* 2 1465
+ 1470 4
= 75 1471
imp 1472 6
all 1473
imp 1474 6
imp 1475 6
imp 1469 1476
imp 1477 6
imp 1478 6
imp 1462 1479
imp 1480 6
imp 1481 6
imp 84 1482
imp 1483 6
imp 1484 6
all 1485
imp 1486 6
imp 1487 6
all 1488
imp 1489 6
imp 1490 244
imp 1491 6
imp 1492 6
imp 1455 1493
imp 1494 6
imp 1495 6
all 1496
imp 1497 6
imp 1498 6
all 1499
imp 1500 6
imp 1501 6
all 1502
imp 1503 6
imp 1504 6
all 1505
imp 1506 6
imp 1422 1507
imp 1508 6
imp 1454 1509
imp 1510 6
* 60 44
s 1512
+ 1513 2
= 1514 114
imp 1515 6
all 1516
imp 1517 6
+ 119 1512
= 0 1519
imp 1520 6
all 1521
imp 1522 6
imp 1523 6
imp 1518 1524
imp 1525 6
imp 108 1526
imp 202 1527
all 1528
all 1529
imp 1530 223
imp 1531 6
imp 1532 6
imp 84 1533
imp 1534 6
imp 1535 6
all 1536
imp 1537 6
imp 1538 6
all 1539
imp 1540 6
imp 1541 299
imp 1542 6
imp 1543 6
imp 1511 1544
imp 1545 6
imp 1546 6
imp 1448 1547
imp 1548 6
imp 1549 6
imp 1433 1550
imp 1551 6
imp 1552 6
all 1553
imp 1554 6
imp 1555 6
all 1556
imp 1557 6
imp 1558 6
all 1559
imp 1560 6
imp 1561 6
all 1562
imp 1563 6
* 60 904
s 1565
+ 1566 2
= 1567 114
imp 1568 6
all 1569
imp 1570 6
+ 119 1565
= 0 1572
imp 1573 6
all 1574
imp 1575 6
imp 1576 6
imp 1571 1577
imp 1578 6
imp 108 1579
imp 202 1580
all 1581
all 1582
imp 1583 223
imp 1584 6
imp 1585 6
imp 84 1586
imp 1587 6
imp 1588 6
all 1589
imp 1590 6
imp 1591 6
all 1592
imp 1593 6
imp 1594 354
imp 1595 6
imp 1596 6
imp 1511 1597
imp 1598 6
imp 1599 6
imp 1448 1600
imp 1601 6
imp 1602 6
imp 1433 1603
imp 1604 6
imp 1605 6
all 1606
imp 1607 6
imp 1608 6
all 1609
imp 1610 6
imp 1611 6
all 1612
imp 1613 6
imp 1614 6
all 1615
imp 1616 6
* 36 60
s 1618
= 35 1619
imp 1620 6
all 1621
imp 1622 6
* 2 1619
+ 1624 18
= 75 1625
imp 1626 6
all 1627
imp 1628 6
imp 1629 6
imp 1623 1630
imp 1631 6
= 93 391
imp 1633 6
all 1634
imp 1635 6
= 429 12
imp 1637 6
all 1638
imp 1639 6
= 434 163
imp 1641 6
all 1642
imp 1643 6
= 439 819
imp 1644 1645
+ 163 2
= 1647 64
imp 1648 6
all 1649
imp 1650 6
imp 1651 447
imp 1652 6
imp 1646 1653
imp 1654 6
+ 1463 2
= 1656 64
imp 1657 6
all 1658
imp 1659 6
imp 1660 29
= 458 87
= 86 1174
imp 1663 6
all 1664
imp 1665 6
imp 1666 128
all 1667
all 1668
s 498
* 1670 60
s 1671
= 133 1672
imp 1673 6
all 1674
imp 1675 6
* 2 1672
+ 1677 4
= 75 1678
imp 1679 6
all 1680
imp 1681 6
imp 1682 6
imp 1676 1683
imp 1684 6
imp 1685 6
imp 1669 1686
imp 1687 6
imp 1688 6
imp 84 1689
imp 1690 6
imp 1691 6
all 1692
imp 1693 6
imp 1694 6
all 1695
imp 1696 6
imp 1697 542
imp 1698 6
imp 1699 6
imp 1662 1700
imp 1701 6
imp 1702 6
all 1703
imp 1704 6
imp 1705 6
all 1706
imp 1707 6
imp 1708 6
all 1709
imp 1710 6
imp 1711 6
all 1712
imp 1713 6
imp 1644 1714
imp 1715 6
imp 1661 1716
imp 1717 6
* 60 87
s 1719
+ 1720 2
= 1721 114
imp 1722 6
all 1723
imp 1724 6
+ 119 1719
= 0 1726
imp 1727 6
all 1728
imp 1729 6
imp 1730 6
imp 1725 1731
imp 1732 6
imp 108 1733
imp 642 1734
all 1735
all 1736
imp 1737 678
imp 1738 6
imp 1739 6
imp 84 1740
imp 1741 6
imp 1742 6
all 1743
imp 1744 6
imp 1745 6
all 1746
imp 1747 6
* 171 134
s 1749
= 93 1750
imp 1751 6
all 1752
imp 1753 6
* 2 1750
+ 1755 60
= 690 1756
imp 1757 6
all 1758
imp 1759 6
imp 1760 6
imp 1754 1761
imp 1762 6
imp 1763 710
imp 1764 6
imp 1765 6
imp 1748 1766
imp 1767 6
imp 1768 6
imp 638 1769
imp 1770 6
imp 1771 6
imp 1718 1772
imp 1773 6
imp 1774 6
imp 1655 1775
imp 1776 6
imp 1777 6
all 1778
imp 1779 6
imp 1780 6
all 1781
imp 1782 6
imp 1783 6
all 1784
imp 1785 6
imp 1786 6
all 1787
imp 1788 6
imp 1789 6
all 1790
imp 1791 6
imp 1640 1792
imp 1640 6
imp 1794 742
imp 1795 6
imp 1793 1796
imp 1797 6
imp 1798 766
imp 1799 6
imp 1800 6
imp 426 1801
imp 1802 6
imp 1803 6
all 1804
imp 1805 6
imp 1806 6
all 1807
imp 1808 6
imp 1636 1809
all 1810
imp 1811 6
imp 1632 1812
imp 1813 6
imp 1814 6
imp 390 1815
imp 1816 6
imp 1817 6
all 1818
imp 1819 6
imp 1820 6
all 1821
imp 1822 6
+ 75 2
= 60 1824
imp 1823 1825
imp 1617 1826
imp 1564 1827
imp 1418 1828
all 1829
all 1830
all 1831
all 1832
all 1833
all 1834
all 1835
all 1836
imp 1837 1837
* 836 60
s 1839
= 35 1840
imp 1841 6
all 1842
imp 1843 6
* 2 1840
+ 1845 18
= 75 1846
imp 1847 6
all 1848
imp 1849 6
imp 1850 6
imp 1844 1851
imp 1852 6
= 93 10
imp 1854 6
all 1855
imp 1856 6
s 37
* 1858 60
s 1859
= 35 1860
imp 1861 6
all 1862
imp 1863 6
* 2 1860
+ 1865 18
= 75 1866
imp 1867 6
all 1868
imp 1869 6
imp 1870 6
imp 1864 1871
imp 1872 6
= 93 44
imp 1874 6
all 1875
imp 1876 6
= 1145 819
imp 1878 6
all 1879
imp 1880 6
= 1150 459
imp 1882 6
all 1883
imp 1884 6
= 1155 87
imp 1885 1886
+ 459 2
= 1888 44
imp 1889 6
all 1890
imp 1891 6
imp 1892 447
imp 1893 6
imp 1887 1894
imp 1895 6
+ 506 2
= 1897 44
imp 1898 6
all 1899
imp 1900 6
imp 1901 29
= 1173 469
v n28
= 86 1904
imp 1905 6
all 1906
imp 1907 6
imp 1908 128
all 1909
all 1910
v n26
s 1912
* 1913 60
s 1914
= 133 1915
imp 1916 6
all 1917
imp 1918 6
* 2 1915
+ 1920 4
= 75 1921
imp 1922 6
all 1923
imp 1924 6
imp 1925 6
imp 1919 1926
imp 1927 6
imp 1928 6
imp 1911 1929
imp 1930 6
imp 1931 6
imp 84 1932
imp 1933 6
imp 1934 6
all 1935
imp 1936 6
imp 1937 6
all 1938
imp 1939 6
imp 1940 1250
imp 1941 6
imp 1942 6
imp 1903 1943
imp 1944 6
imp 1945 6
all 1946
imp 1947 6
imp 1948 6
all 1949
imp 1950 6
imp 1951 6
all 1952
imp 1953 6
imp 1954 6
all 1955
imp 1956 6
imp 1885 1957
imp 1958 6
imp 1902 1959
imp 1960 6
* 60 469
s 1962
+ 1963 2
= 1964 114
imp 1965 6
all 1966
imp 1967 6
+ 119 1962
= 0 1969
imp 1970 6
all 1971
imp 1972 6
imp 1973 6
imp 1968 1974
imp 1975 6
imp 108 1976
imp 642 1977
all 1978
all 1979
imp 1980 678
imp 1981 6
imp 1982 6
imp 84 1983
imp 1984 6
imp 1985 6
all 1986
imp 1987 6
imp 1988 6
all 1989
imp 1990 6
* 904 868
s 1992
= 93 1993
imp 1994 6
all 1995
imp 1996 6
* 2 1993
+ 1998 60
= 498 1999
imp 2000 6
all 2001
imp 2002 6
imp 2003 6
imp 1997 2004
imp 2005 6
imp 2006 710
imp 2007 6
imp 2008 6
imp 1991 2009
imp 2010 6
imp 2011 6
imp 638 2012
imp 2013 6
imp 2014 6
imp 1961 2015
imp 2016 6
imp 2017 6
imp 1896 2018
imp 2019 6
imp 2020 6
all 2021
imp 2022 6
imp 2023 6
all 2024
imp 2025 6
imp 2026 6
all 2027
imp 2028 6
imp 2029 6
all 2030
imp 2031 6
imp 2032 6
all 2033
imp 2034 6
imp 1881 2035
imp 1881 6
imp 2037 742
imp 2038 6
imp 2036 2039
imp 2040 6
imp 2041 766
imp 2042 6
imp 2043 6
imp 426 2044
imp 2045 6
imp 2046 6
all 2047
imp 2048 6
imp 2049 6
all 2050
imp 2051 6
imp 1877 2052
all 2053
imp 2054 6
imp 1873 2055
imp 2056 6
imp 2057 6
imp 390 2058
imp 2059 6
imp 2060 6
all 2061
imp 2062 6
imp 2063 6
all 2064
imp 2065 6
imp 2066 766
imp 2067 6
imp 2068 6
imp 426 2069
imp 2070 6
imp 2071 6
all 2072
imp 2073 6
imp 2074 6
all 2075
imp 2076 6
imp 1857 2077
all 2078
imp 2079 6
imp 1853 2080
imp 2081 6
imp 2082 6
imp 390 2083
imp 2084 6
imp 2085 6
all 2086
imp 2087 6
imp 2088 6
all 2089
imp 2090 6
= 133 1840
imp 2092 6
all 2093
imp 2094 6
+ 1845 4
= 75 2096
imp 2097 6
all 2098
imp 2099 6
imp 2100 6
imp 2095 2101
imp 2102 6
= 818 64
imp 2104 6
all 2105
imp 2106 6
= 824 44
imp 2107 2108
= 434 17
imp 2110 6
all 2111
imp 2112 6
imp 2113 29
imp 2114 6
imp 2109 2115
imp 2116 6
* 836 819
s 2118
= 35 2119
imp 2120 6
all 2121
imp 2122 6
* 2 2119
+ 2124 18
= 163 2125
imp 2126 6
all 2127
imp 2128 6
imp 2129 6
imp 2123 2130
imp 2131 6
+ 171 2
= 2133 17
imp 2134 6
all 2135
imp 2136 6
imp 2137 61
= 859 134
= 133 508
imp 2140 6
all 2141
imp 2142 6
+ 513 4
= 75 2144
imp 2145 6
all 2146
imp 2147 6
imp 2148 6
imp 2143 2149
imp 2150 6
imp 2151 6
imp 505 2152
imp 2153 6
imp 2154 6
imp 84 2155
imp 2156 6
imp 2157 6
all 2158
imp 2159 6
imp 2160 6
all 2161
imp 2162 6
imp 2163 934
imp 2164 6
imp 2165 6
imp 2139 2166
imp 2167 6
imp 2168 6
all 2169
imp 2170 6
imp 2171 6
all 2172
imp 2173 6
imp 2174 6
all 2175
imp 2176 6
imp 2177 6
all 2178
imp 2179 6
imp 2107 2180
imp 2181 6
imp 2138 2182
imp 2183 6
* 60 134
s 2185
+ 2186 2
= 2187 114
imp 2188 6
all 2189
imp 2190 6
+ 119 2185
= 0 2192
imp 2193 6
all 2194
imp 2195 6
imp 2196 6
imp 2191 2197
imp 2198 6
imp 108 2199
imp 202 2200
all 2201
all 2202
imp 2203 223
imp 2204 6
imp 2205 6
imp 84 2206
imp 2207 6
imp 2208 6
all 2209
imp 2210 6
imp 2211 6
all 2212
imp 2213 6
imp 2214 988
imp 2215 6
imp 2216 6
imp 2184 2217
imp 2218 6
imp 2219 6
imp 2132 2220
imp 2221 6
imp 2222 6
imp 2117 2223
imp 2224 6
imp 2225 6
all 2226
imp 2227 6
imp 2228 6
all 2229
imp 2230 6
imp 2231 6
all 2232
imp 2233 6
imp 2234 6
all 2235
imp 2236 6
imp 2237 766
imp 2238 6
imp 2239 6
imp 426 2240
imp 2241 6
imp 2242 6
all 2243
imp 2244 6
imp 2245 6
all 2246
imp 2247 6
imp 1857 2248
all 2249
imp 2250 6
imp 2103 2251
imp 2252 6
imp 2253 6
imp 390 2254
imp 2255 6
imp 2256 6
all 2257
imp 2258 6
imp 2259 6
all 2260
imp 2261 6
= 3 1840
imp 2263 6
all 2264
imp 2265 6
+ 1845 0
= 75 2267
imp 2268 6
all 2269
imp 2270 6
imp 2271 6
imp 2266 2272
imp 2273 6
* 60 135
s 2275
+ 2276 2
= 2277 114
imp 2278 6
all 2279
imp 2280 6
+ 119 2275
= 0 2282
imp 2283 6
all 2284
imp 2285 6
imp 2286 6
imp 2281 2287
imp 2288 6
imp 108 2289
imp 202 2290
all 2291
all 2292
imp 2293 223
imp 2294 6
imp 2295 6
imp 84 2296
imp 2297 6
imp 2298 6
all 2299
imp 2300 6
imp 2301 6
all 2302
imp 2303 6
imp 2304 988
imp 2305 6
imp 2306 6
imp 2184 2307
imp 2308 6
imp 2309 6
imp 2132 2310
imp 2311 6
imp 2312 6
imp 2117 2313
imp 2314 6
imp 2315 6
all 2316
imp 2317 6
imp 2318 6
all 2319
imp 2320 6
imp 2321 6
all 2322
imp 2323 6
imp 2324 6
all 2325
imp 2326 6
imp 2327 766
imp 2328 6
imp 2329 6
imp 426 2330
imp 2331 6
imp 2332 6
all 2333
imp 2334 6
imp 2335 6
all 2336
imp 2337 6
imp 1857 2338
all 2339
imp 2340 6
imp 2274 2341
imp 2342 6
imp 2343 6
imp 390 2344
imp 2345 6
imp 2346 6
all 2347
imp 2348 6
imp 2349 6
all 2350
imp 2351 6
= 133 1619
imp 2353 6
all 2354
imp 2355 6
+ 1624 4
= 75 2357
imp 2358 6
all 2359
imp 2360 6
imp 2361 6
imp 2356 2362
imp 2363 6
imp 1636 1022
all 2365
imp 2366 6
imp 2364 2367
imp 2368 6
imp 2369 6
imp 390 2370
imp 2371 6
imp 2372 6
all 2373
imp 2374 6
imp 2375 6
all 2376
imp 2377 6
+ 207 2
= 2379 1619
imp 2380 6
all 2381
imp 2382 6
+ 1624 206
= 75 2384
imp 2385 6
all 2386
imp 2387 6
imp 2388 6
imp 2383 2389
imp 2390 6
imp 1636 1112
all 2392
imp 2393 6
imp 2391 2394
imp 2395 6
imp 2396 6
imp 390 2397
imp 2398 6
imp 2399 6
all 2400
imp 2401 6
imp 2402 6
all 2403
imp 2404 6
imp 1636 1387
all 2406
imp 2407 6
imp 1632 2408
imp 2409 6
imp 2410 6
imp 390 2411
imp 2412 6
imp 2413 6
all 2414
imp 2415 6
imp 2416 6
all 2417
imp 2418 6
+ 18 2
= 75 2420
imp 2419 2421
imp 2405 2422
imp 2378 2423
= 2379 394
imp 2425 6
all 2426
imp 2427 6
+ 399 206
= 75 2429
imp 2430 6
all 2431
imp 2432 6
imp 2433 6
imp 2428 2434
imp 2435 6
= 818 163
imp 2437 6
all 2438
imp 2439 6
= 824 819
imp 2440 2441
= 1647 17
imp 2443 6
all 2444
imp 2445 6
imp 2446 29
imp 2447 6
imp 2442 2448
imp 2449 6
* 836 134
s 2451
= 35 2452
imp 2453 6
all 2454
imp 2455 6
* 2 2452
+ 2457 18
= 690 2458
imp 2459 6
all 2460
imp 2461 6
imp 2462 6
imp 2456 2463
imp 2464 6
= 1656 17
imp 2466 6
all 2467
imp 2468 6
imp 2469 61
= 859 87
imp 1697 934
imp 2472 6
imp 2473 6
imp 2471 2474
imp 2475 6
imp 2476 6
all 2477
imp 2478 6
imp 2479 6
all 2480
imp 2481 6
imp 2482 6
all 2483
imp 2484 6
imp 2485 6
all 2486
imp 2487 6
imp 2440 2488
imp 2489 6
imp 2470 2490
imp 2491 6
* 60 1220
s 2493
+ 2494 2
= 2495 114
imp 2496 6
all 2497
imp 2498 6
+ 119 2493
= 0 2500
imp 2501 6
all 2502
imp 2503 6
imp 2504 6
imp 2499 2505
imp 2506 6
imp 108 2507
imp 202 2508
all 2509
all 2510
imp 2511 223
imp 2512 6
imp 2513 6
imp 84 2514
imp 2515 6
imp 2516 6
all 2517
imp 2518 6
imp 2519 6
all 2520
imp 2521 6
imp 2522 988
imp 2523 6
imp 2524 6
imp 2492 2525
imp 2526 6
imp 2527 6
imp 2465 2528
imp 2529 6
imp 2530 6
imp 2450 2531
imp 2532 6
imp 2533 6
all 2534
imp 2535 6
imp 2536 6
all 2537
imp 2538 6
imp 2539 6
all 2540
imp 2541 6
imp 2542 6
all 2543
imp 2544 6
imp 2545 766
imp 2546 6
imp 2547 6
imp 426 2548
imp 2549 6
imp 2550 6
all 2551
imp 2552 6
imp 2553 6
all 2554
imp 2555 6
imp 411 2556
all 2557
imp 2558 6
imp 2436 2559
imp 2560 6
imp 2561 6
imp 390 2562
imp 2563 6
imp 2564 6
all 2565
imp 2566 6
imp 2567 6
all 2568
imp 2569 6
= 3 394
imp 2571 6
all 2572
imp 2573 6
+ 399 0
= 75 2575
imp 2576 6
all 2577
imp 2578 6
imp 2579 6
imp 2574 2580
imp 2581 6
imp 202 1734
all 2583
all 2584
imp 2585 223
imp 2586 6
imp 2587 6
imp 84 2588
imp 2589 6
imp 2590 6
all 2591
imp 2592 6
imp 2593 6
all 2594
imp 2595 6
imp 2596 988
imp 2597 6
imp 2598 6
imp 2492 2599
imp 2600 6
imp 2601 6
imp 2465 2602
imp 2603 6
imp 2604 6
imp 2450 2605
imp 2606 6
imp 2607 6
all 2608
imp 2609 6
imp 2610 6
all 2611
imp 2612 6
imp 2613 6
all 2614
imp 2615 6
imp 2616 6
all 2617
imp 2618 6
imp 2619 766
imp 2620 6
imp 2621 6
imp 426 2622
imp 2623 6
imp 2624 6
all 2625
imp 2626 6
imp 2627 6
all 2628
imp 2629 6
imp 411 2630
all 2631
imp 2632 6
imp 2582 2633
imp 2634 6
imp 2635 6
imp 390 2636
imp 2637 6
imp 2638 6
all 2639
imp 2640 6
imp 2641 6
all 2642
imp 2643 6
= 35 173
imp 2645 6
all 2646
imp 2647 6
+ 178 18
= 75 2649
imp 2650 6
all 2651
imp 2652 6
imp 2653 6
imp 2648 2654
imp 2655 6
= 93 819
imp 2657 6
all 2658
imp 2659 6
= 1145 134
imp 2661 6
all 2662
imp 2663 6
= 1150 498
imp 2665 6
all 2666
imp 2667 6
= 1155 868
imp 2668 2669
+ 498 2
= 2671 44
imp 2672 6
all 2673
imp 2674 6
imp 2675 447
imp 2676 6
imp 2670 2677
imp 2678 6
+ 1670 2
= 2680 44
imp 2681 6
all 2682
imp 2683 6
imp 2684 29
= 1173 461
v n30
= 86 2687
imp 2688 6
all 2689
imp 2690 6
imp 2691 128
all 2692
all 2693
s 1904
* 2695 60
s 2696
= 133 2697
imp 2698 6
all 2699
imp 2700 6
* 2 2697
+ 2702 4
= 75 2703
imp 2704 6
all 2705
imp 2706 6
imp 2707 6
imp 2701 2708
imp 2709 6
imp 2710 6
imp 2694 2711
imp 2712 6
imp 2713 6
imp 84 2714
imp 2715 6
imp 2716 6
all 2717
imp 2718 6
imp 2719 6
all 2720
imp 2721 6
imp 2722 1250
imp 2723 6
imp 2724 6
imp 2686 2725
imp 2726 6
imp 2727 6
all 2728
imp 2729 6
imp 2730 6
all 2731
imp 2732 6
imp 2733 6
all 2734
imp 2735 6
imp 2736 6
all 2737
imp 2738 6
imp 2668 2739
imp 2740 6
imp 2685 2741
imp 2742 6
* 60 461
s 2744
+ 2745 2
= 2746 114
imp 2747 6
all 2748
imp 2749 6
+ 119 2744
= 0 2751
imp 2752 6
all 2753
imp 2754 6
imp 2755 6
imp 2750 2756
imp 2757 6
imp 108 2758
imp 642 2759
all 2760
all 2761
imp 2762 678
imp 2763 6
imp 2764 6
imp 84 2765
imp 2766 6
imp 2767 6
all 2768
imp 2769 6
imp 2770 6
all 2771
imp 2772 6
* 904 469
s 2774
= 93 2775
imp 2776 6
all 2777
imp 2778 6
* 2 2775
+ 2780 60
= 1174 2781
imp 2782 6
all 2783
imp 2784 6
imp 2785 6
imp 2779 2786
imp 2787 6
imp 2788 710
imp 2789 6
imp 2790 6
imp 2773 2791
imp 2792 6
imp 2793 6
imp 638 2794
imp 2795 6
imp 2796 6
imp 2743 2797
imp 2798 6
imp 2799 6
imp 2679 2800
imp 2801 6
imp 2802 6
all 2803
imp 2804 6
imp 2805 6
all 2806
imp 2807 6
imp 2808 6
all 2809
imp 2810 6
imp 2811 6
all 2812
imp 2813 6
imp 2814 6
all 2815
imp 2816 6
imp 2664 2817
imp 2664 6
imp 2819 742
imp 2820 6
imp 2818 2821
imp 2822 6
imp 2823 766
imp 2824 6
imp 2825 6
imp 426 2826
imp 2827 6
imp 2828 6
all 2829
imp 2830 6
imp 2831 6
all 2832
imp 2833 6
imp 2660 2834
all 2835
imp 2836 6
imp 2656 2837
imp 2838 6
imp 2839 6
imp 390 2840
imp 2841 6
imp 2842 6
all 2843
imp 2844 6
imp 2845 6
all 2846
imp 2847 6
imp 2848 766
imp 2849 6
imp 2850 6
imp 426 2851
imp 2852 6
imp 2853 6
all 2854
imp 2855 6
imp 2856 6
all 2857
imp 2858 6
imp 411 2859
all 2860
imp 2861 6
imp 407 2862
imp 2863 6
imp 2864 6
imp 390 2865
imp 2866 6
imp 2867 6
all 2868
imp 2869 6
imp 2870 6
all 2871
imp 2872 6
= 18 792
imp 2873 2874
imp 2644 2875
imp 2570 2876
all 2877
= 133 664
imp 2879 6
all 2880
imp 2881 6
+ 669 4
= 75 2883
imp 2884 6
all 2885
imp 2886 6
imp 2887 6
imp 2882 2888
imp 2889 6
= 93 12
imp 2891 6
all 2892
imp 2893 6
= 818 134
imp 2895 6
all 2896
imp 2897 6
= 824 163
imp 2898 2899
= 442 17
imp 2901 6
all 2902
imp 2903 6
imp 2904 29
imp 2905 6
imp 2900 2906
imp 2907 6
* 836 690
s 2909
= 35 2910
imp 2911 6
all 2912
imp 2913 6
* 2 2910
+ 2915 18
= 87 2916
imp 2917 6
all 2918
imp 2919 6
imp 2920 6
imp 2914 2921
imp 2922 6
= 452 17
imp 2924 6
all 2925
imp 2926 6
imp 2927 61
= 859 459
imp 497 934
imp 2930 6
imp 2931 6
imp 2929 2932
imp 2933 6
imp 2934 6
all 2935
imp 2936 6
imp 2937 6
all 2938
imp 2939 6
imp 2940 6
all 2941
imp 2942 6
imp 2943 6
all 2944
imp 2945 6
imp 2898 2946
imp 2947 6
imp 2928 2948
imp 2949 6
* 60 506
s 2951
+ 2952 2
= 2953 114
imp 2954 6
all 2955
imp 2956 6
+ 119 2951
= 0 2958
imp 2959 6
all 2960
imp 2961 6
imp 2962 6
imp 2957 2963
imp 2964 6
imp 108 2965
imp 202 2966
all 2967
all 2968
imp 2969 223
imp 2970 6
imp 2971 6
imp 84 2972
imp 2973 6
imp 2974 6
all 2975
imp 2976 6
imp 2977 6
all 2978
imp 2979 6
imp 2980 988
imp 2981 6
imp 2982 6
imp 2950 2983
imp 2984 6
imp 2985 6
imp 2923 2986
imp 2987 6
imp 2988 6
imp 2908 2989
imp 2990 6
imp 2991 6
all 2992
imp 2993 6
imp 2994 6
all 2995
imp 2996 6
imp 2997 6
all 2998
imp 2999 6
imp 3000 6
all 3001
imp 3002 6
imp 3003 766
imp 3004 6
imp 3005 6
imp 426 3006
imp 3007 6
imp 3008 6
all 3009
imp 3010 6
imp 3011 6
all 3012
imp 3013 6
imp 2894 3014
all 3015
imp 3016 6
imp 2890 3017
imp 3018 6
imp 3019 6
imp 390 3020
imp 3021 6
imp 3022 6
all 3023
imp 3024 6
imp 3025 6
all 3026
imp 3027 6
imp 202 658
all 3029
all 3030
imp 3031 223
imp 3032 6
imp 3033 6
imp 84 3034
imp 3035 6
imp 3036 6
all 3037
imp 3038 6
imp 3039 6
all 3040
imp 3041 6
imp 3042 988
imp 3043 6
imp 3044 6
imp 2950 3045
imp 3046 6
imp 3047 6
imp 2923 3048
imp 3049 6
imp 3050 6
imp 2908 3051
imp 3052 6
imp 3053 6
all 3054
imp 3055 6
imp 3056 6
all 3057
imp 3058 6
imp 3059 6
all 3060
imp 3061 6
imp 3062 6
all 3063
imp 3064 6
imp 3065 766
imp 3066 6
imp 3067 6
imp 426 3068
imp 3069 6
imp 3070 6
all 3071
imp 3072 6
imp 3073 6
all 3074
imp 3075 6
imp 2894 3076
all 3077
imp 3078 6
imp 677 3079
imp 3080 6
imp 3081 6
imp 390 3082
imp 3083 6
imp 3084 6
all 3085
imp 3086 6
imp 3087 6
all 3088
imp 3089 6
= 35 664
imp 3091 6
all 3092
imp 3093 6
+ 669 18
= 75 3095
imp 3096 6
all 3097
imp 3098 6
imp 3099 6
imp 3094 3100
imp 3101 6
* 852 60
s 3103
= 35 3104
imp 3105 6
all 3106
imp 3107 6
* 2 3104
+ 3109 18
= 75 3110
imp 3111 6
all 3112
imp 3113 6
imp 3114 6
imp 3108 3115
imp 3116 6
= 93 163
imp 3118 6
all 3119
imp 3120 6
= 1145 690
imp 3122 6
all 3123
imp 3124 6
= 1150 469
imp 3126 6
all 3127
imp 3128 6
= 1155 498
imp 3129 3130
+ 469 2
= 3132 44
imp 3133 6
all 3134
imp 3135 6
imp 3136 447
imp 3137 6
imp 3131 3138
imp 3139 6
+ 470 2
= 3141 44
imp 3142 6
all 3143
imp 3144 6
imp 3145 29
= 1173 1912
v n31
= 86 3148
imp 3149 6
all 3150
imp 3151 6
imp 3152 128
all 3153
all 3154
s 1176
* 3156 60
s 3157
= 133 3158
imp 3159 6
all 3160
imp 3161 6
* 2 3158
+ 3163 4
= 75 3164
imp 3165 6
all 3166
imp 3167 6
imp 3168 6
imp 3162 3169
imp 3170 6
imp 3171 6
imp 3155 3172
imp 3173 6
imp 3174 6
imp 84 3175
imp 3176 6
imp 3177 6
all 3178
imp 3179 6
imp 3180 6
all 3181
imp 3182 6
imp 3183 1250
imp 3184 6
imp 3185 6
imp 3147 3186
imp 3187 6
imp 3188 6
all 3189
imp 3190 6
imp 3191 6
all 3192
imp 3193 6
imp 3194 6
all 3195
imp 3196 6
imp 3197 6
all 3198
imp 3199 6
imp 3129 3200
imp 3201 6
imp 3146 3202
imp 3203 6
* 60 1912
s 3205
+ 3206 2
= 3207 114
imp 3208 6
all 3209
imp 3210 6
+ 119 3205
= 0 3212
imp 3213 6
all 3214
imp 3215 6
imp 3216 6
imp 3211 3217
imp 3218 6
imp 108 3219
imp 642 3220
all 3221
all 3222
imp 3223 678
imp 3224 6
imp 3225 6
imp 84 3226
imp 3227 6
imp 3228 6
all 3229
imp 3230 6
imp 3231 6
all 3232
imp 3233 6
* 904 1174
s 3235
= 93 3236
imp 3237 6
all 3238
imp 3239 6
* 2 3236
+ 3241 60
= 461 3242
imp 3243 6
all 3244
imp 3245 6
imp 3246 6
imp 3240 3247
imp 3248 6
imp 3249 710
imp 3250 6
imp 3251 6
imp 3234 3252
imp 3253 6
imp 3254 6
imp 638 3255
imp 3256 6
imp 3257 6
imp 3204 3258
imp 3259 6
imp 3260 6
imp 3140 3261
imp 3262 6
imp 3263 6
all 3264
imp 3265 6
imp 3266 6
all 3267
imp 3268 6
imp 3269 6
all 3270
imp 3271 6
imp 3272 6
all 3273
imp 3274 6
imp 3275 6
all 3276
imp 3277 6
imp 3125 3278
imp 3125 6
imp 3280 742
imp 3281 6
imp 3279 3282
imp 3283 6
imp 3284 766
imp 3285 6
imp 3286 6
imp 426 3287
imp 3288 6
imp 3289 6
all 3290
imp 3291 6
imp 3292 6
all 3293
imp 3294 6
imp 3121 3295
all 3296
imp 3297 6
imp 3117 3298
imp 3299 6
imp 3300 6
imp 390 3301
imp 3302 6
imp 3303 6
all 3304
imp 3305 6
imp 3306 6
all 3307
imp 3308 6
imp 3309 766
imp 3310 6
imp 3311 6
imp 426 3312
imp 3313 6
imp 3314 6
all 3315
imp 3316 6
imp 3317 6
all 3318
imp 3319 6
imp 2894 3320
all 3321
imp 3322 6
imp 3102 3323
imp 3324 6
imp 3325 6
imp 390 3326
imp 3327 6
imp 3328 6
all 3329
imp 3330 6
imp 3331 6
all 3332
imp 3333 6
imp 3334 793
imp 3090 3335
imp 3028 3336
all 3337
all 3338
= 3 391
imp 3340 6
all 3341
imp 3342 6
= 11 44
imp 3344 6
all 3345
imp 3346 6
= 19 37
imp 3347 3348
= 1150 10
imp 3350 6
all 3351
imp 3352 6
imp 3353 29
imp 3354 6
imp 3349 3355
imp 3356 6
* 36 64
s 3358
= 35 3359
imp 3360 6
all 3361
imp 3362 6
* 2 3359
+ 3364 18
= 819 3365
imp 3366 6
all 3367
imp 3368 6
imp 3369 6
imp 3363 3370
imp 3371 6
+ 904 2
= 3373 10
imp 3374 6
all 3375
imp 3376 6
imp 3377 61
= 63 163
= 133 1222
imp 3380 6
all 3381
imp 3382 6
+ 1227 4
= 75 3384
imp 3385 6
all 3386
imp 3387 6
imp 3388 6
imp 3383 3389
imp 3390 6
imp 3391 6
imp 1219 3392
imp 3393 6
imp 3394 6
imp 84 3395
imp 3396 6
imp 3397 6
all 3398
imp 3399 6
imp 3400 6
all 3401
imp 3402 6
imp 3403 244
imp 3404 6
imp 3405 6
imp 3379 3406
imp 3407 6
imp 3408 6
all 3409
imp 3410 6
imp 3411 6
all 3412
imp 3413 6
imp 3414 6
all 3415
imp 3416 6
imp 3417 6
all 3418
imp 3419 6
imp 3347 3420
imp 3421 6
imp 3378 3422
imp 3423 6
* 60 1463
s 3425
+ 3426 2
= 3427 114
imp 3428 6
all 3429
imp 3430 6
+ 119 3425
= 0 3432
imp 3433 6
all 3434
imp 3435 6
imp 3436 6
imp 3431 3437
imp 3438 6
imp 108 3439
imp 202 3440
all 3441
all 3442
imp 3443 223
imp 3444 6
imp 3445 6
imp 84 3446
imp 3447 6
imp 3448 6
all 3449
imp 3450 6
imp 3451 6
all 3452
imp 3453 6
imp 3454 299
imp 3455 6
imp 3456 6
imp 3424 3457
imp 3458 6
imp 3459 6
imp 3372 3460
imp 3461 6
imp 3462 6
imp 3357 3463
imp 3464 6
imp 3465 6
all 3466
imp 3467 6
imp 3468 6
all 3469
imp 3470 6
imp 3471 6
all 3472
imp 3473 6
imp 3474 6
all 3475
imp 3476 6
* 60 163
s 3478
+ 3479 2
= 3480 114
imp 3481 6
all 3482
imp 3483 6
+ 119 3478
= 0 3485
imp 3486 6
all 3487
imp 3488 6
imp 3489 6
imp 3484 3490
imp 3491 6
imp 108 3492
imp 202 3493
all 3494
all 3495
imp 3496 223
imp 3497 6
imp 3498 6
imp 84 3499
imp 3500 6
imp 3501 6
all 3502
imp 3503 6
imp 3504 6
all 3505
imp 3506 6
imp 3507 354
imp 3508 6
imp 3509 6
imp 3424 3510
imp 3511 6
imp 3512 6
imp 3372 3513
imp 3514 6
imp 3515 6
imp 3357 3516
imp 3517 6
imp 3518 6
all 3519
imp 3520 6
imp 3521 6
all 3522
imp 3523 6
imp 3524 6
all 3525
imp 3526 6
imp 3527 6
all 3528
imp 3529 6
= 35 583
imp 3531 6
all 3532
imp 3533 6
+ 588 18
= 75 3535
imp 3536 6
all 3537
imp 3538 6
imp 3539 6
imp 3534 3540
imp 3541 6
= 93 37
imp 3543 6
all 3544
imp 3545 6
= 429 64
imp 3547 6
all 3548
imp 3549 6
= 434 87
imp 3551 6
all 3552
imp 3553 6
= 439 690
imp 3554 3555
+ 87 2
= 3557 64
imp 3558 6
all 3559
imp 3560 6
imp 3561 447
imp 3562 6
imp 3556 3563
imp 3564 6
+ 1220 2
= 3566 64
imp 3567 6
all 3568
imp 3569 6
imp 3570 29
= 458 498
= 86 1184
imp 3573 6
all 3574
imp 3575 6
imp 3576 128
all 3577
all 3578
s 461
* 3580 60
s 3581
= 133 3582
imp 3583 6
all 3584
imp 3585 6
* 2 3582
+ 3587 4
= 75 3588
imp 3589 6
all 3590
imp 3591 6
imp 3592 6
imp 3586 3593
imp 3594 6
imp 3595 6
imp 3579 3596
imp 3597 6
imp 3598 6
imp 84 3599
imp 3600 6
imp 3601 6
all 3602
imp 3603 6
imp 3604 6
all 3605
imp 3606 6
imp 3607 542
imp 3608 6
imp 3609 6
imp 3572 3610
imp 3611 6
imp 3612 6
all 3613
imp 3614 6
imp 3615 6
all 3616
imp 3617 6
imp 3618 6
all 3619
imp 3620 6
imp 3621 6
all 3622
imp 3623 6
imp 3554 3624
imp 3625 6
imp 3571 3626
imp 3627 6
* 60 498
s 3629
+ 3630 2
= 3631 114
imp 3632 6
all 3633
imp 3634 6
+ 119 3629
= 0 3636
imp 3637 6
all 3638
imp 3639 6
imp 3640 6
imp 3635 3641
imp 3642 6
imp 108 3643
imp 642 3644
all 3645
all 3646
imp 3647 678
imp 3648 6
imp 3649 6
imp 84 3650
imp 3651 6
imp 3652 6
all 3653
imp 3654 6
imp 3655 6
all 3656
imp 3657 6
* 171 459
s 3659
= 93 3660
imp 3661 6
all 3662
imp 3663 6
* 2 3660
+ 3665 60
= 868 3666
imp 3667 6
all 3668
imp 3669 6
imp 3670 6
imp 3664 3671
imp 3672 6
imp 3673 710
imp 3674 6
imp 3675 6
imp 3658 3676
imp 3677 6
imp 3678 6
imp 638 3679
imp 3680 6
imp 3681 6
imp 3628 3682
imp 3683 6
imp 3684 6
imp 3565 3685
imp 3686 6
imp 3687 6
all 3688
imp 3689 6
imp 3690 6
all 3691
imp 3692 6
imp 3693 6
all 3694
imp 3695 6
imp 3696 6
all 3697
imp 3698 6
imp 3699 6
all 3700
imp 3701 6
imp 3550 3702
imp 3550 6
imp 3704 742
imp 3705 6
imp 3703 3706
imp 3707 6
imp 3708 766
imp 3709 6
imp 3710 6
imp 426 3711
imp 3712 6
imp 3713 6
all 3714
imp 3715 6
imp 3716 6
all 3717
imp 3718 6
imp 3546 3719
all 3720
imp 3721 6
imp 3542 3722
imp 3723 6
imp 3724 6
imp 390 3725
imp 3726 6
imp 3727 6
all 3728
imp 3729 6
imp 3730 6
all 3731
imp 3732 6
imp 3733 793
imp 3530 3734
imp 3477 3735
imp 3343 3736
all 3737
all 3738
all 3739
all 3740
= 11 64
imp 3742 6
all 3743
imp 3744 6
= 19 44
imp 3745 3746
= 434 10
imp 3748 6
all 3749
imp 3750 6
imp 3751 29
imp 3752 6
imp 3747 3753
imp 3754 6
* 36 819
s 3756
= 35 3757
imp 3758 6
all 3759
imp 3760 6
* 2 3757
+ 3762 18
= 163 3763
imp 3764 6
all 3765
imp 3766 6
imp 3767 6
imp 3761 3768
imp 3769 6
= 2133 10
imp 3771 6
all 3772
imp 3773 6
imp 3774 61
= 63 134
imp 2163 244
imp 3777 6
imp 3778 6
imp 3776 3779
imp 3780 6
imp 3781 6
all 3782
imp 3783 6
imp 3784 6
all 3785
imp 3786 6
imp 3787 6
all 3788
imp 3789 6
imp 3790 6
all 3791
imp 3792 6
imp 3745 3793
imp 3794 6
imp 3775 3795
imp 3796 6
imp 2304 299
imp 3798 6
imp 3799 6
imp 3797 3800
imp 3801 6
imp 3802 6
imp 3770 3803
imp 3804 6
imp 3805 6
imp 3755 3806
imp 3807 6
imp 3808 6
all 3809
imp 3810 6
imp 3811 6
all 3812
imp 3813 6
imp 3814 6
all 3815
imp 3816 6
imp 3817 6
all 3818
imp 3819 6
imp 2214 354
imp 3821 6
imp 3822 6
imp 3797 3823
imp 3824 6
imp 3825 6
imp 3770 3826
imp 3827 6
imp 3828 6
imp 3755 3829
imp 3830 6
imp 3831 6
all 3832
imp 3833 6
imp 3834 6
all 3835
imp 3836 6
imp 3837 6
all 3838
imp 3839 6
imp 3840 6
all 3841
imp 3842 6
= 429 819
imp 3844 6
all 3845
imp 3846 6
= 434 459
imp 3848 6
all 3849
imp 3850 6
= 439 87
imp 3851 3852
= 1888 64
imp 3854 6
all 3855
imp 3856 6
imp 3857 447
imp 3858 6
imp 3853 3859
imp 3860 6
= 1897 64
imp 3862 6
all 3863
imp 3864 6
imp 3865 29
= 458 469
imp 1940 542
imp 3868 6
imp 3869 6
imp 3867 3870
imp 3871 6
imp 3872 6
all 3873
imp 3874 6
imp 3875 6
all 3876
imp 3877 6
imp 3878 6
all 3879
imp 3880 6
imp 3881 6
all 3882
imp 3883 6
imp 3851 3884
imp 3885 6
imp 3866 3886
imp 3887 6
* 171 868
s 3889
= 93 3890
imp 3891 6
all 3892
imp 3893 6
* 2 3890
+ 3895 60
= 498 3896
imp 3897 6
all 3898
imp 3899 6
imp 3900 6
imp 3894 3901
imp 3902 6
imp 3903 710
imp 3904 6
imp 3905 6
imp 1991 3906
imp 3907 6
imp 3908 6
imp 638 3909
imp 3910 6
imp 3911 6
imp 3888 3912
imp 3913 6
imp 3914 6
imp 3861 3915
imp 3916 6
imp 3917 6
all 3918
imp 3919 6
imp 3920 6
all 3921
imp 3922 6
imp 3923 6
all 3924
imp 3925 6
imp 3926 6
all 3927
imp 3928 6
imp 3929 6
all 3930
imp 3931 6
imp 3847 3932
imp 3847 6
imp 3934 742
imp 3935 6
imp 3933 3936
imp 3937 6
imp 3938 766
imp 3939 6
imp 3940 6
imp 426 3941
imp 3942 6
imp 3943 6
all 3944
imp 3945 6
imp 3946 6
all 3947
imp 3948 6
imp 1877 3949
all 3950
imp 3951 6
imp 1873 3952
imp 3953 6
imp 3954 6
imp 390 3955
imp 3956 6
imp 3957 6
all 3958
imp 3959 6
imp 3960 6
all 3961
imp 3962 6
imp 3963 793
imp 3843 3964
imp 3820 3965
imp 9 3966
all 3967
all 3968
all 3969
all 3970
= 818 690
imp 3972 6
all 3973
imp 3974 6
= 824 134
imp 3975 3976
+ 690 2
= 3978 17
imp 3979 6
all 3980
imp 3981 6
imp 3982 29
imp 3983 6
imp 3977 3984
imp 3985 6
* 836 87
s 3987
= 35 3988
imp 3989 6
all 3990
imp 3991 6
* 2 3988
+ 3993 18
= 459 3994
imp 3995 6
all 3996
imp 3997 6
imp 3998 6
imp 3992 3999
imp 4000 6
+ 956 2
= 4002 17
imp 4003 6
all 4004
imp 4005 6
imp 4006 61
= 859 868
= 86 1912
imp 4009 6
all 4010
imp 4011 6
imp 4012 128
all 4013
all 4014
s 1174
* 4016 60
s 4017
= 133 4018
imp 4019 6
all 4020
imp 4021 6
* 2 4018
+ 4023 4
= 75 4024
imp 4025 6
all 4026
imp 4027 6
imp 4028 6
imp 4022 4029
imp 4030 6
imp 4031 6
imp 4015 4032
imp 4033 6
imp 4034 6
imp 84 4035
imp 4036 6
imp 4037 6
all 4038
imp 4039 6
imp 4040 6
all 4041
imp 4042 6
imp 4043 934
imp 4044 6
imp 4045 6
imp 4008 4046
imp 4047 6
imp 4048 6
all 4049
imp 4050 6
imp 4051 6
all 4052
imp 4053 6
imp 4054 6
all 4055
imp 4056 6
imp 4057 6
all 4058
imp 4059 6
imp 3975 4060
imp 4061 6
imp 4007 4062
imp 4063 6
* 60 869
s 4065
+ 4066 2
= 4067 114
imp 4068 6
all 4069
imp 4070 6
+ 119 4065
= 0 4072
imp 4073 6
all 4074
imp 4075 6
imp 4076 6
imp 4071 4077
imp 4078 6
imp 108 4079
imp 202 4080
all 4081
all 4082
imp 4083 223
imp 4084 6
imp 4085 6
imp 84 4086
imp 4087 6
imp 4088 6
all 4089
imp 4090 6
imp 4091 6
all 4092
imp 4093 6
imp 4094 988
imp 4095 6
imp 4096 6
imp 4064 4097
imp 4098 6
imp 4099 6
imp 4001 4100
imp 4101 6
imp 4102 6
imp 3986 4103
imp 4104 6
imp 4105 6
all 4106
imp 4107 6
imp 4108 6
all 4109
imp 4110 6
imp 4111 6
all 4112
imp 4113 6
imp 4114 6
all 4115
imp 4116 6
imp 4117 766
imp 4118 6
imp 4119 6
imp 426 4120
imp 4121 6
imp 4122 6
all 4123
imp 4124 6
imp 4125 6
all 4126
imp 4127 6
imp 817 4128
all 4129
imp 4130 6
imp 813 4131
imp 4132 6
imp 4133 6
imp 390 4134
imp 4135 6
imp 4136 6
all 4137
imp 4138 6
imp 4139 6
all 4140
imp 4141 6
* 60 868
s 4143
+ 4144 2
= 4145 114
imp 4146 6
all 4147
imp 4148 6
+ 119 4143
= 0 4150
imp 4151 6
all 4152
imp 4153 6
imp 4154 6
imp 4149 4155
imp 4156 6
imp 108 4157
imp 202 4158
all 4159
all 4160
imp 4161 223
imp 4162 6
imp 4163 6
imp 84 4164
imp 4165 6
imp 4166 6
all 4167
imp 4168 6
imp 4169 6
all 4170
imp 4171 6
imp 4172 988
imp 4173 6
imp 4174 6
imp 4064 4175
imp 4176 6
imp 4177 6
imp 4001 4178
imp 4179 6
imp 4180 6
imp 3986 4181
imp 4182 6
imp 4183 6
all 4184
imp 4185 6
imp 4186 6
all 4187
imp 4188 6
imp 4189 6
all 4190
imp 4191 6
imp 4192 6
all 4193
imp 4194 6
imp 4195 766
imp 4196 6
imp 4197 6
imp 426 4198
imp 4199 6
imp 4200 6
all 4201
imp 4202 6
imp 4203 6
all 4204
imp 4205 6
imp 817 4206
all 4207
imp 4208 6
imp 1048 4209
imp 4210 6
imp 4211 6
imp 390 4212
imp 4213 6
imp 4214 6
all 4215
imp 4216 6
imp 4217 6
all 4218
imp 4219 6
= 35 1465
imp 4221 6
all 4222
imp 4223 6
+ 1470 18
= 75 4225
imp 4226 6
all 4227
imp 4228 6
imp 4229 6
imp 4224 4230
imp 4231 6
= 93 134
imp 4233 6
all 4234
imp 4235 6
= 1145 87
imp 4237 6
all 4238
imp 4239 6
= 1150 1174
imp 4241 6
all 4242
imp 4243 6
= 1155 469
imp 4244 4245
+ 1174 2
= 4247 44
imp 4248 6
all 4249
imp 4250 6
imp 4251 447
imp 4252 6
imp 4246 4253
imp 4254 6
+ 4016 2
= 4256 44
imp 4257 6
all 4258
imp 4259 6
imp 4260 29
= 1173 1184
v n32
= 86 4263
imp 4264 6
all 4265
imp 4266 6
imp 4267 128
all 4268
all 4269
s 2687
* 4271 60
s 4272
= 133 4273
imp 4274 6
all 4275
imp 4276 6
* 2 4273
+ 4278 4
= 75 4279
imp 4280 6
all 4281
imp 4282 6
imp 4283 6
imp 4277 4284
imp 4285 6
imp 4286 6
imp 4270 4287
imp 4288 6
imp 4289 6
imp 84 4290
imp 4291 6
imp 4292 6
all 4293
imp 4294 6
imp 4295 6
all 4296
imp 4297 6
imp 4298 1250
imp 4299 6
imp 4300 6
imp 4262 4301
imp 4302 6
imp 4303 6
all 4304
imp 4305 6
imp 4306 6
all 4307
imp 4308 6
imp 4309 6
all 4310
imp 4311 6
imp 4312 6
all 4313
imp 4314 6
imp 4244 4315
imp 4316 6
imp 4261 4317
imp 4318 6
* 60 1184
s 4320
+ 4321 2
= 4322 114
imp 4323 6
all 4324
imp 4325 6
+ 119 4320
= 0 4327
imp 4328 6
all 4329
imp 4330 6
imp 4331 6
imp 4326 4332
imp 4333 6
imp 108 4334
imp 642 4335
all 4336
all 4337
imp 4338 678
imp 4339 6
imp 4340 6
imp 84 4341
imp 4342 6
imp 4343 6
all 4344
imp 4345 6
imp 4346 6
all 4347
imp 4348 6
* 904 461
s 4350
= 93 4351
imp 4352 6
all 4353
imp 4354 6
* 2 4351
+ 4356 60
= 1912 4357
imp 4358 6
all 4359
imp 4360 6
imp 4361 6
imp 4355 4362
imp 4363 6
imp 4364 710
imp 4365 6
imp 4366 6
imp 4349 4367
imp 4368 6
imp 4369 6
imp 638 4370
imp 4371 6
imp 4372 6
imp 4319 4373
imp 4374 6
imp 4375 6
imp 4255 4376
imp 4377 6
imp 4378 6
all 4379
imp 4380 6
imp 4381 6
all 4382
imp 4383 6
imp 4384 6
all 4385
imp 4386 6
imp 4387 6
all 4388
imp 4389 6
imp 4390 6
all 4391
imp 4392 6
imp 4240 4393
imp 4240 6
imp 4395 742
imp 4396 6
imp 4394 4397
imp 4398 6
imp 4399 766
imp 4400 6
imp 4401 6
imp 426 4402
imp 4403 6
imp 4404 6
all 4405
imp 4406 6
imp 4407 6
all 4408
imp 4409 6
imp 4236 4410
all 4411
imp 4412 6
imp 4232 4413
imp 4414 6
imp 4415 6
imp 390 4416
imp 4417 6
imp 4418 6
all 4419
imp 4420 6
imp 4421 6
all 4422
imp 4423 6
imp 4424 766
imp 4425 6
imp 4426 6
imp 426 4427
imp 4428 6
imp 4429 6
all 4430
imp 4431 6
imp 4432 6
all 4433
imp 4434 6
imp 817 4435
all 4436
imp 4437 6
imp 222 4438
imp 4439 6
imp 4440 6
imp 390 4441
imp 4442 6
imp 4443 6
all 4444
imp 4445 6
imp 4446 6
all 4447
imp 4448 6
imp 4449 793
imp 4220 4450
imp 4142 4451
all 4452
all 4453
all 4454
imp 3971 4455
= 11 819
imp 4457 6
all 4458
imp 4459 6
= 19 64
imp 4460 4461
= 827 10
imp 4463 6
all 4464
imp 4465 6
imp 4466 29
imp 4467 6
imp 4462 4468
imp 4469 6
* 36 163
s 4471
= 35 4472
imp 4473 6
all 4474
imp 4475 6
* 2 4472
+ 4477 18
= 134 4478
imp 4479 6
all 4480
imp 4481 6
imp 4482 6
imp 4476 4483
imp 4484 6
= 853 10
imp 4486 6
all 4487
imp 4488 6
imp 4489 61
= 63 690
imp 896 244
imp 4492 6
imp 4493 6
imp 4491 4494
imp 4495 6
imp 4496 6
all 4497
imp 4498 6
imp 4499 6
all 4500
imp 4501 6
imp 4502 6
all 4503
imp 4504 6
imp 4505 6
all 4506
imp 4507 6
imp 4460 4508
imp 4509 6
imp 4490 4510
imp 4511 6
imp 4512 302
imp 4513 6
imp 4514 6
imp 4485 4515
imp 4516 6
imp 4517 6
imp 4470 4518
imp 4519 6
imp 4520 6
all 4521
imp 4522 6
imp 4523 6
all 4524
imp 4525 6
imp 4526 6
all 4527
imp 4528 6
imp 4529 6
all 4530
imp 4531 6
imp 4512 357
imp 4533 6
imp 4534 6
imp 4485 4535
imp 4536 6
imp 4537 6
imp 4470 4538
imp 4539 6
imp 4540 6
all 4541
imp 4542 6
imp 4543 6
all 4544
imp 4545 6
imp 4546 6
all 4547
imp 4548 6
imp 4549 6
all 4550
imp 4551 6
= 429 163
imp 4553 6
all 4554
imp 4555 6
= 434 868
imp 4557 6
all 4558
imp 4559 6
= 439 459
imp 4560 4561
= 1158 64
imp 4563 6
all 4564
imp 4565 6
imp 4566 447
imp 4567 6
imp 4562 4568
imp 4569 6
= 1167 64
imp 4571 6
all 4572
imp 4573 6
imp 4574 29
= 458 1174
imp 1212 542
imp 4577 6
imp 4578 6
imp 4576 4579
imp 4580 6
imp 4581 6
all 4582
imp 4583 6
imp 4584 6
all 4585
imp 4586 6
imp 4587 6
all 4588
imp 4589 6
imp 4590 6
all 4591
imp 4592 6
imp 4560 4593
imp 4594 6
imp 4575 4595
imp 4596 6
* 171 498
s 4598
= 93 4599
imp 4600 6
all 4601
imp 4602 6
* 2 4599
+ 4604 60
= 469 4605
imp 4606 6
all 4607
imp 4608 6
imp 4609 6
imp 4603 4610
imp 4611 6
imp 4612 710
imp 4613 6
imp 4614 6
imp 689 4615
imp 4616 6
imp 4617 6
imp 638 4618
imp 4619 6
imp 4620 6
imp 4597 4621
imp 4622 6
imp 4623 6
imp 4570 4624
imp 4625 6
imp 4626 6
all 4627
imp 4628 6
imp 4629 6
all 4630
imp 4631 6
imp 4632 6
all 4633
imp 4634 6
imp 4635 6
all 4636
imp 4637 6
imp 4638 6
all 4639
imp 4640 6
imp 4556 4641
imp 4556 6
imp 4643 742
imp 4644 6
imp 4642 4645
imp 4646 6
imp 4647 766
imp 4648 6
imp 4649 6
imp 426 4650
imp 4651 6
imp 4652 6
all 4653
imp 4654 6
imp 4655 6
all 4656
imp 4657 6
imp 1142 4658
all 4659
imp 4660 6
imp 1138 4661
imp 4662 6
imp 4663 6
imp 390 4664
imp 4665 6
imp 4666 6
all 4667
imp 4668 6
imp 4669 6
all 4670
imp 4671 6
imp 4672 793
imp 4552 4673
imp 4532 4674
imp 9 4675
all 4676
all 4677
all 4678
all 4679
= 818 87
imp 4681 6
all 4682
imp 4683 6
= 824 690
imp 4684 4685
= 3557 17
imp 4687 6
all 4688
imp 4689 6
imp 4690 29
imp 4691 6
imp 4686 4692
imp 4693 6
* 836 459
s 4695
= 35 4696
imp 4697 6
all 4698
imp 4699 6
* 2 4696
+ 4701 18
= 868 4702
imp 4703 6
all 4704
imp 4705 6
imp 4706 6
imp 4700 4707
imp 4708 6
= 3566 17
imp 4710 6
all 4711
imp 4712 6
imp 4713 61
= 859 498
imp 3607 934
imp 4716 6
imp 4717 6
imp 4715 4718
imp 4719 6
imp 4720 6
all 4721
imp 4722 6
imp 4723 6
all 4724
imp 4725 6
imp 4726 6
all 4727
imp 4728 6
imp 4729 6
all 4730
imp 4731 6
imp 4684 4732
imp 4733 6
imp 4714 4734
imp 4735 6
imp 4736 991
imp 4737 6
imp 4738 6
imp 4709 4739
imp 4740 6
imp 4741 6
imp 4694 4742
imp 4743 6
imp 4744 6
all 4745
imp 4746 6
imp 4747 6
all 4748
imp 4749 6
imp 4750 6
all 4751
imp 4752 6
imp 4753 6
all 4754
imp 4755 6
imp 4756 766
imp 4757 6
imp 4758 6
imp 426 4759
imp 4760 6
imp 4761 6
all 4762
imp 4763 6
imp 4764 6
all 4765
imp 4766 6
imp 817 4767
all 4768
imp 4769 6
imp 813 4770
imp 4771 6
imp 4772 6
imp 390 4773
imp 4774 6
imp 4775 6
all 4776
imp 4777 6
imp 4778 6
all 4779
imp 4780 6
imp 4736 1081
imp 4782 6
imp 4783 6
imp 4709 4784
imp 4785 6
imp 4786 6
imp 4694 4787
imp 4788 6
imp 4789 6
all 4790
imp 4791 6
imp 4792 6
all 4793
imp 4794 6
imp 4795 6
all 4796
imp 4797 6
imp 4798 6
all 4799
imp 4800 6
imp 4801 766
imp 4802 6
imp 4803 6
imp 426 4804
imp 4805 6
imp 4806 6
all 4807
imp 4808 6
imp 4809 6
all 4810
imp 4811 6
imp 817 4812
all 4813
imp 4814 6
imp 1048 4815
imp 4816 6
imp 4817 6
imp 390 4818
imp 4819 6
imp 4820 6
all 4821
imp 4822 6
imp 4823 6
all 4824
imp 4825 6
= 35 137
imp 4827 6
all 4828
imp 4829 6
+ 142 18
= 75 4831
imp 4832 6
all 4833
imp 4834 6
imp 4835 6
imp 4830 4836
imp 4837 6
= 93 690
imp 4839 6
all 4840
imp 4841 6
= 1145 459
imp 4843 6
all 4844
imp 4845 6
= 1150 461
imp 4847 6
all 4848
imp 4849 6
= 1155 1174
imp 4850 4851
+ 461 2
= 4853 44
imp 4854 6
all 4855
imp 4856 6
imp 4857 447
imp 4858 6
imp 4852 4859
imp 4860 6
+ 3580 2
= 4862 44
imp 4863 6
all 4864
imp 4865 6
imp 4866 29
= 1173 1904
v n33
= 86 4869
imp 4870 6
all 4871
imp 4872 6
imp 4873 128
all 4874
all 4875
s 3148
* 4877 60
s 4878
= 133 4879
imp 4880 6
all 4881
imp 4882 6
* 2 4879
+ 4884 4
= 75 4885
imp 4886 6
all 4887
imp 4888 6
imp 4889 6
imp 4883 4890
imp 4891 6
imp 4892 6
imp 4876 4893
imp 4894 6
imp 4895 6
imp 84 4896
imp 4897 6
imp 4898 6
all 4899
imp 4900 6
imp 4901 6
all 4902
imp 4903 6
imp 4904 1250
imp 4905 6
imp 4906 6
imp 4868 4907
imp 4908 6
imp 4909 6
all 4910
imp 4911 6
imp 4912 6
all 4913
imp 4914 6
imp 4915 6
all 4916
imp 4917 6
imp 4918 6
all 4919
imp 4920 6
imp 4850 4921
imp 4922 6
imp 4867 4923
imp 4924 6
* 904 1912
s 4926
= 93 4927
imp 4928 6
all 4929
imp 4930 6
* 2 4927
+ 4932 60
= 1184 4933
imp 4934 6
all 4935
imp 4936 6
imp 4937 6
imp 4931 4938
imp 4939 6
imp 4940 710
imp 4941 6
imp 4942 6
imp 1301 4943
imp 4944 6
imp 4945 6
imp 638 4946
imp 4947 6
imp 4948 6
imp 4925 4949
imp 4950 6
imp 4951 6
imp 4861 4952
imp 4953 6
imp 4954 6
all 4955
imp 4956 6
imp 4957 6
all 4958
imp 4959 6
imp 4960 6
all 4961
imp 4962 6
imp 4963 6
all 4964
imp 4965 6
imp 4966 6
all 4967
imp 4968 6
imp 4846 4969
imp 4846 6
imp 4971 742
imp 4972 6
imp 4970 4973
imp 4974 6
imp 4975 766
imp 4976 6
imp 4977 6
imp 426 4978
imp 4979 6
imp 4980 6
all 4981
imp 4982 6
imp 4983 6
all 4984
imp 4985 6
imp 4842 4986
all 4987
imp 4988 6
imp 4838 4989
imp 4990 6
imp 4991 6
imp 390 4992
imp 4993 6
imp 4994 6
all 4995
imp 4996 6
imp 4997 6
all 4998
imp 4999 6
imp 5000 766
imp 5001 6
imp 5002 6
imp 426 5003
imp 5004 6
imp 5005 6
all 5006
imp 5007 6
imp 5008 6
all 5009
imp 5010 6
imp 817 5011
all 5012
imp 5013 6
imp 222 5014
imp 5015 6
imp 5016 6
imp 390 5017
imp 5018 6
imp 5019 6
all 5020
imp 5021 6
imp 5022 6
all 5023
imp 5024 6
imp 5025 793
imp 4826 5026
imp 4781 5027
all 5028
all 5029
all 5030
imp 4680 5031
all 5032
* 36 134
s 5034
= 35 5035
imp 5036 6
all 5037
imp 5038 6
* 2 5035
+ 5040 18
= 690 5041
imp 5042 6
all 5043
imp 5044 6
imp 5045 6
imp 5039 5046
imp 5047 6
imp 5048 305
imp 5049 6
imp 5050 6
imp 33 5051
imp 5052 6
imp 5053 6
all 5054
imp 5055 6
imp 5056 6
all 5057
imp 5058 6
imp 5059 6
all 5060
imp 5061 6
imp 5062 6
all 5063
imp 5064 6
imp 5048 360
imp 5066 6
imp 5067 6
imp 33 5068
imp 5069 6
imp 5070 6
all 5071
imp 5072 6
imp 5073 6
all 5074
imp 5075 6
imp 5076 6
all 5077
imp 5078 6
imp 5079 6
all 5080
imp 5081 6
* 171 469
s 5083
= 93 5084
imp 5085 6
all 5086
imp 5087 6
* 2 5084
+ 5089 60
= 1174 5090
imp 5091 6
all 5092
imp 5093 6
imp 5094 6
imp 5088 5095
imp 5096 6
imp 5097 710
imp 5098 6
imp 5099 6
imp 689 5100
imp 5101 6
imp 5102 6
imp 638 5103
imp 5104 6
imp 5105 6
imp 563 5106
imp 5107 6
imp 5108 6
imp 451 5109
imp 5110 6
imp 5111 6
all 5112
imp 5113 6
imp 5114 6
all 5115
imp 5116 6
imp 5117 6
all 5118
imp 5119 6
imp 5120 6
all 5121
imp 5122 6
imp 5123 6
all 5124
imp 5125 6
imp 433 5126
imp 5127 744
imp 5128 6
imp 5129 766
imp 5130 6
imp 5131 6
imp 426 5132
imp 5133 6
imp 5134 6
all 5135
imp 5136 6
imp 5137 6
all 5138
imp 5139 6
imp 411 5140
all 5141
imp 5142 6
imp 407 5143
imp 5144 6
imp 5145 6
imp 390 5146
imp 5147 6
imp 5148 6
all 5149
imp 5150 6
imp 5151 6
all 5152
imp 5153 6
imp 5154 793
imp 5082 5155
imp 5065 5156
imp 9 5157
all 5158
all 5159
all 5160
all 5161
* 836 868
s 5163
= 35 5164
imp 5165 6
all 5166
imp 5167 6
* 2 5164
+ 5169 18
= 498 5170
imp 5171 6
all 5172
imp 5173 6
imp 5174 6
imp 5168 5175
imp 5176 6
imp 5177 994
imp 5178 6
imp 5179 6
imp 835 5180
imp 5181 6
imp 5182 6
all 5183
imp 5184 6
imp 5185 6
all 5186
imp 5187 6
imp 5188 6
all 5189
imp 5190 6
imp 5191 6
all 5192
imp 5193 6
imp 5194 766
imp 5195 6
imp 5196 6
imp 426 5197
imp 5198 6
imp 5199 6
all 5200
imp 5201 6
imp 5202 6
all 5203
imp 5204 6
imp 817 5205
all 5206
imp 5207 6
imp 813 5208
imp 5209 6
imp 5210 6
imp 390 5211
imp 5212 6
imp 5213 6
all 5214
imp 5215 6
imp 5216 6
all 5217
imp 5218 6
imp 5177 1084
imp 5220 6
imp 5221 6
imp 835 5222
imp 5223 6
imp 5224 6
all 5225
imp 5226 6
imp 5227 6
all 5228
imp 5229 6
imp 5230 6
all 5231
imp 5232 6
imp 5233 6
all 5234
imp 5235 6
imp 5236 766
imp 5237 6
imp 5238 6
imp 426 5239
imp 5240 6
imp 5241 6
all 5242
imp 5243 6
imp 5244 6
all 5245
imp 5246 6
imp 817 5247
all 5248
imp 5249 6
imp 1048 5250
imp 5251 6
imp 5252 6
imp 390 5253
imp 5254 6
imp 5255 6
all 5256
imp 5257 6
imp 5258 6
all 5259
imp 5260 6
* 904 1184
s 5262
= 93 5263
imp 5264 6
all 5265
imp 5266 6
* 2 5263
+ 5268 60
= 1904 5269
imp 5270 6
all 5271
imp 5272 6
imp 5273 6
imp 5267 5274
imp 5275 6
imp 5276 710
imp 5277 6
imp 5278 6
imp 1301 5279
imp 5280 6
imp 5281 6
imp 638 5282
imp 5283 6
imp 5284 6
imp 1271 5285
imp 5286 6
imp 5287 6
imp 1166 5288
imp 5289 6
imp 5290 6
all 5291
imp 5292 6
imp 5293 6
all 5294
imp 5295 6
imp 5296 6
all 5297
imp 5298 6
imp 5299 6
all 5300
imp 5301 6
imp 5302 6
all 5303
imp 5304 6
imp 1149 5305
imp 5306 1349
imp 5307 6
imp 5308 766
imp 5309 6
imp 5310 6
imp 426 5311
imp 5312 6
imp 5313 6
all 5314
imp 5315 6
imp 5316 6
all 5317
imp 5318 6
imp 1142 5319
all 5320
imp 5321 6
imp 1138 5322
imp 5323 6
imp 5324 6
imp 390 5325
imp 5326 6
imp 5327 6
all 5328
imp 5329 6
imp 5330 6
all 5331
imp 5332 6
imp 5333 766
imp 5334 6
imp 5335 6
imp 426 5336
imp 5337 6
imp 5338 6
all 5339
imp 5340 6
imp 5341 6
all 5342
imp 5343 6
imp 817 5344
all 5345
imp 5346 6
imp 222 5347
imp 5348 6
imp 5349 6
imp 390 5350
imp 5351 6
imp 5352 6
all 5353
imp 5354 6
imp 5355 6
all 5356
imp 5357 6
imp 5358 793
imp 5261 5359
imp 5219 5360
all 5361
all 5362
all 5363
imp 5162 5364
all 5365
all 5366
= 87 46
imp 5368 6
all 5369
imp 5370 6
imp 5371 6
imp 43 5372
imp 5373 6
imp 5374 305
imp 5375 6
imp 5376 6
imp 33 5377
imp 5378 6
imp 5379 6
all 5380
imp 5381 6
imp 5382 6
all 5383
imp 5384 6
imp 5385 6
all 5386
imp 5387 6
imp 5388 6
all 5389
imp 5390 6
imp 5374 360
imp 5392 6
imp 5393 6
imp 33 5394
imp 5395 6
imp 5396 6
all 5397
imp 5398 6
imp 5399 6
all 5400
imp 5401 6
imp 5402 6
all 5403
imp 5404 6
imp 5405 6
all 5406
imp 5407 6
= 461 698
imp 5409 6
all 5410
imp 5411 6
imp 5412 6
imp 696 5413
imp 5414 6
imp 5415 710
imp 5416 6
imp 5417 6
imp 689 5418
imp 5419 6
imp 5420 6
imp 638 5421
imp 5422 6
imp 5423 6
imp 563 5424
imp 5425 6
imp 5426 6
imp 451 5427
imp 5428 6
imp 5429 6
all 5430
imp 5431 6
imp 5432 6
all 5433
imp 5434 6
imp 5435 6
all 5436
imp 5437 6
imp 5438 6
all 5439
imp 5440 6
imp 5441 6
all 5442
imp 5443 6
imp 433 5444
imp 5445 744
imp 5446 6
imp 5447 766
imp 5448 6
imp 5449 6
imp 426 5450
imp 5451 6
imp 5452 6
all 5453
imp 5454 6
imp 5455 6
all 5456
imp 5457 6
imp 411 5458
all 5459
imp 5460 6
imp 407 5461
imp 5462 6
imp 5463 6
imp 390 5464
imp 5465 6
imp 5466 6
all 5467
imp 5468 6
imp 5469 6
all 5470
imp 5471 6
imp 5472 793
imp 5408 5473
imp 5391 5474
imp 9 5475
all 5476
all 5477
all 5478
all 5479
= 469 844
imp 5481 6
all 5482
imp 5483 6
imp 5484 6
imp 842 5485
imp 5486 6
imp 5487 994
imp 5488 6
imp 5489 6
imp 835 5490
imp 5491 6
imp 5492 6
all 5493
imp 5494 6
imp 5495 6
all 5496
imp 5497 6
imp 5498 6
all 5499
imp 5500 6
imp 5501 6
all 5502
imp 5503 6
imp 5504 766
imp 5505 6
imp 5506 6
imp 426 5507
imp 5508 6
imp 5509 6
all 5510
imp 5511 6
imp 5512 6
all 5513
imp 5514 6
imp 817 5515
all 5516
imp 5517 6
imp 813 5518
imp 5519 6
imp 5520 6
imp 390 5521
imp 5522 6
imp 5523 6
all 5524
imp 5525 6
imp 5526 6
all 5527
imp 5528 6
imp 5487 1084
imp 5530 6
imp 5531 6
imp 835 5532
imp 5533 6
imp 5534 6
all 5535
imp 5536 6
imp 5537 6
all 5538
imp 5539 6
imp 5540 6
all 5541
imp 5542 6
imp 5543 6
all 5544
imp 5545 6
imp 5546 766
imp 5547 6
imp 5548 6
imp 426 5549
imp 5550 6
imp 5551 6
all 5552
imp 5553 6
imp 5554 6
all 5555
imp 5556 6
imp 817 5557
all 5558
imp 5559 6
imp 1048 5560
imp 5561 6
imp 5562 6
imp 390 5563
imp 5564 6
imp 5565 6
all 5566
imp 5567 6
imp 5568 6
all 5569
imp 5570 6
= 1176 1309
imp 5572 6
all 5573
imp 5574 6
imp 5575 6
imp 1307 5576
imp 5577 6
imp 5578 710
imp 5579 6
imp 5580 6
imp 1301 5581
imp 5582 6
imp 5583 6
imp 638 5584
imp 5585 6
imp 5586 6
imp 1271 5587
imp 5588 6
imp 5589 6
imp 1166 5590
imp 5591 6
imp 5592 6
all 5593
imp 5594 6
imp 5595 6
all 5596
imp 5597 6
imp 5598 6
all 5599
imp 5600 6
imp 5601 6
all 5602
imp 5603 6
imp 5604 6
all 5605
imp 5606 6
imp 1149 5607
imp 5608 1349
imp 5609 6
imp 5610 766
imp 5611 6
imp 5612 6
imp 426 5613
imp 5614 6
imp 5615 6
all 5616
imp 5617 6
imp 5618 6
all 5619
imp 5620 6
imp 1142 5621
all 5622
imp 5623 6
imp 1138 5624
imp 5625 6
imp 5626 6
imp 390 5627
imp 5628 6
imp 5629 6
all 5630
imp 5631 6
imp 5632 6
all 5633
imp 5634 6
imp 5635 766
imp 5636 6
imp 5637 6
imp 426 5638
imp 5639 6
imp 5640 6
all 5641
imp 5642 6
imp 5643 6
all 5644
imp 5645 6
imp 817 5646
all 5647
imp 5648 6
imp 222 5649
imp 5650 6
imp 5651 6
imp 390 5652
imp 5653 6
imp 5654 6
all 5655
imp 5656 6
imp 5657 6
all 5658
imp 5659 6
imp 5660 793
imp 5571 5661
imp 5529 5662
all 5663
all 5664
all 5665
imp 5480 5666
all 5667
all 5668
all 5669
hyp
mp 1413 5671 5671
spec 1412 206 5672
spec 5670 4 5673
spec 5367 0 5674
spec 5033 18 5675
spec 4456 0 5676
= 133 20
imp 5678 6
all 5679
imp 5680 6
+ 391 2
= 5682 64
imp 5683 6
all 5684
imp 5685 6
= 1143 44
imp 5686 5687
= 434 391
imp 5689 6
all 5690
imp 5691 6
imp 5692 29
imp 5693 6
imp 5688 5694
imp 5695 6
* 392 819
s 5697
= 35 5698
imp 5699 6
all 5700
imp 5701 6
* 2 5698
+ 5703 18
= 163 5704
imp 5705 6
all 5706
imp 5707 6
imp 5708 6
imp 5702 5709
imp 5710 6
= 2133 391
imp 5712 6
all 5713
imp 5714 6
imp 5715 61
+ 37 18
= 5717 134
= 86 134
imp 5719 6
all 5720
imp 5721 6
imp 5722 128
all 5723
all 5724
= 3 3104
imp 5726 6
all 5727
imp 5728 6
+ 3109 0
= 75 5730
imp 5731 6
all 5732
imp 5733 6
imp 5734 6
imp 5729 5735
imp 5736 6
imp 5737 6
imp 5725 5738
imp 5739 6
imp 5740 6
imp 84 5741
imp 5742 6
imp 5743 6
all 5744
imp 5745 6
imp 5746 6
all 5747
imp 5748 6
imp 5749 241
imp 5750 6
imp 5751 6
imp 2163 5752
imp 5753 6
imp 5754 6
imp 5718 5755
imp 5756 6
imp 5757 6
all 5758
imp 5759 6
imp 5760 6
all 5761
imp 5762 6
imp 5763 6
all 5764
imp 5765 6
imp 5766 6
all 5767
imp 5768 6
imp 5686 5769
imp 5770 6
imp 5716 5771
imp 5772 6
imp 2214 299
imp 5774 6
imp 5775 6
imp 5773 5776
imp 5777 6
imp 5778 6
imp 5711 5779
imp 5780 6
imp 5781 6
imp 5696 5782
imp 5783 6
imp 5784 6
all 5785
imp 5786 6
imp 5787 6
all 5788
imp 5789 6
imp 5790 6
all 5791
imp 5792 6
imp 5793 6
all 5794
imp 5795 6
= 17 297
imp 5797 6
imp 2304 5798
imp 5799 6
imp 5800 6
imp 5773 5801
imp 5802 6
imp 5803 6
imp 5711 5804
imp 5805 6
imp 5806 6
imp 5696 5807
imp 5808 6
imp 5809 6
all 5810
imp 5811 6
imp 5812 6
all 5813
imp 5814 6
imp 5815 6
all 5816
imp 5817 6
imp 5818 6
all 5819
imp 5820 6
s 859
+ 5822 2
= 5823 819
imp 5824 6
all 5825
imp 5826 6
= 827 459
imp 5828 6
all 5829
imp 5830 6
+ 64 0
= 5832 87
imp 5831 5833
= 1888 819
imp 5835 6
all 5836
imp 5837 6
imp 5838 447
imp 5839 6
imp 5834 5840
imp 5841 6
= 1897 819
imp 5843 6
all 5844
imp 5845 6
imp 5846 29
+ 690 18
= 5848 469
= 3 871
imp 5850 6
all 5851
imp 5852 6
+ 876 0
= 75 5854
imp 5855 6
all 5856
imp 5857 6
imp 5858 6
imp 5853 5859
imp 5860 6
imp 5861 6
imp 867 5862
imp 5863 6
imp 5864 6
imp 84 5865
imp 5866 6
imp 5867 6
all 5868
imp 5869 6
imp 5870 6
all 5871
imp 5872 6
imp 5873 539
imp 5874 6
imp 5875 6
imp 1940 5876
imp 5877 6
imp 5878 6
imp 5849 5879
imp 5880 6
imp 5881 6
all 5882
imp 5883 6
imp 5884 6
all 5885
imp 5886 6
imp 5887 6
all 5888
imp 5889 6
imp 5890 6
all 5891
imp 5892 6
imp 5831 5893
imp 5894 6
imp 5847 5895
imp 5896 6
* 852 868
s 5898
= 93 5899
imp 5900 6
all 5901
imp 5902 6
* 2 5899
+ 5904 60
= 498 5905
imp 5906 6
all 5907
imp 5908 6
imp 5909 6
imp 5903 5910
imp 5911 6
imp 5912 710
imp 5913 6
imp 5914 6
imp 1991 5915
imp 5916 6
imp 5917 6
imp 638 5918
imp 5919 6
imp 5920 6
imp 5897 5921
imp 5922 6
imp 5923 6
imp 5842 5924
imp 5925 6
imp 5926 6
all 5927
imp 5928 6
imp 5929 6
all 5930
imp 5931 6
imp 5932 6
all 5933
imp 5934 6
imp 5935 6
all 5936
imp 5937 6
imp 5938 6
all 5939
imp 5940 6
imp 5827 5941
imp 5827 6
imp 5943 742
imp 5944 6
imp 5942 5945
imp 5946 6
imp 5947 766
imp 5948 6
imp 5949 6
imp 426 5950
imp 5951 6
imp 5952 6
all 5953
imp 5954 6
imp 5955 6
all 5956
imp 5957 6
imp 1877 5958
all 5959
imp 5960 6
imp 1873 5961
imp 5962 6
imp 5963 6
imp 390 5964
imp 5965 6
imp 5966 6
all 5967
imp 5968 6
imp 5969 6
all 5970
imp 5971 6
= 18 1824
imp 5972 5973
imp 5821 5974
imp 5796 5975
imp 5681 5976
= 2379 12
imp 5978 6
all 5979
imp 5980 6
= 1425 819
imp 5982 6
all 5983
imp 5984 6
= 427 64
imp 5985 5986
= 827 20
imp 5988 6
all 5989
imp 5990 6
imp 5991 29
imp 5992 6
imp 5987 5993
imp 5994 6
* 662 163
s 5996
= 35 5997
imp 5998 6
all 5999
imp 6000 6
* 2 5997
+ 6002 18
= 134 6003
imp 6004 6
all 6005
imp 6006 6
imp 6007 6
imp 6001 6008
imp 6009 6
= 853 20
imp 6011 6
all 6012
imp 6013 6
imp 6014 61
+ 44 18
= 6016 690
= 3 1465
imp 6018 6
all 6019
imp 6020 6
+ 1470 0
= 75 6022
imp 6023 6
all 6024
imp 6025 6
imp 6026 6
imp 6021 6027
imp 6028 6
imp 6029 6
imp 1462 6030
imp 6031 6
imp 6032 6
imp 84 6033
imp 6034 6
imp 6035 6
all 6036
imp 6037 6
imp 6038 6
all 6039
imp 6040 6
imp 6041 241
imp 6042 6
imp 6043 6
imp 896 6044
imp 6045 6
imp 6046 6
imp 6017 6047
imp 6048 6
imp 6049 6
all 6050
imp 6051 6
imp 6052 6
all 6053
imp 6054 6
imp 6055 6
all 6056
imp 6057 6
imp 6058 6
all 6059
imp 6060 6
imp 5985 6061
imp 6062 6
imp 6015 6063
imp 6064 6
imp 1078 5798
imp 6066 6
imp 6067 6
imp 6065 6068
imp 6069 6
imp 6070 6
imp 6010 6071
imp 6072 6
imp 6073 6
imp 5995 6074
imp 6075 6
imp 6076 6
all 6077
imp 6078 6
imp 6079 6
all 6080
imp 6081 6
imp 6082 6
all 6083
imp 6084 6
imp 6085 6
all 6086
imp 6087 6
imp 986 354
imp 6089 6
imp 6090 6
imp 6065 6091
imp 6092 6
imp 6093 6
imp 6010 6094
imp 6095 6
imp 6096 6
imp 5995 6097
imp 6098 6
imp 6099 6
all 6100
imp 6101 6
imp 6102 6
all 6103
imp 6104 6
imp 6105 6
all 6106
imp 6107 6
imp 6108 6
all 6109
imp 6110 6
s 63
+ 6112 2
= 6113 163
imp 6114 6
all 6115
imp 6116 6
= 1647 868
imp 6118 6
all 6119
imp 6120 6
+ 819 0
= 6122 459
imp 6121 6123
= 1158 163
imp 6125 6
all 6126
imp 6127 6
imp 6128 447
imp 6129 6
imp 6124 6130
imp 6131 6
= 1167 163
imp 6133 6
all 6134
imp 6135 6
imp 6136 29
+ 87 18
= 6138 1174
= 3 1672
imp 6140 6
all 6141
imp 6142 6
+ 1677 0
= 75 6144
imp 6145 6
all 6146
imp 6147 6
imp 6148 6
imp 6143 6149
imp 6150 6
imp 6151 6
imp 1669 6152
imp 6153 6
imp 6154 6
imp 84 6155
imp 6156 6
imp 6157 6
all 6158
imp 6159 6
imp 6160 6
all 6161
imp 6162 6
imp 6163 539
imp 6164 6
imp 6165 6
imp 1212 6166
imp 6167 6
imp 6168 6
imp 6139 6169
imp 6170 6
imp 6171 6
all 6172
imp 6173 6
imp 6174 6
all 6175
imp 6176 6
imp 6177 6
all 6178
imp 6179 6
imp 6180 6
all 6181
imp 6182 6
imp 6121 6183
imp 6184 6
imp 6137 6185
imp 6186 6
* 1463 498
s 6188
= 93 6189
imp 6190 6
all 6191
imp 6192 6
* 2 6189
+ 6194 60
= 469 6195
imp 6196 6
all 6197
imp 6198 6
imp 6199 6
imp 6193 6200
imp 6201 6
imp 6202 710
imp 6203 6
imp 6204 6
imp 1301 6205
imp 6206 6
imp 6207 6
imp 638 6208
imp 6209 6
imp 6210 6
imp 6187 6211
imp 6212 6
imp 6213 6
imp 6132 6214
imp 6215 6
imp 6216 6
all 6217
imp 6218 6
imp 6219 6
all 6220
imp 6221 6
imp 6222 6
all 6223
imp 6224 6
imp 6225 6
all 6226
imp 6227 6
imp 6228 6
all 6229
imp 6230 6
imp 6117 6231
imp 6117 6
imp 6233 742
imp 6234 6
imp 6232 6235
imp 6236 6
imp 6237 766
imp 6238 6
imp 6239 6
imp 426 6240
imp 6241 6
imp 6242 6
all 6243
imp 6244 6
imp 6245 6
all 6246
imp 6247 6
imp 1142 6248
all 6249
imp 6250 6
imp 1138 6251
imp 6252 6
imp 6253 6
imp 390 6254
imp 6255 6
imp 6256 6
all 6257
imp 6258 6
imp 6259 6
all 6260
imp 6261 6
= 60 2420
imp 6262 6263
imp 6111 6264
imp 6088 6265
imp 5981 6266
all 6267
+ 836 2
= 6269 37
imp 6270 6
all 6271
imp 6272 6
= 23 163
imp 6274 6
all 6275
imp 6276 6
= 859 819
imp 6277 6278
= 1647 12
imp 6280 6
all 6281
imp 6282 6
imp 6283 29
imp 6284 6
imp 6279 6285
imp 6286 6
* 54 134
s 6288
= 35 6289
imp 6290 6
all 6291
imp 6292 6
* 2 6289
+ 6294 18
= 690 6295
imp 6296 6
all 6297
imp 6298 6
imp 6299 6
imp 6293 6300
imp 6301 6
= 1656 12
imp 6303 6
all 6304
imp 6305 6
imp 6306 61
+ 64 18
= 6308 87
= 3 137
imp 6310 6
all 6311
imp 6312 6
+ 142 0
= 75 6314
imp 6315 6
all 6316
imp 6317 6
imp 6318 6
imp 6313 6319
imp 6320 6
imp 6321 6
imp 131 6322
imp 6323 6
imp 6324 6
imp 84 6325
imp 6326 6
imp 6327 6
all 6328
imp 6329 6
imp 6330 6
all 6331
imp 6332 6
imp 6333 241
imp 6334 6
imp 6335 6
imp 1697 6336
imp 6337 6
imp 6338 6
imp 6309 6339
imp 6340 6
imp 6341 6
all 6342
imp 6343 6
imp 6344 6
all 6345
imp 6346 6
imp 6347 6
all 6348
imp 6349 6
imp 6350 6
all 6351
imp 6352 6
imp 6277 6353
imp 6354 6
imp 6307 6355
imp 6356 6
imp 2596 299
imp 6358 6
imp 6359 6
imp 6357 6360
imp 6361 6
imp 6362 6
imp 6302 6363
imp 6364 6
imp 6365 6
imp 6287 6366
imp 6367 6
imp 6368 6
all 6369
imp 6370 6
imp 6371 6
all 6372
imp 6373 6
imp 6374 6
all 6375
imp 6376 6
imp 6377 6
all 6378
imp 6379 6
imp 2522 354
imp 6381 6
imp 6382 6
imp 6357 6383
imp 6384 6
imp 6385 6
imp 6302 6386
imp 6387 6
imp 6388 6
imp 6287 6389
imp 6390 6
imp 6391 6
all 6392
imp 6393 6
imp 6394 6
all 6395
imp 6396 6
imp 6397 6
all 6398
imp 6399 6
imp 6400 6
all 6401
imp 6402 6
s 5717
+ 6404 2
= 6405 134
imp 6406 6
all 6407
imp 6408 6
= 442 498
imp 6410 6
all 6411
imp 6412 6
+ 163 0
= 6414 868
imp 6413 6415
= 2671 134
imp 6417 6
all 6418
imp 6419 6
imp 6420 447
imp 6421 6
imp 6416 6422
imp 6423 6
= 2680 134
imp 6425 6
all 6426
imp 6427 6
imp 6428 29
+ 459 18
= 6430 461
= 3 472
imp 6432 6
all 6433
imp 6434 6
+ 477 0
= 75 6436
imp 6437 6
all 6438
imp 6439 6
imp 6440 6
imp 6435 6441
imp 6442 6
imp 6443 6
imp 468 6444
imp 6445 6
imp 6446 6
imp 84 6447
imp 6448 6
imp 6449 6
all 6450
imp 6451 6
imp 6452 6
all 6453
imp 6454 6
imp 6455 539
imp 6456 6
imp 6457 6
imp 2722 6458
imp 6459 6
imp 6460 6
imp 6431 6461
imp 6462 6
imp 6463 6
all 6464
imp 6465 6
imp 6466 6
all 6467
imp 6468 6
imp 6469 6
all 6470
imp 6471 6
imp 6472 6
all 6473
imp 6474 6
imp 6413 6475
imp 6476 6
imp 6429 6477
imp 6478 6
* 135 469
s 6480
= 93 6481
imp 6482 6
all 6483
imp 6484 6
* 2 6481
+ 6486 60
= 1174 6487
imp 6488 6
all 6489
imp 6490 6
imp 6491 6
imp 6485 6492
imp 6493 6
imp 6494 710
imp 6495 6
imp 6496 6
imp 2773 6497
imp 6498 6
imp 6499 6
imp 638 6500
imp 6501 6
imp 6502 6
imp 6479 6503
imp 6504 6
imp 6505 6
imp 6424 6506
imp 6507 6
imp 6508 6
all 6509
imp 6510 6
imp 6511 6
all 6512
imp 6513 6
imp 6514 6
all 6515
imp 6516 6
imp 6517 6
all 6518
imp 6519 6
imp 6520 6
all 6521
imp 6522 6
imp 6409 6523
imp 6409 6
imp 6525 742
imp 6526 6
imp 6524 6527
imp 6528 6
imp 6529 766
imp 6530 6
imp 6531 6
imp 426 6532
imp 6533 6
imp 6534 6
all 6535
imp 6536 6
imp 6537 6
all 6538
imp 6539 6
imp 2660 6540
all 6541
imp 6542 6
imp 2656 6543
imp 6544 6
imp 6545 6
imp 390 6546
imp 6547 6
imp 6548 6
all 6549
imp 6550 6
imp 6551 6
all 6552
imp 6553 6
imp 6554 1825
imp 6403 6555
imp 6380 6556
imp 6273 6557
all 6558
all 6559
= 3 44
imp 6561 6
all 6562
imp 6563 6
= 11 134
imp 6565 6
all 6566
imp 6567 6
= 19 163
imp 6568 6569
= 442 10
imp 6571 6
all 6572
imp 6573 6
imp 6574 29
imp 6575 6
imp 6570 6576
imp 6577 6
* 36 690
s 6579
= 35 6580
imp 6581 6
all 6582
imp 6583 6
* 2 6580
+ 6585 18
= 87 6586
imp 6587 6
all 6588
imp 6589 6
imp 6590 6
imp 6584 6591
imp 6592 6
= 452 10
imp 6594 6
all 6595
imp 6596 6
imp 6597 61
= 63 459
imp 497 244
imp 6600 6
imp 6601 6
imp 6599 6602
imp 6603 6
imp 6604 6
all 6605
imp 6606 6
imp 6607 6
all 6608
imp 6609 6
imp 6610 6
all 6611
imp 6612 6
imp 6613 6
all 6614
imp 6615 6
imp 6568 6616
imp 6617 6
imp 6598 6618
imp 6619 6
imp 3042 299
imp 6621 6
imp 6622 6
imp 6620 6623
imp 6624 6
imp 6625 6
imp 6593 6626
imp 6627 6
imp 6628 6
imp 6578 6629
imp 6630 6
imp 6631 6
all 6632
imp 6633 6
imp 6634 6
all 6635
imp 6636 6
imp 6637 6
all 6638
imp 6639 6
imp 6640 6
all 6641
imp 6642 6
imp 2980 354
imp 6644 6
imp 6645 6
imp 6620 6646
imp 6647 6
imp 6648 6
imp 6593 6649
imp 6650 6
imp 6651 6
imp 6578 6652
imp 6653 6
imp 6654 6
all 6655
imp 6656 6
imp 6657 6
all 6658
imp 6659 6
imp 6660 6
all 6661
imp 6662 6
imp 6663 6
all 6664
imp 6665 6
= 429 690
imp 6667 6
all 6668
imp 6669 6
= 434 469
imp 6671 6
all 6672
imp 6673 6
= 439 498
imp 6674 6675
= 3132 64
imp 6677 6
all 6678
imp 6679 6
imp 6680 447
imp 6681 6
imp 6676 6682
imp 6683 6
= 3141 64
imp 6685 6
all 6686
imp 6687 6
imp 6688 29
= 458 1912
imp 3183 542
imp 6691 6
imp 6692 6
imp 6690 6693
imp 6694 6
imp 6695 6
all 6696
imp 6697 6
imp 6698 6
all 6699
imp 6700 6
imp 6701 6
all 6702
imp 6703 6
imp 6704 6
all 6705
imp 6706 6
imp 6674 6707
imp 6708 6
imp 6689 6709
imp 6710 6
* 171 1174
s 6712
= 93 6713
imp 6714 6
all 6715
imp 6716 6
* 2 6713
+ 6718 60
= 461 6719
imp 6720 6
all 6721
imp 6722 6
imp 6723 6
imp 6717 6724
imp 6725 6
imp 6726 710
imp 6727 6
imp 6728 6
imp 3234 6729
imp 6730 6
imp 6731 6
imp 638 6732
imp 6733 6
imp 6734 6
imp 6711 6735
imp 6736 6
imp 6737 6
imp 6684 6738
imp 6739 6
imp 6740 6
all 6741
imp 6742 6
imp 6743 6
all 6744
imp 6745 6
imp 6746 6
all 6747
imp 6748 6
imp 6749 6
all 6750
imp 6751 6
imp 6752 6
all 6753
imp 6754 6
imp 6670 6755
imp 6670 6
imp 6757 742
imp 6758 6
imp 6756 6759
imp 6760 6
imp 6761 766
imp 6762 6
imp 6763 6
imp 426 6764
imp 6765 6
imp 6766 6
all 6767
imp 6768 6
imp 6769 6
all 6770
imp 6771 6
imp 3121 6772
all 6773
imp 6774 6
imp 3117 6775
imp 6776 6
imp 6777 6
imp 390 6778
imp 6779 6
imp 6780 6
all 6781
imp 6782 6
imp 6783 6
all 6784
imp 6785 6
imp 6786 1825
imp 6666 6787
imp 6643 6788
imp 6564 6789
all 6790
all 6791
all 6792
= 3 64
imp 6794 6
all 6795
imp 6796 6
= 11 690
imp 6798 6
all 6799
imp 6800 6
= 19 134
imp 6801 6802
= 3978 10
imp 6804 6
all 6805
imp 6806 6
imp 6807 29
imp 6808 6
imp 6803 6809
imp 6810 6
* 36 87
s 6812
= 35 6813
imp 6814 6
all 6815
imp 6816 6
* 2 6813
+ 6818 18
= 459 6819
imp 6820 6
all 6821
imp 6822 6
imp 6823 6
imp 6817 6824
imp 6825 6
= 4002 10
imp 6827 6
all 6828
imp 6829 6
imp 6830 61
= 63 868
imp 4043 244
imp 6833 6
imp 6834 6
imp 6832 6835
imp 6836 6
imp 6837 6
all 6838
imp 6839 6
imp 6840 6
all 6841
imp 6842 6
imp 6843 6
all 6844
imp 6845 6
imp 6846 6
all 6847
imp 6848 6
imp 6801 6849
imp 6850 6
imp 6831 6851
imp 6852 6
imp 6853 1544
imp 6854 6
imp 6855 6
imp 6826 6856
imp 6857 6
imp 6858 6
imp 6811 6859
imp 6860 6
imp 6861 6
all 6862
imp 6863 6
imp 6864 6
all 6865
imp 6866 6
imp 6867 6
all 6868
imp 6869 6
imp 6870 6
all 6871
imp 6872 6
imp 6853 1597
imp 6874 6
imp 6875 6
imp 6826 6876
imp 6877 6
imp 6878 6
imp 6811 6879
imp 6880 6
imp 6881 6
all 6882
imp 6883 6
imp 6884 6
all 6885
imp 6886 6
imp 6887 6
all 6888
imp 6889 6
imp 6890 6
all 6891
imp 6892 6
= 429 87
imp 6894 6
all 6895
imp 6896 6
= 434 1174
imp 6898 6
all 6899
imp 6900 6
= 439 469
imp 6901 6902
= 4247 64
imp 6904 6
all 6905
imp 6906 6
imp 6907 447
imp 6908 6
imp 6903 6909
imp 6910 6
= 4256 64
imp 6912 6
all 6913
imp 6914 6
imp 6915 29
= 458 1184
imp 4298 542
imp 6918 6
imp 6919 6
imp 6917 6920
imp 6921 6
imp 6922 6
all 6923
imp 6924 6
imp 6925 6
all 6926
imp 6927 6
imp 6928 6
all 6929
imp 6930 6
imp 6931 6
all 6932
imp 6933 6
imp 6901 6934
imp 6935 6
imp 6916 6936
imp 6937 6
* 171 461
s 6939
= 93 6940
imp 6941 6
all 6942
imp 6943 6
* 2 6940
+ 6945 60
= 1912 6946
imp 6947 6
all 6948
imp 6949 6
imp 6950 6
imp 6944 6951
imp 6952 6
imp 6953 710
imp 6954 6
imp 6955 6
imp 1748 6956
imp 6957 6
imp 6958 6
imp 638 6959
imp 6960 6
imp 6961 6
imp 6938 6962
imp 6963 6
imp 6964 6
imp 6911 6965
imp 6966 6
imp 6967 6
all 6968
imp 6969 6
imp 6970 6
all 6971
imp 6972 6
imp 6973 6
all 6974
imp 6975 6
imp 6976 6
all 6977
imp 6978 6
imp 6979 6
all 6980
imp 6981 6
imp 6897 6982
imp 6897 6
imp 6984 742
imp 6985 6
imp 6983 6986
imp 6987 6
imp 6988 766
imp 6989 6
imp 6990 6
imp 426 6991
imp 6992 6
imp 6993 6
all 6994
imp 6995 6
imp 6996 6
all 6997
imp 6998 6
imp 4236 6999
all 7000
imp 7001 6
imp 4232 7002
imp 7003 6
imp 7004 6
imp 390 7005
imp 7006 6
imp 7007 6
all 7008
imp 7009 6
imp 7010 6
all 7011
imp 7012 6
imp 7013 1825
imp 6893 7014
imp 6873 7015
imp 6797 7016
all 7017
all 7018
all 7019
all 7020
* 36 459
s 7022
= 35 7023
imp 7024 6
all 7025
imp 7026 6
* 2 7023
+ 7028 18
= 868 7029
imp 7030 6
all 7031
imp 7032 6
imp 7033 6
imp 7027 7034
imp 7035 6
imp 7036 1547
imp 7037 6
imp 7038 6
imp 1433 7039
imp 7040 6
imp 7041 6
all 7042
imp 7043 6
imp 7044 6
all 7045
imp 7046 6
imp 7047 6
all 7048
imp 7049 6
imp 7050 6
all 7051
imp 7052 6
imp 7036 1600
imp 7054 6
imp 7055 6
imp 1433 7056
imp 7057 6
imp 7058 6
all 7059
imp 7060 6
imp 7061 6
all 7062
imp 7063 6
imp 7064 6
all 7065
imp 7066 6
imp 7067 6
all 7068
imp 7069 6
* 171 1912
s 7071
= 93 7072
imp 7073 6
all 7074
imp 7075 6
* 2 7072
+ 7077 60
= 1184 7078
imp 7079 6
all 7080
imp 7081 6
imp 7082 6
imp 7076 7083
imp 7084 6
imp 7085 710
imp 7086 6
imp 7087 6
imp 1748 7088
imp 7089 6
imp 7090 6
imp 638 7091
imp 7092 6
imp 7093 6
imp 1718 7094
imp 7095 6
imp 7096 6
imp 1655 7097
imp 7098 6
imp 7099 6
all 7100
imp 7101 6
imp 7102 6
all 7103
imp 7104 6
imp 7105 6
all 7106
imp 7107 6
imp 7108 6
all 7109
imp 7110 6
imp 7111 6
all 7112
imp 7113 6
imp 1640 7114
imp 7115 1796
imp 7116 6
imp 7117 766
imp 7118 6
imp 7119 6
imp 426 7120
imp 7121 6
imp 7122 6
all 7123
imp 7124 6
imp 7125 6
all 7126
imp 7127 6
imp 1636 7128
all 7129
imp 7130 6
imp 1632 7131
imp 7132 6
imp 7133 6
imp 390 7134
imp 7135 6
imp 7136 6
all 7137
imp 7138 6
imp 7139 6
all 7140
imp 7141 6
imp 7142 1825
imp 7070 7143
imp 7053 7144
imp 1418 7145
all 7146
all 7147
all 7148
all 7149
all 7150
= 498 1441
imp 7152 6
all 7153
imp 7154 6
imp 7155 6
imp 1439 7156
imp 7157 6
imp 7158 1547
imp 7159 6
imp 7160 6
imp 1433 7161
imp 7162 6
imp 7163 6
all 7164
imp 7165 6
imp 7166 6
all 7167
imp 7168 6
imp 7169 6
all 7170
imp 7171 6
imp 7172 6
all 7173
imp 7174 6
imp 7158 1600
imp 7176 6
imp 7177 6
imp 1433 7178
imp 7179 6
imp 7180 6
all 7181
imp 7182 6
imp 7183 6
all 7184
imp 7185 6
imp 7186 6
all 7187
imp 7188 6
imp 7189 6
all 7190
imp 7191 6
= 1904 1756
imp 7193 6
all 7194
imp 7195 6
imp 7196 6
imp 1754 7197
imp 7198 6
imp 7199 710
imp 7200 6
imp 7201 6
imp 1748 7202
imp 7203 6
imp 7204 6
imp 638 7205
imp 7206 6
imp 7207 6
imp 1718 7208
imp 7209 6
imp 7210 6
imp 1655 7211
imp 7212 6
imp 7213 6
all 7214
imp 7215 6
imp 7216 6
all 7217
imp 7218 6
imp 7219 6
all 7220
imp 7221 6
imp 7222 6
all 7223
imp 7224 6
imp 7225 6
all 7226
imp 7227 6
imp 1640 7228
imp 7229 1796
imp 7230 6
imp 7231 766
imp 7232 6
imp 7233 6
imp 426 7234
imp 7235 6
imp 7236 6
all 7237
imp 7238 6
imp 7239 6
all 7240
imp 7241 6
imp 1636 7242
all 7243
imp 7244 6
imp 1632 7245
imp 7246 6
imp 7247 6
imp 390 7248
imp 7249 6
imp 7250 6
all 7251
imp 7252 6
imp 7253 6
all 7254
imp 7255 6
imp 7256 1825
imp 7192 7257
imp 7175 7258
imp 1418 7259
all 7260
all 7261
all 7262
all 7263
all 7264
all 7265
mp 1837 5671 5671
spec 1836 20 7267
spec 7266 391 7268
spec 7151 10 7269
spec 7021 17 7270
spec 6793 18 7271
spec 6560 60 7272
spec 6268 75 7273
spec 5977 2 7274
mp 3343 7275 5671
mp 3530 7276 5671
mp 3477 7277 5671
mp 3733 7278 5671
intro 7279
intro 7280
intro 7281
intro 7282
gen 7283
gen 7284
gen 7285
gen 7286
mp 3741 5677 7287
spec 3339 60 7288
spec 2878 75 7289
spec 2424 2 7290
mp 2352 7291 5671
mp 2262 7292 5671
mp 2091 7293 5671
intro 7294
intro 7295
intro 7296
gen 7297
gen 7298
gen 7299
gen 7300
gen 7301
gen 7302
gen 7303
intro 7304
intro 7305
intro 7306
intro 5671
mp 1838 7307 7308
intro 7309
mp 1414 7310 7308"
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
