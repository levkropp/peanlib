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
all 1412"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
s 17
+ 146 1
= 147 6
imp 148 76
all 149
imp 150 76
imp 95 151
all 152
all 153
= 7 5
imp 155 76
all 156
imp 157 76
imp 158 76
all 159
= 1 0
imp 161 76
s 1
= 5 163
imp 164 76
all 165
imp 166 76
imp 162 167
all 168
imp 95 76
= 8 17
imp 171 76
all 172
imp 173 76
imp 170 174
all 175
all 176
imp 91 76
= 147 5
imp 179 76
all 180
imp 181 76
imp 178 182
imp 95 183
all 184
all 185
imp 174 91
imp 95 187
all 188
all 189
= 7 17
imp 191 76
all 192
imp 193 76
imp 170 194
all 195
all 196
s 114
+ 198 1
v n5
s 200
= 199 201
imp 202 76
all 203
imp 204 76
* 198 5
+ 206 99
= 207 200
* 198 1
+ 209 17
= 210 200
imp 211 174
imp 208 212
imp 205 213
all 214
all 215
all 216
all 217
all 218
all 219
s 99
= 147 221
imp 222 76
all 223
imp 224 76
* 221 1
+ 226 17
= 227 114
imp 228 76
all 229
imp 230 76
imp 231 76
imp 225 232
imp 233 76
= 7 221
imp 235 76
all 236
imp 237 76
+ 226 5
= 239 114
imp 240 76
all 241
imp 242 76
imp 243 76
imp 238 244
imp 245 76
imp 246 91
imp 234 247
all 248
all 249
all 250
all 251
* 146 99
s 253
= 7 254
imp 255 76
all 256
imp 257 76
* 1 254
+ 259 5
= 114 260
imp 261 76
all 262
imp 263 76
imp 264 76
imp 258 265
imp 266 76
* 254 1
+ 268 5
= 269 114
imp 270 76
all 271
imp 272 76
imp 273 76
imp 258 274
imp 275 76
imp 267 276
all 277
all 278
all 279
all 280
* 221 114
s 282
= 147 283
imp 284 76
all 285
imp 286 76
* 1 283
+ 288 17
= 200 289
imp 290 76
all 291
imp 292 76
imp 293 76
imp 287 294
imp 295 76
= 7 283
imp 297 76
all 298
imp 299 76
+ 288 5
= 200 301
imp 302 76
all 303
imp 304 76
imp 305 76
imp 300 306
imp 307 76
imp 308 91
imp 296 309
all 310
all 311
all 312
all 313
all 314
s 0
+ 316 1
* 316 5
s 318
= 317 319
imp 320 76
all 321
imp 322 76
* 1 319
+ 324 0
= 17 325
imp 326 76
all 327
imp 328 76
imp 329 76
imp 323 330
imp 331 76
+ 221 1
= 333 319
imp 334 76
all 335
imp 336 76
+ 324 99
= 17 338
imp 339 76
all 340
imp 341 76
imp 342 76
imp 337 343
imp 344 76
= 7 0
imp 346 76
all 347
imp 348 76
v n7
+ 350 1
v n12
= 351 352
imp 353 76
all 354
imp 355 76
v n6
+ 357 99
v n11
= 358 359
imp 356 360
+ 352 1
= 362 350
imp 363 76
all 364
imp 365 76
= 99 0
imp 366 367
imp 368 76
imp 361 369
imp 370 76
s 350
v n13
* 372 373
s 374
= 333 375
imp 376 76
all 377
imp 378 76
v n14
* 1 375
+ 381 99
= 380 382
imp 383 76
all 384
imp 385 76
imp 386 76
imp 379 387
imp 388 76
s 352
+ 390 1
= 391 350
imp 392 76
all 393
imp 394 76
= 5 0
imp 395 396
v n10
+ 398 99
v n15
= 399 400
s 316
+ 402 1
= 403 319
imp 404 76
all 405
imp 406 76
+ 324 316
= 17 408
imp 409 76
all 410
imp 411 76
imp 412 76
imp 407 413
imp 414 76
v n20
= 147 416
imp 417 76
all 418
imp 419 76
* 146 5
s 421
+ 422 1
s 146
* 424 99
s 425
= 423 426
imp 427 76
all 428
imp 429 76
* 1 426
+ 431 421
= 114 432
imp 433 76
all 434
imp 435 76
imp 436 76
imp 430 437
imp 438 76
imp 267 439
imp 420 440
all 441
all 442
+ 201 1
v n18
s 445
* 446 5
s 447
= 444 448
imp 449 76
all 450
imp 451 76
* 1 448
+ 453 200
= 17 454
imp 455 76
all 456
imp 457 76
imp 458 76
imp 452 459
imp 460 76
imp 461 76
imp 443 462
imp 463 76
imp 464 76
imp 415 465
imp 466 76
imp 467 76
all 468
imp 469 76
imp 470 76
all 471
imp 472 76
= 147 400
imp 474 76
all 475
imp 476 76
imp 477 440
all 478
all 479
s 373
* 481 5
s 482
= 199 483
imp 484 76
all 485
imp 486 76
* 1 483
+ 488 114
= 17 489
imp 490 76
all 491
imp 492 76
imp 493 76
imp 487 494
imp 495 76
imp 496 76
imp 480 497
imp 498 76
imp 499 76
imp 415 500
imp 501 76
imp 502 76
all 503
imp 504 76
imp 505 76
all 506
imp 507 76
v n8
= 147 509
imp 510 76
all 511
imp 512 76
imp 513 440
all 514
all 515
s 357
* 517 5
s 518
= 333 519
imp 520 76
all 521
imp 522 76
* 1 519
+ 524 99
= 17 525
imp 526 76
all 527
imp 528 76
imp 529 76
imp 523 530
imp 531 76
imp 532 76
imp 516 533
imp 534 76
imp 535 76
imp 415 536
imp 537 76
imp 538 76
all 539
imp 540 76
imp 541 76
all 542
imp 543 76
* 52 200
= 545 17
imp 546 76
imp 544 547
imp 548 76
imp 549 76
imp 508 550
imp 551 76
imp 552 76
imp 473 553
imp 554 76
imp 555 76
imp 401 556
imp 557 76
imp 558 76
all 559
imp 560 76
imp 561 76
all 562
imp 563 76
imp 564 76
all 565
imp 566 76
imp 567 76
all 568
imp 569 76
imp 356 570
imp 571 76
imp 397 572
imp 573 76
* 5 400
s 575
+ 576 1
= 577 426
imp 578 76
all 579
imp 580 76
+ 431 575
= 114 582
imp 583 76
all 584
imp 585 76
imp 586 76
imp 581 587
imp 588 76
imp 267 589
imp 513 590
all 591
all 592
imp 593 533
imp 594 76
imp 595 76
imp 415 596
imp 597 76
imp 598 76
all 599
imp 600 76
imp 601 76
all 602
imp 603 76
* 62 1
= 114 605
imp 606 76
imp 604 607
imp 608 76
imp 609 76
imp 574 610
imp 611 76
imp 612 76
imp 389 613
imp 614 76
imp 615 76
imp 371 616
imp 617 76
imp 618 76
all 619
imp 620 76
imp 621 76
all 622
imp 623 76
imp 624 76
all 625
imp 626 76
imp 627 76
all 628
imp 629 76
s 18
+ 631 1
s 221
* 633 114
s 634
= 632 635
imp 636 76
all 637
imp 638 76
* 1 635
+ 640 18
= 200 641
imp 642 76
all 643
imp 644 76
imp 645 76
imp 639 646
imp 647 76
imp 648 76
imp 630 649
imp 650 76
imp 651 76
imp 296 652
imp 653 76
imp 654 76
all 655
imp 656 76
imp 657 76
all 658
imp 659 76
imp 349 660
all 661
imp 662 76
imp 345 663
imp 664 76
imp 665 76
imp 332 666
imp 667 76
imp 668 76
all 669
imp 670 76
imp 671 76
all 672
imp 673 76
imp 674 161
all 675
all 676
all 677
all 678
all 679
v n9
s 681
* 682 5
s 683
= 333 684
imp 685 76
all 686
imp 687 76
* 1 684
+ 689 99
= 17 690
imp 691 76
all 692
imp 693 76
imp 694 76
imp 688 695
imp 696 76
= 7 398
imp 698 76
all 699
imp 700 76
+ 509 99
s 702
+ 703 1
= 704 380
imp 705 76
all 706
imp 707 76
+ 373 1
v n19
= 709 710
imp 711 76
all 712
imp 713 76
+ 352 114
= 715 445
imp 714 716
+ 710 1
= 718 373
imp 719 76
all 720
imp 721 76
= 114 0
imp 722 723
imp 724 76
imp 717 725
imp 726 76
s 710
+ 728 1
= 729 373
imp 730 76
all 731
imp 732 76
imp 733 367
v n16
+ 735 99
v n22
= 736 737
v n27
= 147 739
imp 740 76
all 741
imp 742 76
imp 743 440
all 744
all 745
v n25
s 747
* 748 5
s 749
= 444 750
imp 751 76
all 752
imp 753 76
* 1 750
+ 755 200
= 17 756
imp 757 76
all 758
imp 759 76
imp 760 76
imp 754 761
imp 762 76
imp 763 76
imp 746 764
imp 765 76
imp 766 76
imp 415 767
imp 768 76
imp 769 76
all 770
imp 771 76
imp 772 76
all 773
imp 774 76
v n21
= 147 776
imp 777 76
all 778
imp 779 76
imp 780 440
all 781
all 782
* 728 5
s 784
= 199 785
imp 786 76
all 787
imp 788 76
* 1 785
+ 790 114
= 17 791
imp 792 76
all 793
imp 794 76
imp 795 76
imp 789 796
imp 797 76
imp 798 76
imp 783 799
imp 800 76
imp 801 76
imp 415 802
imp 803 76
imp 804 76
all 805
imp 806 76
imp 807 76
all 808
imp 809 76
* 52 350
= 811 17
imp 812 76
imp 544 813
imp 814 76
imp 815 76
imp 810 816
imp 817 76
imp 818 76
imp 775 819
imp 820 76
imp 821 76
imp 738 822
imp 823 76
imp 824 76
all 825
imp 826 76
imp 827 76
all 828
imp 829 76
imp 830 76
all 831
imp 832 76
imp 833 76
all 834
imp 835 76
imp 714 836
imp 837 76
imp 734 838
imp 839 76
= 444 509
imp 841 76
all 842
imp 843 76
= 17 0
imp 844 845
+ 509 1
= 847 200
imp 848 76
all 849
imp 850 76
+ 359 99
= 852 509
= 147 373
imp 854 76
all 855
imp 856 76
imp 857 440
all 858
all 859
s 359
* 861 5
s 862
= 444 863
imp 864 76
all 865
imp 866 76
* 1 863
+ 868 200
= 17 869
imp 870 76
all 871
imp 872 76
imp 873 76
imp 867 874
imp 875 76
imp 876 76
imp 860 877
imp 878 76
imp 879 76
imp 415 880
imp 881 76
imp 882 76
all 883
imp 884 76
imp 885 76
all 886
imp 887 76
= 147 735
imp 889 76
all 890
imp 891 76
imp 892 440
all 893
all 894
s 380
* 896 5
s 897
= 199 898
imp 899 76
all 900
imp 901 76
* 1 898
+ 903 114
= 17 904
imp 905 76
all 906
imp 907 76
imp 908 76
imp 902 909
imp 910 76
imp 911 76
imp 895 912
imp 913 76
imp 914 76
imp 415 915
imp 916 76
imp 917 76
all 918
imp 919 76
imp 920 76
all 921
imp 922 76
* 52 357
= 924 17
imp 925 76
imp 544 926
imp 927 76
imp 928 76
imp 923 929
imp 930 76
imp 931 76
imp 888 932
imp 933 76
imp 934 76
imp 853 935
imp 936 76
imp 937 76
all 938
imp 939 76
imp 940 76
all 941
imp 942 76
imp 943 76
all 944
imp 945 76
imp 946 76
all 947
imp 948 76
imp 851 949
imp 950 76
imp 846 951
imp 952 76
= 147 352
imp 954 76
all 955
imp 956 76
* 5 737
s 958
+ 959 1
= 960 426
imp 961 76
all 962
imp 963 76
+ 431 958
= 114 965
imp 966 76
all 967
imp 968 76
imp 969 76
imp 964 970
imp 971 76
imp 267 972
imp 957 973
all 974
all 975
s 398
* 977 5
s 978
= 199 979
imp 980 76
all 981
imp 982 76
* 1 979
+ 984 114
= 17 985
imp 986 76
all 987
imp 988 76
imp 989 76
imp 983 990
imp 991 76
imp 992 76
imp 976 993
imp 994 76
imp 995 76
imp 415 996
imp 997 76
imp 998 76
all 999
imp 1000 76
imp 1001 76
all 1002
imp 1003 76
* 481 416
s 1005
= 7 1006
imp 1007 76
all 1008
imp 1009 76
* 1 1006
+ 1011 5
= 776 1012
imp 1013 76
all 1014
imp 1015 76
imp 1016 76
imp 1010 1017
imp 1018 76
* 99 17
* 1020 5
* 1021 1
= 200 1022
imp 1023 76
imp 1019 1024
imp 1025 76
imp 1026 76
imp 1004 1027
imp 1028 76
imp 1029 76
imp 953 1030
imp 1031 76
imp 1032 76
imp 840 1033
imp 1034 76
imp 1035 76
imp 727 1036
imp 1037 76
imp 1038 76
all 1039
imp 1040 76
imp 1041 76
all 1042
imp 1043 76
imp 1044 76
all 1045
imp 1046 76
imp 1047 76
all 1048
imp 1049 76
imp 1050 76
all 1051
imp 1052 76
imp 708 1053
imp 708 76
imp 1055 161
imp 1056 76
imp 1054 1057
imp 1058 76
imp 1059 649
imp 1060 76
imp 1061 76
imp 296 1062
imp 1063 76
imp 1064 76
all 1065
imp 1066 76
imp 1067 76
all 1068
imp 1069 76
imp 701 1070
all 1071
imp 1072 76
imp 697 1073
imp 1074 76
imp 1075 76
imp 332 1076
imp 1077 76
imp 1078 76
all 1079
imp 1080 76
imp 1081 76
all 1082
imp 1083 76
imp 1084 649
imp 1085 76
imp 1086 76
imp 296 1087
imp 1088 76
imp 1089 76
all 1090
imp 1091 76
imp 1092 76
all 1093
imp 1094 76
imp 349 1095
all 1096
imp 1097 76
imp 345 1098
imp 1099 76
imp 1100 76
imp 332 1101
imp 1102 76
imp 1103 76
all 1104
imp 1105 76
imp 1106 76
all 1107
imp 1108 76
imp 1109 161
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
s 198
* 1117 5
s 1118
= 333 1119
imp 1120 76
all 1121
imp 1122 76
* 1 1119
+ 1124 99
= 17 1125
imp 1126 76
all 1127
imp 1128 76
imp 1129 76
imp 1123 1130
imp 1131 76
= 7 201
imp 1133 76
all 1134
imp 1135 76
= 351 373
imp 1137 76
all 1138
imp 1139 76
= 358 352
imp 1140 1141
= 709 350
imp 1143 76
all 1144
imp 1145 76
imp 1146 367
imp 1147 76
imp 1142 1148
imp 1149 76
* 372 380
s 1151
= 333 1152
imp 1153 76
all 1154
imp 1155 76
* 1 1152
+ 1157 99
= 400 1158
imp 1159 76
all 1160
imp 1161 76
imp 1162 76
imp 1156 1163
imp 1164 76
+ 481 1
= 1166 350
imp 1167 76
all 1168
imp 1169 76
imp 1170 396
= 399 735
= 444 785
imp 1173 76
all 1174
imp 1175 76
+ 790 200
= 17 1177
imp 1178 76
all 1179
imp 1180 76
imp 1181 76
imp 1176 1182
imp 1183 76
imp 1184 76
imp 783 1185
imp 1186 76
imp 1187 76
imp 415 1188
imp 1189 76
imp 1190 76
all 1191
imp 1192 76
imp 1193 76
all 1194
imp 1195 76
imp 1196 553
imp 1197 76
imp 1198 76
imp 1172 1199
imp 1200 76
imp 1201 76
all 1202
imp 1203 76
imp 1204 76
all 1205
imp 1206 76
imp 1207 76
all 1208
imp 1209 76
imp 1210 76
all 1211
imp 1212 76
imp 1140 1213
imp 1214 76
imp 1171 1215
imp 1216 76
* 5 735
s 1218
+ 1219 1
= 1220 426
imp 1221 76
all 1222
imp 1223 76
+ 431 1218
= 114 1225
imp 1226 76
all 1227
imp 1228 76
imp 1229 76
imp 1224 1230
imp 1231 76
imp 267 1232
imp 513 1233
all 1234
all 1235
imp 1236 533
imp 1237 76
imp 1238 76
imp 415 1239
imp 1240 76
imp 1241 76
all 1242
imp 1243 76
imp 1244 76
all 1245
imp 1246 76
imp 1247 607
imp 1248 76
imp 1249 76
imp 1217 1250
imp 1251 76
imp 1252 76
imp 1165 1253
imp 1254 76
imp 1255 76
imp 1150 1256
imp 1257 76
imp 1258 76
all 1259
imp 1260 76
imp 1261 76
all 1262
imp 1263 76
imp 1264 76
all 1265
imp 1266 76
imp 1267 76
all 1268
imp 1269 76
imp 1270 649
imp 1271 76
imp 1272 76
imp 296 1273
imp 1274 76
imp 1275 76
all 1276
imp 1277 76
imp 1278 76
all 1279
imp 1280 76
imp 1136 1281
all 1282
imp 1283 76
imp 1132 1284
imp 1285 76
imp 1286 76
imp 332 1287
imp 1288 76
imp 1289 76
all 1290
imp 1291 76
imp 1292 76
all 1293
imp 1294 76
= 199 519
imp 1296 76
all 1297
imp 1298 76
+ 524 114
= 17 1300
imp 1301 76
all 1302
imp 1303 76
imp 1304 76
imp 1299 1305
imp 1306 76
= 7 350
imp 1308 76
all 1309
imp 1310 76
= 351 400
imp 1312 76
all 1313
imp 1314 76
= 358 380
imp 1315 1316
+ 400 1
= 1318 350
imp 1319 76
all 1320
imp 1321 76
imp 1322 367
imp 1323 76
imp 1317 1324
imp 1325 76
* 372 735
s 1327
= 333 1328
imp 1329 76
all 1330
imp 1331 76
v n17
* 1 1328
+ 1334 99
= 1333 1335
imp 1336 76
all 1337
imp 1338 76
imp 1339 76
imp 1332 1340
imp 1341 76
s 400
+ 1343 1
= 1344 350
imp 1345 76
all 1346
imp 1347 76
imp 1348 396
= 399 445
v n23
= 147 1351
imp 1352 76
all 1353
imp 1354 76
imp 1355 440
all 1356
all 1357
s 776
* 1359 5
s 1360
= 444 1361
imp 1362 76
all 1363
imp 1364 76
* 1 1361
+ 1366 200
= 17 1367
imp 1368 76
all 1369
imp 1370 76
imp 1371 76
imp 1365 1372
imp 1373 76
imp 1374 76
imp 1358 1375
imp 1376 76
imp 1377 76
imp 415 1378
imp 1379 76
imp 1380 76
all 1381
imp 1382 76
imp 1383 76
all 1384
imp 1385 76
imp 1386 553
imp 1387 76
imp 1388 76
imp 1350 1389
imp 1390 76
imp 1391 76
all 1392
imp 1393 76
imp 1394 76
all 1395
imp 1396 76
imp 1397 76
all 1398
imp 1399 76
imp 1400 76
all 1401
imp 1402 76
imp 1315 1403
imp 1404 76
imp 1349 1405
imp 1406 76
* 5 445
s 1408
+ 1409 1
= 1410 426
imp 1411 76
all 1412
imp 1413 76
+ 431 1408
= 114 1415
imp 1416 76
all 1417
imp 1418 76
imp 1419 76
imp 1414 1420
imp 1421 76
imp 267 1422
imp 513 1423
all 1424
all 1425
imp 1426 533
imp 1427 76
imp 1428 76
imp 415 1429
imp 1430 76
imp 1431 76
all 1432
imp 1433 76
imp 1434 76
all 1435
imp 1436 76
imp 1437 607
imp 1438 76
imp 1439 76
imp 1407 1440
imp 1441 76
imp 1442 76
imp 1342 1443
imp 1444 76
imp 1445 76
imp 1326 1446
imp 1447 76
imp 1448 76
all 1449
imp 1450 76
imp 1451 76
all 1452
imp 1453 76
imp 1454 76
all 1455
imp 1456 76
imp 1457 76
all 1458
imp 1459 76
imp 1460 649
imp 1461 76
imp 1462 76
imp 296 1463
imp 1464 76
imp 1465 76
all 1466
imp 1467 76
imp 1468 76
all 1469
imp 1470 76
imp 1311 1471
all 1472
imp 1473 76
imp 1307 1474
imp 1475 76
imp 1476 76
imp 332 1477
imp 1478 76
imp 1479 76
all 1480
imp 1481 76
imp 1482 76
all 1483
imp 1484 76
= 847 398
imp 1486 76
all 1487
imp 1488 76
+ 350 99
= 1490 681
imp 1489 1491
+ 398 1
= 1493 509
imp 1494 76
all 1495
imp 1496 76
imp 1497 367
imp 1498 76
imp 1492 1499
imp 1500 76
s 509
* 1502 359
s 1503
= 333 1504
imp 1505 76
all 1506
imp 1507 76
* 1 1504
+ 1509 99
= 352 1510
imp 1511 76
all 1512
imp 1513 76
imp 1514 76
imp 1508 1515
imp 1516 76
+ 977 1
= 1518 509
imp 1519 76
all 1520
imp 1521 76
imp 1522 396
= 852 373
= 147 445
imp 1525 76
all 1526
imp 1527 76
imp 1528 440
all 1529
all 1530
s 735
* 1532 5
s 1533
= 444 1534
imp 1535 76
all 1536
imp 1537 76
* 1 1534
+ 1539 200
= 17 1540
imp 1541 76
all 1542
imp 1543 76
imp 1544 76
imp 1538 1545
imp 1546 76
imp 1547 76
imp 1531 1548
imp 1549 76
imp 1550 76
imp 415 1551
imp 1552 76
imp 1553 76
all 1554
imp 1555 76
imp 1556 76
all 1557
imp 1558 76
imp 923 550
imp 1560 76
imp 1561 76
imp 1559 1562
imp 1563 76
imp 1564 76
imp 1524 1565
imp 1566 76
imp 1567 76
all 1568
imp 1569 76
imp 1570 76
all 1571
imp 1572 76
imp 1573 76
all 1574
imp 1575 76
imp 1576 76
all 1577
imp 1578 76
imp 1489 1579
imp 1580 76
imp 1523 1581
imp 1582 76
* 5 373
s 1584
+ 1585 1
= 1586 426
imp 1587 76
all 1588
imp 1589 76
+ 431 1584
= 114 1591
imp 1592 76
all 1593
imp 1594 76
imp 1595 76
imp 1590 1596
imp 1597 76
imp 267 1598
imp 513 1599
all 1600
all 1601
imp 1602 533
imp 1603 76
imp 1604 76
imp 415 1605
imp 1606 76
imp 1607 76
all 1608
imp 1609 76
imp 1610 76
all 1611
imp 1612 76
imp 1613 607
imp 1614 76
imp 1615 76
imp 1583 1616
imp 1617 76
imp 1618 76
imp 1517 1619
imp 1620 76
imp 1621 76
imp 1501 1622
imp 1623 76
imp 1624 76
all 1625
imp 1626 76
imp 1627 76
all 1628
imp 1629 76
imp 1630 76
all 1631
imp 1632 76
imp 1633 76
all 1634
imp 1635 76
= 17 8
imp 1637 76
imp 1636 1638
imp 1639 76
imp 1640 76
imp 1485 1641
imp 1642 76
imp 1643 76
all 1644
imp 1645 76
imp 1646 76
all 1647
imp 1648 76
imp 1295 1649
all 1650
all 1651
all 1652
all 1653
all 1654
all 1655
= 333 979
imp 1657 76
all 1658
imp 1659 76
+ 984 99
= 17 1661
imp 1662 76
all 1663
imp 1664 76
imp 1665 76
imp 1660 1666
imp 1667 76
= 7 359
imp 1669 76
all 1670
imp 1671 76
= 704 400
imp 1673 76
all 1674
imp 1675 76
= 709 416
imp 1677 76
all 1678
imp 1679 76
= 715 710
imp 1680 1681
+ 416 1
= 1683 373
imp 1684 76
all 1685
imp 1686 76
imp 1687 723
imp 1688 76
imp 1682 1689
imp 1690 76
s 416
+ 1692 1
= 1693 373
imp 1694 76
all 1695
imp 1696 76
imp 1697 367
= 736 1351
v n28
= 147 1700
imp 1701 76
all 1702
imp 1703 76
imp 1704 440
all 1705
all 1706
v n26
s 1708
* 1709 5
s 1710
= 444 1711
imp 1712 76
all 1713
imp 1714 76
* 1 1711
+ 1716 200
= 17 1717
imp 1718 76
all 1719
imp 1720 76
imp 1721 76
imp 1715 1722
imp 1723 76
imp 1724 76
imp 1707 1725
imp 1726 76
imp 1727 76
imp 415 1728
imp 1729 76
imp 1730 76
all 1731
imp 1732 76
imp 1733 76
all 1734
imp 1735 76
imp 1736 819
imp 1737 76
imp 1738 76
imp 1699 1739
imp 1740 76
imp 1741 76
all 1742
imp 1743 76
imp 1744 76
all 1745
imp 1746 76
imp 1747 76
all 1748
imp 1749 76
imp 1750 76
all 1751
imp 1752 76
imp 1680 1753
imp 1754 76
imp 1698 1755
imp 1756 76
* 5 1351
s 1758
+ 1759 1
= 1760 426
imp 1761 76
all 1762
imp 1763 76
+ 431 1758
= 114 1765
imp 1766 76
all 1767
imp 1768 76
imp 1769 76
imp 1764 1770
imp 1771 76
imp 267 1772
imp 957 1773
all 1774
all 1775
imp 1776 993
imp 1777 76
imp 1778 76
imp 415 1779
imp 1780 76
imp 1781 76
all 1782
imp 1783 76
imp 1784 76
all 1785
imp 1786 76
* 481 776
s 1788
= 7 1789
imp 1790 76
all 1791
imp 1792 76
* 1 1789
+ 1794 5
= 737 1795
imp 1796 76
all 1797
imp 1798 76
imp 1799 76
imp 1793 1800
imp 1801 76
imp 1802 1024
imp 1803 76
imp 1804 76
imp 1787 1805
imp 1806 76
imp 1807 76
imp 953 1808
imp 1809 76
imp 1810 76
imp 1757 1811
imp 1812 76
imp 1813 76
imp 1691 1814
imp 1815 76
imp 1816 76
all 1817
imp 1818 76
imp 1819 76
all 1820
imp 1821 76
imp 1822 76
all 1823
imp 1824 76
imp 1825 76
all 1826
imp 1827 76
imp 1828 76
all 1829
imp 1830 76
imp 1676 1831
imp 1676 76
imp 1833 161
imp 1834 76
imp 1832 1835
imp 1836 76
imp 1837 649
imp 1838 76
imp 1839 76
imp 296 1840
imp 1841 76
imp 1842 76
all 1843
imp 1844 76
imp 1845 76
all 1846
imp 1847 76
imp 1672 1848
all 1849
imp 1850 76
imp 1668 1851
imp 1852 76
imp 1853 76
imp 332 1854
imp 1855 76
imp 1856 76
all 1857
imp 1858 76
imp 1859 76
all 1860
imp 1861 76
imp 1862 649
imp 1863 76
imp 1864 76
imp 296 1865
imp 1866 76
imp 1867 76
all 1868
imp 1869 76
imp 1870 76
all 1871
imp 1872 76
imp 1136 1873
all 1874
imp 1875 76
imp 1132 1876
imp 1877 76
imp 1878 76
imp 332 1879
imp 1880 76
imp 1881 76
all 1882
imp 1883 76
imp 1884 76
all 1885
imp 1886 76
* 390 5
s 1888
= 333 1889
imp 1890 76
all 1891
imp 1892 76
* 1 1889
+ 1894 99
= 17 1895
imp 1896 76
all 1897
imp 1898 76
imp 1899 76
imp 1893 1900
imp 1901 76
= 7 373
imp 1903 76
all 1904
imp 1905 76
= 704 1333
imp 1907 76
all 1908
imp 1909 76
= 709 737
imp 1911 76
all 1912
imp 1913 76
= 715 776
imp 1914 1915
+ 737 1
= 1917 373
imp 1918 76
all 1919
imp 1920 76
imp 1921 723
imp 1922 76
imp 1916 1923
imp 1924 76
s 737
+ 1926 1
= 1927 373
imp 1928 76
all 1929
imp 1930 76
imp 1931 367
= 736 747
v n30
= 147 1934
imp 1935 76
all 1936
imp 1937 76
imp 1938 440
all 1939
all 1940
s 1700
* 1942 5
s 1943
= 444 1944
imp 1945 76
all 1946
imp 1947 76
* 1 1944
+ 1949 200
= 17 1950
imp 1951 76
all 1952
imp 1953 76
imp 1954 76
imp 1948 1955
imp 1956 76
imp 1957 76
imp 1941 1958
imp 1959 76
imp 1960 76
imp 415 1961
imp 1962 76
imp 1963 76
all 1964
imp 1965 76
imp 1966 76
all 1967
imp 1968 76
imp 1969 819
imp 1970 76
imp 1971 76
imp 1933 1972
imp 1973 76
imp 1974 76
all 1975
imp 1976 76
imp 1977 76
all 1978
imp 1979 76
imp 1980 76
all 1981
imp 1982 76
imp 1983 76
all 1984
imp 1985 76
imp 1914 1986
imp 1987 76
imp 1932 1988
imp 1989 76
* 5 747
s 1991
+ 1992 1
= 1993 426
imp 1994 76
all 1995
imp 1996 76
+ 431 1991
= 114 1998
imp 1999 76
all 2000
imp 2001 76
imp 2002 76
imp 1997 2003
imp 2004 76
imp 267 2005
imp 957 2006
all 2007
all 2008
imp 2009 993
imp 2010 76
imp 2011 76
imp 415 2012
imp 2013 76
imp 2014 76
all 2015
imp 2016 76
imp 2017 76
all 2018
imp 2019 76
* 481 1351
s 2021
= 7 2022
imp 2023 76
all 2024
imp 2025 76
v n24
* 1 2022
+ 2028 5
= 2027 2029
imp 2030 76
all 2031
imp 2032 76
imp 2033 76
imp 2026 2034
imp 2035 76
imp 2036 1024
imp 2037 76
imp 2038 76
imp 2020 2039
imp 2040 76
imp 2041 76
imp 953 2042
imp 2043 76
imp 2044 76
imp 1990 2045
imp 2046 76
imp 2047 76
imp 1925 2048
imp 2049 76
imp 2050 76
all 2051
imp 2052 76
imp 2053 76
all 2054
imp 2055 76
imp 2056 76
all 2057
imp 2058 76
imp 2059 76
all 2060
imp 2061 76
imp 2062 76
all 2063
imp 2064 76
imp 1910 2065
imp 1910 76
imp 2067 161
imp 2068 76
imp 2066 2069
imp 2070 76
imp 2071 649
imp 2072 76
imp 2073 76
imp 296 2074
imp 2075 76
imp 2076 76
all 2077
imp 2078 76
imp 2079 76
all 2080
imp 2081 76
imp 1906 2082
all 2083
imp 2084 76
imp 1902 2085
imp 2086 76
imp 2087 76
imp 332 2088
imp 2089 76
imp 2090 76
all 2091
imp 2092 76
imp 2093 76
all 2094
imp 2095 76
imp 2096 649
imp 2097 76
imp 2098 76
imp 296 2099
imp 2100 76
imp 2101 76
all 2102
imp 2103 76
imp 2104 76
all 2105
imp 2106 76
imp 1311 2107
all 2108
imp 2109 76
imp 1307 2110
imp 2111 76
imp 2112 76
imp 332 2113
imp 2114 76
imp 2115 76
all 2116
imp 2117 76
imp 2118 76
all 2119
imp 2120 76
* 372 5
s 2122
= 333 2123
imp 2124 76
all 2125
imp 2126 76
* 1 2123
+ 2128 99
= 17 2129
imp 2130 76
all 2131
imp 2132 76
imp 2133 76
imp 2127 2134
imp 2135 76
= 7 509
imp 2137 76
all 2138
imp 2139 76
+ 681 99
s 2141
+ 2142 1
= 2143 352
imp 2144 76
all 2145
imp 2146 76
+ 380 1
= 2148 1333
imp 2149 76
all 2150
imp 2151 76
+ 373 114
= 2153 735
imp 2152 2154
+ 1333 1
= 2156 380
imp 2157 76
all 2158
imp 2159 76
imp 2160 723
imp 2161 76
imp 2155 2162
imp 2163 76
s 1333
+ 2165 1
= 2166 380
imp 2167 76
all 2168
imp 2169 76
imp 2170 367
+ 1333 99
= 2172 416
= 147 747
imp 2174 76
all 2175
imp 2176 76
imp 2177 440
all 2178
all 2179
s 1351
* 2181 5
s 2182
= 444 2183
imp 2184 76
all 2185
imp 2186 76
* 1 2183
+ 2188 200
= 17 2189
imp 2190 76
all 2191
imp 2192 76
imp 2193 76
imp 2187 2194
imp 2195 76
imp 2196 76
imp 2180 2197
imp 2198 76
imp 2199 76
imp 415 2200
imp 2201 76
imp 2202 76
all 2203
imp 2204 76
imp 2205 76
all 2206
imp 2207 76
= 147 737
imp 2209 76
all 2210
imp 2211 76
imp 2212 440
all 2213
all 2214
* 1692 5
s 2216
= 199 2217
imp 2218 76
all 2219
imp 2220 76
* 1 2217
+ 2222 114
= 17 2223
imp 2224 76
all 2225
imp 2226 76
imp 2227 76
imp 2221 2228
imp 2229 76
imp 2230 76
imp 2215 2231
imp 2232 76
imp 2233 76
imp 415 2234
imp 2235 76
imp 2236 76
all 2237
imp 2238 76
imp 2239 76
all 2240
imp 2241 76
imp 2242 816
imp 2243 76
imp 2244 76
imp 2208 2245
imp 2246 76
imp 2247 76
imp 2173 2248
imp 2249 76
imp 2250 76
all 2251
imp 2252 76
imp 2253 76
all 2254
imp 2255 76
imp 2256 76
all 2257
imp 2258 76
imp 2259 76
all 2260
imp 2261 76
imp 2152 2262
imp 2263 76
imp 2171 2264
imp 2265 76
* 5 416
s 2267
+ 2268 1
= 2269 426
imp 2270 76
all 2271
imp 2272 76
+ 431 2267
= 114 2274
imp 2275 76
all 2276
imp 2277 76
imp 2278 76
imp 2273 2279
imp 2280 76
imp 267 2281
imp 957 2282
all 2283
all 2284
imp 2285 993
imp 2286 76
imp 2287 76
imp 415 2288
imp 2289 76
imp 2290 76
all 2291
imp 2292 76
imp 2293 76
all 2294
imp 2295 76
* 896 445
s 2297
= 7 2298
imp 2299 76
all 2300
imp 2301 76
* 1 2298
+ 2303 5
= 710 2304
imp 2305 76
all 2306
imp 2307 76
imp 2308 76
imp 2302 2309
imp 2310 76
imp 2311 1024
imp 2312 76
imp 2313 76
imp 2296 2314
imp 2315 76
imp 2316 76
imp 953 2317
imp 2318 76
imp 2319 76
imp 2266 2320
imp 2321 76
imp 2322 76
imp 2164 2323
imp 2324 76
imp 2325 76
all 2326
imp 2327 76
imp 2328 76
all 2329
imp 2330 76
imp 2331 76
all 2332
imp 2333 76
imp 2334 76
all 2335
imp 2336 76
imp 2337 76
all 2338
imp 2339 76
imp 2147 2340
imp 2147 76
imp 2342 161
imp 2343 76
imp 2341 2344
imp 2345 76
imp 2346 649
imp 2347 76
imp 2348 76
imp 296 2349
imp 2350 76
imp 2351 76
all 2352
imp 2353 76
imp 2354 76
all 2355
imp 2356 76
imp 2140 2357
all 2358
imp 2359 76
imp 2136 2360
imp 2361 76
imp 2362 76
imp 332 2363
imp 2364 76
imp 2365 76
all 2366
imp 2367 76
imp 2368 76
all 2369
imp 2370 76
imp 2371 1638
imp 2372 76
imp 2373 76
imp 2121 2374
imp 2375 76
imp 2376 76
all 2377
imp 2378 76
imp 2379 76
all 2380
imp 2381 76
imp 1887 2382
all 2383
all 2384
all 2385
all 2386
all 2387
all 2388
all 2389
= 199 200
imp 2391 76
all 2392
imp 2393 76
= 847 359
imp 2395 76
all 2396
imp 2397 76
= 1490 398
imp 2398 2399
+ 359 1
= 2401 509
imp 2402 76
all 2403
imp 2404 76
imp 2405 367
imp 2406 76
imp 2400 2407
imp 2408 76
* 1502 352
s 2410
= 333 2411
imp 2412 76
all 2413
imp 2414 76
* 1 2411
+ 2416 99
= 373 2417
imp 2418 76
all 2419
imp 2420 76
imp 2421 76
imp 2415 2422
imp 2423 76
+ 861 1
= 2425 509
imp 2426 76
all 2427
imp 2428 76
imp 2429 396
= 852 380
= 147 710
imp 2432 76
all 2433
imp 2434 76
imp 2435 440
all 2436
all 2437
* 2165 5
s 2439
= 444 2440
imp 2441 76
all 2442
imp 2443 76
* 1 2440
+ 2445 200
= 17 2446
imp 2447 76
all 2448
imp 2449 76
imp 2450 76
imp 2444 2451
imp 2452 76
imp 2453 76
imp 2438 2454
imp 2455 76
imp 2456 76
imp 415 2457
imp 2458 76
imp 2459 76
all 2460
imp 2461 76
imp 2462 76
all 2463
imp 2464 76
imp 2465 1562
imp 2466 76
imp 2467 76
imp 2431 2468
imp 2469 76
imp 2470 76
all 2471
imp 2472 76
imp 2473 76
all 2474
imp 2475 76
imp 2476 76
all 2477
imp 2478 76
imp 2479 76
all 2480
imp 2481 76
imp 2398 2482
imp 2483 76
imp 2430 2484
imp 2485 76
* 5 896
s 2487
+ 2488 1
= 2489 426
imp 2490 76
all 2491
imp 2492 76
+ 431 2487
= 114 2494
imp 2495 76
all 2496
imp 2497 76
imp 2498 76
imp 2493 2499
imp 2500 76
imp 267 2501
imp 513 2502
all 2503
all 2504
imp 2505 533
imp 2506 76
imp 2507 76
imp 415 2508
imp 2509 76
imp 2510 76
all 2511
imp 2512 76
imp 2513 76
all 2514
imp 2515 76
= 357 605
imp 2517 76
imp 2516 2518
imp 2519 76
imp 2520 76
imp 2486 2521
imp 2522 76
imp 2523 76
imp 2424 2524
imp 2525 76
imp 2526 76
imp 2409 2527
imp 2528 76
imp 2529 76
all 2530
imp 2531 76
imp 2532 76
all 2533
imp 2534 76
imp 2535 76
all 2536
imp 2537 76
imp 2538 76
all 2539
imp 2540 76
* 5 380
s 2542
+ 2543 1
= 2544 426
imp 2545 76
all 2546
imp 2547 76
+ 431 2542
= 114 2549
imp 2550 76
all 2551
imp 2552 76
imp 2553 76
imp 2548 2554
imp 2555 76
imp 267 2556
imp 513 2557
all 2558
all 2559
imp 2560 533
imp 2561 76
imp 2562 76
imp 415 2563
imp 2564 76
imp 2565 76
all 2566
imp 2567 76
imp 2568 76
all 2569
imp 2570 76
= 200 605
imp 2572 76
imp 2571 2573
imp 2574 76
imp 2575 76
imp 2486 2576
imp 2577 76
imp 2578 76
imp 2424 2579
imp 2580 76
imp 2581 76
imp 2409 2582
imp 2583 76
imp 2584 76
all 2585
imp 2586 76
imp 2587 76
all 2588
imp 2589 76
imp 2590 76
all 2591
imp 2592 76
imp 2593 76
all 2594
imp 2595 76
imp 701 2357
all 2597
imp 2598 76
imp 697 2599
imp 2600 76
imp 2601 76
imp 332 2602
imp 2603 76
imp 2604 76
all 2605
imp 2606 76
imp 2607 76
all 2608
imp 2609 76
imp 2610 1637
imp 2596 2611
imp 2541 2612
imp 2394 2613
all 2614
all 2615
all 2616
all 2617
= 444 519
imp 2619 76
all 2620
imp 2621 76
+ 524 200
= 17 2623
imp 2624 76
all 2625
imp 2626 76
imp 2627 76
imp 2622 2628
imp 2629 76
* 5 446
s 2631
+ 2632 1
= 2633 426
imp 2634 76
all 2635
imp 2636 76
+ 431 2631
= 114 2638
imp 2639 76
all 2640
imp 2641 76
imp 2642 76
imp 2637 2643
imp 2644 76
imp 267 2645
imp 513 2646
all 2647
all 2648
imp 2649 533
imp 2650 76
imp 2651 76
imp 415 2652
imp 2653 76
imp 2654 76
all 2655
imp 2656 76
imp 2657 76
all 2658
imp 2659 76
imp 2660 607
imp 2661 76
imp 2662 76
imp 1407 2663
imp 2664 76
imp 2665 76
imp 1342 2666
imp 2667 76
imp 2668 76
imp 1326 2669
imp 2670 76
imp 2671 76
all 2672
imp 2673 76
imp 2674 76
all 2675
imp 2676 76
imp 2677 76
all 2678
imp 2679 76
imp 2680 76
all 2681
imp 2682 76
imp 2683 649
imp 2684 76
imp 2685 76
imp 296 2686
imp 2687 76
imp 2688 76
all 2689
imp 2690 76
imp 2691 76
all 2692
imp 2693 76
imp 1311 2694
all 2695
imp 2696 76
imp 2630 2697
imp 2698 76
imp 2699 76
imp 332 2700
imp 2701 76
imp 2702 76
all 2703
imp 2704 76
imp 2705 76
all 2706
imp 2707 76
= 333 483
imp 2709 76
all 2710
imp 2711 76
+ 488 99
= 17 2713
imp 2714 76
all 2715
imp 2716 76
imp 2717 76
imp 2712 2718
imp 2719 76
= 7 380
imp 2721 76
all 2722
imp 2723 76
= 704 735
imp 2725 76
all 2726
imp 2727 76
= 709 776
imp 2729 76
all 2730
imp 2731 76
= 715 416
imp 2732 2733
+ 776 1
= 2735 373
imp 2736 76
all 2737
imp 2738 76
imp 2739 723
imp 2740 76
imp 2734 2741
imp 2742 76
+ 1359 1
= 2744 373
imp 2745 76
all 2746
imp 2747 76
imp 2748 367
= 736 2027
v n29
= 147 2751
imp 2752 76
all 2753
imp 2754 76
imp 2755 440
all 2756
all 2757
s 739
* 2759 5
s 2760
= 444 2761
imp 2762 76
all 2763
imp 2764 76
* 1 2761
+ 2766 200
= 17 2767
imp 2768 76
all 2769
imp 2770 76
imp 2771 76
imp 2765 2772
imp 2773 76
imp 2774 76
imp 2758 2775
imp 2776 76
imp 2777 76
imp 415 2778
imp 2779 76
imp 2780 76
all 2781
imp 2782 76
imp 2783 76
all 2784
imp 2785 76
imp 2786 819
imp 2787 76
imp 2788 76
imp 2750 2789
imp 2790 76
imp 2791 76
all 2792
imp 2793 76
imp 2794 76
all 2795
imp 2796 76
imp 2797 76
all 2798
imp 2799 76
imp 2800 76
all 2801
imp 2802 76
imp 2732 2803
imp 2804 76
imp 2749 2805
imp 2806 76
* 5 2027
s 2808
+ 2809 1
= 2810 426
imp 2811 76
all 2812
imp 2813 76
+ 431 2808
= 114 2815
imp 2816 76
all 2817
imp 2818 76
imp 2819 76
imp 2814 2820
imp 2821 76
imp 267 2822
imp 957 2823
all 2824
all 2825
imp 2826 993
imp 2827 76
imp 2828 76
imp 415 2829
imp 2830 76
imp 2831 76
all 2832
imp 2833 76
imp 2834 76
all 2835
imp 2836 76
* 481 737
s 2838
= 7 2839
imp 2840 76
all 2841
imp 2842 76
* 1 2839
+ 2844 5
= 1351 2845
imp 2846 76
all 2847
imp 2848 76
imp 2849 76
imp 2843 2850
imp 2851 76
imp 2852 1024
imp 2853 76
imp 2854 76
imp 2837 2855
imp 2856 76
imp 2857 76
imp 953 2858
imp 2859 76
imp 2860 76
imp 2807 2861
imp 2862 76
imp 2863 76
imp 2743 2864
imp 2865 76
imp 2866 76
all 2867
imp 2868 76
imp 2869 76
all 2870
imp 2871 76
imp 2872 76
all 2873
imp 2874 76
imp 2875 76
all 2876
imp 2877 76
imp 2878 76
all 2879
imp 2880 76
imp 2728 2881
imp 2728 76
imp 2883 161
imp 2884 76
imp 2882 2885
imp 2886 76
imp 2887 649
imp 2888 76
imp 2889 76
imp 296 2890
imp 2891 76
imp 2892 76
all 2893
imp 2894 76
imp 2895 76
all 2896
imp 2897 76
imp 2724 2898
all 2899
imp 2900 76
imp 2720 2901
imp 2902 76
imp 2903 76
imp 332 2904
imp 2905 76
imp 2906 76
all 2907
imp 2908 76
imp 2909 76
all 2910
imp 2911 76
imp 2912 649
imp 2913 76
imp 2914 76
imp 296 2915
imp 2916 76
imp 2917 76
all 2918
imp 2919 76
imp 2920 76
all 2921
imp 2922 76
imp 1311 2923
all 2924
imp 2925 76
imp 532 2926
imp 2927 76
imp 2928 76
imp 332 2929
imp 2930 76
imp 2931 76
all 2932
imp 2933 76
imp 2934 76
all 2935
imp 2936 76
imp 2937 1637
imp 1485 2938
imp 2708 2939
all 2940
all 2941
all 2942
imp 2618 2943
imp 205 2613
all 2945
all 2946
all 2947
all 2948
s 517
* 2950 5
s 2951
= 444 2952
imp 2953 76
all 2954
imp 2955 76
* 1 2952
+ 2957 200
= 17 2958
imp 2959 76
all 2960
imp 2961 76
imp 2962 76
imp 2956 2963
imp 2964 76
= 7 372
imp 2966 76
all 2967
imp 2968 76
imp 2969 2694
all 2970
imp 2971 76
imp 2965 2972
imp 2973 76
imp 2974 76
imp 332 2975
imp 2976 76
imp 2977 76
all 2978
imp 2979 76
imp 2980 76
all 2981
imp 2982 76
= 199 2952
imp 2984 76
all 2985
imp 2986 76
+ 2957 114
= 17 2988
imp 2989 76
all 2990
imp 2991 76
imp 2992 76
imp 2987 2993
imp 2994 76
imp 2969 1471
all 2996
imp 2997 76
imp 2995 2998
imp 2999 76
imp 3000 76
imp 332 3001
imp 3002 76
imp 3003 76
all 3004
imp 3005 76
imp 3006 76
all 3007
imp 3008 76
= 333 2952
imp 3010 76
all 3011
imp 3012 76
+ 2957 99
= 17 3014
imp 3015 76
all 3016
imp 3017 76
imp 3018 76
imp 3013 3019
imp 3020 76
imp 2969 2923
all 3022
imp 3023 76
imp 3021 3024
imp 3025 76
imp 3026 76
imp 332 3027
imp 3028 76
imp 3029 76
all 3030
imp 3031 76
imp 3032 76
all 3033
imp 3034 76
imp 3035 1637
imp 3009 3036
imp 2983 3037
all 3038
all 3039
all 3040
imp 2949 3041
imp 2944 3042
all 3043
= 199 0
imp 3045 76
all 3046
imp 3047 76
* 5 481
s 3049
+ 3050 1
= 3051 426
imp 3052 76
all 3053
imp 3054 76
+ 431 3049
= 114 3056
imp 3057 76
all 3058
imp 3059 76
imp 3060 76
imp 3055 3061
imp 3062 76
imp 267 3063
imp 513 3064
all 3065
all 3066
imp 3067 533
imp 3068 76
imp 3069 76
imp 415 3070
imp 3071 76
imp 3072 76
all 3073
imp 3074 76
imp 3075 76
all 3076
imp 3077 76
imp 3078 2518
imp 3079 76
imp 3080 76
imp 1583 3081
imp 3082 76
imp 3083 76
imp 1517 3084
imp 3085 76
imp 3086 76
imp 1501 3087
imp 3088 76
imp 3089 76
all 3090
imp 3091 76
imp 3092 76
all 3093
imp 3094 76
imp 3095 76
all 3096
imp 3097 76
imp 3098 76
all 3099
imp 3100 76
imp 1613 2573
imp 3102 76
imp 3103 76
imp 1583 3104
imp 3105 76
imp 3106 76
imp 1517 3107
imp 3108 76
imp 3109 76
imp 1501 3110
imp 3111 76
imp 3112 76
all 3113
imp 3114 76
imp 3115 76
all 3116
imp 3117 76
imp 3118 76
all 3119
imp 3120 76
imp 3121 76
all 3122
imp 3123 76
* 1502 5
s 3125
= 333 3126
imp 3127 76
all 3128
imp 3129 76
* 1 3126
+ 3131 99
= 17 3132
imp 3133 76
all 3134
imp 3135 76
imp 3136 76
imp 3130 3137
imp 3138 76
= 7 681
imp 3140 76
all 3141
imp 3142 76
= 2143 359
imp 3144 76
all 3145
imp 3146 76
= 2148 735
imp 3148 76
all 3149
imp 3150 76
= 2153 400
imp 3151 3152
+ 735 1
= 3154 380
imp 3155 76
all 3156
imp 3157 76
imp 3158 723
imp 3159 76
imp 3153 3160
imp 3161 76
+ 1532 1
= 3163 380
imp 3164 76
all 3165
imp 3166 76
imp 3167 367
= 2172 710
= 147 2027
imp 3170 76
all 3171
imp 3172 76
imp 3173 440
all 3174
all 3175
* 1926 5
s 3177
= 444 3178
imp 3179 76
all 3180
imp 3181 76
* 1 3178
+ 3183 200
= 17 3184
imp 3185 76
all 3186
imp 3187 76
imp 3188 76
imp 3182 3189
imp 3190 76
imp 3191 76
imp 3176 3192
imp 3193 76
imp 3194 76
imp 415 3195
imp 3196 76
imp 3197 76
all 3198
imp 3199 76
imp 3200 76
all 3201
imp 3202 76
imp 3203 2245
imp 3204 76
imp 3205 76
imp 3169 3206
imp 3207 76
imp 3208 76
all 3209
imp 3210 76
imp 3211 76
all 3212
imp 3213 76
imp 3214 76
all 3215
imp 3216 76
imp 3217 76
all 3218
imp 3219 76
imp 3151 3220
imp 3221 76
imp 3168 3222
imp 3223 76
* 5 710
s 3225
+ 3226 1
= 3227 426
imp 3228 76
all 3229
imp 3230 76
+ 431 3225
= 114 3232
imp 3233 76
all 3234
imp 3235 76
imp 3236 76
imp 3231 3237
imp 3238 76
imp 267 3239
imp 957 3240
all 3241
all 3242
imp 3243 993
imp 3244 76
imp 3245 76
imp 415 3246
imp 3247 76
imp 3248 76
all 3249
imp 3250 76
imp 3251 76
all 3252
imp 3253 76
* 896 1333
s 3255
= 7 3256
imp 3257 76
all 3258
imp 3259 76
* 1 3256
+ 3261 5
= 445 3262
imp 3263 76
all 3264
imp 3265 76
imp 3266 76
imp 3260 3267
imp 3268 76
imp 3269 1024
imp 3270 76
imp 3271 76
imp 3254 3272
imp 3273 76
imp 3274 76
imp 953 3275
imp 3276 76
imp 3277 76
imp 3224 3278
imp 3279 76
imp 3280 76
imp 3162 3281
imp 3282 76
imp 3283 76
all 3284
imp 3285 76
imp 3286 76
all 3287
imp 3288 76
imp 3289 76
all 3290
imp 3291 76
imp 3292 76
all 3293
imp 3294 76
imp 3295 76
all 3296
imp 3297 76
imp 3147 3298
imp 3147 76
imp 3300 161
imp 3301 76
imp 3299 3302
imp 3303 76
imp 3304 649
imp 3305 76
imp 3306 76
imp 296 3307
imp 3308 76
imp 3309 76
all 3310
imp 3311 76
imp 3312 76
all 3313
imp 3314 76
imp 3143 3315
all 3316
imp 3317 76
imp 3139 3318
imp 3319 76
imp 3320 76
imp 332 3321
imp 3322 76
imp 3323 76
all 3324
imp 3325 76
imp 3326 76
all 3327
imp 3328 76
imp 3329 1637
imp 3124 3330
imp 3101 3331
imp 3048 3332
all 3333
all 3334
all 3335
all 3336
= 444 319
imp 3338 76
all 3339
imp 3340 76
+ 324 200
= 17 3342
imp 3343 76
all 3344
imp 3345 76
imp 3346 76
imp 3341 3347
imp 3348 76
= 351 380
imp 3350 76
all 3351
imp 3352 76
= 358 373
imp 3353 3354
= 2148 350
imp 3356 76
all 3357
imp 3358 76
imp 3359 367
imp 3360 76
imp 3355 3361
imp 3362 76
* 372 400
s 3364
= 333 3365
imp 3366 76
all 3367
imp 3368 76
* 1 3365
+ 3370 99
= 735 3371
imp 3372 76
all 3373
imp 3374 76
imp 3375 76
imp 3369 3376
imp 3377 76
+ 896 1
= 3379 350
imp 3380 76
all 3381
imp 3382 76
imp 3383 396
= 399 1333
= 444 2217
imp 3386 76
all 3387
imp 3388 76
+ 2222 200
= 17 3390
imp 3391 76
all 3392
imp 3393 76
imp 3394 76
imp 3389 3395
imp 3396 76
imp 3397 76
imp 2215 3398
imp 3399 76
imp 3400 76
imp 415 3401
imp 3402 76
imp 3403 76
all 3404
imp 3405 76
imp 3406 76
all 3407
imp 3408 76
imp 3409 553
imp 3410 76
imp 3411 76
imp 3385 3412
imp 3413 76
imp 3414 76
all 3415
imp 3416 76
imp 3417 76
all 3418
imp 3419 76
imp 3420 76
all 3421
imp 3422 76
imp 3423 76
all 3424
imp 3425 76
imp 3353 3426
imp 3427 76
imp 3384 3428
imp 3429 76
* 5 2165
s 3431
+ 3432 1
= 3433 426
imp 3434 76
all 3435
imp 3436 76
+ 431 3431
= 114 3438
imp 3439 76
all 3440
imp 3441 76
imp 3442 76
imp 3437 3443
imp 3444 76
imp 267 3445
imp 513 3446
all 3447
all 3448
imp 3449 533
imp 3450 76
imp 3451 76
imp 415 3452
imp 3453 76
imp 3454 76
all 3455
imp 3456 76
imp 3457 76
all 3458
imp 3459 76
imp 3460 607
imp 3461 76
imp 3462 76
imp 3430 3463
imp 3464 76
imp 3465 76
imp 3378 3466
imp 3467 76
imp 3468 76
imp 3363 3469
imp 3470 76
imp 3471 76
all 3472
imp 3473 76
imp 3474 76
all 3475
imp 3476 76
imp 3477 76
all 3478
imp 3479 76
imp 3480 76
all 3481
imp 3482 76
imp 3483 649
imp 3484 76
imp 3485 76
imp 296 3486
imp 3487 76
imp 3488 76
all 3489
imp 3490 76
imp 3491 76
all 3492
imp 3493 76
imp 349 3494
all 3495
imp 3496 76
imp 3349 3497
imp 3498 76
imp 3499 76
imp 332 3500
imp 3501 76
imp 3502 76
all 3503
imp 3504 76
imp 3505 76
all 3506
imp 3507 76
= 199 319
imp 3509 76
all 3510
imp 3511 76
+ 324 114
= 17 3513
imp 3514 76
all 3515
imp 3516 76
imp 3517 76
imp 3512 3518
imp 3519 76
* 5 1333
s 3521
+ 3522 1
= 3523 426
imp 3524 76
all 3525
imp 3526 76
+ 431 3521
= 114 3528
imp 3529 76
all 3530
imp 3531 76
imp 3532 76
imp 3527 3533
imp 3534 76
imp 267 3535
imp 513 3536
all 3537
all 3538
imp 3539 533
imp 3540 76
imp 3541 76
imp 415 3542
imp 3543 76
imp 3544 76
all 3545
imp 3546 76
imp 3547 76
all 3548
imp 3549 76
imp 3550 607
imp 3551 76
imp 3552 76
imp 3430 3553
imp 3554 76
imp 3555 76
imp 3378 3556
imp 3557 76
imp 3558 76
imp 3363 3559
imp 3560 76
imp 3561 76
all 3562
imp 3563 76
imp 3564 76
all 3565
imp 3566 76
imp 3567 76
all 3568
imp 3569 76
imp 3570 76
all 3571
imp 3572 76
imp 3573 649
imp 3574 76
imp 3575 76
imp 296 3576
imp 3577 76
imp 3578 76
all 3579
imp 3580 76
imp 3581 76
all 3582
imp 3583 76
imp 349 3584
all 3585
imp 3586 76
imp 3520 3587
imp 3588 76
imp 3589 76
imp 332 3590
imp 3591 76
imp 3592 76
all 3593
imp 3594 76
imp 3595 76
all 3596
imp 3597 76
imp 1906 1848
all 3599
imp 3600 76
imp 1902 3601
imp 3602 76
imp 3603 76
imp 332 3604
imp 3605 76
imp 3606 76
all 3607
imp 3608 76
imp 3609 76
all 3610
imp 3611 76
imp 3612 649
imp 3613 76
imp 3614 76
imp 296 3615
imp 3616 76
imp 3617 76
all 3618
imp 3619 76
imp 3620 76
all 3621
imp 3622 76
imp 349 3623
all 3624
imp 3625 76
imp 345 3626
imp 3627 76
imp 3628 76
imp 332 3629
imp 3630 76
imp 3631 76
all 3632
imp 3633 76
imp 3634 76
all 3635
imp 3636 76
imp 3637 1637
imp 3598 3638
imp 3508 3639
all 3640
all 3641
all 3642
imp 3337 3643
ind 2944
= 1 18
= 1 99
imp 349 2694
all 3648
imp 3649 76
imp 345 3650
imp 3651 76
imp 3652 76
imp 332 3653
imp 3654 76
imp 3655 76
all 3656
imp 3657 76
imp 3658 76
all 3659
imp 3660 76
imp 3661 161
= 351 735
imp 3663 76
all 3664
imp 3665 76
= 358 400
imp 3666 3667
= 3154 350
imp 3669 76
all 3670
imp 3671 76
imp 3672 367
imp 3673 76
imp 3668 3674
imp 3675 76
* 372 1333
s 3677
= 333 3678
imp 3679 76
all 3680
imp 3681 76
* 1 3678
+ 3683 99
= 445 3684
imp 3685 76
all 3686
imp 3687 76
imp 3688 76
imp 3682 3689
imp 3690 76
= 3163 350
imp 3692 76
all 3693
imp 3694 76
imp 3695 396
= 399 710
imp 3203 553
imp 3698 76
imp 3699 76
imp 3697 3700
imp 3701 76
imp 3702 76
all 3703
imp 3704 76
imp 3705 76
all 3706
imp 3707 76
imp 3708 76
all 3709
imp 3710 76
imp 3711 76
all 3712
imp 3713 76
imp 3666 3714
imp 3715 76
imp 3696 3716
imp 3717 76
imp 3718 610
imp 3719 76
imp 3720 76
imp 3691 3721
imp 3722 76
imp 3723 76
imp 3676 3724
imp 3725 76
imp 3726 76
all 3727
imp 3728 76
imp 3729 76
all 3730
imp 3731 76
imp 3732 76
all 3733
imp 3734 76
imp 3735 76
all 3736
imp 3737 76
imp 3738 649
imp 3739 76
imp 3740 76
imp 296 3741
imp 3742 76
imp 3743 76
all 3744
imp 3745 76
imp 3746 76
all 3747
imp 3748 76
imp 349 3749
all 3750
imp 3751 76
imp 345 3752
imp 3753 76
imp 3754 76
imp 332 3755
imp 3756 76
imp 3757 76
all 3758
imp 3759 76
imp 3760 76
all 3761
imp 3762 76
imp 3763 161
all 3764
* 372 445
s 3766
= 333 3767
imp 3768 76
all 3769
imp 3770 76
* 1 3767
+ 3772 99
= 710 3773
imp 3774 76
all 3775
imp 3776 76
imp 3777 76
imp 3771 3778
imp 3779 76
imp 3780 613
imp 3781 76
imp 3782 76
imp 371 3783
imp 3784 76
imp 3785 76
all 3786
imp 3787 76
imp 3788 76
all 3789
imp 3790 76
imp 3791 76
all 3792
imp 3793 76
imp 3794 76
all 3795
imp 3796 76
imp 3797 649
imp 3798 76
imp 3799 76
imp 296 3800
imp 3801 76
imp 3802 76
all 3803
imp 3804 76
imp 3805 76
all 3806
imp 3807 76
imp 349 3808
all 3809
imp 3810 76
imp 345 3811
imp 3812 76
imp 3813 76
imp 332 3814
imp 3815 76
imp 3816 76
all 3817
imp 3818 76
imp 3819 76
all 3820
imp 3821 76
imp 3822 161
all 3823
all 3824
= 416 382
imp 3826 76
all 3827
imp 3828 76
imp 3829 76
imp 379 3830
imp 3831 76
imp 3832 613
imp 3833 76
imp 3834 76
imp 371 3835
imp 3836 76
imp 3837 76
all 3838
imp 3839 76
imp 3840 76
all 3841
imp 3842 76
imp 3843 76
all 3844
imp 3845 76
imp 3846 76
all 3847
imp 3848 76
imp 3849 649
imp 3850 76
imp 3851 76
imp 296 3852
imp 3853 76
imp 3854 76
all 3855
imp 3856 76
imp 3857 76
all 3858
imp 3859 76
imp 349 3860
all 3861
imp 3862 76
imp 345 3863
imp 3864 76
imp 3865 76
imp 332 3866
imp 3867 76
imp 3868 76
all 3869
imp 3870 76
imp 3871 76
all 3872
imp 3873 76
imp 3874 161
all 3875
all 3876
all 3877
hyp
spec 679 357 3879
spec 3878 200 3880
spec 3825 114 3881
spec 3765 221 3882
spec 3662 17 3883
mp 3508 3884 3879
refl 17
law 3886
subst 3647 17 0 3885 3887
= 0 13
= 1 17
imp 349 1471
all 3891
imp 3892 76
imp 345 3893
imp 3894 76
imp 3895 76
imp 332 3896
imp 3897 76
imp 3898 76
all 3899
imp 3900 76
imp 3901 76
all 3902
imp 3903 76
imp 3904 161
spec 3765 99 3882
spec 3905 5 3906
mp 3598 3907 3879
refl 5
law 3909
subst 3890 5 0 3908 3910
= 0 2
= 1 5
imp 349 2923
all 3914
imp 3915 76
imp 345 3916
imp 3917 76
imp 3918 76
imp 332 3919
imp 3920 76
imp 3921 76
all 3922
imp 3923 76
imp 3924 76
all 3925
imp 3926 76
imp 3927 161
imp 701 2082
all 3929
imp 3930 76
imp 697 3931
imp 3932 76
imp 3933 76
imp 332 3934
imp 3935 76
imp 3936 76
all 3937
imp 3938 76
imp 3939 76
all 3940
imp 3941 76
imp 3942 649
imp 3943 76
imp 3944 76
imp 296 3945
imp 3946 76
imp 3947 76
all 3948
imp 3949 76
imp 3950 76
all 3951
imp 3952 76
imp 349 3953
all 3954
imp 3955 76
imp 345 3956
imp 3957 76
imp 3958 76
imp 332 3959
imp 3960 76
imp 3961 76
all 3962
imp 3963 76
imp 3964 76
all 3965
imp 3966 76
imp 3967 161
all 3968
= 704 445
imp 3970 76
all 3971
imp 3972 76
= 709 1351
imp 3974 76
all 3975
imp 3976 76
= 715 737
imp 3977 3978
+ 1351 1
= 3980 373
imp 3981 76
all 3982
imp 3983 76
imp 3984 723
imp 3985 76
imp 3979 3986
imp 3987 76
+ 2181 1
= 3989 373
imp 3990 76
all 3991
imp 3992 76
imp 3993 367
= 736 1708
v n31
= 147 3996
imp 3997 76
all 3998
imp 3999 76
imp 4000 440
all 4001
all 4002
s 2751
* 4004 5
s 4005
= 444 4006
imp 4007 76
all 4008
imp 4009 76
* 1 4006
+ 4011 200
= 17 4012
imp 4013 76
all 4014
imp 4015 76
imp 4016 76
imp 4010 4017
imp 4018 76
imp 4019 76
imp 4003 4020
imp 4021 76
imp 4022 76
imp 415 4023
imp 4024 76
imp 4025 76
all 4026
imp 4027 76
imp 4028 76
all 4029
imp 4030 76
imp 4031 819
imp 4032 76
imp 4033 76
imp 3995 4034
imp 4035 76
imp 4036 76
all 4037
imp 4038 76
imp 4039 76
all 4040
imp 4041 76
imp 4042 76
all 4043
imp 4044 76
imp 4045 76
all 4046
imp 4047 76
imp 3977 4048
imp 4049 76
imp 3994 4050
imp 4051 76
* 481 2027
s 4053
= 7 4054
imp 4055 76
all 4056
imp 4057 76
* 1 4054
+ 4059 5
= 747 4060
imp 4061 76
all 4062
imp 4063 76
imp 4064 76
imp 4058 4065
imp 4066 76
imp 4067 1024
imp 4068 76
imp 4069 76
imp 1004 4070
imp 4071 76
imp 4072 76
imp 953 4073
imp 4074 76
imp 4075 76
imp 4052 4076
imp 4077 76
imp 4078 76
imp 3988 4079
imp 4080 76
imp 4081 76
all 4082
imp 4083 76
imp 4084 76
all 4085
imp 4086 76
imp 4087 76
all 4088
imp 4089 76
imp 4090 76
all 4091
imp 4092 76
imp 4093 76
all 4094
imp 4095 76
imp 3973 4096
imp 3973 76
imp 4098 161
imp 4099 76
imp 4097 4100
imp 4101 76
imp 4102 649
imp 4103 76
imp 4104 76
imp 296 4105
imp 4106 76
imp 4107 76
all 4108
imp 4109 76
imp 4110 76
all 4111
imp 4112 76
imp 701 4113
all 4114
imp 4115 76
imp 697 4116
imp 4117 76
imp 4118 76
imp 332 4119
imp 4120 76
imp 4121 76
all 4122
imp 4123 76
imp 4124 76
all 4125
imp 4126 76
imp 4127 649
imp 4128 76
imp 4129 76
imp 296 4130
imp 4131 76
imp 4132 76
all 4133
imp 4134 76
imp 4135 76
all 4136
imp 4137 76
imp 349 4138
all 4139
imp 4140 76
imp 345 4141
imp 4142 76
imp 4143 76
imp 332 4144
imp 4145 76
imp 4146 76
all 4147
imp 4148 76
imp 4149 76
all 4150
imp 4151 76
imp 4152 161
all 4153
all 4154
* 481 747
s 4156
= 7 4157
imp 4158 76
all 4159
imp 4160 76
* 1 4157
+ 4162 5
= 1708 4163
imp 4164 76
all 4165
imp 4166 76
imp 4167 76
imp 4161 4168
imp 4169 76
imp 4170 1024
imp 4171 76
imp 4172 76
imp 1004 4173
imp 4174 76
imp 4175 76
imp 953 4176
imp 4177 76
imp 4178 76
imp 840 4179
imp 4180 76
imp 4181 76
imp 727 4182
imp 4183 76
imp 4184 76
all 4185
imp 4186 76
imp 4187 76
all 4188
imp 4189 76
imp 4190 76
all 4191
imp 4192 76
imp 4193 76
all 4194
imp 4195 76
imp 4196 76
all 4197
imp 4198 76
imp 708 4199
imp 4200 1057
imp 4201 76
imp 4202 649
imp 4203 76
imp 4204 76
imp 296 4205
imp 4206 76
imp 4207 76
all 4208
imp 4209 76
imp 4210 76
all 4211
imp 4212 76
imp 701 4213
all 4214
imp 4215 76
imp 697 4216
imp 4217 76
imp 4218 76
imp 332 4219
imp 4220 76
imp 4221 76
all 4222
imp 4223 76
imp 4224 76
all 4225
imp 4226 76
imp 4227 649
imp 4228 76
imp 4229 76
imp 296 4230
imp 4231 76
imp 4232 76
all 4233
imp 4234 76
imp 4235 76
all 4236
imp 4237 76
imp 349 4238
all 4239
imp 4240 76
imp 345 4241
imp 4242 76
imp 4243 76
imp 332 4244
imp 4245 76
imp 4246 76
all 4247
imp 4248 76
imp 4249 76
all 4250
imp 4251 76
imp 4252 161
all 4253
all 4254
all 4255
= 739 1012
imp 4257 76
all 4258
imp 4259 76
imp 4260 76
imp 1010 4261
imp 4262 76
imp 4263 1024
imp 4264 76
imp 4265 76
imp 1004 4266
imp 4267 76
imp 4268 76
imp 953 4269
imp 4270 76
imp 4271 76
imp 840 4272
imp 4273 76
imp 4274 76
imp 727 4275
imp 4276 76
imp 4277 76
all 4278
imp 4279 76
imp 4280 76
all 4281
imp 4282 76
imp 4283 76
all 4284
imp 4285 76
imp 4286 76
all 4287
imp 4288 76
imp 4289 76
all 4290
imp 4291 76
imp 708 4292
imp 4293 1057
imp 4294 76
imp 4295 649
imp 4296 76
imp 4297 76
imp 296 4298
imp 4299 76
imp 4300 76
all 4301
imp 4302 76
imp 4303 76
all 4304
imp 4305 76
imp 701 4306
all 4307
imp 4308 76
imp 697 4309
imp 4310 76
imp 4311 76
imp 332 4312
imp 4313 76
imp 4314 76
all 4315
imp 4316 76
imp 4317 76
all 4318
imp 4319 76
imp 4320 649
imp 4321 76
imp 4322 76
imp 296 4323
imp 4324 76
imp 4325 76
all 4326
imp 4327 76
imp 4328 76
all 4329
imp 4330 76
imp 349 4331
all 4332
imp 4333 76
imp 345 4334
imp 4335 76
imp 4336 76
imp 332 4337
imp 4338 76
imp 4339 76
all 4340
imp 4341 76
imp 4342 76
all 4343
imp 4344 76
imp 4345 161
all 4346
all 4347
all 4348
all 4349
spec 1115 357 3879
spec 4350 200 4351
spec 4256 114 4352
spec 4155 99 4353
spec 3969 114 4354
spec 3928 1 4355
mp 3637 4356 3879
refl 1
law 4358
subst 3913 1 0 4357 4359
+ 0 0
= 1 4361
add0 0
law 4363
refl 4361
law 4365
subst 4362 4361 0 4364 4366
subst 3912 0 1 4360 4367
subst 3889 0 5 3911 4368
subst 3646 0 17 3888 4369
intro 4370
intro 4371
intro 4372
gen 4373
gen 4374
gen 4375
intro 4376
mp 3644 3645 4377
= 199 3126
imp 4379 76
all 4380
imp 4381 76
+ 3131 114
= 17 4383
imp 4384 76
all 4385
imp 4386 76
imp 4387 76
imp 4382 4388
imp 4389 76
= 351 1333
imp 4391 76
all 4392
imp 4393 76
= 358 735
imp 4394 4395
= 2156 350
imp 4397 76
all 4398
imp 4399 76
imp 4400 367
imp 4401 76
imp 4396 4402
imp 4403 76
= 2166 350
imp 4405 76
all 4406
imp 4407 76
imp 4408 396
= 399 416
imp 2208 553
imp 4411 76
imp 4412 76
imp 4410 4413
imp 4414 76
imp 4415 76
all 4416
imp 4417 76
imp 4418 76
all 4419
imp 4420 76
imp 4421 76
all 4422
imp 4423 76
imp 4424 76
all 4425
imp 4426 76
imp 4394 4427
imp 4428 76
imp 4409 4429
imp 4430 76
* 5 1692
s 4432
+ 4433 1
= 4434 426
imp 4435 76
all 4436
imp 4437 76
+ 431 4432
= 114 4439
imp 4440 76
all 4441
imp 4442 76
imp 4443 76
imp 4438 4444
imp 4445 76
imp 267 4446
imp 513 4447
all 4448
all 4449
imp 4450 533
imp 4451 76
imp 4452 76
imp 415 4453
imp 4454 76
imp 4455 76
all 4456
imp 4457 76
imp 4458 76
all 4459
imp 4460 76
imp 4461 607
imp 4462 76
imp 4463 76
imp 4431 4464
imp 4465 76
imp 4466 76
imp 3780 4467
imp 4468 76
imp 4469 76
imp 4404 4470
imp 4471 76
imp 4472 76
all 4473
imp 4474 76
imp 4475 76
all 4476
imp 4477 76
imp 4478 76
all 4479
imp 4480 76
imp 4481 76
all 4482
imp 4483 76
imp 4484 649
imp 4485 76
imp 4486 76
imp 296 4487
imp 4488 76
imp 4489 76
all 4490
imp 4491 76
imp 4492 76
all 4493
imp 4494 76
imp 3143 4495
all 4496
imp 4497 76
imp 4390 4498
imp 4499 76
imp 4500 76
imp 332 4501
imp 4502 76
imp 4503 76
all 4504
imp 4505 76
imp 4506 76
all 4507
imp 4508 76
= 1493 352
imp 4510 76
all 4511
imp 4512 76
= 2141 359
imp 4513 4514
= 362 398
imp 4516 76
all 4517
imp 4518 76
imp 4519 367
imp 4520 76
imp 4515 4521
imp 4522 76
* 977 373
s 4524
= 333 4525
imp 4526 76
all 4527
imp 4528 76
* 1 4525
+ 4530 99
= 380 4531
imp 4532 76
all 4533
imp 4534 76
imp 4535 76
imp 4529 4536
imp 4537 76
= 391 398
imp 4539 76
all 4540
imp 4541 76
imp 4542 396
+ 373 99
= 4544 400
= 199 1534
imp 4546 76
all 4547
imp 4548 76
+ 1539 114
= 17 4550
imp 4551 76
all 4552
imp 4553 76
imp 4554 76
imp 4549 4555
imp 4556 76
imp 4557 76
imp 1531 4558
imp 4559 76
imp 4560 76
imp 415 4561
imp 4562 76
imp 4563 76
all 4564
imp 4565 76
imp 4566 76
all 4567
imp 4568 76
imp 4569 550
imp 4570 76
imp 4571 76
imp 473 4572
imp 4573 76
imp 4574 76
imp 4545 4575
imp 4576 76
imp 4577 76
all 4578
imp 4579 76
imp 4580 76
all 4581
imp 4582 76
imp 4583 76
all 4584
imp 4585 76
imp 4586 76
all 4587
imp 4588 76
imp 4513 4589
imp 4590 76
imp 4543 4591
imp 4592 76
* 5 1343
s 4594
+ 4595 1
= 4596 426
imp 4597 76
all 4598
imp 4599 76
+ 431 4594
= 114 4601
imp 4602 76
all 4603
imp 4604 76
imp 4605 76
imp 4600 4606
imp 4607 76
imp 267 4608
imp 513 4609
all 4610
all 4611
imp 4612 533
imp 4613 76
imp 4614 76
imp 415 4615
imp 4616 76
imp 4617 76
all 4618
imp 4619 76
imp 4620 76
all 4621
imp 4622 76
imp 4623 607
imp 4624 76
imp 4625 76
imp 4593 4626
imp 4627 76
imp 4628 76
imp 4538 4629
imp 4630 76
imp 4631 76
imp 4523 4632
imp 4633 76
imp 4634 76
all 4635
imp 4636 76
imp 4637 76
all 4638
imp 4639 76
imp 4640 76
all 4641
imp 4642 76
imp 4643 76
all 4644
imp 4645 76
= 114 8
imp 4647 76
imp 4646 4648
imp 4649 76
imp 4650 76
imp 4509 4651
imp 4652 76
imp 4653 76
all 4654
imp 4655 76
imp 4656 76
all 4657
s 372
* 4659 5
s 4660
= 333 4661
imp 4662 76
all 4663
imp 4664 76
* 1 4661
+ 4666 99
= 17 4667
imp 4668 76
all 4669
imp 4670 76
imp 4671 76
imp 4665 4672
imp 4673 76
= 7 1502
imp 4675 76
all 4676
imp 4677 76
* 5 728
s 4679
+ 4680 1
= 4681 426
imp 4682 76
all 4683
imp 4684 76
+ 431 4679
= 114 4686
imp 4687 76
all 4688
imp 4689 76
imp 4690 76
imp 4685 4691
imp 4692 76
imp 267 4693
imp 513 4694
all 4695
all 4696
imp 4697 533
imp 4698 76
imp 4699 76
imp 415 4700
imp 4701 76
imp 4702 76
all 4703
imp 4704 76
imp 4705 76
all 4706
imp 4707 76
imp 4708 607
imp 4709 76
imp 4710 76
imp 3718 4711
imp 4712 76
imp 4713 76
imp 3691 4714
imp 4715 76
imp 4716 76
imp 3676 4717
imp 4718 76
imp 4719 76
all 4720
imp 4721 76
imp 4722 76
all 4723
imp 4724 76
imp 4725 76
all 4726
imp 4727 76
imp 4728 76
all 4729
imp 4730 76
imp 4731 649
imp 4732 76
imp 4733 76
imp 296 4734
imp 4735 76
imp 4736 76
all 4737
imp 4738 76
imp 4739 76
all 4740
imp 4741 76
imp 4678 4742
all 4743
imp 4744 76
imp 4674 4745
imp 4746 76
imp 4747 76
imp 332 4748
imp 4749 76
imp 4750 76
all 4751
imp 4752 76
imp 4753 76
all 4754
imp 4755 76
= 199 684
imp 4757 76
all 4758
imp 4759 76
+ 689 114
= 17 4761
imp 4762 76
all 4763
imp 4764 76
imp 4765 76
imp 4760 4766
imp 4767 76
= 351 445
imp 4769 76
all 4770
imp 4771 76
= 358 1333
imp 4772 4773
+ 445 1
= 4775 350
imp 4776 76
all 4777
imp 4778 76
imp 4779 367
imp 4780 76
imp 4774 4781
imp 4782 76
* 372 710
s 4784
= 333 4785
imp 4786 76
all 4787
imp 4788 76
* 1 4785
+ 4790 99
= 416 4791
imp 4792 76
all 4793
imp 4794 76
imp 4795 76
imp 4789 4796
imp 4797 76
+ 446 1
= 4799 350
imp 4800 76
all 4801
imp 4802 76
imp 4803 396
= 399 776
= 147 1708
imp 4806 76
all 4807
imp 4808 76
imp 4809 440
all 4810
all 4811
s 2027
* 4813 5
s 4814
= 444 4815
imp 4816 76
all 4817
imp 4818 76
* 1 4815
+ 4820 200
= 17 4821
imp 4822 76
all 4823
imp 4824 76
imp 4825 76
imp 4819 4826
imp 4827 76
imp 4828 76
imp 4812 4829
imp 4830 76
imp 4831 76
imp 415 4832
imp 4833 76
imp 4834 76
all 4835
imp 4836 76
imp 4837 76
all 4838
imp 4839 76
imp 4840 553
imp 4841 76
imp 4842 76
imp 4805 4843
imp 4844 76
imp 4845 76
all 4846
imp 4847 76
imp 4848 76
all 4849
imp 4850 76
imp 4851 76
all 4852
imp 4853 76
imp 4854 76
all 4855
imp 4856 76
imp 4772 4857
imp 4858 76
imp 4804 4859
imp 4860 76
* 5 1359
s 4862
+ 4863 1
= 4864 426
imp 4865 76
all 4866
imp 4867 76
+ 431 4862
= 114 4869
imp 4870 76
all 4871
imp 4872 76
imp 4873 76
imp 4868 4874
imp 4875 76
imp 267 4876
imp 513 4877
all 4878
all 4879
imp 4880 533
imp 4881 76
imp 4882 76
imp 415 4883
imp 4884 76
imp 4885 76
all 4886
imp 4887 76
imp 4888 76
all 4889
imp 4890 76
imp 4891 607
imp 4892 76
imp 4893 76
imp 4861 4894
imp 4895 76
imp 4896 76
imp 4798 4897
imp 4898 76
imp 4899 76
imp 4783 4900
imp 4901 76
imp 4902 76
all 4903
imp 4904 76
imp 4905 76
all 4906
imp 4907 76
imp 4908 76
all 4909
imp 4910 76
imp 4911 76
all 4912
imp 4913 76
imp 4914 649
imp 4915 76
imp 4916 76
imp 296 4917
imp 4918 76
imp 4919 76
all 4920
imp 4921 76
imp 4922 76
all 4923
imp 4924 76
imp 701 4925
all 4926
imp 4927 76
imp 4768 4928
imp 4929 76
imp 4930 76
imp 332 4931
imp 4932 76
imp 4933 76
all 4934
imp 4935 76
imp 4936 76
all 4937
imp 4938 76
= 2401 373
imp 4940 76
all 4941
imp 4942 76
= 399 352
imp 4943 4944
= 709 359
imp 4946 76
all 4947
imp 4948 76
imp 4949 367
imp 4950 76
imp 4945 4951
imp 4952 76
* 861 380
s 4954
= 333 4955
imp 4956 76
all 4957
imp 4958 76
* 1 4955
+ 4960 99
= 400 4961
imp 4962 76
all 4963
imp 4964 76
imp 4965 76
imp 4959 4966
imp 4967 76
= 1166 359
imp 4969 76
all 4970
imp 4971 76
imp 4972 396
+ 380 99
= 4974 735
= 199 2440
imp 4976 76
all 4977
imp 4978 76
+ 2445 114
= 17 4980
imp 4981 76
all 4982
imp 4983 76
imp 4984 76
imp 4979 4985
imp 4986 76
imp 4987 76
imp 2438 4988
imp 4989 76
imp 4990 76
imp 415 4991
imp 4992 76
imp 4993 76
all 4994
imp 4995 76
imp 4996 76
all 4997
imp 4998 76
imp 4999 550
imp 5000 76
imp 5001 76
imp 1196 5002
imp 5003 76
imp 5004 76
imp 4975 5005
imp 5006 76
imp 5007 76
all 5008
imp 5009 76
imp 5010 76
all 5011
imp 5012 76
imp 5013 76
all 5014
imp 5015 76
imp 5016 76
all 5017
imp 5018 76
imp 4943 5019
imp 5020 76
imp 4973 5021
imp 5022 76
* 5 1532
s 5024
+ 5025 1
= 5026 426
imp 5027 76
all 5028
imp 5029 76
+ 431 5024
= 114 5031
imp 5032 76
all 5033
imp 5034 76
imp 5035 76
imp 5030 5036
imp 5037 76
imp 267 5038
imp 513 5039
all 5040
all 5041
imp 5042 533
imp 5043 76
imp 5044 76
imp 415 5045
imp 5046 76
imp 5047 76
all 5048
imp 5049 76
imp 5050 76
all 5051
imp 5052 76
imp 5053 607
imp 5054 76
imp 5055 76
imp 5023 5056
imp 5057 76
imp 5058 76
imp 4968 5059
imp 5060 76
imp 5061 76
imp 4953 5062
imp 5063 76
imp 5064 76
all 5065
imp 5066 76
imp 5067 76
all 5068
imp 5069 76
imp 5070 76
all 5071
imp 5072 76
imp 5073 76
all 5074
imp 5075 76
imp 5076 1638
imp 5077 76
imp 5078 76
imp 4939 5079
imp 5080 76
imp 5081 76
all 5082
imp 5083 76
imp 5084 76
all 5085
imp 5086 76
imp 4756 5087
imp 1136 4495
all 5089
imp 5090 76
imp 1132 5091
imp 5092 76
imp 5093 76
imp 332 5094
imp 5095 76
imp 5096 76
all 5097
imp 5098 76
imp 5099 76
all 5100
imp 5101 76
= 351 710
imp 5103 76
all 5104
imp 5105 76
= 358 445
imp 5106 5107
= 718 350
imp 5109 76
all 5110
imp 5111 76
imp 5112 367
imp 5113 76
imp 5108 5114
imp 5115 76
* 372 416
s 5117
= 333 5118
imp 5119 76
all 5120
imp 5121 76
* 1 5118
+ 5123 99
= 776 5124
imp 5125 76
all 5126
imp 5127 76
imp 5128 76
imp 5122 5129
imp 5130 76
= 729 350
imp 5132 76
all 5133
imp 5134 76
imp 5135 396
= 399 737
imp 775 553
imp 5138 76
imp 5139 76
imp 5137 5140
imp 5141 76
imp 5142 76
all 5143
imp 5144 76
imp 5145 76
all 5146
imp 5147 76
imp 5148 76
all 5149
imp 5150 76
imp 5151 76
all 5152
imp 5153 76
imp 5106 5154
imp 5155 76
imp 5136 5156
imp 5157 76
* 5 1926
s 5159
+ 5160 1
= 5161 426
imp 5162 76
all 5163
imp 5164 76
+ 431 5159
= 114 5166
imp 5167 76
all 5168
imp 5169 76
imp 5170 76
imp 5165 5171
imp 5172 76
imp 267 5173
imp 513 5174
all 5175
all 5176
imp 5177 533
imp 5178 76
imp 5179 76
imp 415 5180
imp 5181 76
imp 5182 76
all 5183
imp 5184 76
imp 5185 76
all 5186
imp 5187 76
imp 5188 607
imp 5189 76
imp 5190 76
imp 5158 5191
imp 5192 76
imp 5193 76
imp 5131 5194
imp 5195 76
imp 5196 76
imp 5116 5197
imp 5198 76
imp 5199 76
all 5200
imp 5201 76
imp 5202 76
all 5203
imp 5204 76
imp 5205 76
all 5206
imp 5207 76
imp 5208 76
all 5209
imp 5210 76
imp 5211 649
imp 5212 76
imp 5213 76
imp 296 5214
imp 5215 76
imp 5216 76
all 5217
imp 5218 76
imp 5219 76
all 5220
imp 5221 76
imp 1311 5222
all 5223
imp 5224 76
imp 1307 5225
imp 5226 76
imp 5227 76
imp 332 5228
imp 5229 76
imp 5230 76
all 5231
imp 5232 76
imp 5233 76
all 5234
imp 5235 76
= 847 380
imp 5237 76
all 5238
imp 5239 76
= 1490 373
imp 5240 5241
= 2148 509
imp 5243 76
all 5244
imp 5245 76
imp 5246 367
imp 5247 76
imp 5242 5248
imp 5249 76
* 1502 400
s 5251
= 333 5252
imp 5253 76
all 5254
imp 5255 76
* 1 5252
+ 5257 99
= 735 5258
imp 5259 76
all 5260
imp 5261 76
imp 5262 76
imp 5256 5263
imp 5264 76
= 3379 509
imp 5266 76
all 5267
imp 5268 76
imp 5269 396
= 852 1333
imp 3409 1562
imp 5272 76
imp 5273 76
imp 5271 5274
imp 5275 76
imp 5276 76
all 5277
imp 5278 76
imp 5279 76
all 5280
imp 5281 76
imp 5282 76
all 5283
imp 5284 76
imp 5285 76
all 5286
imp 5287 76
imp 5240 5288
imp 5289 76
imp 5270 5290
imp 5291 76
imp 5292 3463
imp 5293 76
imp 5294 76
imp 5265 5295
imp 5296 76
imp 5297 76
imp 5250 5298
imp 5299 76
imp 5300 76
all 5301
imp 5302 76
imp 5303 76
all 5304
imp 5305 76
imp 5306 76
all 5307
imp 5308 76
imp 5309 76
all 5310
imp 5311 76
imp 5312 1638
imp 5313 76
imp 5314 76
imp 5236 5315
imp 5316 76
imp 5317 76
all 5318
imp 5319 76
imp 5320 76
all 5321
imp 5322 76
imp 5102 5323
all 5324
imp 4861 1250
imp 5326 76
imp 5327 76
imp 4798 5328
imp 5329 76
imp 5330 76
imp 4783 5331
imp 5332 76
imp 5333 76
all 5334
imp 5335 76
imp 5336 76
all 5337
imp 5338 76
imp 5339 76
all 5340
imp 5341 76
imp 5342 76
all 5343
imp 5344 76
imp 5345 649
imp 5346 76
imp 5347 76
imp 296 5348
imp 5349 76
imp 5350 76
all 5351
imp 5352 76
imp 5353 76
all 5354
imp 5355 76
imp 1136 5356
all 5357
imp 5358 76
imp 1132 5359
imp 5360 76
imp 5361 76
imp 332 5362
imp 5363 76
imp 5364 76
all 5365
imp 5366 76
imp 5367 76
all 5368
imp 5369 76
= 351 416
imp 5371 76
all 5372
imp 5373 76
= 358 710
imp 5374 5375
= 1683 350
imp 5377 76
all 5378
imp 5379 76
imp 5380 367
imp 5381 76
imp 5376 5382
imp 5383 76
* 372 776
s 5385
= 333 5386
imp 5387 76
all 5388
imp 5389 76
* 1 5386
+ 5391 99
= 737 5392
imp 5393 76
all 5394
imp 5395 76
imp 5396 76
imp 5390 5397
imp 5398 76
= 1693 350
imp 5400 76
all 5401
imp 5402 76
imp 5403 396
= 399 1351
imp 1736 553
imp 5406 76
imp 5407 76
imp 5405 5408
imp 5409 76
imp 5410 76
all 5411
imp 5412 76
imp 5413 76
all 5414
imp 5415 76
imp 5416 76
all 5417
imp 5418 76
imp 5419 76
all 5420
imp 5421 76
imp 5374 5422
imp 5423 76
imp 5404 5424
imp 5425 76
imp 5426 1440
imp 5427 76
imp 5428 76
imp 5399 5429
imp 5430 76
imp 5431 76
imp 5384 5432
imp 5433 76
imp 5434 76
all 5435
imp 5436 76
imp 5437 76
all 5438
imp 5439 76
imp 5440 76
all 5441
imp 5442 76
imp 5443 76
all 5444
imp 5445 76
imp 5446 649
imp 5447 76
imp 5448 76
imp 296 5449
imp 5450 76
imp 5451 76
all 5452
imp 5453 76
imp 5454 76
all 5455
imp 5456 76
imp 1311 5457
all 5458
imp 5459 76
imp 1307 5460
imp 5461 76
imp 5462 76
imp 332 5463
imp 5464 76
imp 5465 76
all 5466
imp 5467 76
imp 5468 76
all 5469
imp 5470 76
= 847 400
imp 5472 76
all 5473
imp 5474 76
= 1490 380
imp 5475 5476
= 1318 509
imp 5478 76
all 5479
imp 5480 76
imp 5481 367
imp 5482 76
imp 5477 5483
imp 5484 76
* 1502 735
s 5486
= 333 5487
imp 5488 76
all 5489
imp 5490 76
* 1 5487
+ 5492 99
= 1333 5493
imp 5494 76
all 5495
imp 5496 76
imp 5497 76
imp 5491 5498
imp 5499 76
= 1344 509
imp 5501 76
all 5502
imp 5503 76
imp 5504 396
= 852 445
imp 1386 1562
imp 5507 76
imp 5508 76
imp 5506 5509
imp 5510 76
imp 5511 76
all 5512
imp 5513 76
imp 5514 76
all 5515
imp 5516 76
imp 5517 76
all 5518
imp 5519 76
imp 5520 76
all 5521
imp 5522 76
imp 5475 5523
imp 5524 76
imp 5505 5525
imp 5526 76
imp 5527 1616
imp 5528 76
imp 5529 76
imp 5500 5530
imp 5531 76
imp 5532 76
imp 5485 5533
imp 5534 76
imp 5535 76
all 5536
imp 5537 76
imp 5538 76
all 5539
imp 5540 76
imp 5541 76
all 5542
imp 5543 76
imp 5544 76
all 5545
imp 5546 76
imp 5547 1638
imp 5548 76
imp 5549 76
imp 5471 5550
imp 5551 76
imp 5552 76
all 5553
imp 5554 76
imp 5555 76
all 5556
imp 5557 76
imp 5370 5558
all 5559
all 5560
imp 5131 1253
imp 5562 76
imp 5563 76
imp 1150 5564
imp 5565 76
imp 5566 76
all 5567
imp 5568 76
imp 5569 76
all 5570
imp 5571 76
imp 5572 76
all 5573
imp 5574 76
imp 5575 76
all 5576
imp 5577 76
imp 5578 649
imp 5579 76
imp 5580 76
imp 296 5581
imp 5582 76
imp 5583 76
all 5584
imp 5585 76
imp 5586 76
all 5587
imp 5588 76
imp 1136 5589
all 5590
imp 5591 76
imp 1132 5592
imp 5593 76
imp 5594 76
imp 332 5595
imp 5596 76
imp 5597 76
all 5598
imp 5599 76
imp 5600 76
all 5601
imp 5602 76
* 372 737
s 5604
= 333 5605
imp 5606 76
all 5607
imp 5608 76
* 1 5605
+ 5610 99
= 1351 5611
imp 5612 76
all 5613
imp 5614 76
imp 5615 76
imp 5609 5616
imp 5617 76
imp 5618 1443
imp 5619 76
imp 5620 76
imp 1326 5621
imp 5622 76
imp 5623 76
all 5624
imp 5625 76
imp 5626 76
all 5627
imp 5628 76
imp 5629 76
all 5630
imp 5631 76
imp 5632 76
all 5633
imp 5634 76
imp 5635 649
imp 5636 76
imp 5637 76
imp 296 5638
imp 5639 76
imp 5640 76
all 5641
imp 5642 76
imp 5643 76
all 5644
imp 5645 76
imp 1311 5646
all 5647
imp 5648 76
imp 1307 5649
imp 5650 76
imp 5651 76
imp 332 5652
imp 5653 76
imp 5654 76
all 5655
imp 5656 76
imp 5657 76
all 5658
imp 5659 76
* 1502 1333
s 5661
= 333 5662
imp 5663 76
all 5664
imp 5665 76
* 1 5662
+ 5667 99
= 445 5668
imp 5669 76
all 5670
imp 5671 76
imp 5672 76
imp 5666 5673
imp 5674 76
imp 5675 1619
imp 5676 76
imp 5677 76
imp 1501 5678
imp 5679 76
imp 5680 76
all 5681
imp 5682 76
imp 5683 76
all 5684
imp 5685 76
imp 5686 76
all 5687
imp 5688 76
imp 5689 76
all 5690
imp 5691 76
imp 5692 1638
imp 5693 76
imp 5694 76
imp 5660 5695
imp 5696 76
imp 5697 76
all 5698
imp 5699 76
imp 5700 76
all 5701
imp 5702 76
imp 5603 5703
all 5704
all 5705
all 5706
= 737 1158
imp 5708 76
all 5709
imp 5710 76
imp 5711 76
imp 1156 5712
imp 5713 76
imp 5714 1253
imp 5715 76
imp 5716 76
imp 1150 5717
imp 5718 76
imp 5719 76
all 5720
imp 5721 76
imp 5722 76
all 5723
imp 5724 76
imp 5725 76
all 5726
imp 5727 76
imp 5728 76
all 5729
imp 5730 76
imp 5731 649
imp 5732 76
imp 5733 76
imp 296 5734
imp 5735 76
imp 5736 76
all 5737
imp 5738 76
imp 5739 76
all 5740
imp 5741 76
imp 1136 5742
all 5743
imp 5744 76
imp 1132 5745
imp 5746 76
imp 5747 76
imp 332 5748
imp 5749 76
imp 5750 76
all 5751
imp 5752 76
imp 5753 76
all 5754
imp 5755 76
= 2027 1335
imp 5757 76
all 5758
imp 5759 76
imp 5760 76
imp 1332 5761
imp 5762 76
imp 5763 1443
imp 5764 76
imp 5765 76
imp 1326 5766
imp 5767 76
imp 5768 76
all 5769
imp 5770 76
imp 5771 76
all 5772
imp 5773 76
imp 5774 76
all 5775
imp 5776 76
imp 5777 76
all 5778
imp 5779 76
imp 5780 649
imp 5781 76
imp 5782 76
imp 296 5783
imp 5784 76
imp 5785 76
all 5786
imp 5787 76
imp 5788 76
all 5789
imp 5790 76
imp 1311 5791
all 5792
imp 5793 76
imp 1307 5794
imp 5795 76
imp 5796 76
imp 332 5797
imp 5798 76
imp 5799 76
all 5800
imp 5801 76
imp 5802 76
all 5803
imp 5804 76
= 710 1510
imp 5806 76
all 5807
imp 5808 76
imp 5809 76
imp 1508 5810
imp 5811 76
imp 5812 1619
imp 5813 76
imp 5814 76
imp 1501 5815
imp 5816 76
imp 5817 76
all 5818
imp 5819 76
imp 5820 76
all 5821
imp 5822 76
imp 5823 76
all 5824
imp 5825 76
imp 5826 76
all 5827
imp 5828 76
imp 5829 1638
imp 5830 76
imp 5831 76
imp 5805 5832
imp 5833 76
imp 5834 76
all 5835
imp 5836 76
imp 5837 76
all 5838
imp 5839 76
imp 5756 5840
all 5841
all 5842
all 5843
all 5844
spec 1655 350 3879
spec 5845 357 5846
spec 5707 200 5847
spec 5561 198 5848
spec 5325 99 5849
spec 5088 17 5850
mp 2983 5851 3879
= 99 18
+ 99 17
= 114 5854
imp 513 973
all 5856
all 5857
imp 5858 533
imp 5859 76
imp 5860 76
imp 415 5861
imp 5862 76
imp 5863 76
all 5864
imp 5865 76
imp 5866 76
all 5867
imp 5868 76
imp 5869 607
imp 5870 76
imp 5871 76
imp 5158 5872
imp 5873 76
imp 5874 76
imp 5131 5875
imp 5876 76
imp 5877 76
imp 5116 5878
imp 5879 76
imp 5880 76
all 5881
imp 5882 76
imp 5883 76
all 5884
imp 5885 76
imp 5886 76
all 5887
imp 5888 76
imp 5889 76
all 5890
imp 5891 76
imp 5892 649
imp 5893 76
imp 5894 76
imp 296 5895
imp 5896 76
imp 5897 76
all 5898
imp 5899 76
imp 5900 76
all 5901
imp 5902 76
imp 1672 5903
all 5904
imp 5905 76
imp 992 5906
imp 5907 76
imp 5908 76
imp 332 5909
imp 5910 76
imp 5911 76
all 5912
imp 5913 76
imp 5914 76
all 5915
imp 5916 76
= 362 380
imp 5918 76
all 5919
imp 5920 76
imp 5921 1524
= 2148 352
imp 5923 76
all 5924
imp 5925 76
imp 5926 367
imp 5927 76
imp 5922 5928
imp 5929 76
* 390 400
s 5931
= 333 5932
imp 5933 76
all 5934
imp 5935 76
* 1 5932
+ 5937 99
= 735 5938
imp 5939 76
all 5940
imp 5941 76
imp 5942 76
imp 5936 5943
imp 5944 76
= 3379 352
imp 5946 76
all 5947
imp 5948 76
imp 5949 396
+ 400 99
= 5951 1333
= 199 448
imp 5953 76
all 5954
imp 5955 76
+ 453 114
= 17 5957
imp 5958 76
all 5959
imp 5960 76
imp 5961 76
imp 5956 5962
imp 5963 76
imp 5964 76
imp 443 5965
imp 5966 76
imp 5967 76
imp 415 5968
imp 5969 76
imp 5970 76
all 5971
imp 5972 76
imp 5973 76
all 5974
imp 5975 76
imp 5976 550
imp 5977 76
imp 5978 76
imp 3409 5979
imp 5980 76
imp 5981 76
imp 5952 5982
imp 5983 76
imp 5984 76
all 5985
imp 5986 76
imp 5987 76
all 5988
imp 5989 76
imp 5990 76
all 5991
imp 5992 76
imp 5993 76
all 5994
imp 5995 76
imp 5921 5996
imp 5997 76
imp 5950 5998
imp 5999 76
imp 6000 3553
imp 6001 76
imp 6002 76
imp 5945 6003
imp 6004 76
imp 6005 76
imp 5930 6006
imp 6007 76
imp 6008 76
all 6009
imp 6010 76
imp 6011 76
all 6012
imp 6013 76
imp 6014 76
all 6015
imp 6016 76
imp 6017 76
all 6018
imp 6019 76
= 200 8
imp 6021 76
imp 6020 6022
imp 6023 76
imp 6024 76
imp 5917 6025
imp 6026 76
imp 6027 76
all 6028
imp 6029 76
imp 6030 76
all 6031
+ 517 1
s 1502
* 6034 5
s 6035
= 6033 6036
imp 6037 76
all 6038
imp 6039 76
* 1 6036
+ 6041 357
= 17 6042
imp 6043 76
all 6044
imp 6045 76
imp 6046 76
imp 6040 6047
imp 6048 76
= 7 682
imp 6050 76
all 6051
imp 6052 76
imp 513 2282
all 6054
all 6055
imp 6056 533
imp 6057 76
imp 6058 76
imp 415 6059
imp 6060 76
imp 6061 76
all 6062
imp 6063 76
imp 6064 76
all 6065
imp 6066 76
imp 6067 607
imp 6068 76
imp 6069 76
imp 4431 6070
imp 6071 76
imp 6072 76
imp 3780 6073
imp 6074 76
imp 6075 76
imp 4404 6076
imp 6077 76
imp 6078 76
all 6079
imp 6080 76
imp 6081 76
all 6082
imp 6083 76
imp 6084 76
all 6085
imp 6086 76
imp 6087 76
all 6088
imp 6089 76
imp 6090 649
imp 6091 76
imp 6092 76
imp 296 6093
imp 6094 76
imp 6095 76
all 6096
imp 6097 76
imp 6098 76
all 6099
imp 6100 76
imp 6053 6101
all 6102
imp 6103 76
imp 6049 6104
imp 6105 76
imp 6106 76
imp 332 6107
imp 6108 76
imp 6109 76
all 6110
imp 6111 76
imp 6112 76
all 6113
imp 6114 76
s 682
* 6116 5
s 6117
= 333 6118
imp 6119 76
all 6120
imp 6121 76
* 1 6118
+ 6123 99
= 17 6124
imp 6125 76
all 6126
imp 6127 76
imp 6128 76
imp 6122 6129
imp 6130 76
= 7 977
imp 6132 76
all 6133
imp 6134 76
* 5 776
s 6136
+ 6137 1
= 6138 426
imp 6139 76
all 6140
imp 6141 76
+ 431 6136
= 114 6143
imp 6144 76
all 6145
imp 6146 76
imp 6147 76
imp 6142 6148
imp 6149 76
imp 267 6150
imp 513 6151
all 6152
all 6153
imp 6154 533
imp 6155 76
imp 6156 76
imp 415 6157
imp 6158 76
imp 6159 76
all 6160
imp 6161 76
imp 6162 76
all 6163
imp 6164 76
imp 6165 607
imp 6166 76
imp 6167 76
imp 4861 6168
imp 6169 76
imp 6170 76
imp 4798 6171
imp 6172 76
imp 6173 76
imp 4783 6174
imp 6175 76
imp 6176 76
all 6177
imp 6178 76
imp 6179 76
all 6180
imp 6181 76
imp 6182 76
all 6183
imp 6184 76
imp 6185 76
all 6186
imp 6187 76
imp 6188 649
imp 6189 76
imp 6190 76
imp 296 6191
imp 6192 76
imp 6193 76
all 6194
imp 6195 76
imp 6196 76
all 6197
imp 6198 76
imp 6135 6199
all 6200
imp 6201 76
imp 6131 6202
imp 6203 76
imp 6204 76
imp 332 6205
imp 6206 76
imp 6207 76
all 6208
imp 6209 76
imp 6210 76
all 6211
imp 6212 76
= 199 863
imp 6214 76
all 6215
imp 6216 76
+ 868 114
= 17 6218
imp 6219 76
all 6220
imp 6221 76
imp 6222 76
imp 6217 6223
imp 6224 76
= 7 352
imp 6226 76
all 6227
imp 6228 76
imp 513 1773
all 6230
all 6231
imp 6232 533
imp 6233 76
imp 6234 76
imp 415 6235
imp 6236 76
imp 6237 76
all 6238
imp 6239 76
imp 6240 76
all 6241
imp 6242 76
imp 6243 607
imp 6244 76
imp 6245 76
imp 5426 6246
imp 6247 76
imp 6248 76
imp 5399 6249
imp 6250 76
imp 6251 76
imp 5384 6252
imp 6253 76
imp 6254 76
all 6255
imp 6256 76
imp 6257 76
all 6258
imp 6259 76
imp 6260 76
all 6261
imp 6262 76
imp 6263 76
all 6264
imp 6265 76
imp 6266 649
imp 6267 76
imp 6268 76
imp 296 6269
imp 6270 76
imp 6271 76
all 6272
imp 6273 76
imp 6274 76
all 6275
imp 6276 76
imp 6229 6277
all 6278
imp 6279 76
imp 6225 6280
imp 6281 76
imp 6282 76
imp 332 6283
imp 6284 76
imp 6285 76
all 6286
imp 6287 76
imp 6288 76
all 6289
imp 6290 76
= 709 400
imp 6292 76
all 6293
imp 6294 76
+ 352 99
= 6296 380
imp 6295 6297
= 1318 373
imp 6299 76
all 6300
imp 6301 76
imp 6302 367
imp 6303 76
imp 6298 6304
imp 6305 76
* 481 735
s 6307
= 333 6308
imp 6309 76
all 6310
imp 6311 76
* 1 6308
+ 6313 99
= 1333 6314
imp 6315 76
all 6316
imp 6317 76
imp 6318 76
imp 6312 6319
imp 6320 76
= 1344 373
imp 6322 76
all 6323
imp 6324 76
imp 6325 396
= 736 445
imp 810 550
imp 6328 76
imp 6329 76
imp 1386 6330
imp 6331 76
imp 6332 76
imp 6327 6333
imp 6334 76
imp 6335 76
all 6336
imp 6337 76
imp 6338 76
all 6339
imp 6340 76
imp 6341 76
all 6342
imp 6343 76
imp 6344 76
all 6345
imp 6346 76
imp 6295 6347
imp 6348 76
imp 6326 6349
imp 6350 76
imp 6351 1440
imp 6352 76
imp 6353 76
imp 6321 6354
imp 6355 76
imp 6356 76
imp 6306 6357
imp 6358 76
imp 6359 76
all 6360
imp 6361 76
imp 6362 76
all 6363
imp 6364 76
imp 6365 76
all 6366
imp 6367 76
imp 6368 76
all 6369
imp 6370 76
imp 6371 1638
imp 6372 76
imp 6373 76
imp 6291 6374
imp 6375 76
imp 6376 76
all 6377
imp 6378 76
imp 6379 76
all 6380
imp 6381 76
imp 6213 6382
imp 1136 5903
all 6384
imp 6385 76
imp 1132 6386
imp 6387 76
imp 6388 76
imp 332 6389
imp 6390 76
imp 6391 76
all 6392
imp 6393 76
imp 6394 76
all 6395
imp 6396 76
= 351 776
imp 6398 76
all 6399
imp 6400 76
= 358 416
imp 6401 6402
= 2735 350
imp 6404 76
all 6405
imp 6406 76
imp 6407 367
imp 6408 76
imp 6403 6409
imp 6410 76
= 2744 350
imp 6412 76
all 6413
imp 6414 76
imp 6415 396
= 399 2027
imp 2786 553
imp 6418 76
imp 6419 76
imp 6417 6420
imp 6421 76
imp 6422 76
all 6423
imp 6424 76
imp 6425 76
all 6426
imp 6427 76
imp 6428 76
all 6429
imp 6430 76
imp 6431 76
all 6432
imp 6433 76
imp 6401 6434
imp 6435 76
imp 6416 6436
imp 6437 76
imp 513 2823
all 6439
all 6440
imp 6441 533
imp 6442 76
imp 6443 76
imp 415 6444
imp 6445 76
imp 6446 76
all 6447
imp 6448 76
imp 6449 76
all 6450
imp 6451 76
imp 6452 607
imp 6453 76
imp 6454 76
imp 6438 6455
imp 6456 76
imp 6457 76
imp 5618 6458
imp 6459 76
imp 6460 76
imp 6411 6461
imp 6462 76
imp 6463 76
all 6464
imp 6465 76
imp 6466 76
all 6467
imp 6468 76
imp 6469 76
all 6470
imp 6471 76
imp 6472 76
all 6473
imp 6474 76
imp 6475 649
imp 6476 76
imp 6477 76
imp 296 6478
imp 6479 76
imp 6480 76
all 6481
imp 6482 76
imp 6483 76
all 6484
imp 6485 76
imp 1311 6486
all 6487
imp 6488 76
imp 1307 6489
imp 6490 76
imp 6491 76
imp 332 6492
imp 6493 76
imp 6494 76
all 6495
imp 6496 76
imp 6497 76
all 6498
imp 6499 76
= 847 735
imp 6501 76
all 6502
imp 6503 76
= 1490 400
imp 6504 6505
= 3154 509
imp 6507 76
all 6508
imp 6509 76
imp 6510 367
imp 6511 76
imp 6506 6512
imp 6513 76
= 3163 509
imp 6515 76
all 6516
imp 6517 76
imp 6518 396
= 852 710
imp 3203 1562
imp 6521 76
imp 6522 76
imp 6520 6523
imp 6524 76
imp 6525 76
all 6526
imp 6527 76
imp 6528 76
all 6529
imp 6530 76
imp 6531 76
all 6532
imp 6533 76
imp 6534 76
all 6535
imp 6536 76
imp 6504 6537
imp 6538 76
imp 6519 6539
imp 6540 76
imp 513 3240
all 6542
all 6543
imp 6544 533
imp 6545 76
imp 6546 76
imp 415 6547
imp 6548 76
imp 6549 76
all 6550
imp 6551 76
imp 6552 76
all 6553
imp 6554 76
imp 6555 607
imp 6556 76
imp 6557 76
imp 6541 6558
imp 6559 76
imp 6560 76
imp 5675 6561
imp 6562 76
imp 6563 76
imp 6514 6564
imp 6565 76
imp 6566 76
all 6567
imp 6568 76
imp 6569 76
all 6570
imp 6571 76
imp 6572 76
all 6573
imp 6574 76
imp 6575 76
all 6576
imp 6577 76
imp 6578 1638
imp 6579 76
imp 6580 76
imp 6500 6581
imp 6582 76
imp 6583 76
all 6584
imp 6585 76
imp 6586 76
all 6587
imp 6588 76
imp 6397 6589
all 6590
imp 5426 1250
imp 6592 76
imp 6593 76
imp 5399 6594
imp 6595 76
imp 6596 76
imp 5384 6597
imp 6598 76
imp 6599 76
all 6600
imp 6601 76
imp 6602 76
all 6603
imp 6604 76
imp 6605 76
all 6606
imp 6607 76
imp 6608 76
all 6609
imp 6610 76
imp 6611 649
imp 6612 76
imp 6613 76
imp 296 6614
imp 6615 76
imp 6616 76
all 6617
imp 6618 76
imp 6619 76
all 6620
imp 6621 76
imp 1136 6622
all 6623
imp 6624 76
imp 1132 6625
imp 6626 76
imp 6627 76
imp 332 6628
imp 6629 76
imp 6630 76
all 6631
imp 6632 76
imp 6633 76
all 6634
imp 6635 76
= 351 737
imp 6637 76
all 6638
imp 6639 76
= 358 776
imp 6640 6641
= 1917 350
imp 6643 76
all 6644
imp 6645 76
imp 6646 367
imp 6647 76
imp 6642 6648
imp 6649 76
* 372 1351
s 6651
= 333 6652
imp 6653 76
all 6654
imp 6655 76
* 1 6652
+ 6657 99
= 2027 6658
imp 6659 76
all 6660
imp 6661 76
imp 6662 76
imp 6656 6663
imp 6664 76
= 1927 350
imp 6666 76
all 6667
imp 6668 76
imp 6669 396
= 399 747
imp 1969 553
imp 6672 76
imp 6673 76
imp 6671 6674
imp 6675 76
imp 6676 76
all 6677
imp 6678 76
imp 6679 76
all 6680
imp 6681 76
imp 6682 76
all 6683
imp 6684 76
imp 6685 76
all 6686
imp 6687 76
imp 6640 6688
imp 6689 76
imp 6670 6690
imp 6691 76
imp 6692 1440
imp 6693 76
imp 6694 76
imp 6665 6695
imp 6696 76
imp 6697 76
imp 6650 6698
imp 6699 76
imp 6700 76
all 6701
imp 6702 76
imp 6703 76
all 6704
imp 6705 76
imp 6706 76
all 6707
imp 6708 76
imp 6709 76
all 6710
imp 6711 76
imp 6712 649
imp 6713 76
imp 6714 76
imp 296 6715
imp 6716 76
imp 6717 76
all 6718
imp 6719 76
imp 6720 76
all 6721
imp 6722 76
imp 1311 6723
all 6724
imp 6725 76
imp 1307 6726
imp 6727 76
imp 6728 76
imp 332 6729
imp 6730 76
imp 6731 76
all 6732
imp 6733 76
imp 6734 76
all 6735
imp 6736 76
= 847 1333
imp 6738 76
all 6739
imp 6740 76
= 1490 735
imp 6741 6742
= 2156 509
imp 6744 76
all 6745
imp 6746 76
imp 6747 367
imp 6748 76
imp 6743 6749
imp 6750 76
* 1502 445
s 6752
= 333 6753
imp 6754 76
all 6755
imp 6756 76
* 1 6753
+ 6758 99
= 710 6759
imp 6760 76
all 6761
imp 6762 76
imp 6763 76
imp 6757 6764
imp 6765 76
= 2166 509
imp 6767 76
all 6768
imp 6769 76
imp 6770 396
= 852 416
imp 2208 1562
imp 6773 76
imp 6774 76
imp 6772 6775
imp 6776 76
imp 6777 76
all 6778
imp 6779 76
imp 6780 76
all 6781
imp 6782 76
imp 6783 76
all 6784
imp 6785 76
imp 6786 76
all 6787
imp 6788 76
imp 6741 6789
imp 6790 76
imp 6771 6791
imp 6792 76
imp 6793 1616
imp 6794 76
imp 6795 76
imp 6766 6796
imp 6797 76
imp 6798 76
imp 6751 6799
imp 6800 76
imp 6801 76
all 6802
imp 6803 76
imp 6804 76
all 6805
imp 6806 76
imp 6807 76
all 6808
imp 6809 76
imp 6810 76
all 6811
imp 6812 76
imp 6813 1638
imp 6814 76
imp 6815 76
imp 6737 6816
imp 6817 76
imp 6818 76
all 6819
imp 6820 76
imp 6821 76
all 6822
imp 6823 76
imp 6636 6824
all 6825
all 6826
imp 5618 1253
imp 6828 76
imp 6829 76
imp 1150 6830
imp 6831 76
imp 6832 76
all 6833
imp 6834 76
imp 6835 76
all 6836
imp 6837 76
imp 6838 76
all 6839
imp 6840 76
imp 6841 76
all 6842
imp 6843 76
imp 6844 649
imp 6845 76
imp 6846 76
imp 296 6847
imp 6848 76
imp 6849 76
all 6850
imp 6851 76
imp 6852 76
all 6853
imp 6854 76
imp 1136 6855
all 6856
imp 6857 76
imp 1132 6858
imp 6859 76
imp 6860 76
imp 332 6861
imp 6862 76
imp 6863 76
all 6864
imp 6865 76
imp 6866 76
all 6867
imp 6868 76
* 372 2027
s 6870
= 333 6871
imp 6872 76
all 6873
imp 6874 76
* 1 6871
+ 6876 99
= 747 6877
imp 6878 76
all 6879
imp 6880 76
imp 6881 76
imp 6875 6882
imp 6883 76
imp 6884 1443
imp 6885 76
imp 6886 76
imp 1326 6887
imp 6888 76
imp 6889 76
all 6890
imp 6891 76
imp 6892 76
all 6893
imp 6894 76
imp 6895 76
all 6896
imp 6897 76
imp 6898 76
all 6899
imp 6900 76
imp 6901 649
imp 6902 76
imp 6903 76
imp 296 6904
imp 6905 76
imp 6906 76
all 6907
imp 6908 76
imp 6909 76
all 6910
imp 6911 76
imp 1311 6912
all 6913
imp 6914 76
imp 1307 6915
imp 6916 76
imp 6917 76
imp 332 6918
imp 6919 76
imp 6920 76
all 6921
imp 6922 76
imp 6923 76
all 6924
imp 6925 76
* 1502 710
s 6927
= 333 6928
imp 6929 76
all 6930
imp 6931 76
* 1 6928
+ 6933 99
= 416 6934
imp 6935 76
all 6936
imp 6937 76
imp 6938 76
imp 6932 6939
imp 6940 76
imp 6941 1619
imp 6942 76
imp 6943 76
imp 1501 6944
imp 6945 76
imp 6946 76
all 6947
imp 6948 76
imp 6949 76
all 6950
imp 6951 76
imp 6952 76
all 6953
imp 6954 76
imp 6955 76
all 6956
imp 6957 76
imp 6958 1638
imp 6959 76
imp 6960 76
imp 6926 6961
imp 6962 76
imp 6963 76
all 6964
imp 6965 76
imp 6966 76
all 6967
imp 6968 76
imp 6869 6969
all 6970
all 6971
all 6972
= 2027 1158
imp 6974 76
all 6975
imp 6976 76
imp 6977 76
imp 1156 6978
imp 6979 76
imp 6980 1253
imp 6981 76
imp 6982 76
imp 1150 6983
imp 6984 76
imp 6985 76
all 6986
imp 6987 76
imp 6988 76
all 6989
imp 6990 76
imp 6991 76
all 6992
imp 6993 76
imp 6994 76
all 6995
imp 6996 76
imp 6997 649
imp 6998 76
imp 6999 76
imp 296 7000
imp 7001 76
imp 7002 76
all 7003
imp 7004 76
imp 7005 76
all 7006
imp 7007 76
imp 1136 7008
all 7009
imp 7010 76
imp 1132 7011
imp 7012 76
imp 7013 76
imp 332 7014
imp 7015 76
imp 7016 76
all 7017
imp 7018 76
imp 7019 76
all 7020
imp 7021 76
= 1708 1335
imp 7023 76
all 7024
imp 7025 76
imp 7026 76
imp 1332 7027
imp 7028 76
imp 7029 1443
imp 7030 76
imp 7031 76
imp 1326 7032
imp 7033 76
imp 7034 76
all 7035
imp 7036 76
imp 7037 76
all 7038
imp 7039 76
imp 7040 76
all 7041
imp 7042 76
imp 7043 76
all 7044
imp 7045 76
imp 7046 649
imp 7047 76
imp 7048 76
imp 296 7049
imp 7050 76
imp 7051 76
all 7052
imp 7053 76
imp 7054 76
all 7055
imp 7056 76
imp 1311 7057
all 7058
imp 7059 76
imp 1307 7060
imp 7061 76
imp 7062 76
imp 332 7063
imp 7064 76
imp 7065 76
all 7066
imp 7067 76
imp 7068 76
all 7069
imp 7070 76
= 776 1510
imp 7072 76
all 7073
imp 7074 76
imp 7075 76
imp 1508 7076
imp 7077 76
imp 7078 1619
imp 7079 76
imp 7080 76
imp 1501 7081
imp 7082 76
imp 7083 76
all 7084
imp 7085 76
imp 7086 76
all 7087
imp 7088 76
imp 7089 76
all 7090
imp 7091 76
imp 7092 76
all 7093
imp 7094 76
imp 7095 1638
imp 7096 76
imp 7097 76
imp 7071 7098
imp 7099 76
imp 7100 76
all 7101
imp 7102 76
imp 7103 76
all 7104
imp 7105 76
imp 7022 7106
all 7107
all 7108
all 7109
all 7110
spec 1655 681 3879
spec 7111 509 7112
spec 6973 350 7113
spec 6827 357 7114
spec 6591 200 7115
spec 6383 99 7116
mp 6115 7117 3879
+ 114 99
= 200 7119
+ 200 114
= 357 7121
= 199 1889
imp 7123 76
all 7124
imp 7125 76
+ 1894 114
= 17 7127
imp 7128 76
all 7129
imp 7130 76
imp 7131 76
imp 7126 7132
imp 7133 76
= 333 785
imp 7135 76
all 7136
imp 7137 76
+ 790 99
= 17 7139
imp 7140 76
all 7141
imp 7142 76
imp 7143 76
imp 7138 7144
imp 7145 76
= 7 416
imp 7147 76
all 7148
imp 7149 76
= 704 737
imp 7151 76
all 7152
imp 7153 76
= 709 739
imp 7155 76
all 7156
imp 7157 76
= 715 1708
imp 7158 7159
+ 739 1
= 7161 373
imp 7162 76
all 7163
imp 7164 76
imp 7165 723
imp 7166 76
imp 7160 7167
imp 7168 76
+ 2759 1
= 7170 373
imp 7171 76
all 7172
imp 7173 76
imp 7174 367
= 736 1934
v n35
= 147 7177
imp 7178 76
all 7179
imp 7180 76
imp 7181 440
all 7182
all 7183
v n33
s 7185
* 7186 5
s 7187
= 444 7188
imp 7189 76
all 7190
imp 7191 76
* 1 7188
+ 7193 200
= 17 7194
imp 7195 76
all 7196
imp 7197 76
imp 7198 76
imp 7192 7199
imp 7200 76
imp 7201 76
imp 7184 7202
imp 7203 76
imp 7204 76
imp 415 7205
imp 7206 76
imp 7207 76
all 7208
imp 7209 76
imp 7210 76
all 7211
imp 7212 76
imp 7213 819
imp 7214 76
imp 7215 76
imp 7176 7216
imp 7217 76
imp 7218 76
all 7219
imp 7220 76
imp 7221 76
all 7222
imp 7223 76
imp 7224 76
all 7225
imp 7226 76
imp 7227 76
all 7228
imp 7229 76
imp 7158 7230
imp 7231 76
imp 7175 7232
imp 7233 76
* 5 1934
s 7235
+ 7236 1
= 7237 426
imp 7238 76
all 7239
imp 7240 76
+ 431 7235
= 114 7242
imp 7243 76
all 7244
imp 7245 76
imp 7246 76
imp 7241 7247
imp 7248 76
imp 267 7249
imp 957 7250
all 7251
all 7252
imp 7253 993
imp 7254 76
imp 7255 76
imp 415 7256
imp 7257 76
imp 7258 76
all 7259
imp 7260 76
imp 7261 76
all 7262
imp 7263 76
* 481 1700
s 7265
= 7 7266
imp 7267 76
all 7268
imp 7269 76
* 1 7266
+ 7271 5
= 2751 7272
imp 7273 76
all 7274
imp 7275 76
imp 7276 76
imp 7270 7277
imp 7278 76
imp 7279 1024
imp 7280 76
imp 7281 76
imp 7264 7282
imp 7283 76
imp 7284 76
imp 953 7285
imp 7286 76
imp 7287 76
imp 7234 7288
imp 7289 76
imp 7290 76
imp 7169 7291
imp 7292 76
imp 7293 76
all 7294
imp 7295 76
imp 7296 76
all 7297
imp 7298 76
imp 7299 76
all 7300
imp 7301 76
imp 7302 76
all 7303
imp 7304 76
imp 7305 76
all 7306
imp 7307 76
imp 7154 7308
imp 7154 76
imp 7310 161
imp 7311 76
imp 7309 7312
imp 7313 76
imp 7314 649
imp 7315 76
imp 7316 76
imp 296 7317
imp 7318 76
imp 7319 76
all 7320
imp 7321 76
imp 7322 76
all 7323
imp 7324 76
imp 7150 7325
all 7326
imp 7327 76
imp 7146 7328
imp 7329 76
imp 7330 76
imp 332 7331
imp 7332 76
imp 7333 76
all 7334
imp 7335 76
imp 7336 76
all 7337
imp 7338 76
imp 7339 649
imp 7340 76
imp 7341 76
imp 296 7342
imp 7343 76
imp 7344 76
all 7345
imp 7346 76
imp 7347 76
all 7348
imp 7349 76
imp 1906 7350
all 7351
imp 7352 76
imp 7134 7353
imp 7354 76
imp 7355 76
imp 332 7356
imp 7357 76
imp 7358 76
all 7359
imp 7360 76
imp 7361 76
all 7362
imp 7363 76
= 333 898
imp 7365 76
all 7366
imp 7367 76
+ 903 99
= 17 7369
imp 7370 76
all 7371
imp 7372 76
imp 7373 76
imp 7368 7374
imp 7375 76
= 7 400
imp 7377 76
all 7378
imp 7379 76
s 5951
+ 7381 1
= 7382 1333
imp 7383 76
all 7384
imp 7385 76
= 1683 737
imp 7387 76
all 7388
imp 7389 76
+ 710 114
= 7391 776
imp 7390 7392
= 1917 416
imp 7394 76
all 7395
imp 7396 76
imp 7397 723
imp 7398 76
imp 7393 7399
imp 7400 76
= 1927 416
imp 7402 76
all 7403
imp 7404 76
imp 7405 367
+ 1351 99
= 7407 747
= 199 1711
imp 7409 76
all 7410
imp 7411 76
+ 1716 114
= 17 7413
imp 7414 76
all 7415
imp 7416 76
imp 7417 76
imp 7412 7418
imp 7419 76
imp 7420 76
imp 1707 7421
imp 7422 76
imp 7423 76
imp 415 7424
imp 7425 76
imp 7426 76
all 7427
imp 7428 76
imp 7429 76
all 7430
imp 7431 76
imp 7432 816
imp 7433 76
imp 7434 76
imp 1969 7435
imp 7436 76
imp 7437 76
imp 7408 7438
imp 7439 76
imp 7440 76
all 7441
imp 7442 76
imp 7443 76
all 7444
imp 7445 76
imp 7446 76
all 7447
imp 7448 76
imp 7449 76
all 7450
imp 7451 76
imp 7390 7452
imp 7453 76
imp 7406 7454
imp 7455 76
* 1692 1351
s 7457
= 7 7458
imp 7459 76
all 7460
imp 7461 76
* 1 7458
+ 7463 5
= 2027 7464
imp 7465 76
all 7466
imp 7467 76
imp 7468 76
imp 7462 7469
imp 7470 76
imp 7471 1024
imp 7472 76
imp 7473 76
imp 2020 7474
imp 7475 76
imp 7476 76
imp 953 7477
imp 7478 76
imp 7479 76
imp 7456 7480
imp 7481 76
imp 7482 76
imp 7401 7483
imp 7484 76
imp 7485 76
all 7486
imp 7487 76
imp 7488 76
all 7489
imp 7490 76
imp 7491 76
all 7492
imp 7493 76
imp 7494 76
all 7495
imp 7496 76
imp 7497 76
all 7498
imp 7499 76
imp 7386 7500
imp 7386 76
imp 7502 161
imp 7503 76
imp 7501 7504
imp 7505 76
imp 7506 649
imp 7507 76
imp 7508 76
imp 296 7509
imp 7510 76
imp 7511 76
all 7512
imp 7513 76
imp 7514 76
all 7515
imp 7516 76
imp 7380 7517
all 7518
imp 7519 76
imp 7376 7520
imp 7521 76
imp 7522 76
imp 332 7523
imp 7524 76
imp 7525 76
all 7526
imp 7527 76
imp 7528 76
all 7529
imp 7530 76
= 357 8
imp 7532 76
imp 7531 7533
imp 7534 76
imp 7535 76
imp 7364 7536
imp 7537 76
imp 7538 76
all 7539
imp 7540 76
imp 7541 76
all 7542
+ 372 1
s 977
* 7545 5
s 7546
= 7544 7547
imp 7548 76
all 7549
imp 7550 76
* 1 7547
+ 7552 350
= 17 7553
imp 7554 76
all 7555
imp 7556 76
imp 7557 76
imp 7551 7558
imp 7559 76
= 7 861
imp 7561 76
all 7562
imp 7563 76
= 333 2440
imp 7565 76
all 7566
imp 7567 76
+ 2445 99
= 17 7569
imp 7570 76
all 7571
imp 7572 76
imp 7573 76
imp 7568 7574
imp 7575 76
= 7 445
imp 7577 76
all 7578
imp 7579 76
= 704 416
imp 7581 76
all 7582
imp 7583 76
= 709 747
imp 7585 76
all 7586
imp 7587 76
= 715 2027
imp 7588 7589
+ 747 1
= 7591 373
imp 7592 76
all 7593
imp 7594 76
imp 7595 723
imp 7596 76
imp 7590 7597
imp 7598 76
+ 748 1
= 7600 373
imp 7601 76
all 7602
imp 7603 76
imp 7604 367
= 736 1700
= 147 7185
imp 7607 76
all 7608
imp 7609 76
imp 7610 440
all 7611
all 7612
s 3996
* 7614 5
s 7615
= 444 7616
imp 7617 76
all 7618
imp 7619 76
* 1 7616
+ 7621 200
= 17 7622
imp 7623 76
all 7624
imp 7625 76
imp 7626 76
imp 7620 7627
imp 7628 76
imp 7629 76
imp 7613 7630
imp 7631 76
imp 7632 76
imp 415 7633
imp 7634 76
imp 7635 76
all 7636
imp 7637 76
imp 7638 76
all 7639
imp 7640 76
imp 7641 819
imp 7642 76
imp 7643 76
imp 7606 7644
imp 7645 76
imp 7646 76
all 7647
imp 7648 76
imp 7649 76
all 7650
imp 7651 76
imp 7652 76
all 7653
imp 7654 76
imp 7655 76
all 7656
imp 7657 76
imp 7588 7658
imp 7659 76
imp 7605 7660
imp 7661 76
* 5 1700
s 7663
+ 7664 1
= 7665 426
imp 7666 76
all 7667
imp 7668 76
+ 431 7663
= 114 7670
imp 7671 76
all 7672
imp 7673 76
imp 7674 76
imp 7669 7675
imp 7676 76
imp 267 7677
imp 957 7678
all 7679
all 7680
imp 7681 993
imp 7682 76
imp 7683 76
imp 415 7684
imp 7685 76
imp 7686 76
all 7687
imp 7688 76
imp 7689 76
all 7690
imp 7691 76
* 481 1708
s 7693
= 7 7694
imp 7695 76
all 7696
imp 7697 76
* 1 7694
+ 7699 5
= 739 7700
imp 7701 76
all 7702
imp 7703 76
imp 7704 76
imp 7698 7705
imp 7706 76
imp 7707 1024
imp 7708 76
imp 7709 76
imp 7692 7710
imp 7711 76
imp 7712 76
imp 953 7713
imp 7714 76
imp 7715 76
imp 7662 7716
imp 7717 76
imp 7718 76
imp 7599 7719
imp 7720 76
imp 7721 76
all 7722
imp 7723 76
imp 7724 76
all 7725
imp 7726 76
imp 7727 76
all 7728
imp 7729 76
imp 7730 76
all 7731
imp 7732 76
imp 7733 76
all 7734
imp 7735 76
imp 7584 7736
imp 7584 76
imp 7738 161
imp 7739 76
imp 7737 7740
imp 7741 76
imp 7742 649
imp 7743 76
imp 7744 76
imp 296 7745
imp 7746 76
imp 7747 76
all 7748
imp 7749 76
imp 7750 76
all 7751
imp 7752 76
imp 7580 7753
all 7754
imp 7755 76
imp 7576 7756
imp 7757 76
imp 7758 76
imp 332 7759
imp 7760 76
imp 7761 76
all 7762
imp 7763 76
imp 7764 76
all 7765
imp 7766 76
imp 7767 649
imp 7768 76
imp 7769 76
imp 296 7770
imp 7771 76
imp 7772 76
all 7773
imp 7774 76
imp 7775 76
all 7776
imp 7777 76
imp 7564 7778
all 7779
imp 7780 76
imp 7560 7781
imp 7782 76
imp 7783 76
imp 332 7784
imp 7785 76
imp 7786 76
all 7787
imp 7788 76
imp 7789 76
all 7790
imp 7791 76
s 861
* 7793 5
s 7794
= 333 7795
imp 7796 76
all 7797
imp 7798 76
* 1 7795
+ 7800 99
= 17 7801
imp 7802 76
all 7803
imp 7804 76
imp 7805 76
imp 7799 7806
imp 7807 76
= 7 390
imp 7809 76
all 7810
imp 7811 76
= 333 448
imp 7813 76
all 7814
imp 7815 76
+ 453 99
= 17 7817
imp 7818 76
all 7819
imp 7820 76
imp 7821 76
imp 7816 7822
imp 7823 76
= 7 710
imp 7825 76
all 7826
imp 7827 76
= 704 776
imp 7829 76
all 7830
imp 7831 76
= 709 1708
imp 7833 76
all 7834
imp 7835 76
= 715 747
imp 7836 7837
+ 1708 1
= 7839 373
imp 7840 76
all 7841
imp 7842 76
imp 7843 723
imp 7844 76
imp 7838 7845
imp 7846 76
+ 1709 1
= 7848 373
imp 7849 76
all 7850
imp 7851 76
imp 7852 367
= 736 2751
v n34
= 147 7855
imp 7856 76
all 7857
imp 7858 76
imp 7859 440
all 7860
all 7861
v n32
s 7863
* 7864 5
s 7865
= 444 7866
imp 7867 76
all 7868
imp 7869 76
* 1 7866
+ 7871 200
= 17 7872
imp 7873 76
all 7874
imp 7875 76
imp 7876 76
imp 7870 7877
imp 7878 76
imp 7879 76
imp 7862 7880
imp 7881 76
imp 7882 76
imp 415 7883
imp 7884 76
imp 7885 76
all 7886
imp 7887 76
imp 7888 76
all 7889
imp 7890 76
imp 7891 819
imp 7892 76
imp 7893 76
imp 7854 7894
imp 7895 76
imp 7896 76
all 7897
imp 7898 76
imp 7899 76
all 7900
imp 7901 76
imp 7902 76
all 7903
imp 7904 76
imp 7905 76
all 7906
imp 7907 76
imp 7836 7908
imp 7909 76
imp 7853 7910
imp 7911 76
* 5 2751
s 7913
+ 7914 1
= 7915 426
imp 7916 76
all 7917
imp 7918 76
+ 431 7913
= 114 7920
imp 7921 76
all 7922
imp 7923 76
imp 7924 76
imp 7919 7925
imp 7926 76
imp 267 7927
imp 957 7928
all 7929
all 7930
imp 7931 993
imp 7932 76
imp 7933 76
imp 415 7934
imp 7935 76
imp 7936 76
all 7937
imp 7938 76
imp 7939 76
all 7940
imp 7941 76
* 481 739
s 7943
= 7 7944
imp 7945 76
all 7946
imp 7947 76
* 1 7944
+ 7949 5
= 1700 7950
imp 7951 76
all 7952
imp 7953 76
imp 7954 76
imp 7948 7955
imp 7956 76
imp 7957 1024
imp 7958 76
imp 7959 76
imp 7942 7960
imp 7961 76
imp 7962 76
imp 953 7963
imp 7964 76
imp 7965 76
imp 7912 7966
imp 7967 76
imp 7968 76
imp 7847 7969
imp 7970 76
imp 7971 76
all 7972
imp 7973 76
imp 7974 76
all 7975
imp 7976 76
imp 7977 76
all 7978
imp 7979 76
imp 7980 76
all 7981
imp 7982 76
imp 7983 76
all 7984
imp 7985 76
imp 7832 7986
imp 7832 76
imp 7988 161
imp 7989 76
imp 7987 7990
imp 7991 76
imp 7992 649
imp 7993 76
imp 7994 76
imp 296 7995
imp 7996 76
imp 7997 76
all 7998
imp 7999 76
imp 8000 76
all 8001
imp 8002 76
imp 7828 8003
all 8004
imp 8005 76
imp 7824 8006
imp 8007 76
imp 8008 76
imp 332 8009
imp 8010 76
imp 8011 76
all 8012
imp 8013 76
imp 8014 76
all 8015
imp 8016 76
imp 8017 649
imp 8018 76
imp 8019 76
imp 296 8020
imp 8021 76
imp 8022 76
all 8023
imp 8024 76
imp 8025 76
all 8026
imp 8027 76
imp 7812 8028
all 8029
imp 8030 76
imp 7808 8031
imp 8032 76
imp 8033 76
imp 332 8034
imp 8035 76
imp 8036 76
all 8037
imp 8038 76
imp 8039 76
all 8040
imp 8041 76
= 333 2217
imp 8043 76
all 8044
imp 8045 76
+ 2222 99
= 17 8047
imp 8048 76
all 8049
imp 8050 76
imp 8051 76
imp 8046 8052
imp 8053 76
= 7 776
imp 8055 76
all 8056
imp 8057 76
= 704 1351
imp 8059 76
all 8060
imp 8061 76
= 709 1700
imp 8063 76
all 8064
imp 8065 76
= 715 739
imp 8066 8067
+ 1700 1
= 8069 373
imp 8070 76
all 8071
imp 8072 76
imp 8073 723
imp 8074 76
imp 8068 8075
imp 8076 76
+ 1942 1
= 8078 373
imp 8079 76
all 8080
imp 8081 76
imp 8082 367
= 736 3996
v n36
= 147 8085
imp 8086 76
all 8087
imp 8088 76
imp 8089 440
all 8090
all 8091
s 7855
* 8093 5
s 8094
= 444 8095
imp 8096 76
all 8097
imp 8098 76
* 1 8095
+ 8100 200
= 17 8101
imp 8102 76
all 8103
imp 8104 76
imp 8105 76
imp 8099 8106
imp 8107 76
imp 8108 76
imp 8092 8109
imp 8110 76
imp 8111 76
imp 415 8112
imp 8113 76
imp 8114 76
all 8115
imp 8116 76
imp 8117 76
all 8118
imp 8119 76
imp 8120 819
imp 8121 76
imp 8122 76
imp 8084 8123
imp 8124 76
imp 8125 76
all 8126
imp 8127 76
imp 8128 76
all 8129
imp 8130 76
imp 8131 76
all 8132
imp 8133 76
imp 8134 76
all 8135
imp 8136 76
imp 8066 8137
imp 8138 76
imp 8083 8139
imp 8140 76
* 5 3996
s 8142
+ 8143 1
= 8144 426
imp 8145 76
all 8146
imp 8147 76
+ 431 8142
= 114 8149
imp 8150 76
all 8151
imp 8152 76
imp 8153 76
imp 8148 8154
imp 8155 76
imp 267 8156
imp 957 8157
all 8158
all 8159
imp 8160 993
imp 8161 76
imp 8162 76
imp 415 8163
imp 8164 76
imp 8165 76
all 8166
imp 8167 76
imp 8168 76
all 8169
imp 8170 76
* 481 2751
s 8172
= 7 8173
imp 8174 76
all 8175
imp 8176 76
* 1 8173
+ 8178 5
= 1934 8179
imp 8180 76
all 8181
imp 8182 76
imp 8183 76
imp 8177 8184
imp 8185 76
imp 8186 1024
imp 8187 76
imp 8188 76
imp 8171 8189
imp 8190 76
imp 8191 76
imp 953 8192
imp 8193 76
imp 8194 76
imp 8141 8195
imp 8196 76
imp 8197 76
imp 8077 8198
imp 8199 76
imp 8200 76
all 8201
imp 8202 76
imp 8203 76
all 8204
imp 8205 76
imp 8206 76
all 8207
imp 8208 76
imp 8209 76
all 8210
imp 8211 76
imp 8212 76
all 8213
imp 8214 76
imp 8062 8215
imp 8062 76
imp 8217 161
imp 8218 76
imp 8216 8219
imp 8220 76
imp 8221 649
imp 8222 76
imp 8223 76
imp 296 8224
imp 8225 76
imp 8226 76
all 8227
imp 8228 76
imp 8229 76
all 8230
imp 8231 76
imp 8058 8232
all 8233
imp 8234 76
imp 8054 8235
imp 8236 76
imp 8237 76
imp 332 8238
imp 8239 76
imp 8240 76
all 8241
imp 8242 76
imp 8243 76
all 8244
imp 8245 76
imp 8246 649
imp 8247 76
imp 8248 76
imp 296 8249
imp 8250 76
imp 8251 76
all 8252
imp 8253 76
imp 8254 76
all 8255
imp 8256 76
imp 2724 8257
all 8258
imp 8259 76
imp 496 8260
imp 8261 76
imp 8262 76
imp 332 8263
imp 8264 76
imp 8265 76
all 8266
imp 8267 76
imp 8268 76
all 8269
imp 8270 76
* 1343 5
s 8272
= 333 8273
imp 8274 76
all 8275
imp 8276 76
* 1 8273
+ 8278 99
= 17 8279
imp 8280 76
all 8281
imp 8282 76
imp 8283 76
imp 8277 8284
imp 8285 76
= 7 735
imp 8287 76
all 8288
imp 8289 76
s 736
+ 8291 1
= 8292 445
imp 8293 76
all 8294
imp 8295 76
= 2735 1351
imp 8297 76
all 8298
imp 8299 76
+ 416 114
= 8301 737
imp 8300 8302
= 3980 776
imp 8304 76
all 8305
imp 8306 76
imp 8307 723
imp 8308 76
imp 8303 8309
imp 8310 76
= 3989 776
imp 8312 76
all 8313
imp 8314 76
imp 8315 367
+ 2027 99
= 8317 1708
= 199 2761
imp 8319 76
all 8320
imp 8321 76
+ 2766 114
= 17 8323
imp 8324 76
all 8325
imp 8326 76
imp 8327 76
imp 8322 8328
imp 8329 76
imp 8330 76
imp 2758 8331
imp 8332 76
imp 8333 76
imp 415 8334
imp 8335 76
imp 8336 76
all 8337
imp 8338 76
imp 8339 76
all 8340
imp 8341 76
imp 8342 816
imp 8343 76
imp 8344 76
imp 4031 8345
imp 8346 76
imp 8347 76
imp 8318 8348
imp 8349 76
imp 8350 76
all 8351
imp 8352 76
imp 8353 76
all 8354
imp 8355 76
imp 8356 76
all 8357
imp 8358 76
imp 8359 76
all 8360
imp 8361 76
imp 8300 8362
imp 8363 76
imp 8316 8364
imp 8365 76
* 5 1708
s 8367
+ 8368 1
= 8369 426
imp 8370 76
all 8371
imp 8372 76
+ 431 8367
= 114 8374
imp 8375 76
all 8376
imp 8377 76
imp 8378 76
imp 8373 8379
imp 8380 76
imp 267 8381
imp 957 8382
all 8383
all 8384
imp 8385 993
imp 8386 76
imp 8387 76
imp 415 8388
imp 8389 76
imp 8390 76
all 8391
imp 8392 76
imp 8393 76
all 8394
imp 8395 76
* 1359 2027
s 8397
= 7 8398
imp 8399 76
all 8400
imp 8401 76
* 1 8398
+ 8403 5
= 747 8404
imp 8405 76
all 8406
imp 8407 76
imp 8408 76
imp 8402 8409
imp 8410 76
imp 8411 1024
imp 8412 76
imp 8413 76
imp 8396 8414
imp 8415 76
imp 8416 76
imp 953 8417
imp 8418 76
imp 8419 76
imp 8366 8420
imp 8421 76
imp 8422 76
imp 8311 8423
imp 8424 76
imp 8425 76
all 8426
imp 8427 76
imp 8428 76
all 8429
imp 8430 76
imp 8431 76
all 8432
imp 8433 76
imp 8434 76
all 8435
imp 8436 76
imp 8437 76
all 8438
imp 8439 76
imp 8296 8440
imp 8296 76
imp 8442 161
imp 8443 76
imp 8441 8444
imp 8445 76
imp 8446 649
imp 8447 76
imp 8448 76
imp 296 8449
imp 8450 76
imp 8451 76
all 8452
imp 8453 76
imp 8454 76
all 8455
imp 8456 76
imp 8290 8457
all 8458
imp 8459 76
imp 8286 8460
imp 8461 76
imp 8462 76
imp 332 8463
imp 8464 76
imp 8465 76
all 8466
imp 8467 76
imp 8468 76
all 8469
imp 8470 76
imp 8471 1638
imp 8472 76
imp 8473 76
imp 8271 8474
imp 8475 76
imp 8476 76
all 8477
imp 8478 76
imp 8479 76
all 8480
imp 8481 76
imp 8042 8482
imp 1136 7350
all 8484
imp 8485 76
imp 1132 8486
imp 8487 76
imp 8488 76
imp 332 8489
imp 8490 76
imp 8491 76
all 8492
imp 8493 76
imp 8494 76
all 8495
imp 8496 76
= 333 1361
imp 8498 76
all 8499
imp 8500 76
+ 1366 99
= 17 8502
imp 8503 76
all 8504
imp 8505 76
imp 8506 76
imp 8501 8507
imp 8508 76
= 7 737
imp 8510 76
all 8511
imp 8512 76
= 704 2027
imp 8514 76
all 8515
imp 8516 76
= 709 2751
imp 8518 76
all 8519
imp 8520 76
= 715 1700
imp 8521 8522
+ 2751 1
= 8524 373
imp 8525 76
all 8526
imp 8527 76
imp 8528 723
imp 8529 76
imp 8523 8530
imp 8531 76
+ 4004 1
= 8533 373
imp 8534 76
all 8535
imp 8536 76
imp 8537 367
= 736 7863
v n37
= 147 8540
imp 8541 76
all 8542
imp 8543 76
imp 8544 440
all 8545
all 8546
s 7177
* 8548 5
s 8549
= 444 8550
imp 8551 76
all 8552
imp 8553 76
* 1 8550
+ 8555 200
= 17 8556
imp 8557 76
all 8558
imp 8559 76
imp 8560 76
imp 8554 8561
imp 8562 76
imp 8563 76
imp 8547 8564
imp 8565 76
imp 8566 76
imp 415 8567
imp 8568 76
imp 8569 76
all 8570
imp 8571 76
imp 8572 76
all 8573
imp 8574 76
imp 8575 819
imp 8576 76
imp 8577 76
imp 8539 8578
imp 8579 76
imp 8580 76
all 8581
imp 8582 76
imp 8583 76
all 8584
imp 8585 76
imp 8586 76
all 8587
imp 8588 76
imp 8589 76
all 8590
imp 8591 76
imp 8521 8592
imp 8593 76
imp 8538 8594
imp 8595 76
* 5 7863
s 8597
+ 8598 1
= 8599 426
imp 8600 76
all 8601
imp 8602 76
+ 431 8597
= 114 8604
imp 8605 76
all 8606
imp 8607 76
imp 8608 76
imp 8603 8609
imp 8610 76
imp 267 8611
imp 957 8612
all 8613
all 8614
imp 8615 993
imp 8616 76
imp 8617 76
imp 415 8618
imp 8619 76
imp 8620 76
all 8621
imp 8622 76
imp 8623 76
all 8624
imp 8625 76
* 481 1934
s 8627
= 7 8628
imp 8629 76
all 8630
imp 8631 76
* 1 8628
+ 8633 5
= 3996 8634
imp 8635 76
all 8636
imp 8637 76
imp 8638 76
imp 8632 8639
imp 8640 76
imp 8641 1024
imp 8642 76
imp 8643 76
imp 8626 8644
imp 8645 76
imp 8646 76
imp 953 8647
imp 8648 76
imp 8649 76
imp 8596 8650
imp 8651 76
imp 8652 76
imp 8532 8653
imp 8654 76
imp 8655 76
all 8656
imp 8657 76
imp 8658 76
all 8659
imp 8660 76
imp 8661 76
all 8662
imp 8663 76
imp 8664 76
all 8665
imp 8666 76
imp 8667 76
all 8668
imp 8669 76
imp 8517 8670
imp 8517 76
imp 8672 161
imp 8673 76
imp 8671 8674
imp 8675 76
imp 8676 649
imp 8677 76
imp 8678 76
imp 296 8679
imp 8680 76
imp 8681 76
all 8682
imp 8683 76
imp 8684 76
all 8685
imp 8686 76
imp 8513 8687
all 8688
imp 8689 76
imp 8509 8690
imp 8691 76
imp 8692 76
imp 332 8693
imp 8694 76
imp 8695 76
all 8696
imp 8697 76
imp 8698 76
all 8699
imp 8700 76
imp 8701 649
imp 8702 76
imp 8703 76
imp 296 8704
imp 8705 76
imp 8706 76
all 8707
imp 8708 76
imp 8709 76
all 8710
imp 8711 76
imp 1311 8712
all 8713
imp 8714 76
imp 1307 8715
imp 8716 76
imp 8717 76
imp 332 8718
imp 8719 76
imp 8720 76
all 8721
imp 8722 76
imp 8723 76
all 8724
imp 8725 76
= 333 1534
imp 8727 76
all 8728
imp 8729 76
+ 1539 99
= 17 8731
imp 8732 76
all 8733
imp 8734 76
imp 8735 76
imp 8730 8736
imp 8737 76
= 7 1333
imp 8739 76
all 8740
imp 8741 76
= 2143 710
imp 8743 76
all 8744
imp 8745 76
= 2148 2027
imp 8747 76
all 8748
imp 8749 76
= 2153 1351
imp 8750 8751
+ 2027 1
= 8753 380
imp 8754 76
all 8755
imp 8756 76
imp 8757 723
imp 8758 76
imp 8752 8759
imp 8760 76
+ 4813 1
= 8762 380
imp 8763 76
all 8764
imp 8765 76
imp 8766 367
= 2172 739
= 147 7863
imp 8769 76
all 8770
imp 8771 76
imp 8772 440
all 8773
all 8774
s 1934
* 8776 5
s 8777
= 444 8778
imp 8779 76
all 8780
imp 8781 76
* 1 8778
+ 8783 200
= 17 8784
imp 8785 76
all 8786
imp 8787 76
imp 8788 76
imp 8782 8789
imp 8790 76
imp 8791 76
imp 8775 8792
imp 8793 76
imp 8794 76
imp 415 8795
imp 8796 76
imp 8797 76
all 8798
imp 8799 76
imp 8800 76
all 8801
imp 8802 76
imp 8803 2245
imp 8804 76
imp 8805 76
imp 8768 8806
imp 8807 76
imp 8808 76
all 8809
imp 8810 76
imp 8811 76
all 8812
imp 8813 76
imp 8814 76
all 8815
imp 8816 76
imp 8817 76
all 8818
imp 8819 76
imp 8750 8820
imp 8821 76
imp 8767 8822
imp 8823 76
* 5 739
s 8825
+ 8826 1
= 8827 426
imp 8828 76
all 8829
imp 8830 76
+ 431 8825
= 114 8832
imp 8833 76
all 8834
imp 8835 76
imp 8836 76
imp 8831 8837
imp 8838 76
imp 267 8839
imp 957 8840
all 8841
all 8842
imp 8843 993
imp 8844 76
imp 8845 76
imp 415 8846
imp 8847 76
imp 8848 76
all 8849
imp 8850 76
imp 8851 76
all 8852
imp 8853 76
* 896 747
s 8855
= 7 8856
imp 8857 76
all 8858
imp 8859 76
* 1 8856
+ 8861 5
= 1708 8862
imp 8863 76
all 8864
imp 8865 76
imp 8866 76
imp 8860 8867
imp 8868 76
imp 8869 1024
imp 8870 76
imp 8871 76
imp 8854 8872
imp 8873 76
imp 8874 76
imp 953 8875
imp 8876 76
imp 8877 76
imp 8824 8878
imp 8879 76
imp 8880 76
imp 8761 8881
imp 8882 76
imp 8883 76
all 8884
imp 8885 76
imp 8886 76
all 8887
imp 8888 76
imp 8889 76
all 8890
imp 8891 76
imp 8892 76
all 8893
imp 8894 76
imp 8895 76
all 8896
imp 8897 76
imp 8746 8898
imp 8746 76
imp 8900 161
imp 8901 76
imp 8899 8902
imp 8903 76
imp 8904 649
imp 8905 76
imp 8906 76
imp 296 8907
imp 8908 76
imp 8909 76
all 8910
imp 8911 76
imp 8912 76
all 8913
imp 8914 76
imp 8742 8915
all 8916
imp 8917 76
imp 8738 8918
imp 8919 76
imp 8920 76
imp 332 8921
imp 8922 76
imp 8923 76
all 8924
imp 8925 76
imp 8926 76
all 8927
imp 8928 76
imp 8929 1638
imp 8930 76
imp 8931 76
imp 8726 8932
imp 8933 76
imp 8934 76
all 8935
imp 8936 76
imp 8937 76
all 8938
imp 8939 76
imp 8497 8940
all 8941
imp 1672 8232
all 8943
imp 8944 76
imp 1668 8945
imp 8946 76
imp 8947 76
imp 332 8948
imp 8949 76
imp 8950 76
all 8951
imp 8952 76
imp 8953 76
all 8954
imp 8955 76
imp 8956 649
imp 8957 76
imp 8958 76
imp 296 8959
imp 8960 76
imp 8961 76
all 8962
imp 8963 76
imp 8964 76
all 8965
imp 8966 76
imp 1136 8967
all 8968
imp 8969 76
imp 1132 8970
imp 8971 76
imp 8972 76
imp 332 8973
imp 8974 76
imp 8975 76
all 8976
imp 8977 76
imp 8978 76
all 8979
imp 8980 76
= 704 747
imp 8982 76
all 8983
imp 8984 76
= 709 1934
imp 8986 76
all 8987
imp 8988 76
= 715 2751
imp 8989 8990
+ 1934 1
= 8992 373
imp 8993 76
all 8994
imp 8995 76
imp 8996 723
imp 8997 76
imp 8991 8998
imp 8999 76
+ 8776 1
= 9001 373
imp 9002 76
all 9003
imp 9004 76
imp 9005 367
= 736 7185
v n38
= 147 9008
imp 9009 76
all 9010
imp 9011 76
imp 9012 440
all 9013
all 9014
s 8085
* 9016 5
s 9017
= 444 9018
imp 9019 76
all 9020
imp 9021 76
* 1 9018
+ 9023 200
= 17 9024
imp 9025 76
all 9026
imp 9027 76
imp 9028 76
imp 9022 9029
imp 9030 76
imp 9031 76
imp 9015 9032
imp 9033 76
imp 9034 76
imp 415 9035
imp 9036 76
imp 9037 76
all 9038
imp 9039 76
imp 9040 76
all 9041
imp 9042 76
imp 9043 819
imp 9044 76
imp 9045 76
imp 9007 9046
imp 9047 76
imp 9048 76
all 9049
imp 9050 76
imp 9051 76
all 9052
imp 9053 76
imp 9054 76
all 9055
imp 9056 76
imp 9057 76
all 9058
imp 9059 76
imp 8989 9060
imp 9061 76
imp 9006 9062
imp 9063 76
* 5 7185
s 9065
+ 9066 1
= 9067 426
imp 9068 76
all 9069
imp 9070 76
+ 431 9065
= 114 9072
imp 9073 76
all 9074
imp 9075 76
imp 9076 76
imp 9071 9077
imp 9078 76
imp 267 9079
imp 957 9080
all 9081
all 9082
imp 9083 993
imp 9084 76
imp 9085 76
imp 415 9086
imp 9087 76
imp 9088 76
all 9089
imp 9090 76
imp 9091 76
all 9092
imp 9093 76
* 481 3996
s 9095
= 7 9096
imp 9097 76
all 9098
imp 9099 76
* 1 9096
+ 9101 5
= 7863 9102
imp 9103 76
all 9104
imp 9105 76
imp 9106 76
imp 9100 9107
imp 9108 76
imp 9109 1024
imp 9110 76
imp 9111 76
imp 9094 9112
imp 9113 76
imp 9114 76
imp 953 9115
imp 9116 76
imp 9117 76
imp 9064 9118
imp 9119 76
imp 9120 76
imp 9000 9121
imp 9122 76
imp 9123 76
all 9124
imp 9125 76
imp 9126 76
all 9127
imp 9128 76
imp 9129 76
all 9130
imp 9131 76
imp 9132 76
all 9133
imp 9134 76
imp 9135 76
all 9136
imp 9137 76
imp 8985 9138
imp 8985 76
imp 9140 161
imp 9141 76
imp 9139 9142
imp 9143 76
imp 9144 649
imp 9145 76
imp 9146 76
imp 296 9147
imp 9148 76
imp 9149 76
all 9150
imp 9151 76
imp 9152 76
all 9153
imp 9154 76
imp 1906 9155
all 9156
imp 9157 76
imp 1902 9158
imp 9159 76
imp 9160 76
imp 332 9161
imp 9162 76
imp 9163 76
all 9164
imp 9165 76
imp 9166 76
all 9167
imp 9168 76
imp 9169 649
imp 9170 76
imp 9171 76
imp 296 9172
imp 9173 76
imp 9174 76
all 9175
imp 9176 76
imp 9177 76
all 9178
imp 9179 76
imp 1311 9180
all 9181
imp 9182 76
imp 1307 9183
imp 9184 76
imp 9185 76
imp 332 9186
imp 9187 76
imp 9188 76
all 9189
imp 9190 76
imp 9191 76
all 9192
imp 9193 76
= 2143 416
imp 9195 76
all 9196
imp 9197 76
= 2148 747
imp 9199 76
all 9200
imp 9201 76
= 2153 2027
imp 9202 9203
= 7591 380
imp 9205 76
all 9206
imp 9207 76
imp 9208 723
imp 9209 76
imp 9204 9210
imp 9211 76
= 7600 380
imp 9213 76
all 9214
imp 9215 76
imp 9216 367
= 2172 1700
imp 7641 2245
imp 9219 76
imp 9220 76
imp 9218 9221
imp 9222 76
imp 9223 76
all 9224
imp 9225 76
imp 9226 76
all 9227
imp 9228 76
imp 9229 76
all 9230
imp 9231 76
imp 9232 76
all 9233
imp 9234 76
imp 9202 9235
imp 9236 76
imp 9217 9237
imp 9238 76
* 896 1708
s 9240
= 7 9241
imp 9242 76
all 9243
imp 9244 76
* 1 9241
+ 9246 5
= 739 9247
imp 9248 76
all 9249
imp 9250 76
imp 9251 76
imp 9245 9252
imp 9253 76
imp 9254 1024
imp 9255 76
imp 9256 76
imp 7692 9257
imp 9258 76
imp 9259 76
imp 953 9260
imp 9261 76
imp 9262 76
imp 9239 9263
imp 9264 76
imp 9265 76
imp 9212 9266
imp 9267 76
imp 9268 76
all 9269
imp 9270 76
imp 9271 76
all 9272
imp 9273 76
imp 9274 76
all 9275
imp 9276 76
imp 9277 76
all 9278
imp 9279 76
imp 9280 76
all 9281
imp 9282 76
imp 9198 9283
imp 9198 76
imp 9285 161
imp 9286 76
imp 9284 9287
imp 9288 76
imp 9289 649
imp 9290 76
imp 9291 76
imp 296 9292
imp 9293 76
imp 9294 76
all 9295
imp 9296 76
imp 9297 76
all 9298
imp 9299 76
imp 2140 9300
all 9301
imp 9302 76
imp 2136 9303
imp 9304 76
imp 9305 76
imp 332 9306
imp 9307 76
imp 9308 76
all 9309
imp 9310 76
imp 9311 76
all 9312
imp 9313 76
imp 9314 1638
imp 9315 76
imp 9316 76
imp 9194 9317
imp 9318 76
imp 9319 76
all 9320
imp 9321 76
imp 9322 76
all 9323
imp 9324 76
imp 8981 9325
all 9326
all 9327
imp 1787 8644
imp 9329 76
imp 9330 76
imp 953 9331
imp 9332 76
imp 9333 76
imp 8596 9334
imp 9335 76
imp 9336 76
imp 8532 9337
imp 9338 76
imp 9339 76
all 9340
imp 9341 76
imp 9342 76
all 9343
imp 9344 76
imp 9345 76
all 9346
imp 9347 76
imp 9348 76
all 9349
imp 9350 76
imp 9351 76
all 9352
imp 9353 76
imp 8517 9354
imp 9355 8674
imp 9356 76
imp 9357 649
imp 9358 76
imp 9359 76
imp 296 9360
imp 9361 76
imp 9362 76
all 9363
imp 9364 76
imp 9365 76
all 9366
imp 9367 76
imp 1672 9368
all 9369
imp 9370 76
imp 1668 9371
imp 9372 76
imp 9373 76
imp 332 9374
imp 9375 76
imp 9376 76
all 9377
imp 9378 76
imp 9379 76
all 9380
imp 9381 76
imp 9382 649
imp 9383 76
imp 9384 76
imp 296 9385
imp 9386 76
imp 9387 76
all 9388
imp 9389 76
imp 9390 76
all 9391
imp 9392 76
imp 1136 9393
all 9394
imp 9395 76
imp 1132 9396
imp 9397 76
imp 9398 76
imp 332 9399
imp 9400 76
imp 9401 76
all 9402
imp 9403 76
imp 9404 76
all 9405
imp 9406 76
= 704 1708
imp 9408 76
all 9409
imp 9410 76
= 709 3996
imp 9412 76
all 9413
imp 9414 76
= 715 1934
imp 9415 9416
+ 3996 1
= 9418 373
imp 9419 76
all 9420
imp 9421 76
imp 9422 723
imp 9423 76
imp 9417 9424
imp 9425 76
+ 7614 1
= 9427 373
imp 9428 76
all 9429
imp 9430 76
imp 9431 367
= 736 7855
v n39
= 147 9434
imp 9435 76
all 9436
imp 9437 76
imp 9438 440
all 9439
all 9440
s 8540
* 9442 5
s 9443
= 444 9444
imp 9445 76
all 9446
imp 9447 76
* 1 9444
+ 9449 200
= 17 9450
imp 9451 76
all 9452
imp 9453 76
imp 9454 76
imp 9448 9455
imp 9456 76
imp 9457 76
imp 9441 9458
imp 9459 76
imp 9460 76
imp 415 9461
imp 9462 76
imp 9463 76
all 9464
imp 9465 76
imp 9466 76
all 9467
imp 9468 76
imp 9469 819
imp 9470 76
imp 9471 76
imp 9433 9472
imp 9473 76
imp 9474 76
all 9475
imp 9476 76
imp 9477 76
all 9478
imp 9479 76
imp 9480 76
all 9481
imp 9482 76
imp 9483 76
all 9484
imp 9485 76
imp 9415 9486
imp 9487 76
imp 9432 9488
imp 9489 76
* 481 7863
s 9491
= 7 9492
imp 9493 76
all 9494
imp 9495 76
* 1 9492
+ 9497 5
= 7185 9498
imp 9499 76
all 9500
imp 9501 76
imp 9502 76
imp 9496 9503
imp 9504 76
imp 9505 1024
imp 9506 76
imp 9507 76
imp 2020 9508
imp 9509 76
imp 9510 76
imp 953 9511
imp 9512 76
imp 9513 76
imp 9490 9514
imp 9515 76
imp 9516 76
imp 9426 9517
imp 9518 76
imp 9519 76
all 9520
imp 9521 76
imp 9522 76
all 9523
imp 9524 76
imp 9525 76
all 9526
imp 9527 76
imp 9528 76
all 9529
imp 9530 76
imp 9531 76
all 9532
imp 9533 76
imp 9411 9534
imp 9411 76
imp 9536 161
imp 9537 76
imp 9535 9538
imp 9539 76
imp 9540 649
imp 9541 76
imp 9542 76
imp 296 9543
imp 9544 76
imp 9545 76
all 9546
imp 9547 76
imp 9548 76
all 9549
imp 9550 76
imp 1906 9551
all 9552
imp 9553 76
imp 1902 9554
imp 9555 76
imp 9556 76
imp 332 9557
imp 9558 76
imp 9559 76
all 9560
imp 9561 76
imp 9562 76
all 9563
imp 9564 76
imp 9565 649
imp 9566 76
imp 9567 76
imp 296 9568
imp 9569 76
imp 9570 76
all 9571
imp 9572 76
imp 9573 76
all 9574
imp 9575 76
imp 1311 9576
all 9577
imp 9578 76
imp 1307 9579
imp 9580 76
imp 9581 76
imp 332 9582
imp 9583 76
imp 9584 76
all 9585
imp 9586 76
imp 9587 76
all 9588
imp 9589 76
= 2143 776
imp 9591 76
all 9592
imp 9593 76
= 2148 1708
imp 9595 76
all 9596
imp 9597 76
= 2153 747
imp 9598 9599
= 7839 380
imp 9601 76
all 9602
imp 9603 76
imp 9604 723
imp 9605 76
imp 9600 9606
imp 9607 76
= 7848 380
imp 9609 76
all 9610
imp 9611 76
imp 9612 367
= 2172 2751
imp 7891 2245
imp 9615 76
imp 9616 76
imp 9614 9617
imp 9618 76
imp 9619 76
all 9620
imp 9621 76
imp 9622 76
all 9623
imp 9624 76
imp 9625 76
all 9626
imp 9627 76
imp 9628 76
all 9629
imp 9630 76
imp 9598 9631
imp 9632 76
imp 9613 9633
imp 9634 76
* 896 739
s 9636
= 7 9637
imp 9638 76
all 9639
imp 9640 76
* 1 9637
+ 9642 5
= 1700 9643
imp 9644 76
all 9645
imp 9646 76
imp 9647 76
imp 9641 9648
imp 9649 76
imp 9650 1024
imp 9651 76
imp 9652 76
imp 2296 9653
imp 9654 76
imp 9655 76
imp 953 9656
imp 9657 76
imp 9658 76
imp 9635 9659
imp 9660 76
imp 9661 76
imp 9608 9662
imp 9663 76
imp 9664 76
all 9665
imp 9666 76
imp 9667 76
all 9668
imp 9669 76
imp 9670 76
all 9671
imp 9672 76
imp 9673 76
all 9674
imp 9675 76
imp 9676 76
all 9677
imp 9678 76
imp 9594 9679
imp 9594 76
imp 9681 161
imp 9682 76
imp 9680 9683
imp 9684 76
imp 9685 649
imp 9686 76
imp 9687 76
imp 296 9688
imp 9689 76
imp 9690 76
all 9691
imp 9692 76
imp 9693 76
all 9694
imp 9695 76
imp 2140 9696
all 9697
imp 9698 76
imp 2136 9699
imp 9700 76
imp 9701 76
imp 332 9702
imp 9703 76
imp 9704 76
all 9705
imp 9706 76
imp 9707 76
all 9708
imp 9709 76
imp 9710 1638
imp 9711 76
imp 9712 76
imp 9590 9713
imp 9714 76
imp 9715 76
all 9716
imp 9717 76
imp 9718 76
all 9719
imp 9720 76
imp 9407 9721
all 9722
all 9723
all 9724
imp 1787 9112
imp 9726 76
imp 9727 76
imp 953 9728
imp 9729 76
imp 9730 76
imp 1757 9731
imp 9732 76
imp 9733 76
imp 1691 9734
imp 9735 76
imp 9736 76
all 9737
imp 9738 76
imp 9739 76
all 9740
imp 9741 76
imp 9742 76
all 9743
imp 9744 76
imp 9745 76
all 9746
imp 9747 76
imp 9748 76
all 9749
imp 9750 76
imp 1676 9751
imp 9752 1835
imp 9753 76
imp 9754 649
imp 9755 76
imp 9756 76
imp 296 9757
imp 9758 76
imp 9759 76
all 9760
imp 9761 76
imp 9762 76
all 9763
imp 9764 76
imp 1672 9765
all 9766
imp 9767 76
imp 1668 9768
imp 9769 76
imp 9770 76
imp 332 9771
imp 9772 76
imp 9773 76
all 9774
imp 9775 76
imp 9776 76
all 9777
imp 9778 76
imp 9779 649
imp 9780 76
imp 9781 76
imp 296 9782
imp 9783 76
imp 9784 76
all 9785
imp 9786 76
imp 9787 76
all 9788
imp 9789 76
imp 1136 9790
all 9791
imp 9792 76
imp 1132 9793
imp 9794 76
imp 9795 76
imp 332 9796
imp 9797 76
imp 9798 76
all 9799
imp 9800 76
imp 9801 76
all 9802
imp 9803 76
* 481 7185
s 9805
= 7 9806
imp 9807 76
all 9808
imp 9809 76
* 1 9806
+ 9811 5
= 7855 9812
imp 9813 76
all 9814
imp 9815 76
imp 9816 76
imp 9810 9817
imp 9818 76
imp 9819 1024
imp 9820 76
imp 9821 76
imp 2020 9822
imp 9823 76
imp 9824 76
imp 953 9825
imp 9826 76
imp 9827 76
imp 1990 9828
imp 9829 76
imp 9830 76
imp 1925 9831
imp 9832 76
imp 9833 76
all 9834
imp 9835 76
imp 9836 76
all 9837
imp 9838 76
imp 9839 76
all 9840
imp 9841 76
imp 9842 76
all 9843
imp 9844 76
imp 9845 76
all 9846
imp 9847 76
imp 1910 9848
imp 9849 2069
imp 9850 76
imp 9851 649
imp 9852 76
imp 9853 76
imp 296 9854
imp 9855 76
imp 9856 76
all 9857
imp 9858 76
imp 9859 76
all 9860
imp 9861 76
imp 1906 9862
all 9863
imp 9864 76
imp 1902 9865
imp 9866 76
imp 9867 76
imp 332 9868
imp 9869 76
imp 9870 76
all 9871
imp 9872 76
imp 9873 76
all 9874
imp 9875 76
imp 9876 649
imp 9877 76
imp 9878 76
imp 296 9879
imp 9880 76
imp 9881 76
all 9882
imp 9883 76
imp 9884 76
all 9885
imp 9886 76
imp 1311 9887
all 9888
imp 9889 76
imp 1307 9890
imp 9891 76
imp 9892 76
imp 332 9893
imp 9894 76
imp 9895 76
all 9896
imp 9897 76
imp 9898 76
all 9899
imp 9900 76
* 896 1700
s 9902
= 7 9903
imp 9904 76
all 9905
imp 9906 76
* 1 9903
+ 9908 5
= 2751 9909
imp 9910 76
all 9911
imp 9912 76
imp 9913 76
imp 9907 9914
imp 9915 76
imp 9916 1024
imp 9917 76
imp 9918 76
imp 2296 9919
imp 9920 76
imp 9921 76
imp 953 9922
imp 9923 76
imp 9924 76
imp 2266 9925
imp 9926 76
imp 9927 76
imp 2164 9928
imp 9929 76
imp 9930 76
all 9931
imp 9932 76
imp 9933 76
all 9934
imp 9935 76
imp 9936 76
all 9937
imp 9938 76
imp 9939 76
all 9940
imp 9941 76
imp 9942 76
all 9943
imp 9944 76
imp 2147 9945
imp 9946 2344
imp 9947 76
imp 9948 649
imp 9949 76
imp 9950 76
imp 296 9951
imp 9952 76
imp 9953 76
all 9954
imp 9955 76
imp 9956 76
all 9957
imp 9958 76
imp 2140 9959
all 9960
imp 9961 76
imp 2136 9962
imp 9963 76
imp 9964 76
imp 332 9965
imp 9966 76
imp 9967 76
all 9968
imp 9969 76
imp 9970 76
all 9971
imp 9972 76
imp 9973 1638
imp 9974 76
imp 9975 76
imp 9901 9976
imp 9977 76
imp 9978 76
all 9979
imp 9980 76
imp 9981 76
all 9982
imp 9983 76
imp 9804 9984
all 9985
all 9986
all 9987
all 9988
= 7185 1795
imp 9990 76
all 9991
imp 9992 76
imp 9993 76
imp 1793 9994
imp 9995 76
imp 9996 1024
imp 9997 76
imp 9998 76
imp 1787 9999
imp 10000 76
imp 10001 76
imp 953 10002
imp 10003 76
imp 10004 76
imp 1757 10005
imp 10006 76
imp 10007 76
imp 1691 10008
imp 10009 76
imp 10010 76
all 10011
imp 10012 76
imp 10013 76
all 10014
imp 10015 76
imp 10016 76
all 10017
imp 10018 76
imp 10019 76
all 10020
imp 10021 76
imp 10022 76
all 10023
imp 10024 76
imp 1676 10025
imp 10026 1835
imp 10027 76
imp 10028 649
imp 10029 76
imp 10030 76
imp 296 10031
imp 10032 76
imp 10033 76
all 10034
imp 10035 76
imp 10036 76
all 10037
imp 10038 76
imp 1672 10039
all 10040
imp 10041 76
imp 1668 10042
imp 10043 76
imp 10044 76
imp 332 10045
imp 10046 76
imp 10047 76
all 10048
imp 10049 76
imp 10050 76
all 10051
imp 10052 76
imp 10053 649
imp 10054 76
imp 10055 76
imp 296 10056
imp 10057 76
imp 10058 76
all 10059
imp 10060 76
imp 10061 76
all 10062
imp 10063 76
imp 1136 10064
all 10065
imp 10066 76
imp 1132 10067
imp 10068 76
imp 10069 76
imp 332 10070
imp 10071 76
imp 10072 76
all 10073
imp 10074 76
imp 10075 76
all 10076
imp 10077 76
= 7177 2029
imp 10079 76
all 10080
imp 10081 76
imp 10082 76
imp 2026 10083
imp 10084 76
imp 10085 1024
imp 10086 76
imp 10087 76
imp 2020 10088
imp 10089 76
imp 10090 76
imp 953 10091
imp 10092 76
imp 10093 76
imp 1990 10094
imp 10095 76
imp 10096 76
imp 1925 10097
imp 10098 76
imp 10099 76
all 10100
imp 10101 76
imp 10102 76
all 10103
imp 10104 76
imp 10105 76
all 10106
imp 10107 76
imp 10108 76
all 10109
imp 10110 76
imp 10111 76
all 10112
imp 10113 76
imp 1910 10114
imp 10115 2069
imp 10116 76
imp 10117 649
imp 10118 76
imp 10119 76
imp 296 10120
imp 10121 76
imp 10122 76
all 10123
imp 10124 76
imp 10125 76
all 10126
imp 10127 76
imp 1906 10128
all 10129
imp 10130 76
imp 1902 10131
imp 10132 76
imp 10133 76
imp 332 10134
imp 10135 76
imp 10136 76
all 10137
imp 10138 76
imp 10139 76
all 10140
imp 10141 76
imp 10142 649
imp 10143 76
imp 10144 76
imp 296 10145
imp 10146 76
imp 10147 76
all 10148
imp 10149 76
imp 10150 76
all 10151
imp 10152 76
imp 1311 10153
all 10154
imp 10155 76
imp 1307 10156
imp 10157 76
imp 10158 76
imp 332 10159
imp 10160 76
imp 10161 76
all 10162
imp 10163 76
imp 10164 76
all 10165
imp 10166 76
= 1934 2304
imp 10168 76
all 10169
imp 10170 76
imp 10171 76
imp 2302 10172
imp 10173 76
imp 10174 1024
imp 10175 76
imp 10176 76
imp 2296 10177
imp 10178 76
imp 10179 76
imp 953 10180
imp 10181 76
imp 10182 76
imp 2266 10183
imp 10184 76
imp 10185 76
imp 2164 10186
imp 10187 76
imp 10188 76
all 10189
imp 10190 76
imp 10191 76
all 10192
imp 10193 76
imp 10194 76
all 10195
imp 10196 76
imp 10197 76
all 10198
imp 10199 76
imp 10200 76
all 10201
imp 10202 76
imp 2147 10203
imp 10204 2344
imp 10205 76
imp 10206 649
imp 10207 76
imp 10208 76
imp 296 10209
imp 10210 76
imp 10211 76
all 10212
imp 10213 76
imp 10214 76
all 10215
imp 10216 76
imp 2140 10217
all 10218
imp 10219 76
imp 2136 10220
imp 10221 76
imp 10222 76
imp 332 10223
imp 10224 76
imp 10225 76
all 10226
imp 10227 76
imp 10228 76
all 10229
imp 10230 76
imp 10231 1638
imp 10232 76
imp 10233 76
imp 10167 10234
imp 10235 76
imp 10236 76
all 10237
imp 10238 76
imp 10239 76
all 10240
imp 10241 76
imp 10078 10242
all 10243
all 10244
all 10245
all 10246
all 10247
spec 2389 359 3879
spec 10248 398 10249
spec 9989 681 10250
spec 9725 509 10251
spec 9328 681 10252
spec 8942 350 10253
spec 8483 114 10254
mp 7792 10255 3879
+ 357 200
= 350 10257
+ 350 357
= 509 10259
= 200 122
= 114 25
+ 509 350
= 1 10263
= 1 681
refl 509
law 10266
subst 10265 509 7121 3879 10267
+ 1 350
= 10257 10269
= 1 509
refl 350
law 10272
subst 10271 350 5854 3879 10273
+ 7119 1
= 10257 10275
= 1 350
refl 357
law 10278
subst 10277 357 8 3879 10279
= 10257 1
+ 5854 8
+ 122 25
+ 120 122
= 10284 1
+ 17 99
+ 5 10286
+ 1 10287
+ 7119 18
= 1 10289
= 10289 1
+ 10286 13
+ 99 114
+ 5 17
+ 10293 10294
= 10295 1
+ 5 99
+ 1 10297
+ 17 10298
+ 17 114
+ 5 10300
+ 99 10301
= 10302 1
+ 17 10297
+ 1 10304
+ 99 10300
+ 5 10306
= 10307 8
+ 99 25
+ 17 100
= 10309 10310
+ 114 8
+ 5 115
= 10312 10313
all 10314
spec 34 17 3879
spec 10315 5 10316
spec 10311 99 10317
refl 10305
law 10319
subst 10308 10304 10287 10318 10320
+ 99 8
+ 5 100
= 10322 10323
spec 10315 1 10316
spec 10324 10297 10325
subst 10303 10305 10288 10321 10326
+ 99 13
+ 17 10328
+ 114 10294
+ 99 10330
= 10331 100
= 10330 1
+ 1 122
+ 5 120
= 10335 8
+ 1 114
= 115 10337
spec 15 99 3879
spec 10338 5 10339
refl 10334
law 10341
subst 10336 122 10297 10340 10342
+ 200 8
+ 200 1
+ 5 10345
= 10344 10346
all 10347
spec 34 99 3879
spec 10348 1 10349
spec 10314 5 10350
subst 10333 10334 10298 10343 10351
refl 10329
law 10353
subst 10332 10328 10298 10352 10354
+ 10293 1
+ 99 115
= 10356 10357
+ 114 5
+ 10359 1
= 10360 10312
all 10361
spec 23 17 3879
spec 10362 99 10363
spec 10358 13 10364
subst 10296 10329 10299 10355 10365
subst 10296 10299 10288 10327 10366
+ 10286 8
+ 10293 18
= 10369 10356
= 25 42
spec 15 5 3879
spec 10371 1 10372
refl 10368
law 10374
subst 10370 8 13 10373 10375
+ 1 18
= 10289 10377
spec 10338 17 10339
refl 10282
law 10380
subst 10378 5854 10286 10379 10381
subst 10291 10368 10292 10376 10382
subst 10291 10292 10288 10367 10383
subst 10290 10282 10288 10384 10381
+ 10297 42
+ 10300 10297
= 10387 1
+ 1 10286
+ 5 10389
all 10324
spec 34 5 3879
spec 10391 1 10392
spec 32 10286 10393
+ 99 42
+ 5 10395
+ 114 10297
+ 17 10397
= 10398 25
= 10397 1
+ 1 5854
+ 5 7119
= 10402 8
refl 10401
law 10404
subst 10403 5854 10286 10379 10405
spec 10314 17 10350
subst 10400 10401 10389 10406 10407
refl 10396
law 10409
subst 10399 10395 10389 10408 10410
+ 10300 1
+ 17 115
= 10412 10413
+ 122 1
= 10415 10322
all 10416
spec 23 5 3879
spec 10417 99 10418
spec 10414 42 10419
subst 10388 10396 10390 10411 10420
subst 10388 10390 10288 10394 10421
+ 10297 25
+ 10300 122
= 10424 10412
+ 1 99
= 100 10426
spec 15 17 3879
spec 10427 1 10428
refl 10423
law 10430
subst 10425 25 42 10429 10431
= 10284 10334
refl 10283
law 10434
subst 10433 122 10297 10340 10435
subst 10285 10423 10386 10432 10436
subst 10285 10386 10288 10422 10437
subst 10285 10288 10282 10385 10438
+ 1 200
= 10440 10284
= 1 357
refl 200
law 10443
subst 10442 200 122 3879 10444
= 121 10284
= 1 200
refl 114
law 10448
subst 10447 114 25 3879 10449
subst 10446 25 114 10450 10435
subst 10441 122 200 10445 10451
subst 10281 10283 10282 10439 10452
refl 7121
law 10454
subst 10281 7121 10282 10453 10455
subst 10276 8 357 10280 10456
subst 10270 5854 350 10274 10457
subst 10264 7121 509 10268 10458
intro 10459
imp 3151 4545
imp 3158 367
imp 10462 76
imp 10461 10463
imp 10464 76
= 333 3256
imp 10466 76
all 10467
imp 10468 76
+ 3261 99
= 445 10470
imp 10471 76
all 10472
imp 10473 76
imp 10474 76
imp 10469 10475
imp 10476 76
imp 3167 396
imp 2242 550
imp 10479 76
imp 10480 76
imp 3203 10481
imp 10482 76
imp 10483 76
imp 3169 10484
imp 10485 76
imp 10486 76
all 10487
imp 10488 76
imp 10489 76
all 10490
imp 10491 76
imp 10492 76
all 10493
imp 10494 76
imp 10495 76
all 10496
imp 10497 76
imp 3151 10498
imp 10499 76
imp 10478 10500
imp 10501 76
imp 6555 2518
imp 10503 76
imp 10504 76
imp 10502 10505
imp 10506 76
imp 10507 76
imp 10477 10508
imp 10509 76
imp 10510 76
imp 10465 10511
imp 10512 76
imp 10513 76
all 10514
imp 10515 76
imp 10516 76
all 10517
imp 10518 76
imp 10519 76
all 10520
imp 10521 76
imp 10522 76
all 10523
imp 10524 76
= 509 605
imp 10526 76
imp 4708 10527
imp 10528 76
imp 10529 76
imp 10502 10530
imp 10531 76
imp 10532 76
imp 10477 10533
imp 10534 76
imp 10535 76
imp 10465 10536
imp 10537 76
imp 10538 76
all 10539
imp 10540 76
imp 10541 76
all 10542
imp 10543 76
imp 10544 76
all 10545
imp 10546 76
imp 10547 76
all 10548
imp 10549 76
= 1518 977
imp 10551 76
all 10552
imp 10553 76
= 2425 861
imp 10555 76
all 10556
imp 10557 76
= 1318 1333
imp 10559 76
all 10560
imp 10561 76
imp 10562 4975
= 2156 400
imp 10564 76
all 10565
imp 10566 76
imp 10567 367
imp 10568 76
imp 10563 10569
imp 10570 76
* 1343 445
s 10572
= 333 10573
imp 10574 76
all 10575
imp 10576 76
* 1 10573
+ 10578 99
= 710 10579
imp 10580 76
all 10581
imp 10582 76
imp 10583 76
imp 10577 10584
imp 10585 76
= 2166 400
imp 10587 76
all 10588
imp 10589 76
imp 10590 396
+ 445 99
= 10592 416
= 199 1361
imp 10594 76
all 10595
imp 10596 76
+ 1366 114
= 17 10598
imp 10599 76
all 10600
imp 10601 76
imp 10602 76
imp 10597 10603
imp 10604 76
imp 10605 76
imp 1358 10606
imp 10607 76
imp 10608 76
imp 415 10609
imp 10610 76
imp 10611 76
all 10612
imp 10613 76
imp 10614 76
all 10615
imp 10616 76
imp 10617 550
imp 10618 76
imp 10619 76
imp 2208 10620
imp 10621 76
imp 10622 76
imp 10593 10623
imp 10624 76
imp 10625 76
all 10626
imp 10627 76
imp 10628 76
all 10629
imp 10630 76
imp 10631 76
all 10632
imp 10633 76
imp 10634 76
all 10635
imp 10636 76
imp 10562 10637
imp 10638 76
imp 10591 10639
imp 10640 76
= 681 605
imp 10642 76
imp 4461 10643
imp 10644 76
imp 10645 76
imp 10641 10646
imp 10647 76
imp 10648 76
imp 10586 10649
imp 10650 76
imp 10651 76
imp 10571 10652
imp 10653 76
imp 10654 76
all 10655
imp 10656 76
imp 10657 76
all 10658
imp 10659 76
imp 10660 76
all 10661
imp 10662 76
imp 10663 76
all 10664
imp 10665 76
= 350 605
imp 10667 76
imp 6067 10668
imp 10669 76
imp 10670 76
imp 10641 10671
imp 10672 76
imp 10673 76
imp 10586 10674
imp 10675 76
imp 10676 76
imp 10571 10677
imp 10678 76
imp 10679 76
all 10680
imp 10681 76
imp 10682 76
all 10683
imp 10684 76
imp 10685 76
all 10686
imp 10687 76
imp 10688 76
all 10689
imp 10690 76
= 200 100
imp 8471 10692
imp 10691 10693
imp 10666 10694
imp 10558 10695
= 391 390
imp 10697 76
all 10698
imp 10699 76
= 3154 445
imp 10701 76
all 10702
imp 10703 76
imp 10704 5952
= 4775 735
imp 10706 76
all 10707
imp 10708 76
imp 10709 367
imp 10710 76
imp 10705 10711
imp 10712 76
* 1532 710
s 10714
= 333 10715
imp 10716 76
all 10717
imp 10718 76
* 1 10715
+ 10720 99
= 416 10721
imp 10722 76
all 10723
imp 10724 76
imp 10725 76
imp 10719 10726
imp 10727 76
= 4799 735
imp 10729 76
all 10730
imp 10731 76
imp 10732 396
+ 710 99
= 10734 776
= 199 3178
imp 10736 76
all 10737
imp 10738 76
+ 3183 114
= 17 10740
imp 10741 76
all 10742
imp 10743 76
imp 10744 76
imp 10739 10745
imp 10746 76
imp 10747 76
imp 3176 10748
imp 10749 76
imp 10750 76
imp 415 10751
imp 10752 76
imp 10753 76
all 10754
imp 10755 76
imp 10756 76
all 10757
imp 10758 76
imp 10759 550
imp 10760 76
imp 10761 76
imp 4840 10762
imp 10763 76
imp 10764 76
imp 10735 10765
imp 10766 76
imp 10767 76
all 10768
imp 10769 76
imp 10770 76
all 10771
imp 10772 76
imp 10773 76
all 10774
imp 10775 76
imp 10776 76
all 10777
imp 10778 76
imp 10704 10779
imp 10780 76
imp 10733 10781
imp 10782 76
= 398 605
imp 10784 76
imp 4891 10785
imp 10786 76
imp 10787 76
imp 10783 10788
imp 10789 76
imp 10790 76
imp 10728 10791
imp 10792 76
imp 10793 76
imp 10713 10794
imp 10795 76
imp 10796 76
all 10797
imp 10798 76
imp 10799 76
all 10800
imp 10801 76
imp 10802 76
all 10803
imp 10804 76
imp 10805 76
all 10806
imp 10807 76
imp 6165 2573
imp 10809 76
imp 10810 76
imp 10783 10811
imp 10812 76
imp 10813 76
imp 10728 10814
imp 10815 76
imp 10816 76
imp 10713 10817
imp 10818 76
imp 10819 76
all 10820
imp 10821 76
imp 10822 76
all 10823
imp 10824 76
imp 10825 76
all 10826
imp 10827 76
imp 10828 76
all 10829
imp 10830 76
s 2172
+ 10832 1
= 10833 710
imp 10834 76
all 10835
imp 10836 76
= 1917 2027
imp 10838 76
all 10839
imp 10840 76
+ 776 114
= 10842 1351
imp 10841 10843
= 8753 737
imp 10845 76
all 10846
imp 10847 76
imp 10848 723
imp 10849 76
imp 10844 10850
imp 10851 76
= 8762 737
imp 10853 76
all 10854
imp 10855 76
imp 10856 367
+ 747 99
= 10858 739
= 199 1944
imp 10860 76
all 10861
imp 10862 76
+ 1949 114
= 17 10864
imp 10865 76
all 10866
imp 10867 76
imp 10868 76
imp 10863 10869
imp 10870 76
imp 10871 76
imp 1941 10872
imp 10873 76
imp 10874 76
imp 415 10875
imp 10876 76
imp 10877 76
all 10878
imp 10879 76
imp 10880 76
all 10881
imp 10882 76
imp 10883 816
imp 10884 76
imp 10885 76
imp 8803 10886
imp 10887 76
imp 10888 76
imp 10859 10889
imp 10890 76
imp 10891 76
all 10892
imp 10893 76
imp 10894 76
all 10895
imp 10896 76
imp 10897 76
all 10898
imp 10899 76
imp 10900 76
all 10901
imp 10902 76
imp 10841 10903
imp 10904 76
imp 10857 10905
imp 10906 76
* 1926 747
s 10908
= 7 10909
imp 10910 76
all 10911
imp 10912 76
* 1 10909
+ 10914 5
= 1708 10915
imp 10916 76
all 10917
imp 10918 76
imp 10919 76
imp 10913 10920
imp 10921 76
imp 10922 1024
imp 10923 76
imp 10924 76
imp 8854 10925
imp 10926 76
imp 10927 76
imp 953 10928
imp 10929 76
imp 10930 76
imp 10907 10931
imp 10932 76
imp 10933 76
imp 10852 10934
imp 10935 76
imp 10936 76
all 10937
imp 10938 76
imp 10939 76
all 10940
imp 10941 76
imp 10942 76
all 10943
imp 10944 76
imp 10945 76
all 10946
imp 10947 76
imp 10948 76
all 10949
imp 10950 76
imp 10837 10951
imp 10837 76
imp 10953 161
imp 10954 76
imp 10952 10955
imp 10956 76
imp 10957 649
imp 10958 76
imp 10959 76
imp 296 10960
imp 10961 76
imp 10962 76
all 10963
imp 10964 76
imp 10965 76
all 10966
imp 10967 76
imp 8742 10968
all 10969
imp 10970 76
imp 8738 10971
imp 10972 76
imp 10973 76
imp 332 10974
imp 10975 76
imp 10976 76
all 10977
imp 10978 76
imp 10979 76
all 10980
imp 10981 76
imp 10982 7532
imp 10831 10983
imp 10808 10984
imp 10700 10985
all 10986
= 1166 481
imp 10988 76
all 10989
imp 10990 76
= 2156 710
imp 10992 76
all 10993
imp 10994 76
imp 10995 6327
= 718 1333
imp 10997 76
all 10998
imp 10999 76
imp 11000 367
imp 11001 76
imp 10996 11002
imp 11003 76
* 2165 416
s 11005
= 333 11006
imp 11007 76
all 11008
imp 11009 76
* 1 11006
+ 11011 99
= 776 11012
imp 11013 76
all 11014
imp 11015 76
imp 11016 76
imp 11010 11017
imp 11018 76
= 729 1333
imp 11020 76
all 11021
imp 11022 76
imp 11023 396
+ 416 99
= 11025 737
= 199 2183
imp 11027 76
all 11028
imp 11029 76
+ 2188 114
= 17 11031
imp 11032 76
all 11033
imp 11034 76
imp 11035 76
imp 11030 11036
imp 11037 76
imp 11038 76
imp 2180 11039
imp 11040 76
imp 11041 76
imp 415 11042
imp 11043 76
imp 11044 76
all 11045
imp 11046 76
imp 11047 76
all 11048
imp 11049 76
imp 11050 550
imp 11051 76
imp 11052 76
imp 775 11053
imp 11054 76
imp 11055 76
imp 11026 11056
imp 11057 76
imp 11058 76
all 11059
imp 11060 76
imp 11061 76
all 11062
imp 11063 76
imp 11064 76
all 11065
imp 11066 76
imp 11067 76
all 11068
imp 11069 76
imp 10995 11070
imp 11071 76
imp 11024 11072
imp 11073 76
imp 5188 2518
imp 11075 76
imp 11076 76
imp 11074 11077
imp 11078 76
imp 11079 76
imp 11019 11080
imp 11081 76
imp 11082 76
imp 11004 11083
imp 11084 76
imp 11085 76
all 11086
imp 11087 76
imp 11088 76
all 11089
imp 11090 76
imp 11091 76
all 11092
imp 11093 76
imp 11094 76
all 11095
imp 11096 76
imp 5869 2573
imp 11098 76
imp 11099 76
imp 11074 11100
imp 11101 76
imp 11102 76
imp 11019 11103
imp 11104 76
imp 11105 76
imp 11004 11106
imp 11107 76
imp 11108 76
all 11109
imp 11110 76
imp 11111 76
all 11112
imp 11113 76
imp 11114 76
all 11115
imp 11116 76
imp 11117 76
all 11118
imp 11119 76
s 10592
+ 11121 1
= 11122 416
imp 11123 76
all 11124
imp 11125 76
= 3980 747
imp 11127 76
all 11128
imp 11129 76
+ 737 114
= 11131 2027
imp 11130 11132
= 7591 1351
imp 11134 76
all 11135
imp 11136 76
imp 11137 723
imp 11138 76
imp 11133 11139
imp 11140 76
= 7600 1351
imp 11142 76
all 11143
imp 11144 76
imp 11145 367
+ 1708 99
= 11147 1700
= 199 4006
imp 11149 76
all 11150
imp 11151 76
+ 4011 114
= 17 11153
imp 11154 76
all 11155
imp 11156 76
imp 11157 76
imp 11152 11158
imp 11159 76
imp 11160 76
imp 4003 11161
imp 11162 76
imp 11163 76
imp 415 11164
imp 11165 76
imp 11166 76
all 11167
imp 11168 76
imp 11169 76
all 11170
imp 11171 76
imp 11172 816
imp 11173 76
imp 11174 76
imp 7641 11175
imp 11176 76
imp 11177 76
imp 11148 11178
imp 11179 76
imp 11180 76
all 11181
imp 11182 76
imp 11183 76
all 11184
imp 11185 76
imp 11186 76
all 11187
imp 11188 76
imp 11189 76
all 11190
imp 11191 76
imp 11130 11192
imp 11193 76
imp 11146 11194
imp 11195 76
* 2181 1708
s 11197
= 7 11198
imp 11199 76
all 11200
imp 11201 76
* 1 11198
+ 11203 5
= 739 11204
imp 11205 76
all 11206
imp 11207 76
imp 11208 76
imp 11202 11209
imp 11210 76
imp 11211 1024
imp 11212 76
imp 11213 76
imp 7692 11214
imp 11215 76
imp 11216 76
imp 953 11217
imp 11218 76
imp 11219 76
imp 11196 11220
imp 11221 76
imp 11222 76
imp 11141 11223
imp 11224 76
imp 11225 76
all 11226
imp 11227 76
imp 11228 76
all 11229
imp 11230 76
imp 11231 76
all 11232
imp 11233 76
imp 11234 76
all 11235
imp 11236 76
imp 11237 76
all 11238
imp 11239 76
imp 11126 11240
imp 11126 76
imp 11242 161
imp 11243 76
imp 11241 11244
imp 11245 76
imp 11246 649
imp 11247 76
imp 11248 76
imp 296 11249
imp 11250 76
imp 11251 76
all 11252
imp 11253 76
imp 11254 76
all 11255
imp 11256 76
imp 7580 11257
all 11258
imp 11259 76
imp 7576 11260
imp 11261 76
imp 11262 76
imp 332 11263
imp 11264 76
imp 11265 76
all 11266
imp 11267 76
imp 11268 76
all 11269
imp 11270 76
imp 11271 1637
imp 11120 11272
imp 11097 11273
imp 10991 11274
all 11275
all 11276
= 199 896
imp 11278 76
all 11279
imp 11280 76
= 847 416
imp 11282 76
all 11283
imp 11284 76
= 1490 710
imp 11285 11286
= 1683 509
imp 11288 76
all 11289
imp 11290 76
imp 11291 367
imp 11292 76
imp 11287 11293
imp 11294 76
* 1502 776
s 11296
= 333 11297
imp 11298 76
all 11299
imp 11300 76
* 1 11297
+ 11302 99
= 737 11303
imp 11304 76
all 11305
imp 11306 76
imp 11307 76
imp 11301 11308
imp 11309 76
= 1693 509
imp 11311 76
all 11312
imp 11313 76
imp 11314 396
= 852 1351
imp 1736 1562
imp 11317 76
imp 11318 76
imp 11316 11319
imp 11320 76
imp 11321 76
all 11322
imp 11323 76
imp 11324 76
all 11325
imp 11326 76
imp 11327 76
all 11328
imp 11329 76
imp 11330 76
all 11331
imp 11332 76
imp 11285 11333
imp 11334 76
imp 11315 11335
imp 11336 76
* 5 2181
s 11338
+ 11339 1
= 11340 426
imp 11341 76
all 11342
imp 11343 76
+ 431 11338
= 114 11345
imp 11346 76
all 11347
imp 11348 76
imp 11349 76
imp 11344 11350
imp 11351 76
imp 267 11352
imp 513 11353
all 11354
all 11355
imp 11356 533
imp 11357 76
imp 11358 76
imp 415 11359
imp 11360 76
imp 11361 76
all 11362
imp 11363 76
imp 11364 76
all 11365
imp 11366 76
imp 11367 2518
imp 11368 76
imp 11369 76
imp 11337 11370
imp 11371 76
imp 11372 76
imp 11310 11373
imp 11374 76
imp 11375 76
imp 11295 11376
imp 11377 76
imp 11378 76
all 11379
imp 11380 76
imp 11381 76
all 11382
imp 11383 76
imp 11384 76
all 11385
imp 11386 76
imp 11387 76
all 11388
imp 11389 76
imp 6243 2573
imp 11391 76
imp 11392 76
imp 11337 11393
imp 11394 76
imp 11395 76
imp 11310 11396
imp 11397 76
imp 11398 76
imp 11295 11399
imp 11400 76
imp 11401 76
all 11402
imp 11403 76
imp 11404 76
all 11405
imp 11406 76
imp 11407 76
all 11408
imp 11409 76
imp 11410 76
all 11411
imp 11412 76
imp 7942 9653
imp 11414 76
imp 11415 76
imp 953 11416
imp 11417 76
imp 11418 76
imp 9635 11419
imp 11420 76
imp 11421 76
imp 9608 11422
imp 11423 76
imp 11424 76
all 11425
imp 11426 76
imp 11427 76
all 11428
imp 11429 76
imp 11430 76
all 11431
imp 11432 76
imp 11433 76
all 11434
imp 11435 76
imp 11436 76
all 11437
imp 11438 76
imp 9594 11439
imp 11440 9683
imp 11441 76
imp 11442 649
imp 11443 76
imp 11444 76
imp 296 11445
imp 11446 76
imp 11447 76
all 11448
imp 11449 76
imp 11450 76
all 11451
imp 11452 76
imp 7828 11453
all 11454
imp 11455 76
imp 7824 11456
imp 11457 76
imp 11458 76
imp 332 11459
imp 11460 76
imp 11461 76
all 11462
imp 11463 76
imp 11464 76
all 11465
imp 11466 76
imp 11467 1637
imp 11413 11468
imp 11390 11469
imp 11281 11470
all 11471
all 11472
all 11473
spec 11474 681 3879
spec 11277 114 11475
spec 10987 17 11476
spec 10696 1 11477
spec 79 682 3879
mp 10554 11478 11479
mp 10550 11480 3879
mp 10525 11481 3879
mp 7531 11482 3879
mp 10262 10460 11483
intro 11484
= 6033 1889
imp 11486 76
all 11487
imp 11488 76
+ 1894 357
= 17 11490
imp 11491 76
all 11492
imp 11493 76
imp 11494 76
imp 11489 11495
imp 11496 76
imp 1906 6486
all 11498
imp 11499 76
imp 11497 11500
imp 11501 76
imp 11502 76
imp 332 11503
imp 11504 76
imp 11505 76
all 11506
imp 11507 76
imp 11508 76
all 11509
imp 11510 76
+ 1502 1
= 11512 1889
imp 11513 76
all 11514
imp 11515 76
+ 1894 509
= 17 11517
imp 11518 76
all 11519
imp 11520 76
imp 11521 76
imp 11516 11522
imp 11523 76
* 5 4813
s 11525
+ 11526 1
= 11527 426
imp 11528 76
all 11529
imp 11530 76
+ 431 11525
= 114 11532
imp 11533 76
all 11534
imp 11535 76
imp 11536 76
imp 11531 11537
imp 11538 76
imp 267 11539
imp 513 11540
all 11541
all 11542
imp 11543 533
imp 11544 76
imp 11545 76
imp 415 11546
imp 11547 76
imp 11548 76
all 11549
imp 11550 76
imp 11551 76
all 11552
imp 11553 76
imp 11554 607
imp 11555 76
imp 11556 76
imp 6438 11557
imp 11558 76
imp 11559 76
imp 5618 11560
imp 11561 76
imp 11562 76
imp 6411 11563
imp 11564 76
imp 11565 76
all 11566
imp 11567 76
imp 11568 76
all 11569
imp 11570 76
imp 11571 76
all 11572
imp 11573 76
imp 11574 76
all 11575
imp 11576 76
imp 11577 649
imp 11578 76
imp 11579 76
imp 296 11580
imp 11581 76
imp 11582 76
all 11583
imp 11584 76
imp 11585 76
all 11586
imp 11587 76
imp 1906 11588
all 11589
imp 11590 76
imp 11524 11591
imp 11592 76
imp 11593 76
imp 332 11594
imp 11595 76
imp 11596 76
all 11597
imp 11598 76
imp 11599 76
all 11600
imp 11601 76
+ 682 1
= 11603 483
imp 11604 76
all 11605
imp 11606 76
+ 488 681
= 17 11608
imp 11609 76
all 11610
imp 11611 76
imp 11612 76
imp 11607 11613
imp 11614 76
* 5 748
s 11616
+ 11617 1
= 11618 426
imp 11619 76
all 11620
imp 11621 76
+ 431 11616
= 114 11623
imp 11624 76
all 11625
imp 11626 76
imp 11627 76
imp 11622 11628
imp 11629 76
imp 267 11630
imp 513 11631
all 11632
all 11633
imp 11634 533
imp 11635 76
imp 11636 76
imp 415 11637
imp 11638 76
imp 11639 76
all 11640
imp 11641 76
imp 11642 76
all 11643
imp 11644 76
imp 11645 607
imp 11646 76
imp 11647 76
imp 6692 11648
imp 11649 76
imp 11650 76
imp 6665 11651
imp 11652 76
imp 11653 76
imp 6650 11654
imp 11655 76
imp 11656 76
all 11657
imp 11658 76
imp 11659 76
all 11660
imp 11661 76
imp 11662 76
all 11663
imp 11664 76
imp 11665 76
all 11666
imp 11667 76
imp 11668 649
imp 11669 76
imp 11670 76
imp 296 11671
imp 11672 76
imp 11673 76
all 11674
imp 11675 76
imp 11676 76
all 11677
imp 11678 76
imp 2724 11679
all 11680
imp 11681 76
imp 11615 11682
imp 11683 76
imp 11684 76
imp 332 11685
imp 11686 76
imp 11687 76
all 11688
imp 11689 76
imp 11690 76
all 11691
imp 11692 76
= 7544 483
imp 11694 76
all 11695
imp 11696 76
+ 488 350
= 17 11698
imp 11699 76
all 11700
imp 11701 76
imp 11702 76
imp 11697 11703
imp 11704 76
imp 513 2006
all 11706
all 11707
imp 11708 533
imp 11709 76
imp 11710 76
imp 415 11711
imp 11712 76
imp 11713 76
all 11714
imp 11715 76
imp 11716 76
all 11717
imp 11718 76
imp 11719 607
imp 11720 76
imp 11721 76
imp 6692 11722
imp 11723 76
imp 11724 76
imp 6665 11725
imp 11726 76
imp 11727 76
imp 6650 11728
imp 11729 76
imp 11730 76
all 11731
imp 11732 76
imp 11733 76
all 11734
imp 11735 76
imp 11736 76
all 11737
imp 11738 76
imp 11739 76
all 11740
imp 11741 76
imp 11742 649
imp 11743 76
imp 11744 76
imp 296 11745
imp 11746 76
imp 11747 76
all 11748
imp 11749 76
imp 11750 76
all 11751
imp 11752 76
imp 2724 11753
all 11754
imp 11755 76
imp 11705 11756
imp 11757 76
imp 11758 76
imp 332 11759
imp 11760 76
imp 11761 76
all 11762
imp 11763 76
imp 11764 76
all 11765
imp 11766 76
imp 2720 8260
imp 11768 76
imp 11769 76
imp 332 11770
imp 11771 76
imp 11772 76
all 11773
imp 11774 76
imp 11775 76
all 11776
imp 11777 76
= 357 115
imp 11778 11779
imp 11767 11780
imp 11693 11781
= 1518 898
imp 11783 76
all 11784
imp 11785 76
+ 903 398
= 17 11787
imp 11788 76
all 11789
imp 11790 76
imp 11791 76
imp 11786 11792
imp 11793 76
= 351 1351
imp 11795 76
all 11796
imp 11797 76
= 358 737
imp 11798 11799
= 3980 350
imp 11801 76
all 11802
imp 11803 76
imp 11804 367
imp 11805 76
imp 11800 11806
imp 11807 76
= 3989 350
imp 11809 76
all 11810
imp 11811 76
imp 11812 396
= 399 1708
imp 4031 553
imp 11815 76
imp 11816 76
imp 11814 11817
imp 11818 76
imp 11819 76
all 11820
imp 11821 76
imp 11822 76
all 11823
imp 11824 76
imp 11825 76
all 11826
imp 11827 76
imp 11828 76
all 11829
imp 11830 76
imp 11798 11831
imp 11832 76
imp 11813 11833
imp 11834 76
* 5 1709
s 11836
+ 11837 1
= 11838 426
imp 11839 76
all 11840
imp 11841 76
+ 431 11836
= 114 11843
imp 11844 76
all 11845
imp 11846 76
imp 11847 76
imp 11842 11848
imp 11849 76
imp 267 11850
imp 513 11851
all 11852
all 11853
imp 11854 533
imp 11855 76
imp 11856 76
imp 415 11857
imp 11858 76
imp 11859 76
all 11860
imp 11861 76
imp 11862 76
all 11863
imp 11864 76
imp 11865 607
imp 11866 76
imp 11867 76
imp 11835 11868
imp 11869 76
imp 11870 76
imp 6884 11871
imp 11872 76
imp 11873 76
imp 11808 11874
imp 11875 76
imp 11876 76
all 11877
imp 11878 76
imp 11879 76
all 11880
imp 11881 76
imp 11882 76
all 11883
imp 11884 76
imp 11885 76
all 11886
imp 11887 76
imp 11888 649
imp 11889 76
imp 11890 76
imp 296 11891
imp 11892 76
imp 11893 76
all 11894
imp 11895 76
imp 11896 76
all 11897
imp 11898 76
imp 7380 11899
all 11900
imp 11901 76
imp 11794 11902
imp 11903 76
imp 11904 76
imp 332 11905
imp 11906 76
imp 11907 76
all 11908
imp 11909 76
imp 11910 76
all 11911
imp 11912 76
imp 513 8382
all 11914
all 11915
imp 11916 533
imp 11917 76
imp 11918 76
imp 415 11919
imp 11920 76
imp 11921 76
all 11922
imp 11923 76
imp 11924 76
all 11925
imp 11926 76
imp 11927 607
imp 11928 76
imp 11929 76
imp 11835 11930
imp 11931 76
imp 11932 76
imp 6884 11933
imp 11934 76
imp 11935 76
imp 11808 11936
imp 11937 76
imp 11938 76
all 11939
imp 11940 76
imp 11941 76
all 11942
imp 11943 76
imp 11944 76
all 11945
imp 11946 76
imp 11947 76
all 11948
imp 11949 76
imp 11950 649
imp 11951 76
imp 11952 76
imp 296 11953
imp 11954 76
imp 11955 76
all 11956
imp 11957 76
imp 11958 76
all 11959
imp 11960 76
imp 7380 11961
all 11962
imp 11963 76
imp 911 11964
imp 11965 76
imp 11966 76
imp 332 11967
imp 11968 76
imp 11969 76
all 11970
imp 11971 76
imp 11972 76
all 11973
imp 11974 76
imp 7380 8712
all 11976
imp 11977 76
imp 7376 11978
imp 11979 76
imp 11980 76
imp 332 11981
imp 11982 76
imp 11983 76
all 11984
imp 11985 76
imp 11986 76
all 11987
imp 11988 76
= 350 8
imp 11989 11990
imp 11975 11991
imp 11913 11992
all 11993
= 444 8273
imp 11995 76
all 11996
imp 11997 76
+ 8278 200
= 17 11999
imp 12000 76
all 12001
imp 12002 76
imp 12003 76
imp 11998 12004
imp 12005 76
= 351 2027
imp 12007 76
all 12008
imp 12009 76
= 358 1351
imp 12010 12011
= 8753 350
imp 12013 76
all 12014
imp 12015 76
imp 12016 367
imp 12017 76
imp 12012 12018
imp 12019 76
* 372 747
s 12021
= 333 12022
imp 12023 76
all 12024
imp 12025 76
* 1 12022
+ 12027 99
= 1708 12028
imp 12029 76
all 12030
imp 12031 76
imp 12032 76
imp 12026 12033
imp 12034 76
= 8762 350
imp 12036 76
all 12037
imp 12038 76
imp 12039 396
= 399 739
imp 8803 553
imp 12042 76
imp 12043 76
imp 12041 12044
imp 12045 76
imp 12046 76
all 12047
imp 12048 76
imp 12049 76
all 12050
imp 12051 76
imp 12052 76
all 12053
imp 12054 76
imp 12055 76
all 12056
imp 12057 76
imp 12010 12058
imp 12059 76
imp 12040 12060
imp 12061 76
* 5 2759
s 12063
+ 12064 1
= 12065 426
imp 12066 76
all 12067
imp 12068 76
+ 431 12063
= 114 12070
imp 12071 76
all 12072
imp 12073 76
imp 12074 76
imp 12069 12075
imp 12076 76
imp 267 12077
imp 513 12078
all 12079
all 12080
imp 12081 533
imp 12082 76
imp 12083 76
imp 415 12084
imp 12085 76
imp 12086 76
all 12087
imp 12088 76
imp 12089 76
all 12090
imp 12091 76
imp 12092 607
imp 12093 76
imp 12094 76
imp 12062 12095
imp 12096 76
imp 12097 76
imp 12035 12098
imp 12099 76
imp 12100 76
imp 12020 12101
imp 12102 76
imp 12103 76
all 12104
imp 12105 76
imp 12106 76
all 12107
imp 12108 76
imp 12109 76
all 12110
imp 12111 76
imp 12112 76
all 12113
imp 12114 76
imp 12115 649
imp 12116 76
imp 12117 76
imp 296 12118
imp 12119 76
imp 12120 76
all 12121
imp 12122 76
imp 12123 76
all 12124
imp 12125 76
imp 8290 12126
all 12127
imp 12128 76
imp 12006 12129
imp 12130 76
imp 12131 76
imp 332 12132
imp 12133 76
imp 12134 76
all 12135
imp 12136 76
imp 12137 76
all 12138
imp 12139 76
= 199 8273
imp 12141 76
all 12142
imp 12143 76
+ 8278 114
= 17 12145
imp 12146 76
all 12147
imp 12148 76
imp 12149 76
imp 12144 12150
imp 12151 76
imp 513 8840
all 12153
all 12154
imp 12155 533
imp 12156 76
imp 12157 76
imp 415 12158
imp 12159 76
imp 12160 76
all 12161
imp 12162 76
imp 12163 76
all 12164
imp 12165 76
imp 12166 607
imp 12167 76
imp 12168 76
imp 12062 12169
imp 12170 76
imp 12171 76
imp 12035 12172
imp 12173 76
imp 12174 76
imp 12020 12175
imp 12176 76
imp 12177 76
all 12178
imp 12179 76
imp 12180 76
all 12181
imp 12182 76
imp 12183 76
all 12184
imp 12185 76
imp 12186 76
all 12187
imp 12188 76
imp 12189 649
imp 12190 76
imp 12191 76
imp 296 12192
imp 12193 76
imp 12194 76
all 12195
imp 12196 76
imp 12197 76
all 12198
imp 12199 76
imp 8290 12200
all 12201
imp 12202 76
imp 12152 12203
imp 12204 76
imp 12205 76
imp 332 12206
imp 12207 76
imp 12208 76
all 12209
imp 12210 76
imp 12211 76
all 12212
imp 12213 76
= 333 3178
imp 12215 76
all 12216
imp 12217 76
+ 3183 99
= 17 12219
imp 12220 76
all 12221
imp 12222 76
imp 12223 76
imp 12218 12224
imp 12225 76
= 7 1351
imp 12227 76
all 12228
imp 12229 76
imp 12230 9155
all 12231
imp 12232 76
imp 12226 12233
imp 12234 76
imp 12235 76
imp 332 12236
imp 12237 76
imp 12238 76
all 12239
imp 12240 76
imp 12241 76
all 12242
imp 12243 76
imp 12244 649
imp 12245 76
imp 12246 76
imp 296 12247
imp 12248 76
imp 12249 76
all 12250
imp 12251 76
imp 12252 76
all 12253
imp 12254 76
imp 8290 12255
all 12256
imp 12257 76
imp 8286 12258
imp 12259 76
imp 12260 76
imp 332 12261
imp 12262 76
imp 12263 76
all 12264
imp 12265 76
imp 12266 76
all 12267
imp 12268 76
imp 12269 1637
imp 12214 12270
imp 12140 12271
all 12272
all 12273
= 199 380
imp 12275 76
all 12276
imp 12277 76
imp 12278 11470
all 12279
all 12280
all 12281
all 12282
= 444 1343
imp 12284 76
all 12285
imp 12286 76
+ 681 1
= 12288 776
imp 12289 76
all 12290
imp 12291 76
= 702 416
imp 12292 12293
= 2735 681
imp 12295 76
all 12296
imp 12297 76
imp 12298 367
imp 12299 76
imp 12294 12300
imp 12301 76
* 682 737
s 12303
= 333 12304
imp 12305 76
all 12306
imp 12307 76
* 1 12304
+ 12309 99
= 1351 12310
imp 12311 76
all 12312
imp 12313 76
imp 12314 76
imp 12308 12315
imp 12316 76
= 2744 681
imp 12318 76
all 12319
imp 12320 76
imp 12321 396
= 6296 2027
= 147 1333
imp 12324 76
all 12325
imp 12326 76
imp 12327 440
all 12328
all 12329
imp 12152 76
imp 12330 12331
imp 12332 76
imp 12333 76
imp 415 12334
imp 12335 76
imp 12336 76
all 12337
imp 12338 76
imp 12339 76
all 12340
imp 12341 76
imp 12342 550
imp 12343 76
imp 12344 76
imp 2786 12345
imp 12346 76
imp 12347 76
imp 12323 12348
imp 12349 76
imp 12350 76
all 12351
imp 12352 76
imp 12353 76
all 12354
imp 12355 76
imp 12356 76
all 12357
imp 12358 76
imp 12359 76
all 12360
imp 12361 76
imp 12292 12362
imp 12363 76
imp 12322 12364
imp 12365 76
imp 11554 10668
imp 12367 76
imp 12368 76
imp 12366 12369
imp 12370 76
imp 12371 76
imp 12317 12372
imp 12373 76
imp 12374 76
imp 12302 12375
imp 12376 76
imp 12377 76
all 12378
imp 12379 76
imp 12380 76
all 12381
imp 12382 76
imp 12383 76
all 12384
imp 12385 76
imp 12386 76
all 12387
imp 12388 76
imp 6452 2518
imp 12390 76
imp 12391 76
imp 12366 12392
imp 12393 76
imp 12394 76
imp 12317 12395
imp 12396 76
imp 12397 76
imp 12302 12398
imp 12399 76
imp 12400 76
all 12401
imp 12402 76
imp 12403 76
all 12404
imp 12405 76
imp 12406 76
all 12407
imp 12408 76
imp 12409 76
all 12410
imp 12411 76
s 399
+ 12413 1
= 12414 737
imp 12415 76
all 12416
imp 12417 76
= 1318 739
imp 12419 76
all 12420
imp 12421 76
+ 380 114
= 12423 1708
imp 12422 12424
= 7161 400
imp 12426 76
all 12427
imp 12428 76
imp 12429 723
imp 12430 76
imp 12425 12431
imp 12432 76
= 7170 400
imp 12434 76
all 12435
imp 12436 76
imp 12437 367
= 10592 1934
imp 10617 816
imp 12440 76
imp 12441 76
imp 7213 12442
imp 12443 76
imp 12444 76
imp 12439 12445
imp 12446 76
imp 12447 76
all 12448
imp 12449 76
imp 12450 76
all 12451
imp 12452 76
imp 12453 76
all 12454
imp 12455 76
imp 12456 76
all 12457
imp 12458 76
imp 12422 12459
imp 12460 76
imp 12438 12461
imp 12462 76
* 1343 1700
s 12464
= 7 12465
imp 12466 76
all 12467
imp 12468 76
* 1 12465
+ 12470 5
= 2751 12471
imp 12472 76
all 12473
imp 12474 76
imp 12475 76
imp 12469 12476
imp 12477 76
imp 12478 1024
imp 12479 76
imp 12480 76
imp 7264 12481
imp 12482 76
imp 12483 76
imp 953 12484
imp 12485 76
imp 12486 76
imp 12463 12487
imp 12488 76
imp 12489 76
imp 12433 12490
imp 12491 76
imp 12492 76
all 12493
imp 12494 76
imp 12495 76
all 12496
imp 12497 76
imp 12498 76
all 12499
imp 12500 76
imp 12501 76
all 12502
imp 12503 76
imp 12504 76
all 12505
imp 12506 76
imp 12418 12507
imp 12418 76
imp 12509 161
imp 12510 76
imp 12508 12511
imp 12512 76
imp 12513 649
imp 12514 76
imp 12515 76
imp 296 12516
imp 12517 76
imp 12518 76
all 12519
imp 12520 76
imp 12521 76
all 12522
imp 12523 76
imp 7150 12524
all 12525
imp 12526 76
imp 7146 12527
imp 12528 76
imp 12529 76
imp 332 12530
imp 12531 76
imp 12532 76
all 12533
imp 12534 76
imp 12535 76
all 12536
imp 12537 76
= 99 25
imp 12538 12539
imp 12412 12540
imp 12389 12541
imp 12287 12542
= 6033 1532
imp 12544 76
all 12545
imp 12546 76
= 1493 737
imp 12548 76
all 12549
imp 12550 76
= 2141 776
imp 12551 12552
= 1917 398
imp 12554 76
all 12555
imp 12556 76
imp 12557 367
imp 12558 76
imp 12553 12559
imp 12560 76
* 977 1351
s 12562
= 333 12563
imp 12564 76
all 12565
imp 12566 76
* 1 12563
+ 12568 99
= 2027 12569
imp 12570 76
all 12571
imp 12572 76
imp 12573 76
imp 12567 12574
imp 12575 76
= 1927 398
imp 12577 76
all 12578
imp 12579 76
imp 12580 396
= 4544 747
imp 1969 4572
imp 12583 76
imp 12584 76
imp 12582 12585
imp 12586 76
imp 12587 76
all 12588
imp 12589 76
imp 12590 76
all 12591
imp 12592 76
imp 12593 76
all 12594
imp 12595 76
imp 12596 76
all 12597
imp 12598 76
imp 12551 12599
imp 12600 76
imp 12581 12601
imp 12602 76
imp 11645 10527
imp 12604 76
imp 12605 76
imp 12603 12606
imp 12607 76
imp 12608 76
imp 12576 12609
imp 12610 76
imp 12611 76
imp 12561 12612
imp 12613 76
imp 12614 76
all 12615
imp 12616 76
imp 12617 76
all 12618
imp 12619 76
imp 12620 76
all 12621
imp 12622 76
imp 12623 76
all 12624
imp 12625 76
imp 11719 2573
imp 12627 76
imp 12628 76
imp 12603 12629
imp 12630 76
imp 12631 76
imp 12576 12632
imp 12633 76
imp 12634 76
imp 12561 12635
imp 12636 76
imp 12637 76
all 12638
imp 12639 76
imp 12640 76
all 12641
imp 12642 76
imp 12643 76
all 12644
imp 12645 76
imp 12646 76
all 12647
imp 12648 76
s 852
+ 12650 1
= 12651 1351
imp 12652 76
all 12653
imp 12654 76
= 3154 1700
imp 12656 76
all 12657
imp 12658 76
+ 400 114
= 12660 739
imp 12659 12661
= 8069 735
imp 12663 76
all 12664
imp 12665 76
imp 12666 723
imp 12667 76
imp 12662 12668
imp 12669 76
= 8078 735
imp 12671 76
all 12672
imp 12673 76
imp 12674 367
= 10734 3996
imp 10759 816
imp 12677 76
imp 12678 76
imp 8120 12679
imp 12680 76
imp 12681 76
imp 12676 12682
imp 12683 76
imp 12684 76
all 12685
imp 12686 76
imp 12687 76
all 12688
imp 12689 76
imp 12690 76
all 12691
imp 12692 76
imp 12693 76
all 12694
imp 12695 76
imp 12659 12696
imp 12697 76
imp 12675 12698
imp 12699 76
* 1532 2751
s 12701
= 7 12702
imp 12703 76
all 12704
imp 12705 76
* 1 12702
+ 12707 5
= 1934 12708
imp 12709 76
all 12710
imp 12711 76
imp 12712 76
imp 12706 12713
imp 12714 76
imp 12715 1024
imp 12716 76
imp 12717 76
imp 8171 12718
imp 12719 76
imp 12720 76
imp 953 12721
imp 12722 76
imp 12723 76
imp 12700 12724
imp 12725 76
imp 12726 76
imp 12670 12727
imp 12728 76
imp 12729 76
all 12730
imp 12731 76
imp 12732 76
all 12733
imp 12734 76
imp 12735 76
all 12736
imp 12737 76
imp 12738 76
all 12739
imp 12740 76
imp 12741 76
all 12742
imp 12743 76
imp 12655 12744
imp 12655 76
imp 12746 161
imp 12747 76
imp 12745 12748
imp 12749 76
imp 12750 649
imp 12751 76
imp 12752 76
imp 296 12753
imp 12754 76
imp 12755 76
all 12756
imp 12757 76
imp 12758 76
all 12759
imp 12760 76
imp 8058 12761
all 12762
imp 12763 76
imp 8054 12764
imp 12765 76
imp 12766 76
imp 332 12767
imp 12768 76
imp 12769 76
all 12770
imp 12771 76
imp 12772 76
all 12773
imp 12774 76
imp 12775 4647
imp 12649 12776
imp 12626 12777
imp 12547 12778
all 12779
= 7544 2165
imp 12781 76
all 12782
imp 12783 76
= 2401 1351
imp 12785 76
all 12786
imp 12787 76
imp 12788 5137
= 3980 359
imp 12790 76
all 12791
imp 12792 76
imp 12793 367
imp 12794 76
imp 12789 12795
imp 12796 76
* 861 2027
s 12798
= 333 12799
imp 12800 76
all 12801
imp 12802 76
* 1 12799
+ 12804 99
= 747 12805
imp 12806 76
all 12807
imp 12808 76
imp 12809 76
imp 12803 12810
imp 12811 76
= 3989 359
imp 12813 76
all 12814
imp 12815 76
imp 12816 396
= 4974 1708
imp 4031 5002
imp 12819 76
imp 12820 76
imp 12818 12821
imp 12822 76
imp 12823 76
all 12824
imp 12825 76
imp 12826 76
all 12827
imp 12828 76
imp 12829 76
all 12830
imp 12831 76
imp 12832 76
all 12833
imp 12834 76
imp 12788 12835
imp 12836 76
imp 12817 12837
imp 12838 76
imp 11865 2518
imp 12840 76
imp 12841 76
imp 12839 12842
imp 12843 76
imp 12844 76
imp 12812 12845
imp 12846 76
imp 12847 76
imp 12797 12848
imp 12849 76
imp 12850 76
all 12851
imp 12852 76
imp 12853 76
all 12854
imp 12855 76
imp 12856 76
all 12857
imp 12858 76
imp 12859 76
all 12860
imp 12861 76
imp 11927 2573
imp 12863 76
imp 12864 76
imp 12839 12865
imp 12866 76
imp 12867 76
imp 12812 12868
imp 12869 76
imp 12870 76
imp 12797 12871
imp 12872 76
imp 12873 76
all 12874
imp 12875 76
imp 12876 76
all 12877
imp 12878 76
imp 12879 76
all 12880
imp 12881 76
imp 12882 76
all 12883
imp 12884 76
s 6296
+ 12886 1
= 12887 2027
imp 12888 76
all 12889
imp 12890 76
= 2156 2751
imp 12892 76
all 12893
imp 12894 76
+ 735 114
= 12896 1700
imp 12895 12897
= 8524 1333
imp 12899 76
all 12900
imp 12901 76
imp 12902 723
imp 12903 76
imp 12898 12904
imp 12905 76
= 8533 1333
imp 12907 76
all 12908
imp 12909 76
imp 12910 367
= 11025 7863
imp 11050 816
imp 12913 76
imp 12914 76
imp 8575 12915
imp 12916 76
imp 12917 76
imp 12912 12918
imp 12919 76
imp 12920 76
all 12921
imp 12922 76
imp 12923 76
all 12924
imp 12925 76
imp 12926 76
all 12927
imp 12928 76
imp 12929 76
all 12930
imp 12931 76
imp 12895 12932
imp 12933 76
imp 12911 12934
imp 12935 76
* 2165 1934
s 12937
= 7 12938
imp 12939 76
all 12940
imp 12941 76
* 1 12938
+ 12943 5
= 3996 12944
imp 12945 76
all 12946
imp 12947 76
imp 12948 76
imp 12942 12949
imp 12950 76
imp 12951 1024
imp 12952 76
imp 12953 76
imp 8626 12954
imp 12955 76
imp 12956 76
imp 953 12957
imp 12958 76
imp 12959 76
imp 12936 12960
imp 12961 76
imp 12962 76
imp 12906 12963
imp 12964 76
imp 12965 76
all 12966
imp 12967 76
imp 12968 76
all 12969
imp 12970 76
imp 12971 76
all 12972
imp 12973 76
imp 12974 76
all 12975
imp 12976 76
imp 12977 76
all 12978
imp 12979 76
imp 12891 12980
imp 12891 76
imp 12982 161
imp 12983 76
imp 12981 12984
imp 12985 76
imp 12986 649
imp 12987 76
imp 12988 76
imp 296 12989
imp 12990 76
imp 12991 76
all 12992
imp 12993 76
imp 12994 76
all 12995
imp 12996 76
imp 8513 12997
all 12998
imp 12999 76
imp 8509 13000
imp 13001 76
imp 13002 76
imp 332 13003
imp 13004 76
imp 13005 76
all 13006
imp 13007 76
imp 13008 76
all 13009
imp 13010 76
imp 13011 1637
imp 12885 13012
imp 12862 13013
imp 12784 13014
all 13015
all 13016
= 199 446
imp 13018 76
all 13019
imp 13020 76
= 847 2027
imp 13022 76
all 13023
imp 13024 76
= 1490 1351
imp 13025 13026
= 8753 509
imp 13028 76
all 13029
imp 13030 76
imp 13031 367
imp 13032 76
imp 13027 13033
imp 13034 76
* 1502 747
s 13036
= 333 13037
imp 13038 76
all 13039
imp 13040 76
* 1 13037
+ 13042 99
= 1708 13043
imp 13044 76
all 13045
imp 13046 76
imp 13047 76
imp 13041 13048
imp 13049 76
= 8762 509
imp 13051 76
all 13052
imp 13053 76
imp 13054 396
= 852 739
imp 8803 1562
imp 13057 76
imp 13058 76
imp 13056 13059
imp 13060 76
imp 13061 76
all 13062
imp 13063 76
imp 13064 76
all 13065
imp 13066 76
imp 13067 76
all 13068
imp 13069 76
imp 13070 76
all 13071
imp 13072 76
imp 13025 13073
imp 13074 76
imp 13055 13075
imp 13076 76
imp 12092 2518
imp 13078 76
imp 13079 76
imp 13077 13080
imp 13081 76
imp 13082 76
imp 13050 13083
imp 13084 76
imp 13085 76
imp 13035 13086
imp 13087 76
imp 13088 76
all 13089
imp 13090 76
imp 13091 76
all 13092
imp 13093 76
imp 13094 76
all 13095
imp 13096 76
imp 13097 76
all 13098
imp 13099 76
imp 12166 2573
imp 13101 76
imp 13102 76
imp 13077 13103
imp 13104 76
imp 13105 76
imp 13050 13106
imp 13107 76
imp 13108 76
imp 13035 13109
imp 13110 76
imp 13111 76
all 13112
imp 13113 76
imp 13114 76
all 13115
imp 13116 76
imp 13117 76
all 13118
imp 13119 76
imp 13120 76
all 13121
imp 13122 76
= 2143 747
imp 13124 76
all 13125
imp 13126 76
= 2148 1934
imp 13128 76
all 13129
imp 13130 76
= 2153 2751
imp 13131 13132
= 8992 380
imp 13134 76
all 13135
imp 13136 76
imp 13137 723
imp 13138 76
imp 13133 13139
imp 13140 76
= 9001 380
imp 13142 76
all 13143
imp 13144 76
imp 13145 367
= 2172 7185
imp 9043 2245
imp 13148 76
imp 13149 76
imp 13147 13150
imp 13151 76
imp 13152 76
all 13153
imp 13154 76
imp 13155 76
all 13156
imp 13157 76
imp 13158 76
all 13159
imp 13160 76
imp 13161 76
all 13162
imp 13163 76
imp 13131 13164
imp 13165 76
imp 13146 13166
imp 13167 76
* 896 3996
s 13169
= 7 13170
imp 13171 76
all 13172
imp 13173 76
* 1 13170
+ 13175 5
= 7863 13176
imp 13177 76
all 13178
imp 13179 76
imp 13180 76
imp 13174 13181
imp 13182 76
imp 13183 1024
imp 13184 76
imp 13185 76
imp 9094 13186
imp 13187 76
imp 13188 76
imp 953 13189
imp 13190 76
imp 13191 76
imp 13168 13192
imp 13193 76
imp 13194 76
imp 13141 13195
imp 13196 76
imp 13197 76
all 13198
imp 13199 76
imp 13200 76
all 13201
imp 13202 76
imp 13203 76
all 13204
imp 13205 76
imp 13206 76
all 13207
imp 13208 76
imp 13209 76
all 13210
imp 13211 76
imp 13127 13212
imp 13127 76
imp 13214 161
imp 13215 76
imp 13213 13216
imp 13217 76
imp 13218 649
imp 13219 76
imp 13220 76
imp 296 13221
imp 13222 76
imp 13223 76
all 13224
imp 13225 76
imp 13226 76
all 13227
imp 13228 76
imp 12230 13229
all 13230
imp 13231 76
imp 12226 13232
imp 13233 76
imp 13234 76
imp 332 13235
imp 13236 76
imp 13237 76
all 13238
imp 13239 76
imp 13240 76
all 13241
imp 13242 76
imp 13243 1637
imp 13123 13244
imp 13100 13245
imp 13021 13246
all 13247
all 13248
all 13249
spec 13250 99 3879
spec 13017 17 13251
spec 12780 5 13252
spec 12543 1 13253
= 2148 896
imp 13255 76
all 13256
imp 13257 76
= 444 400
imp 13259 76
all 13260
imp 13261 76
= 1318 5
imp 13263 76
all 13264
imp 13265 76
= 444 5
imp 13267 76
all 13268
imp 13269 76
imp 13266 13270
imp 13262 13271
= 6033 17
imp 13273 76
all 13274
imp 13275 76
= 6033 5
imp 13277 76
all 13278
imp 13279 76
imp 95 13280
imp 13276 13281
all 13282
spec 112 221 3879
spec 13283 373 13284
spec 13272 481 13285
mp 12278 13286 3879
spec 89 373 3879
mp 13258 13287 13288
mp 11281 13254 13289
mp 11390 13290 3879
mp 11413 13291 3879
mp 11467 13292 3879
intro 13293
intro 13294
intro 13295
intro 13296
gen 13297
gen 13298
gen 13299
gen 13300
mp 12283 3879 13301
spec 12274 200 13302
spec 11994 99 13303
spec 11782 5 13304
mp 11602 13305 3879
mp 11511 13306 3879
mp 7364 13307 3879
mp 10261 11485 13308
intro 13309
mp 7532 3879 3879
intro 13311
intro 13312
mp 7534 3879 13313
intro 13314
dne 13315
mp 7532 13310 13316
intro 13317
mp 7531 3879 3879
intro 13319
intro 13320
mp 7534 3879 13321
intro 13322
dne 13323
mp 7531 13318 13324
intro 13325
mp 7535 3879 3879
intro 13327
intro 13328
mp 7537 3879 13329
intro 13330
dne 13331
mp 7535 13326 13332
intro 13333
mp 7364 3879 3879
intro 13335
intro 13336
mp 7537 3879 13337
intro 13338
dne 13339
mp 7364 13334 13340
intro 13341
mp 7538 13342 3879
mp 10260 3879 13343
intro 13344
gen 13345
mp 7540 3879 13346
intro 13347
dne 13348
mp 10258 3879 13349
intro 13350
gen 13351
mp 7543 10256 13352
intro 13353
dne 13354
intro 13355
mp 6021 3879 3879
intro 13357
intro 13358
mp 6023 3879 13359
intro 13360
dne 13361
mp 6021 13356 13362
intro 13363
mp 6020 3879 3879
intro 13365
intro 13366
mp 6023 3879 13367
intro 13368
dne 13369
mp 6020 13364 13370
intro 13371
mp 6024 3879 3879
intro 13373
intro 13374
mp 6026 3879 13375
intro 13376
dne 13377
mp 6024 13372 13378
intro 13379
mp 5917 3879 3879
intro 13381
intro 13382
mp 6026 3879 13383
intro 13384
dne 13385
mp 5917 13380 13386
intro 13387
mp 6027 13388 3879
mp 7122 3879 13389
intro 13390
gen 13391
mp 6029 3879 13392
intro 13393
dne 13394
mp 7120 3879 13395
intro 13396
gen 13397
mp 6032 7118 13398
intro 13399
dne 13400
intro 13401
mp 4647 3879 3879
intro 13403
intro 13404
mp 4649 3879 13405
intro 13406
dne 13407
mp 4647 13402 13408
intro 13409
mp 4646 3879 3879
intro 13411
intro 13412
mp 4649 3879 13413
intro 13414
dne 13415
mp 4646 13410 13416
intro 13417
mp 4650 3879 3879
intro 13419
intro 13420
mp 4652 3879 13421
intro 13422
dne 13423
mp 4650 13418 13424
intro 13425
mp 4509 3879 3879
intro 13427
intro 13428
mp 4652 3879 13429
intro 13430
dne 13431
mp 4509 13426 13432
intro 13433
mp 4653 13434 3879
mp 5855 3879 13435
intro 13436
gen 13437
mp 4655 3879 13438
intro 13439
dne 13440
mp 5853 3879 13441
intro 13442
gen 13443
mp 4658 5852 13444
intro 13445
dne 13446
intro 13447
intro 13448
intro 13449
gen 13450
gen 13451
gen 13452
intro 13453
intro 13454
gen 13455
mp 3044 4378 13456
gen 13457
gen 13458
gen 13459
gen 13460
intro 13461
= 199 2123
imp 13463 76
all 13464
imp 13465 76
+ 2128 114
= 17 13467
imp 13468 76
all 13469
imp 13470 76
imp 13471 76
imp 13466 13472
imp 13473 76
imp 8396 4070
imp 13475 76
imp 13476 76
imp 953 13477
imp 13478 76
imp 13479 76
imp 4052 13480
imp 13481 76
imp 13482 76
imp 3988 13483
imp 13484 76
imp 13485 76
all 13486
imp 13487 76
imp 13488 76
all 13489
imp 13490 76
imp 13491 76
all 13492
imp 13493 76
imp 13494 76
all 13495
imp 13496 76
imp 13497 76
all 13498
imp 13499 76
imp 3973 13500
imp 13501 4100
imp 13502 76
imp 13503 649
imp 13504 76
imp 13505 76
imp 296 13506
imp 13507 76
imp 13508 76
all 13509
imp 13510 76
imp 13511 76
all 13512
imp 13513 76
imp 2724 13514
all 13515
imp 13516 76
imp 2720 13517
imp 13518 76
imp 13519 76
imp 332 13520
imp 13521 76
imp 13522 76
all 13523
imp 13524 76
imp 13525 76
all 13526
imp 13527 76
imp 13528 649
imp 13529 76
imp 13530 76
imp 296 13531
imp 13532 76
imp 13533 76
all 13534
imp 13535 76
imp 13536 76
all 13537
imp 13538 76
imp 2140 13539
all 13540
imp 13541 76
imp 13474 13542
imp 13543 76
imp 13544 76
imp 332 13545
imp 13546 76
imp 13547 76
all 13548
imp 13549 76
imp 13550 76
all 13551
imp 13552 76
= 12414 373
imp 13554 76
all 13555
imp 13556 76
= 1318 445
imp 13558 76
all 13559
imp 13560 76
= 12423 1333
imp 13561 13562
= 4775 400
imp 13564 76
all 13565
imp 13566 76
imp 13567 723
imp 13568 76
imp 13563 13569
imp 13570 76
= 4799 400
imp 13572 76
all 13573
imp 13574 76
imp 13575 367
= 10592 776
imp 4840 12442
imp 13578 76
imp 13579 76
imp 13577 13580
imp 13581 76
imp 13582 76
all 13583
imp 13584 76
imp 13585 76
all 13586
imp 13587 76
imp 13588 76
all 13589
imp 13590 76
imp 13591 76
all 13592
imp 13593 76
imp 13561 13594
imp 13595 76
imp 13576 13596
imp 13597 76
imp 957 6151
all 13599
all 13600
imp 13601 993
imp 13602 76
imp 13603 76
imp 415 13604
imp 13605 76
imp 13606 76
all 13607
imp 13608 76
imp 13609 76
all 13610
imp 13611 76
* 1343 710
s 13613
= 7 13614
imp 13615 76
all 13616
imp 13617 76
* 1 13614
+ 13619 5
= 416 13620
imp 13621 76
all 13622
imp 13623 76
imp 13624 76
imp 13618 13625
imp 13626 76
imp 13627 1024
imp 13628 76
imp 13629 76
imp 13612 13630
imp 13631 76
imp 13632 76
imp 953 13633
imp 13634 76
imp 13635 76
imp 13598 13636
imp 13637 76
imp 13638 76
imp 13571 13639
imp 13640 76
imp 13641 76
all 13642
imp 13643 76
imp 13644 76
all 13645
imp 13646 76
imp 13647 76
all 13648
imp 13649 76
imp 13650 76
all 13651
imp 13652 76
imp 13653 76
all 13654
imp 13655 76
imp 13557 13656
imp 13557 76
imp 13658 161
imp 13659 76
imp 13657 13660
imp 13661 76
imp 13662 649
imp 13663 76
imp 13664 76
imp 296 13665
imp 13666 76
imp 13667 76
all 13668
imp 13669 76
imp 13670 76
all 13671
imp 13672 76
imp 3143 13673
all 13674
imp 13675 76
imp 3139 13676
imp 13677 76
imp 13678 76
imp 332 13679
imp 13680 76
imp 13681 76
all 13682
imp 13683 76
imp 13684 76
all 13685
imp 13686 76
= 99 8
imp 13688 76
imp 13687 13689
imp 13690 76
imp 13691 76
imp 13553 13692
imp 13693 76
imp 13694 76
all 13695
imp 13696 76
imp 13697 76
all 13698
imp 13699 76
= 704 710
imp 13701 76
all 13702
imp 13703 76
= 709 2027
imp 13705 76
all 13706
imp 13707 76
= 715 1351
imp 13708 13709
= 8753 373
imp 13711 76
all 13712
imp 13713 76
imp 13714 723
imp 13715 76
imp 13710 13716
imp 13717 76
= 8762 373
imp 13719 76
all 13720
imp 13721 76
imp 13722 367
= 736 739
imp 8803 819
imp 13725 76
imp 13726 76
imp 13724 13727
imp 13728 76
imp 13729 76
all 13730
imp 13731 76
imp 13732 76
all 13733
imp 13734 76
imp 13735 76
all 13736
imp 13737 76
imp 13738 76
all 13739
imp 13740 76
imp 13708 13741
imp 13742 76
imp 13723 13743
imp 13744 76
imp 8854 4173
imp 13746 76
imp 13747 76
imp 953 13748
imp 13749 76
imp 13750 76
imp 13745 13751
imp 13752 76
imp 13753 76
imp 13718 13754
imp 13755 76
imp 13756 76
all 13757
imp 13758 76
imp 13759 76
all 13760
imp 13761 76
imp 13762 76
all 13763
imp 13764 76
imp 13765 76
all 13766
imp 13767 76
imp 13768 76
all 13769
imp 13770 76
imp 13704 13771
imp 13704 76
imp 13773 161
imp 13774 76
imp 13772 13775
imp 13776 76
imp 13777 649
imp 13778 76
imp 13779 76
imp 296 13780
imp 13781 76
imp 13782 76
all 13783
imp 13784 76
imp 13785 76
all 13786
imp 13787 76
imp 7380 13788
all 13789
imp 13790 76
imp 7376 13791
imp 13792 76
imp 13793 76
imp 332 13794
imp 13795 76
imp 13796 76
all 13797
imp 13798 76
imp 13799 76
all 13800
imp 13801 76
imp 13802 649
imp 13803 76
imp 13804 76
imp 296 13805
imp 13806 76
imp 13807 76
all 13808
imp 13809 76
imp 13810 76
all 13811
imp 13812 76
imp 3143 13813
all 13814
imp 13815 76
imp 4390 13816
imp 13817 76
imp 13818 76
imp 332 13819
imp 13820 76
imp 13821 76
all 13822
imp 13823 76
imp 13824 76
all 13825
imp 13826 76
= 12651 380
imp 13828 76
all 13829
imp 13830 76
= 3154 710
imp 13832 76
all 13833
imp 13834 76
= 12660 445
imp 13835 13836
= 718 735
imp 13838 76
all 13839
imp 13840 76
imp 13841 723
imp 13842 76
imp 13837 13843
imp 13844 76
= 729 735
imp 13846 76
all 13847
imp 13848 76
imp 13849 367
= 10734 737
imp 775 12679
imp 13852 76
imp 13853 76
imp 13851 13854
imp 13855 76
imp 13856 76
all 13857
imp 13858 76
imp 13859 76
all 13860
imp 13861 76
imp 13862 76
all 13863
imp 13864 76
imp 13865 76
all 13866
imp 13867 76
imp 13835 13868
imp 13869 76
imp 13850 13870
imp 13871 76
* 1532 416
s 13873
= 7 13874
imp 13875 76
all 13876
imp 13877 76
* 1 13874
+ 13879 5
= 776 13880
imp 13881 76
all 13882
imp 13883 76
imp 13884 76
imp 13878 13885
imp 13886 76
imp 13887 1024
imp 13888 76
imp 13889 76
imp 1004 13890
imp 13891 76
imp 13892 76
imp 953 13893
imp 13894 76
imp 13895 76
imp 13872 13896
imp 13897 76
imp 13898 76
imp 13845 13899
imp 13900 76
imp 13901 76
all 13902
imp 13903 76
imp 13904 76
all 13905
imp 13906 76
imp 13907 76
all 13908
imp 13909 76
imp 13910 76
all 13911
imp 13912 76
imp 13913 76
all 13914
imp 13915 76
imp 13831 13916
imp 13831 76
imp 13918 161
imp 13919 76
imp 13917 13920
imp 13921 76
imp 13922 649
imp 13923 76
imp 13924 76
imp 296 13925
imp 13926 76
imp 13927 76
all 13928
imp 13929 76
imp 13930 76
all 13931
imp 13932 76
imp 701 13933
all 13934
imp 13935 76
imp 697 13936
imp 13937 76
imp 13938 76
imp 332 13939
imp 13940 76
imp 13941 76
all 13942
imp 13943 76
imp 13944 76
all 13945
imp 13946 76
imp 13947 4648
imp 13948 76
imp 13949 76
imp 13827 13950
imp 13951 76
imp 13952 76
all 13953
imp 13954 76
imp 13955 76
all 13956
imp 13957 76
* 517 99
s 13959
= 147 13960
imp 13961 76
all 13962
imp 13963 76
* 1 13960
+ 13965 17
= 114 13966
imp 13967 76
all 13968
imp 13969 76
imp 13970 76
imp 13964 13971
imp 13972 76
* 2950 99
s 13974
= 632 13975
imp 13976 76
all 13977
imp 13978 76
* 1 13975
+ 13980 18
= 114 13981
imp 13982 76
all 13983
imp 13984 76
imp 13985 76
imp 13979 13986
imp 13987 76
imp 13988 76
imp 13947 13989
imp 13990 76
imp 13991 76
imp 13973 13992
imp 13993 76
imp 13994 76
all 13995
imp 13996 76
imp 13997 76
all 13998
= 199 198
imp 14000 76
all 14001
imp 14002 76
spec 1874 99 3879
spec 79 221 3879
mp 14003 14004 14005
imp 8290 7753
all 14007
imp 14008 76
imp 8286 14009
imp 14010 76
imp 14011 76
imp 332 14012
imp 14013 76
imp 14014 76
all 14015
imp 14016 76
imp 14017 76
all 14018
imp 14019 76
imp 14020 649
imp 14021 76
imp 14022 76
imp 296 14023
imp 14024 76
imp 14025 76
all 14026
imp 14027 76
imp 14028 76
all 14029
imp 14030 76
imp 701 14031
all 14032
imp 14033 76
imp 4768 14034
imp 14035 76
imp 14036 76
imp 332 14037
imp 14038 76
imp 14039 76
all 14040
imp 14041 76
imp 14042 76
all 14043
imp 14044 76
= 12887 400
imp 14046 76
all 14047
imp 14048 76
= 2156 416
imp 14050 76
all 14051
imp 14052 76
= 12896 710
imp 14053 14054
= 1683 1333
imp 14056 76
all 14057
imp 14058 76
imp 14059 723
imp 14060 76
imp 14055 14061
imp 14062 76
= 1693 1333
imp 14064 76
all 14065
imp 14066 76
imp 14067 367
= 11025 1351
imp 1736 12915
imp 14070 76
imp 14071 76
imp 14069 14072
imp 14073 76
imp 14074 76
all 14075
imp 14076 76
imp 14077 76
all 14078
imp 14079 76
imp 14080 76
all 14081
imp 14082 76
imp 14083 76
all 14084
imp 14085 76
imp 14053 14086
imp 14087 76
imp 14068 14088
imp 14089 76
* 2165 776
s 14091
= 7 14092
imp 14093 76
all 14094
imp 14095 76
* 1 14092
+ 14097 5
= 737 14098
imp 14099 76
all 14100
imp 14101 76
imp 14102 76
imp 14096 14103
imp 14104 76
imp 14105 1024
imp 14106 76
imp 14107 76
imp 1787 14108
imp 14109 76
imp 14110 76
imp 953 14111
imp 14112 76
imp 14113 76
imp 14090 14114
imp 14115 76
imp 14116 76
imp 14063 14117
imp 14118 76
imp 14119 76
all 14120
imp 14121 76
imp 14122 76
all 14123
imp 14124 76
imp 14125 76
all 14126
imp 14127 76
imp 14128 76
all 14129
imp 14130 76
imp 14131 76
all 14132
imp 14133 76
imp 14049 14134
imp 14049 76
imp 14136 161
imp 14137 76
imp 14135 14138
imp 14139 76
imp 14140 649
imp 14141 76
imp 14142 76
imp 296 14143
imp 14144 76
imp 14145 76
all 14146
imp 14147 76
imp 14148 76
all 14149
imp 14150 76
imp 1672 14151
all 14152
imp 14153 76
imp 1668 14154
imp 14155 76
imp 14156 76
imp 332 14157
imp 14158 76
imp 14159 76
all 14160
imp 14161 76
imp 14162 76
all 14163
imp 14164 76
imp 14165 6022
imp 14166 76
imp 14167 76
imp 14045 14168
imp 14169 76
imp 14170 76
all 14171
imp 14172 76
imp 14173 76
all 14174
imp 14175 76
imp 8742 8003
all 14177
imp 14178 76
imp 8738 14179
imp 14180 76
imp 14181 76
imp 332 14182
imp 14183 76
imp 14184 76
all 14185
imp 14186 76
imp 14187 76
all 14188
imp 14189 76
imp 14190 649
imp 14191 76
imp 14192 76
imp 296 14193
imp 14194 76
imp 14195 76
all 14196
imp 14197 76
imp 14198 76
all 14199
imp 14200 76
imp 1672 14201
all 14202
imp 14203 76
imp 992 14204
imp 14205 76
imp 14206 76
imp 332 14207
imp 14208 76
imp 14209 76
all 14210
imp 14211 76
imp 14212 76
all 14213
imp 14214 76
= 333 863
imp 14216 76
all 14217
imp 14218 76
+ 868 99
= 17 14220
imp 14221 76
all 14222
imp 14223 76
imp 14224 76
imp 14219 14225
imp 14226 76
s 4544
+ 14228 1
= 14229 735
imp 14230 76
all 14231
imp 14232 76
= 4775 776
imp 14234 76
all 14235
imp 14236 76
+ 1333 114
= 14238 416
imp 14237 14239
= 2735 445
imp 14241 76
all 14242
imp 14243 76
imp 14244 723
imp 14245 76
imp 14240 14246
imp 14247 76
= 2744 445
imp 14249 76
all 14250
imp 14251 76
imp 14252 367
+ 776 99
= 14254 2027
= 199 4815
imp 14256 76
all 14257
imp 14258 76
+ 4820 114
= 17 14260
imp 14261 76
all 14262
imp 14263 76
imp 14264 76
imp 14259 14265
imp 14266 76
imp 14267 76
imp 4812 14268
imp 14269 76
imp 14270 76
imp 415 14271
imp 14272 76
imp 14273 76
all 14274
imp 14275 76
imp 14276 76
all 14277
imp 14278 76
imp 14279 816
imp 14280 76
imp 14281 76
imp 2786 14282
imp 14283 76
imp 14284 76
imp 14255 14285
imp 14286 76
imp 14287 76
all 14288
imp 14289 76
imp 14290 76
all 14291
imp 14292 76
imp 14293 76
all 14294
imp 14295 76
imp 14296 76
all 14297
imp 14298 76
imp 14237 14299
imp 14300 76
imp 14253 14301
imp 14302 76
* 446 737
s 14304
= 7 14305
imp 14306 76
all 14307
imp 14308 76
* 1 14305
+ 14310 5
= 1351 14311
imp 14312 76
all 14313
imp 14314 76
imp 14315 76
imp 14309 14316
imp 14317 76
imp 14318 1024
imp 14319 76
imp 14320 76
imp 2837 14321
imp 14322 76
imp 14323 76
imp 953 14324
imp 14325 76
imp 14326 76
imp 14303 14327
imp 14328 76
imp 14329 76
imp 14248 14330
imp 14331 76
imp 14332 76
all 14333
imp 14334 76
imp 14335 76
all 14336
imp 14337 76
imp 14338 76
all 14339
imp 14340 76
imp 14341 76
all 14342
imp 14343 76
imp 14344 76
all 14345
imp 14346 76
imp 14233 14347
imp 14233 76
imp 14349 161
imp 14350 76
imp 14348 14351
imp 14352 76
imp 14353 649
imp 14354 76
imp 14355 76
imp 296 14356
imp 14357 76
imp 14358 76
all 14359
imp 14360 76
imp 14361 76
all 14362
imp 14363 76
imp 6229 14364
all 14365
imp 14366 76
imp 14227 14367
imp 14368 76
imp 14369 76
imp 332 14370
imp 14371 76
imp 14372 76
all 14373
imp 14374 76
imp 14375 76
all 14376
imp 14377 76
imp 14378 7533
imp 14379 76
imp 14380 76
imp 14215 14381
imp 14382 76
imp 14383 76
all 14384
imp 14385 76
imp 14386 76
all 14387
imp 14388 76
= 444 684
imp 14390 76
all 14391
imp 14392 76
+ 689 200
= 17 14394
imp 14395 76
all 14396
imp 14397 76
imp 14398 76
imp 14393 14399
imp 14400 76
imp 14401 14034
imp 14402 76
imp 14403 76
imp 332 14404
imp 14405 76
imp 14406 76
all 14407
imp 14408 76
imp 14409 76
all 14410
imp 14411 76
= 200 25
imp 14413 76
imp 14165 14414
imp 14415 76
imp 14416 76
imp 14412 14417
imp 14418 76
imp 14419 76
all 14420
imp 14421 76
spec 14387 5 3879
spec 14420 1 3879
= 200 325
imp 14425 76
all 14426
imp 14427 76
imp 14428 76
imp 323 14429
imp 14430 76
= 200 2129
imp 14432 76
all 14433
imp 14434 76
imp 14435 76
imp 2127 14436
imp 14437 76
= 509 289
imp 14439 76
all 14440
imp 14441 76
imp 14442 76
imp 287 14443
imp 14444 76
= 509 641
imp 14446 76
all 14447
imp 14448 76
imp 14449 76
imp 639 14450
imp 14451 76
imp 14452 76
imp 13528 14453
imp 14454 76
imp 14455 76
imp 14445 14456
imp 14457 76
imp 14458 76
all 14459
imp 14460 76
imp 14461 76
all 14462
imp 14463 76
imp 2140 14464
all 14465
imp 14466 76
imp 14438 14467
imp 14468 76
imp 14469 76
imp 14431 14470
imp 14471 76
imp 14472 76
all 14473
imp 14474 76
spec 13825 99 3879
* 316 99
s 14477
= 317 14478
imp 14479 76
all 14480
imp 14481 76
* 1 14478
+ 14483 0
= 114 14484
imp 14485 76
all 14486
imp 14487 76
imp 14488 76
imp 14482 14489
imp 14490 76
* 221 357
s 14492
= 147 14493
imp 14494 76
all 14495
imp 14496 76
* 1 14493
+ 14498 17
= 350 14499
imp 14500 76
all 14501
imp 14502 76
imp 14503 76
imp 14497 14504
imp 14505 76
* 633 357
s 14507
= 632 14508
imp 14509 76
all 14510
imp 14511 76
* 1 14508
+ 14513 18
= 350 14514
imp 14515 76
all 14516
imp 14517 76
imp 14518 76
imp 14512 14519
imp 14520 76
imp 14521 76
imp 2096 14522
imp 14523 76
imp 14524 76
imp 14506 14525
imp 14526 76
imp 14527 76
all 14528
imp 14529 76
imp 14530 76
all 14531
imp 14532 76
imp 1311 14533
all 14534
imp 14535 76
imp 13973 14536
imp 14537 76
imp 14538 76
imp 14491 14539
imp 14540 76
spec 14473 17 3879
mp 14491 3879 3879
mp 13973 3879 3879
* 221 350
s 14545
= 147 14546
imp 14547 76
all 14548
imp 14549 76
* 1 14546
+ 14551 17
= 509 14552
imp 14553 76
all 14554
imp 14555 76
imp 14556 76
imp 14550 14557
imp 14558 76
* 633 350
s 14560
= 632 14561
imp 14562 76
all 14563
imp 14564 76
* 1 14561
+ 14566 18
= 509 14567
imp 14568 76
all 14569
imp 14570 76
imp 14571 76
imp 14565 14572
imp 14573 76
imp 14574 76
imp 13528 14575
imp 14576 76
imp 14577 76
imp 14559 14578
imp 14579 76
imp 14580 76
all 14581
imp 14582 76
imp 14583 76
all 14584
imp 14585 76
imp 4678 14586
spec 14587 1 3879
= 351 372
imp 14589 76
all 14590
imp 14591 76
= 847 5
imp 14593 76
all 14594
imp 14595 76
imp 14596 182
imp 513 14597
= 333 17
imp 14599 76
all 14600
imp 14601 76
= 333 5
imp 14603 76
all 14604
imp 14605 76
imp 95 14606
imp 14602 14607
all 14608
spec 112 163 3879
spec 14609 357 14610
spec 14598 517 14611
mp 1311 14612 3879
spec 89 357 3879
mp 14592 14613 14614
mp 2969 14588 14615
intro 14616
gen 14617
mp 14535 14544 14618
intro 14619
mp 14538 14543 14620
intro 14621
mp 14541 14542 14622
intro 14623
mp 14475 14476 14624
intro 14625
mp 13827 3879 14626
mp 13947 3879 3879
= 444 13975
imp 14629 76
all 14630
imp 14631 76
+ 13980 200
= 114 14633
imp 14634 76
all 14635
imp 14636 76
imp 14637 76
imp 14632 14638
imp 14639 76
* 4659 114
s 14641
= 6033 14642
imp 14643 76
all 14644
imp 14645 76
* 1 14642
+ 14647 357
= 200 14648
imp 14649 76
all 14650
imp 14651 76
imp 14652 76
imp 14646 14653
imp 14654 76
= 7 14642
imp 14656 76
all 14657
imp 14658 76
+ 14647 5
= 200 14660
imp 14661 76
all 14662
imp 14663 76
imp 14664 76
imp 14659 14665
imp 14666 76
= 200 1
imp 14667 14668
imp 14655 14669
* 6034 200
s 14671
= 147 14672
imp 14673 76
all 14674
imp 14675 76
* 1 14672
+ 14677 17
= 357 14678
imp 14679 76
all 14680
imp 14681 76
imp 14682 76
imp 14676 14683
imp 14684 76
= 7 14672
imp 14686 76
all 14687
imp 14688 76
+ 14677 5
= 357 14690
imp 14691 76
all 14692
imp 14693 76
imp 14694 76
imp 14689 14695
imp 14696 76
imp 14697 91
imp 14685 14698
all 14699
= 7 14493
imp 14701 76
all 14702
imp 14703 76
+ 14498 5
= 350 14705
imp 14706 76
all 14707
imp 14708 76
imp 14709 76
imp 14704 14710
imp 14711 76
imp 14712 91
imp 14506 14713
all 14714
all 14715
= 509 301
imp 14717 76
all 14718
imp 14719 76
imp 14720 76
imp 300 14721
imp 14722 76
imp 14723 91
imp 14445 14724
all 14725
all 14726
all 14727
spec 314 99 3879
spec 14728 17 14729
spec 14716 201 14730
spec 14700 114 14731
spec 14670 8 14732
mp 14640 14733 3879
mp 13988 14734 3879
mp 4647 14628 14735
intro 14736
mp 13949 14627 14737
intro 14738
mp 13952 14424 14739
intro 14740
mp 14422 14423 14741
intro 14742
intro 14743
mp 13988 3879 3879
intro 14745
intro 14746
mp 13990 3879 14747
intro 14748
dne 14749
mp 13988 14744 14750
intro 14751
intro 14628
intro 14753
mp 13990 3879 14754
intro 14755
dne 14756
mp 13947 14752 14757
intro 14758
mp 13991 3879 3879
intro 14760
intro 14761
mp 13993 3879 14762
intro 14763
dne 14764
mp 13991 14759 14765
intro 14766
intro 14544
intro 14768
mp 13993 3879 14769
intro 14770
dne 14771
mp 13973 14767 14772
intro 14773
mp 13994 14774 3879
mp 14389 3879 14775
intro 14776
gen 14777
mp 13996 3879 14778
intro 14779
dne 14780
mp 14176 3879 14781
intro 14782
gen 14783
mp 13999 14006 14784
intro 14785
dne 14786
intro 14787
mp 1875 3879 3879
intro 14789
intro 14790
mp 1877 3879 14791
intro 14792
dne 14793
mp 1875 14788 14794
intro 14795
mp 1132 3879 3879
intro 14797
intro 14798
mp 1877 3879 14799
intro 14800
dne 14801
mp 1132 14796 14802
intro 14803
mp 1878 3879 3879
intro 14805
intro 14806
mp 1880 3879 14807
intro 14808
dne 14809
mp 1878 14804 14810
intro 14811
mp 332 3879 3879
intro 14813
intro 14814
mp 1880 3879 14815
intro 14816
dne 14817
mp 332 14812 14818
intro 14819
mp 1881 14820 3879
mp 13958 3879 14821
intro 14822
gen 14823
mp 1883 3879 14824
intro 14825
dne 14826
mp 13700 3879 14827
intro 14828
gen 14829
mp 1886 3879 14830
intro 14831
dne 14832
intro 14833
gen 14834
gen 14835
gen 14836
gen 14837
gen 14838
gen 14839
gen 14840
mp 2390 13462 14841
intro 14842
imp 3718 6558
imp 14844 76
imp 14845 76
imp 3691 14846
imp 14847 76
imp 14848 76
imp 3676 14849
imp 14850 76
imp 14851 76
all 14852
imp 14853 76
imp 14854 76
all 14855
imp 14856 76
imp 14857 76
all 14858
imp 14859 76
imp 14860 76
all 14861
imp 14862 76
imp 14863 649
imp 14864 76
imp 14865 76
imp 296 14866
imp 14867 76
imp 14868 76
all 14869
imp 14870 76
imp 14871 76
all 14872
imp 14873 76
imp 2140 14874
all 14875
imp 14876 76
imp 13474 14877
imp 14878 76
imp 14879 76
imp 332 14880
imp 14881 76
imp 14882 76
all 14883
imp 14884 76
imp 14885 76
all 14886
imp 14887 76
= 12288 359
imp 14889 76
all 14890
imp 14891 76
= 702 398
imp 14892 14893
= 2401 681
imp 14895 76
all 14896
imp 14897 76
imp 14898 367
imp 14899 76
imp 14894 14900
imp 14901 76
* 682 352
s 14903
= 333 14904
imp 14905 76
all 14906
imp 14907 76
* 1 14904
+ 14909 99
= 373 14910
imp 14911 76
all 14912
imp 14913 76
imp 14914 76
imp 14908 14915
imp 14916 76
= 2425 681
imp 14918 76
all 14919
imp 14920 76
imp 14921 396
imp 2465 12345
imp 14923 76
imp 14924 76
imp 6297 14925
imp 14926 76
imp 14927 76
all 14928
imp 14929 76
imp 14930 76
all 14931
imp 14932 76
imp 14933 76
all 14934
imp 14935 76
imp 14936 76
all 14937
imp 14938 76
imp 14892 14939
imp 14940 76
imp 14922 14941
imp 14942 76
imp 2571 607
imp 14944 76
imp 14945 76
imp 14943 14946
imp 14947 76
imp 14948 76
imp 14917 14949
imp 14950 76
imp 14951 76
imp 14902 14952
imp 14953 76
imp 14954 76
all 14955
imp 14956 76
imp 14957 76
all 14958
imp 14959 76
imp 14960 76
all 14961
imp 14962 76
imp 14963 76
all 14964
imp 14965 76
imp 14966 13689
imp 14967 76
imp 14968 76
imp 14888 14969
imp 14970 76
imp 14971 76
all 14972
imp 14973 76
imp 14974 76
all 14975
imp 14976 76
imp 3143 6101
all 14978
imp 14979 76
imp 4390 14980
imp 14981 76
imp 14982 76
imp 332 14983
imp 14984 76
imp 14985 76
all 14986
imp 14987 76
imp 14988 76
all 14989
imp 14990 76
imp 4593 610
imp 14992 76
imp 14993 76
imp 4538 14994
imp 14995 76
imp 14996 76
imp 4523 14997
imp 14998 76
imp 14999 76
all 15000
imp 15001 76
imp 15002 76
all 15003
imp 15004 76
imp 15005 76
all 15006
imp 15007 76
imp 15008 76
all 15009
imp 15010 76
imp 15011 4648
imp 15012 76
imp 15013 76
imp 14991 15014
imp 15015 76
imp 15016 76
all 15017
imp 15018 76
imp 15019 76
all 15020
imp 15021 76
imp 15011 13989
imp 15023 76
imp 15024 76
imp 13973 15025
imp 15026 76
imp 15027 76
all 15028
imp 15029 76
imp 15030 76
all 15031
spec 1282 99 3879
mp 14003 15033 14005
imp 701 6199
all 15035
imp 15036 76
imp 4768 15037
imp 15038 76
imp 15039 76
imp 332 15040
imp 15041 76
imp 15042 76
all 15043
imp 15044 76
imp 15045 76
all 15046
imp 15047 76
imp 5023 1250
imp 15049 76
imp 15050 76
imp 4968 15051
imp 15052 76
imp 15053 76
imp 4953 15054
imp 15055 76
imp 15056 76
all 15057
imp 15058 76
imp 15059 76
all 15060
imp 15061 76
imp 15062 76
all 15063
imp 15064 76
imp 15065 76
all 15066
imp 15067 76
imp 15068 6022
imp 15069 76
imp 15070 76
imp 15048 15071
imp 15072 76
imp 15073 76
all 15074
imp 15075 76
imp 15076 76
all 15077
imp 15078 76
imp 6020 7533
imp 15080 76
imp 15081 76
imp 5917 15082
imp 15083 76
imp 15084 76
all 15085
imp 15086 76
imp 15087 76
all 15088
imp 15089 76
imp 14401 15037
imp 15091 76
imp 15092 76
imp 332 15093
imp 15094 76
imp 15095 76
all 15096
imp 15097 76
imp 15098 76
all 15099
imp 15100 76
imp 15068 14414
imp 15102 76
imp 15103 76
imp 15101 15104
imp 15105 76
imp 15106 76
all 15107
imp 15108 76
spec 15088 5 3879
spec 15107 1 3879
imp 14863 14453
imp 15112 76
imp 15113 76
imp 14445 15114
imp 15115 76
imp 15116 76
all 15117
imp 15118 76
imp 15119 76
all 15120
imp 15121 76
imp 2140 15122
all 15123
imp 15124 76
imp 14438 15125
imp 15126 76
imp 15127 76
imp 14431 15128
imp 15129 76
imp 15130 76
all 15131
imp 15132 76
spec 14989 99 3879
imp 1460 14522
imp 15135 76
imp 15136 76
imp 14506 15137
imp 15138 76
imp 15139 76
all 15140
imp 15141 76
imp 15142 76
all 15143
imp 15144 76
imp 1311 15145
all 15146
imp 15147 76
imp 13973 15148
imp 15149 76
imp 15150 76
imp 14491 15151
imp 15152 76
spec 15131 17 3879
imp 14863 14575
imp 15155 76
imp 15156 76
imp 14559 15157
imp 15158 76
imp 15159 76
all 15160
imp 15161 76
imp 15162 76
all 15163
imp 15164 76
imp 4678 15165
spec 15166 1 3879
mp 2969 15167 14615
intro 15168
gen 15169
mp 15147 14544 15170
intro 15171
mp 15150 14543 15172
intro 15173
mp 15153 15154 15174
intro 15175
mp 15133 15134 15176
intro 15177
mp 14991 3879 15178
mp 15011 3879 3879
mp 4647 15180 14735
intro 15181
mp 15013 15179 15182
intro 15183
mp 15016 15111 15184
intro 15185
mp 15109 15110 15186
intro 15187
intro 15188
mp 15023 3879 14747
intro 15190
dne 15191
mp 13988 15189 15192
intro 15193
intro 15180
intro 15195
mp 15023 3879 15196
intro 15197
dne 15198
mp 15011 15194 15199
intro 15200
mp 15024 3879 3879
intro 15202
intro 15203
mp 15026 3879 15204
intro 15205
dne 15206
mp 15024 15201 15207
intro 15208
mp 15026 3879 14769
intro 15210
dne 15211
mp 13973 15209 15212
intro 15213
mp 15027 15214 3879
mp 15090 3879 15215
intro 15216
gen 15217
mp 15029 3879 15218
intro 15219
dne 15220
mp 15079 3879 15221
intro 15222
gen 15223
mp 15032 15034 15224
intro 15225
dne 15226
intro 15227
mp 1283 3879 3879
intro 15229
intro 15230
mp 1285 3879 15231
intro 15232
dne 15233
mp 1283 15228 15234
intro 15235
mp 1285 3879 14799
intro 15237
dne 15238
mp 1132 15236 15239
intro 15240
mp 1286 3879 3879
intro 15242
intro 15243
mp 1288 3879 15244
intro 15245
dne 15246
mp 1286 15241 15247
intro 15248
mp 1288 3879 14815
intro 15250
dne 15251
mp 332 15249 15252
intro 15253
mp 1289 15254 3879
mp 15022 3879 15255
intro 15256
gen 15257
mp 1291 3879 15258
intro 15259
dne 15260
mp 14977 3879 15261
intro 15262
gen 15263
mp 1294 3879 15264
intro 15265
dne 15266
intro 15267
gen 15268
gen 15269
gen 15270
gen 15271
gen 15272
gen 15273
mp 1656 14843 15274
intro 15275
* 316 17
s 15277
= 199 15278
imp 15279 76
all 15280
imp 15281 76
* 1 15278
+ 15283 114
= 99 15284
imp 15285 76
all 15286
imp 15287 76
imp 15288 76
imp 15282 15289
imp 15290 76
= 7 15278
imp 15292 76
all 15293
imp 15294 76
+ 15283 5
= 99 15296
imp 15297 76
all 15298
imp 15299 76
imp 15300 76
imp 15295 15301
imp 15302 76
= 99 1
imp 15303 15304
imp 15291 15305
= 147 14478
imp 15307 76
all 15308
imp 15309 76
+ 14483 17
= 114 15311
imp 15312 76
all 15313
imp 15314 76
imp 15315 76
imp 15310 15316
imp 15317 76
= 7 14478
imp 15319 76
all 15320
imp 15321 76
+ 14483 5
= 114 15323
imp 15324 76
all 15325
imp 15326 76
imp 15327 76
imp 15322 15328
imp 15329 76
imp 15330 91
imp 15318 15331
all 15332
= 357 289
imp 15334 76
all 15335
imp 15336 76
imp 15337 76
imp 287 15338
imp 15339 76
= 357 301
imp 15341 76
all 15342
imp 15343 76
imp 15344 76
imp 300 15345
imp 15346 76
imp 15347 91
imp 15340 15348
all 15349
all 15350
all 15351
spec 314 5 3879
spec 15352 1 15353
spec 312 0 15354
spec 15333 17 15355
spec 15306 0 15356
mp 345 15357 3879
mp 332 15358 3879
intro 15359
mp 1097 3879 3879
intro 15361
intro 15362
mp 1099 3879 15363
intro 15364
dne 15365
mp 1097 15360 15366
intro 15367
mp 345 3879 3879
intro 15369
intro 15370
mp 1099 3879 15371
intro 15372
dne 15373
mp 345 15368 15374
intro 15375
mp 1100 3879 3879
intro 15377
intro 15378
mp 1102 3879 15379
intro 15380
dne 15381
mp 1100 15376 15382
intro 15383
mp 1102 3879 14815
intro 15385
dne 15386
mp 332 15384 15387
intro 15388
mp 1103 15389 3879
mp 845 3879 15390
intro 15391
gen 15392
mp 1105 3879 15393
intro 15394
dne 15395
mp 396 3879 15396
intro 15397
gen 15398
mp 1108 3879 15399
intro 15400
dne 15401
intro 15402
gen 15403
gen 15404
gen 15405
gen 15406
gen 15407
gen 15408
mp 1116 15276 15409
intro 15410
mp 662 3879 3879
intro 15412
intro 15413
mp 664 3879 15414
intro 15415
dne 15416
mp 662 15360 15417
intro 15418
mp 664 3879 15371
intro 15420
dne 15421
mp 345 15419 15422
intro 15423
mp 665 3879 3879
intro 15425
intro 15426
mp 667 3879 15427
intro 15428
dne 15429
mp 665 15424 15430
intro 15431
mp 667 3879 14815
intro 15433
dne 15434
mp 332 15432 15435
intro 15436
mp 668 15437 3879
mp 845 3879 15438
intro 15439
gen 15440
mp 670 3879 15441
intro 15442
dne 15443
mp 396 3879 15444
intro 15445
gen 15446
mp 673 3879 15447
intro 15448
dne 15449
intro 15450
gen 15451
gen 15452
gen 15453
gen 15454
gen 15455
mp 680 15411 15456
intro 15457
* 283 1
+ 15459 5
= 15460 200
imp 15461 76
all 15462
imp 15463 76
imp 15464 76
imp 300 15465
imp 15466 76
+ 15459 17
= 15468 200
imp 15469 76
all 15470
imp 15471 76
imp 15472 76
imp 287 15473
imp 15474 76
* 198 200
s 15476
= 333 15477
imp 15478 76
all 15479
imp 15480 76
* 15477 1
+ 15482 99
= 15483 357
imp 15484 76
all 15485
imp 15486 76
imp 15487 76
imp 15481 15488
imp 15489 76
= 7 15477
imp 15491 76
all 15492
imp 15493 76
+ 15482 5
= 15495 357
imp 15496 76
all 15497
imp 15498 76
imp 15499 76
imp 15494 15500
imp 15501 76
= 17 1
imp 15502 15503
imp 15490 15504
* 201 357
s 15506
= 147 15507
imp 15508 76
all 15509
imp 15510 76
* 15507 1
+ 15512 17
= 15513 350
imp 15514 76
all 15515
imp 15516 76
imp 15517 76
imp 15511 15518
imp 15519 76
= 7 15507
imp 15521 76
all 15522
imp 15523 76
+ 15512 5
= 15525 350
imp 15526 76
all 15527
imp 15528 76
imp 15529 76
imp 15524 15530
imp 15531 76
imp 15532 91
imp 15520 15533
all 15534
= 227 509
imp 15536 76
all 15537
imp 15538 76
imp 15539 76
imp 225 15540
imp 15541 76
= 239 509
imp 15543 76
all 15544
imp 15545 76
imp 15546 76
imp 238 15547
imp 15548 76
imp 15549 91
imp 15542 15550
all 15551
all 15552
spec 251 114 3879
spec 15553 253 15554
spec 15535 5 15555
spec 15505 1 15556
* 1 15477
+ 15558 5
= 357 15559
imp 15560 76
all 15561
imp 15562 76
imp 15563 76
imp 15494 15564
imp 15565 76
imp 15566 15502
* 146 357
s 15568
= 7 15569
imp 15570 76
all 15571
imp 15572 76
* 1 15569
+ 15574 5
= 350 15575
imp 15576 76
all 15577
imp 15578 76
imp 15579 76
imp 15573 15580
imp 15581 76
* 15569 1
+ 15583 5
= 15584 350
imp 15585 76
all 15586
imp 15587 76
imp 15588 76
imp 15573 15589
imp 15590 76
imp 15582 15591
all 15592
= 509 260
imp 15594 76
all 15595
imp 15596 76
imp 15597 76
imp 258 15598
imp 15599 76
= 269 509
imp 15601 76
all 15602
imp 15603 76
imp 15604 76
imp 258 15605
imp 15606 76
imp 15600 15607
all 15608
all 15609
spec 280 114 3879
spec 15610 99 15611
spec 15593 17 15612
spec 15567 5 15613
mp 296 15614 3879
mp 15475 15557 15615
spec 15567 1 15613
mp 308 15617 3879
mp 15467 15616 15618
intro 15619
intro 15620
gen 15621
gen 15622
gen 15623
gen 15624
gen 15625
mp 315 15458 15626
intro 15627
mp 258 3879 3879
intro 15629
intro 15630
mp 266 3879 15631
intro 15632
dne 15633
mp 258 3879 15634
mp 264 3879 3879
intro 15636
intro 15637
mp 266 3879 15638
intro 15639
dne 15640
spec 15470 1 3879
* 283 5
+ 15643 17
= 15644 1
subst 10447 114 260 3879 10449
= 15644 42
= 15459 288
spec 59 254 3879
spec 15648 1 15649
refl 269
law 15651
subst 15647 268 259 15650 15652
subst 15645 260 114 15646 15653
mp 270 15642 15654
intro 15655
mp 15472 3879 15656
intro 15657
gen 15658
mp 263 15641 15659
intro 15660
dne 15661
mp 273 15635 15662
intro 15663
intro 15664
gen 15665
gen 15666
gen 15667
gen 15668
mp 281 15628 15669
intro 15670
imp 211 76
all 15672
= 99 17
+ 206 17
= 207 15675
= 10337 10426
= 114 99
imp 15677 15678
= 10440 13
= 200 5
imp 15680 15681
all 15682
spec 46 99 3879
spec 15683 17 15684
spec 15679 206 15685
* 201 17
+ 15687 114
= 15688 1
= 357 1
* 201 1
+ 15691 99
+ 15687 99
= 15692 15693
= 8 99
imp 15695 76
all 15696
imp 15697 76
imp 15698 15503
imp 108 15699
spec 189 5 3879
spec 15700 1 15701
= 333 201
imp 15703 76
all 15704
imp 15705 76
= 199 517
imp 15707 76
all 15708
imp 15709 76
* 201 5
+ 15711 99
= 15712 357
+ 15691 114
= 15714 357
imp 15715 174
imp 15713 15716
imp 15710 15717
= 444 372
imp 15719 76
all 15720
imp 15721 76
+ 518 114
= 15723 350
* 517 1
+ 15725 200
= 15726 350
imp 15727 174
imp 15724 15728
imp 15722 15729
all 15730
= 6033 1502
imp 15732 76
all 15733
imp 15734 76
+ 2122 200
= 15736 509
* 372 1
+ 15738 17
= 15739 509
imp 15740 174
imp 15737 15741
imp 15735 15742
all 15743
all 15744
= 199 682
imp 15746 76
all 15747
imp 15748 76
+ 3125 99
= 15750 681
* 1502 1
+ 15752 17
= 15753 681
imp 15754 174
imp 15751 15755
imp 15749 15756
all 15757
all 15758
all 15759
= 207 398
= 210 398
imp 15762 174
imp 15761 15763
imp 205 15764
all 15765
all 15766
all 15767
all 15768
spec 219 200 3879
spec 15769 114 15770
spec 15760 17 15771
spec 15745 99 15772
spec 15731 1 15773
spec 15718 5 15774
mp 15706 15775 3879
mp 211 15776 3879
mp 208 15777 3879
mp 95 15702 15778
= 444 517
imp 15780 76
all 15781
imp 15782 76
= 15688 357
= 15692 357
imp 15785 15698
imp 15784 15786
imp 15783 15787
= 6033 372
imp 15789 76
all 15790
imp 15791 76
+ 518 200
= 15793 350
+ 15725 114
= 15795 350
imp 15796 174
imp 15794 15797
imp 15792 15798
all 15799
= 7544 1502
imp 15801 76
all 15802
imp 15803 76
+ 2122 357
= 15805 509
imp 15806 15741
imp 15804 15807
all 15808
all 15809
spec 15760 99 15771
spec 15810 17 15811
spec 15800 5 15812
spec 15788 1 15813
mp 205 15814 3879
mp 208 15815 3879
mp 211 15816 3879
mp 174 15779 15817
subst 3890 5 1 15818 3910
subst 3913 1 5 15819 4359
refl 15675
law 15821
subst 15694 5 1 15820 15822
= 1 15712
refl 210
law 15825
subst 15824 210 200 3879 15826
subst 15690 210 15675 15823 15827
subst 15689 200 15675 15828 3879
mp 15676 15686 15829
mp 15674 3879 15830
intro 15831
gen 15832
mp 15673 3879 15833
intro 15834
dne 15835
mp 37 3879 15836
intro 15837
gen 15838
mp 230 3879 15839
intro 15840
dne 15841
intro 15842
mp 243 3879 3879
intro 15844
intro 15845
mp 245 3879 15846
intro 15847
dne 15848
mp 243 15843 15849
intro 15850
mp 238 3879 3879
intro 15852
intro 15853
mp 245 3879 15854
intro 15855
dne 15856
mp 238 15851 15857
intro 15858
mp 246 15859 3879
intro 15860
mp 231 3879 3879
intro 15862
intro 15863
mp 233 3879 15864
intro 15865
dne 15866
mp 231 15861 15867
intro 15868
mp 225 3879 3879
intro 15870
intro 15871
mp 233 3879 15872
intro 15873
dne 15874
mp 225 15869 15875
intro 15876
mp 234 15877 3879
intro 15878
intro 15879
gen 15880
gen 15881
gen 15882
gen 15883
mp 252 15671 15884
intro 15885
s 15688
+ 15887 1
= 15888 15688
imp 15889 76
all 15890
imp 15891 76
spec 159 207 3879
+ 15712 1
= 15894 15688
imp 15895 76
all 15896
imp 15897 76
= 15888 15712
imp 15899 76
all 15900
imp 15901 76
+ 13959 200
s 15903
+ 15904 1
* 517 17
+ 15906 114
= 15905 15907
imp 15908 76
all 15909
imp 15910 76
+ 15907 1
= 15912 5
imp 15913 76
all 15914
imp 15915 76
= 15905 5
imp 15917 76
all 15918
imp 15919 76
imp 15916 15920
imp 15911 15921
* 372 114
+ 15923 357
s 15924
+ 15925 1
= 15926 17
imp 15927 76
all 15928
imp 15929 76
= 15926 5
imp 15931 76
all 15932
imp 15933 76
imp 95 15934
imp 15930 15935
all 15936
s 207
spec 112 15938 3879
spec 15937 210 15939
spec 15922 207 15940
+ 15687 201
+ 15942 1
= 15943 15712
imp 15944 76
all 15945
imp 15946 76
= 15888 15942
imp 15948 76
all 15949
imp 15950 76
+ 13959 517
= 15905 15952
imp 15953 76
all 15954
imp 15955 76
+ 15952 1
= 15957 5
imp 15958 76
all 15959
imp 15960 76
imp 15961 15920
imp 15956 15962
+ 206 198
spec 15937 15964 15939
spec 15963 210 15965
+ 15687 198
+ 15967 1
= 15968 15942
imp 15969 76
all 15970
imp 15971 76
= 15888 15967
imp 15973 76
all 15974
imp 15975 76
+ 13959 201
= 15905 15977
imp 15978 76
all 15979
imp 15980 76
+ 15977 1
= 15982 5
imp 15983 76
all 15984
imp 15985 76
imp 15986 15920
imp 15981 15987
+ 206 221
spec 15937 15989 15939
spec 15988 15964 15990
= 15938 15989
= 15887 1
imp 15993 15920
spec 97 15938 3879
spec 15994 15989 15995
= 1 15967
addS 206 99
law 15998
refl 15989
law 16000
subst 15997 15989 15938 15999 16001
mp 15992 15996 16002
mp 15976 15991 16003
+ 15687 1
= 16005 15687
imp 16006 76
all 16007
imp 16008 76
+ 13959 1
= 16010 13959
imp 16011 76
all 16012
imp 16013 76
+ 13959 5
= 15982 16015
imp 16016 76
all 16017
imp 16018 76
imp 13270 16019
imp 16014 16020
+ 15923 1
= 16022 15923
imp 16023 76
all 16024
imp 16025 76
+ 15923 17
+ 16027 1
+ 15923 5
= 16028 16029
imp 16030 76
all 16031
imp 16032 76
imp 95 16033
imp 16026 16034
all 16035
* 1502 200
+ 16037 1
= 16038 99
imp 16039 76
all 16040
imp 16041 76
+ 16037 17
+ 16043 1
= 16044 122
imp 16045 76
all 16046
imp 16047 76
imp 95 16048
imp 16042 16049
all 16050
all 16051
spec 131 206 3879
spec 16052 206 16053
spec 16036 221 16054
spec 16021 198 16055
spec 79 206 3879
mp 16009 16056 16057
mp 205 16058 3879
mp 15972 16004 16059
mp 15951 15966 16060
+ 15711 1
= 16062 15712
imp 16063 76
all 16064
imp 16065 76
= 15943 15711
imp 16067 76
all 16068
imp 16069 76
= 15957 15906
imp 16071 76
all 16072
imp 16073 76
+ 15906 1
= 16075 5
imp 16076 76
all 16077
imp 16078 76
imp 16079 15961
imp 16074 16080
+ 15923 372
+ 16082 1
= 16083 17
imp 16084 76
all 16085
imp 16086 76
= 16083 5
imp 16088 76
all 16089
imp 16090 76
imp 95 16091
imp 16087 16092
all 16093
spec 112 15964 3879
spec 16094 209 16095
spec 16081 210 16096
* 201 146
+ 16098 1
= 16099 15711
imp 16100 76
all 16101
imp 16102 76
= 15943 16098
imp 16104 76
all 16105
imp 16106 76
* 517 221
= 15957 16108
imp 16109 76
all 16110
imp 16111 76
+ 16108 1
= 16113 5
imp 16114 76
all 16115
imp 16116 76
imp 16117 15961
imp 16112 16118
* 198 6
spec 16094 16120 16095
spec 16119 209 16121
= 15964 16120
= 15942 1
imp 16124 15961
spec 97 15964 3879
spec 16125 16120 16126
= 1 16098
mulS 198 5
law 16129
refl 16120
law 16131
subst 16128 16120 15964 16130 16132
mp 16123 16127 16133
mp 16107 16122 16134
= 444 201
imp 16136 76
all 16137
imp 16138 76
= 6033 517
imp 16140 76
all 16141
imp 16142 76
= 16113 518
imp 16144 76
all 16145
imp 16146 76
imp 14606 16147
imp 16143 16148
= 7544 372
imp 16150 76
all 16151
imp 16152 76
* 372 17
+ 16154 1
= 16155 2122
imp 16156 76
all 16157
imp 16158 76
imp 95 16159
imp 16153 16160
all 16161
= 11512 99
imp 16163 76
all 16164
imp 16165 76
* 1502 17
+ 16167 1
= 16168 135
imp 16169 76
all 16170
imp 16171 76
imp 95 16172
imp 16166 16173
all 16174
all 16175
spec 144 198 3879
spec 16176 198 16177
spec 16162 6 16178
spec 16149 1 16179
spec 79 198 3879
mp 16139 16180 16181
mp 182 16182 3879
mp 16103 16135 16183
mp 16070 16097 16184
= 210 210
spec 16064 17 3879
mp 16186 16187 15826
intro 16188
mp 16066 16185 16189
mp 15947 16061 16190
mp 15902 15941 16191
= 210 207
= 15712 1
imp 16194 15916
spec 97 210 3879
spec 16195 207 16196
= 1 15688
refl 207
law 16199
subst 16198 207 200 3879 16200
subst 16194 200 207 16201 3879
mp 16193 16197 16202
mp 15898 16192 16203
mp 15892 15893 16204
intro 16205
imp 174 76
spec 196 1 3879
spec 195 5 16208
mp 16207 16209 3879
mp 182 16206 16210
intro 16211
dne 16212
intro 16213
intro 16214
intro 16215
gen 16216
gen 16217
gen 16218
gen 16219
gen 16220
gen 16221
mp 220 15886 16222
intro 16223
imp 3913 76
spec 185 1 3879
spec 184 5 16226
imp 108 76
imp 16228 15698
spec 176 5 3879
spec 16229 1 16230
mp 170 16231 3879
mp 174 16227 16232
imp 15503 108
spec 97 5 3879
spec 16234 1 16235
subst 3913 1 5 3879 4359
mp 91 16236 16237
mp 95 3879 16238
intro 16239
mp 16225 16233 16240
intro 16241
gen 16242
gen 16243
mp 197 16224 16244
intro 16245
= 147 17
imp 16247 76
all 16248
imp 16249 76
spec 159 5 3879
= 199 17
imp 16252 76
all 16253
imp 16254 76
= 199 5
imp 16256 76
all 16257
imp 16258 76
imp 95 16259
imp 16255 16260
all 16261
spec 112 6 3879
spec 16262 1 16263
spec 14608 5 16264
imp 15503 76
imp 16266 14606
imp 108 16267
spec 185 5 3879
spec 16268 1 16269
mp 95 16270 3879
mp 178 16271 3879
mp 182 16265 16272
mp 174 16273 3879
mp 16250 16251 16274
intro 16275
dne 16276
intro 16277
intro 16278
gen 16279
gen 16280
mp 190 16246 16281
intro 16282
spec 168 1 3879
mp 162 16284 3879
= 199 99
imp 16286 76
all 16287
imp 16288 76
spec 16287 1 3879
+ 198 5
= 16291 1
= 1 120
refl 122
law 16294
subst 16293 122 17 3879 16295
subst 3647 17 122 16296 3887
= 16291 115
subst 3890 5 163 3879 3910
+ 316 10426
+ 99 163
+ 114 6
= 1 16302
= 16302 1
+ 99 317
+ 316 5
+ 114 16306
= 16307 1
+ 316 100
+ 316 10359
= 16310 317
spec 10338 1 10339
refl 16309
law 16313
subst 16311 100 10426 16312 16314
+ 114 317
+ 316 115
= 16316 16317
spec 10348 316 10349
spec 16318 1 16319
subst 16308 16309 16300 16315 16320
= 16302 115
= 6 1
+ 1 316
spec 15 1 3879
spec 14 316 16325
+ 5 316
= 1 16327
= 16327 1
+ 1 0
s 16330
+ 5 0
s 16332
= 16333 163
add0 1
law 16335
refl 16331
law 16337
subst 16334 16330 1 16336 16338
addS 1 0
law 16340
subst 16329 16331 163 16339 16341
refl 16324
law 16343
subst 16328 16324 163 16342 16344
subst 16323 16324 317 16326 16345
refl 16301
law 16347
subst 16322 163 317 16346 16348
subst 16304 16305 16300 16321 16349
subst 16303 16301 16300 16350 16348
+ 316 99
+ 16352 1
+ 316 114
+ 16354 5
= 16355 1
+ 16354 1
= 16357 16317
+ 16306 1
+ 316 8
= 16359 16360
all 16361
spec 23 316 3879
spec 16362 99 16363
spec 16358 1 16364
subst 16356 16309 16300 16315 16365
= 16291 13
= 198 1
+ 99 316
spec 10338 316 10339
+ 114 316
= 1 16371
= 16371 1
+ 99 0
s 16374
+ 114 0
s 16376
= 16377 163
add0 99
law 16379
refl 16375
law 16381
subst 16378 16374 99 16380 16382
addS 99 0
law 16384
subst 16373 16375 221 16383 16385
refl 16369
law 16387
subst 16372 16369 221 16386 16388
subst 16368 16369 16352 16370 16389
refl 333
law 16391
subst 16367 221 16352 16390 16392
subst 16292 16353 16300 16366 16393
subst 16292 16300 16301 16351 16394
subst 16298 163 5 16299 16395
subst 16292 122 17 16297 16396
mp 14599 16290 16397
intro 16398
mp 16289 3879 16399
intro 16400
gen 16401
mp 166 16285 16402
intro 16403
dne 16404
mp 14602 3879 16405
intro 16406
= 99 100
subst 3913 1 0 3879 4359
= 1 16374
+ 17 0
add0 17
law 16412
refl 16411
law 16414
subst 16410 16411 17 16413 16415
subst 16408 0 1 16409 16416
subst 15304 25 5 3879 16417
mp 37 3879 16418
intro 16419
dne 16420
mp 14602 3879 16421
intro 16422
mp 162 16407 16423
intro 16424
dne 16425
mp 14602 3879 16426
intro 16427
gen 16428
mp 94 3879 16429
intro 16430
dne 16431
intro 16432
intro 16433
gen 16434
gen 16435
mp 186 16283 16436
intro 16437
imp 182 76
= 8 146
imp 16440 76
all 16441
imp 16442 76
imp 16439 16443
all 16444
imp 176 16445
all 16446
imp 84 76
= 8 0
imp 16449 76
all 16450
imp 16451 76
imp 16448 16452
all 16453
ind 176
spec 84 1 3879
mp 84 3879 16456
intro 16457
dne 16458
intro 16459
gen 16460
mp 16454 16455 16461
= 25 221
imp 16463 76
all 16464
imp 16465 76
= 8 198
imp 16467 76
all 16468
imp 16469 76
spec 153 1 3879
spec 152 17 16471
= 115 5
imp 16473 76
all 16474
imp 16475 76
imp 16476 76
= 8 114
imp 16478 76
all 16479
imp 16480 76
imp 16477 16481
spec 16482 1 3879
= 199 6
imp 16484 76
all 16485
imp 16486 76
imp 16476 16487
spec 153 17 3879
spec 16488 1 16489
mp 108 16490 3879
subst 16259 163 5 16299 16491
mp 14602 3879 16492
intro 16493
mp 16228 16483 16494
mp 15698 16472 16495
subst 16470 163 5 16299 16496
mp 16466 3879 16497
intro 16498
gen 16499
mp 166 16285 16500
intro 16501
dne 16502
mp 16443 3879 16503
intro 16504
= 8 221
imp 16506 76
all 16507
imp 16508 76
spec 84 6 3879
subst 16509 0 1 16409 16510
mp 16443 3879 16511
intro 16512
mp 162 16505 16513
intro 16514
dne 16515
intro 16516
gen 16517
intro 16518
gen 16519
mp 16447 16462 16520
mp 177 16438 16521
intro 16522
= 163 0
imp 16524 76
= 6 163
imp 16526 76
all 16527
imp 16528 76
imp 16525 16529
imp 168 16530
all 16531
= 0 0
imp 16533 76
= 0 163
imp 16535 76
all 16536
imp 16537 76
imp 16534 16538
ind 168
refl 0
law 16541
mp 16533 3879 16542
intro 16543
dne 16544
intro 16545
mp 16539 16540 16546
= 163 163
spec 16527 1 3879
refl 163
law 16550
mp 16548 16549 16551
intro 16552
intro 16553
intro 16554
gen 16555
mp 16532 16547 16556
mp 169 16523 16557
intro 16558
nz 1
law 16560
+ 5 163
= 16562 16332
+ 1 6
= 16564 16330
= 6 0
imp 16565 16566
+ 1 146
= 16568 13
= 146 5
imp 16569 16570
all 16571
spec 46 163 3879
spec 16572 0 16573
spec 16567 5 16574
+ 17 6
= 16576 1
+ 146 5
= 16578 1
= 1 16411
add0 5
law 16581
refl 16332
law 16583
subst 16580 16332 5 16582 16584
subst 16579 5 16332 16585 3879
+ 316 13
= 1 16578
+ 316 17
+ 16589 5
= 16590 1
+ 316 18
= 16592 317
refl 16360
law 16594
subst 16593 8 13 10373 16595
+ 16589 1
+ 316 25
= 16597 16598
spec 16362 5 16363
spec 16599 1 16600
subst 16591 16360 16587 16596 16601
= 16578 13
= 146 1
spec 10371 316 10372
+ 17 316
= 1 16606
= 16606 1
s 16411
= 16609 163
refl 16333
law 16611
subst 16610 16332 5 16582 16612
addS 5 0
law 16614
subst 16608 16333 6 16613 16615
refl 16327
law 16617
subst 16607 16327 6 16616 16618
subst 16604 16327 16306 16605 16619
refl 7
law 16621
subst 16603 6 16306 16620 16622
subst 16579 16359 16587 16602 16623
subst 16588 7 16587 16624 16622
+ 5 317
+ 17 16306
= 16627 1
+ 17 317
= 16629 16598
spec 10391 316 10392
spec 16630 1 16631
subst 16628 16360 16587 16596 16632
= 16576 25
refl 16562
law 16635
subst 16634 163 317 16346 16636
subst 16577 16626 16587 16633 16637
subst 16577 16587 7 16625 16638
subst 16577 7 16332 16586 16639
mp 16563 16575 16640
mp 16524 16561 16641
mp 76 3879 16642
intro 16643
gen 16644
mp 157 3879 16645
intro 16646
dne 16647
intro 16648
gen 16649
mp 160 16559 16650
intro 16651
= 333 146
imp 16653 76
all 16654
imp 16655 76
spec 16654 1 3879
+ 221 5
= 16658 163
= 1 122
refl 25
law 16661
subst 16660 25 5 3879 16662
subst 3890 5 25 16663 3910
= 16658 1
+ 316 42
s 25
s 122
= 1 16668
= 16668 1
+ 42 316
+ 10297 316
= 16672 1
+ 1 16589
= 16626 16360
spec 34 1 3879
spec 33 316 16676
spec 16675 17 16677
+ 1 16606
+ 5 16369
= 16680 8
spec 10427 316 10428
refl 16679
law 16683
subst 16681 16606 16589 16682 16684
+ 10297 1
= 16686 10323
spec 23 1 3879
spec 22 17 16688
spec 16687 316 16689
subst 16673 16679 16674 16685 16690
subst 16673 16674 16666 16678 16691
s 42
= 1 16672
+ 42 0
s 16695
+ 10297 0
s 16697
= 16698 163
add0 42
law 16700
refl 16696
law 16702
subst 16699 16695 42 16701 16703
addS 42 0
law 16705
subst 16673 16696 16693 16704 16706
refl 16671
law 16708
subst 16694 16671 16693 16707 16709
= 16668 163
refl 16667
law 16712
subst 16711 25 42 10429 16713
subst 16670 16693 16671 16710 16714
subst 16670 16671 16666 16692 16715
subst 16669 16667 16666 16716 16713
+ 16352 5
= 16718 1
+ 316 122
= 16720 317
refl 16598
law 16722
subst 16721 25 42 10429 16723
= 16353 16309
spec 16362 17 16363
spec 16725 1 16726
subst 16719 16598 16666 16724 16727
= 16658 13
= 221 1
= 1 16369
= 16369 1
= 16375 163
refl 16609
law 16734
subst 16733 16411 17 16413 16735
addS 17 0
law 16737
subst 16732 16609 146 16736 16738
refl 16606
law 16740
subst 16731 16606 146 16739 16741
subst 16730 16606 16589 16682 16742
refl 147
law 16744
subst 16729 146 16589 16743 16745
subst 16665 16597 16666 16728 16746
subst 16665 16666 16667 16717 16747
subst 16659 25 5 16664 16748
mp 148 16657 16749
intro 16750
mp 16656 3879 16751
intro 16752
gen 16753
mp 94 3879 16754
intro 16755
dne 16756
intro 16757
gen 16758
gen 16759
mp 154 16652 16760
intro 16761
* 200 99
+ 16763 1
= 16764 133
imp 16765 76
all 16766
imp 16767 76
* 357 114
+ 16769 1
= 16770 16763
imp 16771 76
all 16772
imp 16773 76
* 5 99
* 114 1
+ 16775 16776
+ 16763 16777
= 16778 133
spec 16772 16777 3879
* 17 114
+ 16781 57
+ 16769 16782
* 1 99
= 16783 16784
+ 200 5
+ 357 17
= 1 16787
refl 16786
law 16789
subst 16788 16786 114 3879 16790
subst 10447 114 16786 16791 10449
* 16787 5
+ 16781 16793
+ 16769 16794
* 16787 1
= 16795 16796
= 1 10359
refl 100
law 16799
subst 16798 100 17 3879 16800
subst 3647 17 100 16801 3887
= 16795 1
* 1 200
* 99 200
+ 16775 16805
+ 16804 16806
+ 57 16807
* 16786 100
* 16787 10359
= 1 16810
= 16810 1
+ 5 200
* 16813 10426
+ 17 357
+ 5 114
* 16815 16816
= 16817 1
+ 57 16775
+ 16804 16805
+ 16819 16820
* 5 17
+ 16822 16781
* 5 357
* 114 357
+ 16824 16825
+ 16823 16826
= 16827 1
+ 16775 16820
+ 57 16829
+ 16781 16826
+ 16822 16831
+ 16822 1
= 16832 16833
+ 16824 1
+ 16781 16835
+ 16781 1
+ 16824 16837
= 16836 16838
+ 16805 8
+ 16805 1
+ 5 16841
= 16840 16842
all 16843
spec 34 16775 3879
spec 16844 16804 16845
spec 16839 16805 16846
refl 16830
law 16848
subst 16834 16829 16807 16847 16849
+ 16823 1
+ 16822 16837
= 16851 16852
* 17 99
+ 16854 5
+ 16855 1
+ 16854 8
= 16856 16857
all 16858
spec 23 57 3879
spec 16859 16775 16860
spec 16853 16820 16861
subst 16828 16830 16808 16850 16862
* 5 10426
* 200 10426
+ 16864 16865
* 17 16816
* 357 16816
+ 16867 16868
= 16869 1
+ 16819 16865
+ 16823 16868
= 16872 16851
= 16868 1
* 200 1
+ 16875 16763
* 357 5
+ 16877 16769
= 16878 1
+ 16804 16763
+ 16824 16769
= 16881 16835
* 357 1
* 1 357
= 16883 16884
spec 59 200 3879
spec 16885 99 16886
refl 16880
law 16888
subst 16882 16763 16805 16887 16889
+ 1 16769
= 16878 16891
spec 16885 1 16886
refl 16876
law 16894
subst 16892 16875 16804 16893 16895
subst 16879 16880 16820 16890 16896
* 357 8
+ 16877 16883
= 16898 16899
* 350 8
* 350 5
* 350 1
+ 16902 16903
= 16901 16904
all 16905
spec 67 200 3879
spec 16906 1 16907
spec 16900 99 16908
subst 16874 16876 16820 16897 16909
refl 16871
law 16911
subst 16873 16865 16820 16910 16912
+ 1 16868
= 16869 16914
= 16867 1
+ 52 16775
+ 62 16781
+ 1 16781
= 16918 16919
* 1 17
= 63 16921
spec 59 5 3879
spec 16922 1 16923
refl 16917
law 16925
subst 16920 52 57 16924 16926
* 99 8
* 99 1
+ 135 16929
= 16928 16930
all 16931
spec 67 5 3879
spec 16932 1 16933
spec 65 99 16934
subst 16916 16917 16819 16927 16935
refl 16866
law 16937
subst 16915 16864 16819 16936 16938
subst 16870 16871 16821 16913 16939
* 16815 1
+ 63 16883
= 16941 16942
* 122 1
+ 16929 52
= 16944 16945
all 16946
spec 73 5 3879
spec 16947 200 16948
spec 16943 10426 16949
subst 16818 16866 16821 16940 16950
subst 16818 16821 16808 16863 16951
* 16813 100
* 16815 10359
= 16954 16941
refl 16953
law 16956
subst 16955 100 10426 16312 16957
* 1 10359
= 16810 16959
+ 357 1
+ 1 357
= 16961 16962
spec 15 200 3879
spec 16963 5 16964
refl 16809
law 16966
subst 16960 16786 16813 16965 16967
subst 16812 16953 16814 16958 16968
subst 16812 16814 16808 16952 16969
subst 16811 16809 16808 16970 16967
+ 16804 16775
+ 57 16972
+ 16805 16973
+ 16824 16781
+ 16822 16975
+ 16825 16976
= 16977 1
+ 16805 16972
+ 57 16979
+ 16825 16975
+ 16822 16981
= 16982 16833
= 16981 1
+ 16805 16775
+ 16804 16985
+ 16825 16781
+ 16824 16987
= 16988 16835
+ 16825 1
+ 1 16825
= 16990 16991
spec 15 16805 3879
spec 16992 16775 16993
refl 16986
law 16995
subst 16989 16985 16806 16994 16996
+ 16825 16835
+ 16824 16990
= 16998 16999
* 200 350
+ 17001 8
+ 17001 1
+ 5 17003
= 17002 17004
all 17005
spec 34 16805 3879
spec 17006 16804 17007
spec 17000 16775 17008
subst 16984 16986 16807 16997 17009
refl 16980
law 17011
subst 16983 16979 16807 17010 17012
+ 16825 16833
+ 16822 16990
= 17014 17015
spec 17006 57 17007
spec 17016 16972 17017
subst 16978 16980 16808 17013 17018
* 16786 1
+ 16775 17020
+ 16805 17021
+ 16825 16794
= 17023 16990
= 16794 1
+ 57 16804
+ 16775 17026
+ 16822 16824
+ 16781 17028
= 17029 1
+ 16775 16804
+ 57 17031
+ 16781 16824
+ 16822 17033
= 17034 16833
= 16837 16919
spec 15 16775 3879
spec 17036 16804 17037
refl 17032
law 17039
subst 17035 17031 16972 17038 17040
+ 16781 16833
= 17042 16852
spec 16844 57 16845
spec 17043 16804 17044
subst 17030 17032 16973 17041 17045
= 16794 16837
= 16793 1
* 16813 1
* 16815 5
= 17050 1
+ 52 16875
+ 62 16877
= 17053 1
+ 57 16875
+ 16822 16877
= 17056 16833
refl 17055
law 17058
subst 17057 16875 16804 16893 17059
+ 1 16877
= 17053 17061
refl 17052
law 17063
subst 17062 52 57 16924 17064
subst 17054 17055 17026 17060 17065
spec 16943 1 16949
subst 17051 17052 17026 17066 17067
= 16793 57
refl 17020
law 17070
subst 17069 16786 16813 16965 17071
subst 17048 17049 17026 17068 17072
refl 17021
law 17074
subst 17047 17020 17026 17073 17075
subst 17025 17027 16973 17046 17076
refl 17022
law 17078
subst 17024 17021 16973 17077 17079
+ 1 16794
= 16795 17081
+ 16763 17021
refl 17083
law 17084
subst 17082 16763 16805 16887 17085
subst 16803 17022 16974 17080 17086
subst 16803 16974 16808 17019 17087
subst 16803 16808 16809 16971 17088
subst 16797 100 17 16802 17089
subst 16785 16786 114 16792 17090
mp 16779 16780 17091
intro 17092
mp 16774 3879 17093
intro 17094
gen 17095
mp 103 3879 17096
intro 17097
dne 17098
mp 16768 3879 17099
intro 17100
gen 17101
mp 118 3879 17102
intro 17103
dne 17104
intro 17105
intro 17106
gen 17107
gen 17108
gen 17109
gen 17110
mp 145 16762 17111
intro 17112
+ 200 99
+ 17114 1
= 17115 120
imp 17116 76
all 17117
imp 17118 76
+ 357 114
+ 17120 1
= 17121 17114
imp 17122 76
all 17123
imp 17124 76
+ 17114 8
= 17126 120
spec 17123 8 3879
+ 17120 18
= 17129 10426
+ 16787 1
= 17129 17131
= 17129 1
+ 99 200
+ 5 17134
+ 1 17135
+ 16786 100
+ 16787 10359
= 1 17138
= 17138 1
+ 16813 10426
+ 16815 16816
= 17142 1
+ 1 17134
+ 5 17144
spec 32 17134 10393
+ 200 10426
+ 5 17147
+ 357 16816
+ 17 17149
= 17150 25
= 17149 1
+ 1 17114
+ 5 17120
= 17154 8
spec 16963 99 16964
refl 17153
law 17157
subst 17155 17114 17134 17156 17158
+ 357 8
+ 5 16961
= 17160 17161
+ 350 8
+ 5 351
= 17163 17164
all 17165
spec 34 200 3879
spec 17166 1 17167
spec 17162 99 17168
subst 17152 17153 17144 17159 17169
refl 17148
law 17171
subst 17151 17147 17144 17170 17172
+ 16815 1
+ 17 16961
= 17174 17175
spec 10417 200 10418
spec 17176 10426 17177
subst 17143 17148 17145 17173 17178
subst 17143 17145 17136 17146 17179
+ 16813 100
+ 16815 10359
= 17182 17174
refl 17181
law 17184
subst 17183 100 10426 16312 17185
+ 1 10359
= 17138 17187
refl 17137
law 17189
subst 17188 16786 16813 16965 17190
subst 17140 17181 17141 17186 17191
subst 17140 17141 17136 17180 17192
subst 17139 17137 17136 17193 17190
+ 17134 13
+ 114 357
+ 17196 10294
= 17197 1
+ 1 16813
+ 99 17199
+ 5 16815
+ 114 17201
= 17202 1
+ 99 16813
+ 1 17204
+ 114 16815
+ 5 17206
= 17207 8
+ 114 25
= 17209 10413
spec 10348 5 10349
spec 17210 200 17211
refl 17205
law 17213
subst 17208 17204 17135 17212 17214
spec 10314 16813 10350
subst 17203 17205 17136 17215 17216
+ 200 13
+ 99 17218
+ 357 10294
+ 114 17220
= 17221 115
= 17220 1
+ 1 16786
+ 5 16787
= 17225 8
refl 17224
law 17227
subst 17226 16786 16813 16965 17228
spec 17162 5 17168
subst 17223 17224 17199 17229 17230
refl 17219
law 17232
subst 17222 17218 17199 17231 17233
+ 17196 1
+ 114 16961
= 17235 17236
+ 16786 1
= 17238 10344
all 17239
spec 23 99 3879
spec 17240 200 17241
spec 17237 13 17242
subst 17198 17219 17200 17234 17243
subst 17198 17200 17136 17217 17244
+ 17134 8
+ 17196 18
= 17247 17235
refl 17246
law 17249
subst 17248 8 13 10373 17250
= 17129 10377
refl 17126
law 17253
subst 17252 17114 17134 17156 17254
subst 17133 17246 17195 17251 17255
subst 17133 17195 17136 17245 17256
subst 17133 17136 17137 17194 17257
subst 17132 100 17 16802 17258
subst 17130 16786 114 16792 17259
mp 17127 17128 17260
intro 17261
mp 17125 3879 17262
intro 17263
gen 17264
mp 103 3879 17265
intro 17266
dne 17267
mp 17119 3879 17268
intro 17269
gen 17270
mp 118 3879 17271
intro 17272
dne 17273
intro 17274
intro 17275
gen 17276
gen 17277
gen 17278
gen 17279
mp 132 17113 17280
intro 17281
= 115 17
imp 17283 76
all 17284
imp 17285 76
= 10345 99
imp 17287 76
all 17288
imp 17289 76
= 10312 17
spec 17288 8 3879
+ 200 18
= 17293 1
= 17293 13
= 1 114
+ 200 17
= 1 17297
refl 10359
law 17299
subst 17298 10359 99 3879 17300
refl 99
law 17302
subst 17296 99 10359 17301 17303
+ 1 16816
+ 17297 5
= 1 17306
= 17306 1
+ 16816 1
+ 17 200
+ 17310 5
= 17311 1
+ 5 10337
spec 32 114 10393
+ 17 16786
= 17315 25
= 10345 10440
spec 15 114 3879
spec 17317 1 17318
refl 10313
law 17320
subst 17316 115 10337 17319 17321
+ 17310 1
+ 17 10345
= 17323 17324
spec 10417 114 10418
spec 17325 1 17326
subst 17312 10313 17313 17322 17327
subst 17312 17313 17305 17314 17328
= 17306 13
spec 17317 5 17318
refl 10360
law 17332
subst 17330 10359 16816 17331 17333
subst 17308 17309 17305 17329 17334
subst 17307 10360 17305 17335 17333
+ 114 13
+ 200 10294
= 17338 1
+ 5 17297
= 17340 8
refl 17187
law 17342
subst 17341 10359 16816 17331 17343
all 17162
spec 34 114 3879
spec 17345 1 17346
spec 10347 5 17347
subst 17339 17187 17305 17344 17348
= 17293 10345
refl 10312
law 17351
subst 17350 8 13 10373 17352
subst 17294 17337 17305 17349 17353
subst 17294 17305 10360 17336 17354
subst 17295 10359 99 17304 17355
subst 17294 100 17 16802 17356
mp 17291 17292 17357
intro 17358
mp 17290 3879 17359
intro 17360
gen 17361
mp 103 3879 17362
intro 17363
dne 17364
mp 17286 3879 17365
intro 17366
gen 17367
mp 103 3879 17368
intro 17369
dne 17370
intro 17371
intro 17372
gen 17373
gen 17374
gen 17375
mp 113 17282 17376
intro 17377
= 16332 1
spec 93 0 3879
= 16411 1
subst 17381 5 1 3879 16582
mp 17379 17380 17382
intro 17383
intro 17384
gen 17385
gen 17386
mp 98 17378 17387
intro 17388
= 16324 163
spec 87 316 3879
= 1 6
subst 17392 163 317 16346 16551
subst 16329 317 163 17393 16326
mp 17390 17391 17394
intro 17395
gen 17396
mp 90 17389 17397
intro 17398
spec 82 1 3879
spec 3 1 3879
mp 3 17400 17401
intro 17402
gen 17403
mp 85 17399 17404
intro 17405
= 16330 1
spec 77 0 3879
mp 17407 17408 16336
intro 17409
gen 17410
mp 80 17406 17411
intro 17412
* 5854 5
= 17414 1
* 1 18
* 5 5854
= 17417 1
+ 16921 57
+ 16775 16822
= 17420 1
+ 63 57
+ 135 16822
+ 135 1
= 17423 17424
spec 59 1 3879
spec 58 5 17426
refl 17422
law 17428
subst 17425 57 52 17427 17429
+ 1 16822
= 17420 17431
spec 58 17 17426
refl 17419
law 17434
subst 17432 16921 63 17433 17435
subst 17421 17422 70 17430 17436
* 5 100
+ 16775 52
= 17438 17439
spec 67 1 3879
spec 66 17 17441
spec 17440 5 17442
subst 17418 17419 70 17437 17443
* 5854 1
* 1 5854
= 17445 17446
spec 59 18 3879
spec 17447 1 17448
subst 17415 17416 70 17444 17449
gen 17450
gen 17451
gen 17452
mp 74 17413 17453
intro 17454
* 17 16562
* 17 163
+ 62 17457
= 17456 17458
imp 65 17459
all 17460
* 5 16330
* 5 0
+ 52 17463
= 17462 17464
ind 65
* 17 16332
= 17467 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 17471 17472
* 17 0
= 1 17474
mul0 5
law 17476
refl 17463
law 17478
subst 17475 17463 0 17477 17479
refl 17470
law 17481
subst 17473 0 17463 17480 17482
= 1 17471
add0 52
law 17485
subst 17484 17470 52 17486 17482
subst 17469 17470 17464 17483 17487
= 17467 63
refl 17462
law 17490
subst 17489 16330 1 16336 17491
subst 17468 52 17464 17488 17492
mp 17465 17466 17493
* 99 16576
= 17495 1
* 17 9
* 99 631
= 17498 1
+ 61 17
* 99 18
+ 17501 99
= 17502 1
+ 64 17
+ 1020 135
+ 17505 99
= 17506 1
+ 63 17
+ 62 17508
+ 135 99
+ 1020 17510
+ 1020 1
= 17511 17512
* 99 6
= 1 17514
mulS 17 1
law 17516
refl 17457
law 17518
subst 17515 17457 17508 17517 17519
refl 17509
law 17521
subst 17513 17508 17457 17520 17522
+ 17505 1
+ 1020 17424
= 17524 17525
* 114 99
+ 17527 5
+ 17528 1
+ 17527 8
= 17529 17530
all 17531
spec 23 62 3879
spec 17532 63 17533
spec 17526 17 17534
subst 17507 17509 17458 17523 17535
= 17502 10426
refl 17500
law 17538
subst 17537 61 64 3879 17539
subst 17503 17504 17458 17536 17540
mulS 17 8
law 17542
subst 17499 17500 17458 17541 17543
= 17495 16929
addS 5 1
law 17546
refl 17456
law 17548
subst 17545 16562 9 17547 17549
subst 17496 17497 17458 17544 17550
intro 17551
gen 17552
mp 17461 17494 17553
gen 17554
gen 17555
mp 68 17455 17556
intro 17557
* 5 163
* 163 5
= 17559 17560
imp 58 17561
all 17562
* 1 0
= 17564 48
ind 58
= 17463 1
* 0 5
= 1 17568
spec 49 1 3879
refl 48
law 17571
subst 17569 48 0 17570 17572
mul0 1
law 17574
subst 17567 0 48 17573 17575
mp 17565 17566 17576
* 17 6
= 17578 1
+ 52 5
+ 62 17
= 17581 1
+ 57 5
* 6 17
= 1 17584
spec 55 1 3879
spec 54 5 17586
refl 17560
law 17588
subst 17585 17560 17583 17587 17589
= 17581 42
refl 17580
law 17592
subst 17591 52 57 3879 17593
subst 17582 17583 17560 17590 17594
mulS 5 1
law 17596
subst 17579 17580 17560 17595 17597
intro 17598
gen 17599
mp 17563 17577 17600
gen 17601
mp 60 17558 17602
intro 17603
* 6 163
+ 17559 163
= 17605 17606
imp 54 17607
all 17608
* 163 0
+ 17564 0
= 17610 17611
ind 54
* 6 0
= 17614 1
= 0 1
+ 17463 0
= 1 17617
add0 17564
law 17619
refl 17611
law 17621
subst 17618 17611 17564 17620 17622
= 1 17463
refl 17564
law 17625
subst 17624 17564 0 17575 17626
subst 17616 17564 17611 17623 17627
mul0 163
law 17629
subst 17615 0 17611 17628 17630
mp 17612 17613 17631
* 146 6
= 17633 1
+ 51 6
+ 421 146
= 17636 1
+ 53 6
+ 62 5
+ 17639 146
= 17640 1
+ 53 5
s 17642
+ 17639 17
s 17644
= 17645 1
+ 17580 1
s 17647
+ 17581 5
s 17649
= 17650 1
+ 17580 163
+ 17581 6
= 17653 16564
= 1 17578
refl 17559
law 17656
subst 17655 17559 17580 17597 17657
refl 17652
law 17659
subst 17654 17580 17559 17658 17660
= 1 17653
addS 17580 1
law 17663
subst 17662 17652 17648 17664 17660
subst 17651 17652 17606 17661 17665
= 17645 163
+ 17639 1
+ 17472 5
= 17668 17669
+ 1020 5
+ 17671 1
+ 17512 5
= 17672 17673
all 17674
spec 29 52 3879
spec 17675 1 17676
spec 17670 5 17677
refl 17643
law 17679
subst 17667 17642 17647 17678 17680
subst 17646 17648 17606 17666 17681
addS 53 5
law 17683
subst 17641 17643 17606 17682 17684
= 17636 16568
refl 17635
law 17687
subst 17686 51 53 3879 17688
subst 17637 17638 17606 17685 17689
mulS 6 1
law 17691
subst 17634 17635 17606 17690 17692
intro 17693
gen 17694
mp 17609 17632 17695
gen 17696
mp 56 17604 17697
intro 17698
* 0 163
= 17700 0
imp 49 17701
all 17702
* 0 0
= 17704 0
ind 49
mul0 0
law 17707
mp 17705 17706 17708
* 0 6
= 17710 1
+ 48 0
+ 17568 0
= 17713 1
add0 48
law 17715
subst 17714 48 0 3879 17716
mulS 0 1
law 17718
subst 17711 17712 0 17717 17719
intro 17720
gen 17721
mp 17703 17709 17722
mp 50 17699 17723
intro 17724
= 100 25
imp 17726 15674
= 115 8
= 114 5
imp 17728 17729
all 17730
spec 40 17 3879
spec 17731 5 17732
spec 17727 1 17733
= 122 1
= 10297 1
spec 14 5 16325
subst 17736 13 8 17737 3879
subst 17735 42 8 17738 10429
mp 36 17734 17739
intro 17740
gen 17741
gen 17742
gen 17743
mp 47 17725 17744
intro 17745
+ 17 163
= 17747 16562
imp 17748 37
imp 38 17749
all 17750
= 16332 16330
imp 17752 91
ind 38
subst 17381 16330 1 16336 3879
subst 15503 16332 1 17755 16585
intro 17756
mp 17753 17754 17757
= 16667 9
inj 25 8
law 17760
+ 99 6
= 17762 1
subst 17763 16562 9 17547 3879
= 1 17762
addS 17 1
law 17766
refl 17747
law 17768
subst 17765 17747 16667 17767 17769
subst 16670 17747 9 17764 17770
mp 17759 17761 17771
mp 36 3879 17772
intro 17773
intro 17774
gen 17775
mp 17751 17758 17776
gen 17777
gen 17778
mp 41 17746 17779
intro 17780
+ 99 18
= 17782 1
+ 5854 5
= 17784 1
+ 10294 1
+ 10286 1
= 17787 10310
spec 10417 17 10418
spec 17788 1 17789
= 17784 13
spec 10427 5 10428
refl 19
law 17793
subst 17791 18 10294 17792 17794
subst 17785 17786 31 17790 17795
= 1 17784
+ 5854 1
= 17798 10309
spec 10362 5 10363
spec 17799 1 17800
subst 17797 19 20 17801 17794
subst 17783 19 31 17796 17802
gen 17803
gen 17804
gen 17805
mp 35 17781 17806
intro 17807
+ 17 13
+ 122 17
= 1 17810
spec 10362 1 10363
spec 10416 5 17812
refl 26
law 17814
subst 17811 26 17809 17813 17815
= 17782 100
refl 20
law 17818
subst 17817 8 13 10373 17819
subst 17783 17809 26 17816 17820
subst 17785 20 26 17821 17801
gen 17822
gen 17823
gen 17824
mp 30 17808 17825
intro 17826
+ 18 163
+ 17 16562
= 17828 17829
imp 21 17830
all 17831
+ 8 0
+ 5 16330
= 17833 17834
ind 21
+ 18 0
= 17837 1
= 18 25
= 1 16332
refl 16330
law 17841
subst 17840 16330 1 16336 17842
refl 8
law 17844
subst 17839 1 16330 17843 17845
add0 8
law 17847
subst 17838 8 17834 17846 17848
mp 17835 17836 17849
+ 5854 6
= 17851 1
s 19
s 17784
= 17854 1
s 20
s 17782
= 17857 1
+ 17 9
+ 99 631
= 17860 100
= 1 16576
subst 17862 16562 9 17547 16636
refl 17859
law 17864
subst 17861 9 16562 17863 17865
= 1 17860
addS 17 8
law 17868
subst 17867 17859 17856 17869 17865
subst 17858 17859 17829 17866 17870
= 17854 163
refl 17853
law 17873
subst 17872 19 20 3879 17874
subst 17855 17856 17829 17871 17875
addS 18 1
law 17877
subst 17852 17853 17829 17876 17878
intro 17879
gen 17880
mp 17832 17850 17881
gen 17882
gen 17883
mp 24 17827 17884
intro 17885
+ 163 5
= 16562 17887
imp 14 17888
all 17889
= 16330 2
ind 14
+ 0 5
= 1 17893
refl 2
law 17895
subst 17894 2 1 17401 17896
subst 17379 1 2 17897 16336
mp 17891 17892 17898
= 631 1
s 13
+ 6 17
= 1 17902
spec 11 1 3879
spec 10 5 17904
refl 17887
law 17906
subst 17903 17887 17901 17905 17907
= 631 163
refl 9
law 17910
subst 17909 8 13 3879 17911
subst 17900 17901 17887 17908 17912
subst 16577 9 17887 17913 17547
intro 17914
gen 17915
mp 17890 17899 17916
gen 17917
mp 16 17886 17918
intro 17919
+ 6 163
s 16562
= 17921 17922
imp 10 17923
all 17924
+ 163 0
= 17926 16331
ind 10
+ 6 0
= 17929 1
subst 16526 1 16330 17843 16551
add0 163
law 17932
subst 17930 163 16331 17931 17933
mp 17927 17928 17934
+ 146 6
= 17936 1
s 7
s 16578
= 17939 1
s 9
s 631
= 17942 163
refl 17941
law 17944
subst 17943 9 16562 17863 17945
= 17939 163
refl 17938
law 17948
subst 17947 7 9 3879 17949
subst 17940 17941 17922 17946 17950
addS 6 1
law 17952
subst 17937 17938 17922 17951 17953
intro 17954
gen 17955
mp 17925 17935 17956
gen 17957
mp 12 17920 17958
intro 17959
+ 0 163
= 17961 163
imp 3 17962
all 17963
= 4361 0
ind 3
mp 17965 17966 4364
+ 0 6
= 17968 1
s 2
s 17893
= 17971 163
refl 17970
law 17973
subst 17972 2 1 3879 17974
addS 0 1
law 17976
subst 17969 17970 163 17975 17977
intro 17978
gen 17979
mp 17964 17967 17980
mp 4 17960 17981"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n4) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, ((((((((∀ n13 : Nat, (((n5 + n13) = n2) → False)) → False) → ((n5 + n9) = n2)) → ((((∀ n13 : Nat, (((n2 + n13) = n5) → False)) → False) → (n9 = 0)) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n5) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ n2) + n13) = n5) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n5 + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n5 + n13) = n2) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n5) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n5) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * (Nat.succ n3))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ n3)))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n6 = ((n10 * n11) * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, ((((((((∀ n13 : Nat, (((n5 + n13) = n2) → False)) → False) → ((n5 + n9) = n2)) → ((((∀ n13 : Nat, (((n2 + n13) = n5) → False)) → False) → (n9 = 0)) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n5) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ n2) + n13) = n5) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n5 + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n5 + n13) = n2) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n5) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n5) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n3)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 = ((n10 * n11) * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (n5 + n11)) + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((((((∀ n19 : Nat, (((n5 + n19) = n2) → False)) → False) → ((n5 + n14) = n2)) → ((((∀ n19 : Nat, (((n2 + n19) = n5) → False)) → False) → (n14 = 0)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n2) + n19) = n5) → False)) → False) → (n15 = 0)) → ((((∀ n19 : Nat, (((n5 + n19) = n2) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n5 + n19) = n2) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n2) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n2) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n2) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n5) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n5) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n5) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n15) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = n11) → False)) → False) → (n16 = 0)) → ((((∀ n19 : Nat, (((n11 + n19) = n14) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n11 + n19) = n14) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n14) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n14) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n11) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n11) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n11) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n16) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n11) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n3)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n11) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n5) * n1))) + n18)) → False)) → False) → False)) → False) → ((n13 = (((n15 * n16) * n17) * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n14 : Nat, ((((Nat.succ (n5 + n11)) + n14) = n2) → False)) → False) → False) → (n13 = 0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n6 = (n7 + n8)))))))))) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n5)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((((((∀ n17 : Nat, (((n10 + n17) = n2) → False)) → False) → ((n10 + n13) = n2)) → ((((∀ n17 : Nat, (((n2 + n17) = n10) → False)) → False) → (n13 = 0)) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n14)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n2) + n17) = n10) → False)) → False) → (n15 = 0)) → ((((∀ n17 : Nat, (((n10 + n17) = n2) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n10 + n17) = n2) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n2) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n2) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n2) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n15) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * (Nat.succ n3))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ n3)))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n12 = ((n14 * n15) * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n6)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((((((∀ n17 : Nat, (((n10 + n17) = n2) → False)) → False) → ((n10 + n13) = n2)) → ((((∀ n17 : Nat, (((n2 + n17) = n10) → False)) → False) → (n13 = 0)) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n14)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n2) + n17) = n10) → False)) → False) → (n15 = 0)) → ((((∀ n17 : Nat, (((n10 + n17) = n2) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n10 + n17) = n2) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n2) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n2) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n2) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n15) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * n3)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n12 = ((n14 * n15) * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n4) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n12)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n2) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ (n10 + n15)) + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((((((∀ n23 : Nat, (((n10 + n23) = n2) → False)) → False) → ((n10 + n18) = n2)) → ((((∀ n23 : Nat, (((n2 + n23) = n10) → False)) → False) → (n18 = 0)) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ n2) + n23) = n10) → False)) → False) → (n19 = 0)) → ((((∀ n23 : Nat, (((n10 + n23) = n2) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n10 + n23) = n2) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n2) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n2) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n2) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n10) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n10) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n10) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n19) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = n15) → False)) → False) → (n20 = 0)) → ((((∀ n23 : Nat, (((n15 + n23) = n18) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n15 + n23) = n18) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n18) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n18) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n15) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n15) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n15) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n20) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n15) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ (n26 * n3)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + (n26 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n15) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n15) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n23 : Nat, ((n0 = ((n23 * (Nat.succ ((Nat.succ n10) * n1))) + n22)) → False)) → False) → False)) → False) → ((n17 = (((n19 * n20) * n21) * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n18 : Nat, ((((Nat.succ (n10 + n15)) + n18) = n2) → False)) → False) → False) → (n17 = 0)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n6 + n7)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n4)) → ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((((∃ n13 : Nat, ((n5 + n13) = n2)) → ((n5 + n9) = n2)) ∧ ((∃ n13 : Nat, ((n2 + n13) = n5)) → (n9 = 0))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n5) * n1))) + n10)))) ∧ ((((∃ n13 : Nat, (((Nat.succ n2) + n13) = n5)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n5 + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n5 + n13) = n2) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n5)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n5) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * (Nat.succ n3))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ n3)))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (n6 = ((n10 * n11) * n12)))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((((∃ n13 : Nat, ((n5 + n13) = n2)) → ((n5 + n9) = n2)) ∧ ((∃ n13 : Nat, ((n2 + n13) = n5)) → (n9 = 0))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n5) * n1))) + n10)))) ∧ ((((∃ n13 : Nat, (((Nat.succ n2) + n13) = n5)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n5 + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n5 + n13) = n2) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n5)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n5) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n5) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n3)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n3))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (n7 = ((n10 * n11) * n12)))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ (n5 + n11)) + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((((∃ n19 : Nat, ((n5 + n19) = n2)) → ((n5 + n14) = n2)) ∧ ((∃ n19 : Nat, ((n2 + n19) = n5)) → (n14 = 0))) ∧ ((((∃ n19 : Nat, (((Nat.succ n2) + n19) = n5)) → (n15 = 0)) ∧ ((∃ n19 : Nat, ((n5 + n19) = n2)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n5 + n19) = n2) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n2)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n2) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n2) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n5)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n5) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n5) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n15) = n20))))))))))) ∧ ((((∃ n19 : Nat, (((Nat.succ n14) + n19) = n11)) → (n16 = 0)) ∧ ((∃ n19 : Nat, ((n11 + n19) = n14)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n11 + n19) = n14) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n14)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n14) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n11)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n11) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n11) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n16) = n20))))))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n11)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n3)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n3))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n11) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n17)))))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n5) * n1))) + n18)))) ∧ (n13 = (((n15 * n16) * n17) * n18))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ (n5 + n11)) + n14) = n2)) → False) → (n13 = 0))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) → (n6 = (n7 + n8)))))))))) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n5)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((((∃ n17 : Nat, ((n10 + n17) = n2)) → ((n10 + n13) = n2)) ∧ ((∃ n17 : Nat, ((n2 + n17) = n10)) → (n13 = 0))) ∧ (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n14)))) ∧ ((((∃ n17 : Nat, (((Nat.succ n2) + n17) = n10)) → (n15 = 0)) ∧ ((∃ n17 : Nat, ((n10 + n17) = n2)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n10 + n17) = n2) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n2)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n2) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n2) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n15) = n18))))))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * (Nat.succ n3))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ n3)))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (n12 = ((n14 * n15) * n16)))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n6)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((((∃ n17 : Nat, ((n10 + n17) = n2)) → ((n10 + n13) = n2)) ∧ ((∃ n17 : Nat, ((n2 + n17) = n10)) → (n13 = 0))) ∧ (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n14)))) ∧ ((((∃ n17 : Nat, (((Nat.succ n2) + n17) = n10)) → (n15 = 0)) ∧ ((∃ n17 : Nat, ((n10 + n17) = n2)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n10 + n17) = n2) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n2)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n2) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n2) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n15) = n18))))))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * n3)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n3))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (n12 = ((n14 * n15) * n16)))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n4)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n12)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n2)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((((∃ n18 : Nat, (((Nat.succ (n10 + n15)) + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((((∃ n23 : Nat, ((n10 + n23) = n2)) → ((n10 + n18) = n2)) ∧ ((∃ n23 : Nat, ((n2 + n23) = n10)) → (n18 = 0))) ∧ ((((∃ n23 : Nat, (((Nat.succ n2) + n23) = n10)) → (n19 = 0)) ∧ ((∃ n23 : Nat, ((n10 + n23) = n2)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n10 + n23) = n2) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n2)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n2) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n2) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n10)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n10) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n10) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n19) = n24))))))))))) ∧ ((((∃ n23 : Nat, (((Nat.succ n18) + n23) = n15)) → (n20 = 0)) ∧ ((∃ n23 : Nat, ((n15 + n23) = n18)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n15 + n23) = n18) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n18)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n18) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n15)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n15) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n15) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n20) = n24))))))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n15)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ (n26 * n3)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + (n26 * n3))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n15) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n15) * n24))) + n21)))))))) ∧ (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n23 : Nat, (n0 = ((n23 * (Nat.succ ((Nat.succ n10) * n1))) + n22)))) ∧ (n17 = (((n19 * n20) * n21) * n22))))))))))))) ∧ (((∃ n18 : Nat, (((Nat.succ (n10 + n15)) + n18) = n2)) → False) → (n17 = 0))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → (n5 = (n6 + n7)))))))))))))) :=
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
