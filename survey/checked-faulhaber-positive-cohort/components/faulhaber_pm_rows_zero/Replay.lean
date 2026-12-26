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
all 618"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
+ 51 1
* 51 5
s 325
= 324 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 0
= 17 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
+ 229 1
= 340 326
imp 341 89
all 342
imp 343 89
+ 331 107
= 17 345
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
= 7 0
imp 353 89
all 354
imp 355 89
v n9
s 357
* 358 5
s 359
= 340 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 107
= 17 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
v n10
= 7 374
imp 375 89
all 376
imp 377 89
v n8
+ 379 107
s 380
+ 381 1
v n14
= 382 383
imp 384 89
all 385
imp 386 89
v n13
+ 388 1
v n19
= 389 390
imp 391 89
all 392
imp 393 89
v n12
+ 395 122
v n18
= 396 397
imp 394 398
+ 390 1
= 400 388
imp 401 89
all 402
imp 403 89
= 122 0
imp 404 405
imp 406 89
imp 399 407
imp 408 89
s 390
+ 410 1
= 411 388
imp 412 89
all 413
imp 414 89
= 107 0
imp 415 416
v n16
+ 418 107
v n22
= 419 420
s 51
+ 422 1
= 423 326
imp 424 89
all 425
imp 426 89
+ 331 51
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 427 433
imp 434 89
v n27
= 155 436
imp 437 89
all 438
imp 439 89
* 154 5
s 441
+ 442 1
s 154
* 444 107
s 445
= 443 446
imp 447 89
all 448
imp 449 89
* 1 446
+ 451 441
= 122 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 450 457
imp 458 89
imp 275 459
imp 440 460
all 461
all 462
+ 209 1
v n25
s 465
* 466 5
s 467
= 464 468
imp 469 89
all 470
imp 471 89
* 1 468
+ 473 208
= 17 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
imp 463 482
imp 483 89
imp 484 89
imp 435 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
v n21
= 155 494
imp 495 89
all 496
imp 497 89
imp 498 460
all 499
all 500
* 410 5
s 502
= 207 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 122
= 17 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
imp 516 89
imp 501 517
imp 518 89
imp 519 89
imp 435 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
= 155 379
imp 529 89
all 530
imp 531 89
imp 532 460
all 533
all 534
v n6
s 536
* 537 5
s 538
= 340 539
imp 540 89
all 541
imp 542 89
* 1 539
+ 544 107
= 17 545
imp 546 89
all 547
imp 548 89
imp 549 89
imp 543 550
imp 551 89
imp 552 89
imp 535 553
imp 554 89
imp 555 89
imp 435 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
v n7
* 59 565
= 566 17
imp 567 89
imp 564 568
imp 569 89
imp 570 89
imp 528 571
imp 572 89
imp 573 89
imp 493 574
imp 575 89
imp 576 89
imp 421 577
imp 578 89
imp 579 89
all 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 394 591
imp 592 89
imp 417 593
imp 594 89
= 464 379
imp 596 89
all 597
imp 598 89
= 17 0
imp 599 600
+ 379 1
= 602 208
imp 603 89
all 604
imp 605 89
v n11
+ 607 107
= 608 379
= 155 388
imp 610 89
all 611
imp 612 89
imp 613 460
all 614
all 615
s 607
* 617 5
s 618
= 464 619
imp 620 89
all 621
imp 622 89
* 1 619
+ 624 208
= 17 625
imp 626 89
all 627
imp 628 89
imp 629 89
imp 623 630
imp 631 89
imp 632 89
imp 616 633
imp 634 89
imp 635 89
imp 435 636
imp 637 89
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
= 155 418
imp 645 89
all 646
imp 647 89
imp 648 460
all 649
all 650
s 383
* 652 5
s 653
= 207 654
imp 655 89
all 656
imp 657 89
* 1 654
+ 659 122
= 17 660
imp 661 89
all 662
imp 663 89
imp 664 89
imp 658 665
imp 666 89
imp 667 89
imp 651 668
imp 669 89
imp 670 89
imp 435 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
* 59 536
= 680 17
imp 681 89
imp 564 682
imp 683 89
imp 684 89
imp 679 685
imp 686 89
imp 687 89
imp 644 688
imp 689 89
imp 690 89
imp 609 691
imp 692 89
imp 693 89
all 694
imp 695 89
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 606 705
imp 706 89
imp 601 707
imp 708 89
= 155 395
imp 710 89
all 711
imp 712 89
* 5 420
s 714
+ 715 1
= 716 446
imp 717 89
all 718
imp 719 89
+ 451 714
= 122 721
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
imp 275 728
imp 713 729
all 730
all 731
s 374
* 733 5
s 734
= 207 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 122
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
imp 748 89
imp 732 749
imp 750 89
imp 751 89
imp 435 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 757 89
all 758
imp 759 89
s 388
v n20
* 761 762
s 763
= 7 764
imp 765 89
all 766
imp 767 89
* 1 764
+ 769 5
= 494 770
imp 771 89
all 772
imp 773 89
imp 774 89
imp 768 775
imp 776 89
* 107 17
* 778 5
* 779 1
= 208 780
imp 781 89
imp 777 782
imp 783 89
imp 784 89
imp 760 785
imp 786 89
imp 787 89
imp 709 788
imp 789 89
imp 790 89
imp 595 791
imp 792 89
imp 793 89
imp 409 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 387 811
imp 387 89
imp 813 169
imp 814 89
imp 812 815
imp 816 89
s 18
+ 818 1
s 229
* 820 122
s 821
= 819 822
imp 823 89
all 824
imp 825 89
* 1 822
+ 827 18
= 208 828
imp 829 89
all 830
imp 831 89
imp 832 89
imp 826 833
imp 834 89
imp 835 89
imp 817 836
imp 837 89
imp 838 89
imp 304 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
imp 378 847
all 848
imp 849 89
imp 373 850
imp 851 89
imp 852 89
imp 339 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 858 89
all 859
imp 860 89
imp 861 836
imp 862 89
imp 863 89
imp 304 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 356 872
all 873
imp 874 89
imp 352 875
imp 876 89
imp 877 89
imp 339 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
hyp
= 5 0
* 51 17
s 888
= 207 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 122
= 107 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
= 7 889
imp 903 89
all 904
imp 905 89
+ 894 5
= 107 907
imp 908 89
all 909
imp 910 89
imp 911 89
imp 906 912
imp 913 89
= 107 1
imp 914 915
imp 902 916
* 51 107
s 918
= 155 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 17
= 122 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
= 7 919
imp 933 89
all 934
imp 935 89
+ 924 5
= 122 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 944 99
imp 932 945
all 946
= 536 297
imp 948 89
all 949
imp 950 89
imp 951 89
imp 295 952
imp 953 89
= 536 309
imp 955 89
all 956
imp 957 89
imp 958 89
imp 308 959
imp 960 89
imp 961 99
imp 954 962
all 963
all 964
all 965
spec 322 5 886
spec 966 1 967
spec 320 0 968
spec 947 17 969
spec 917 0 970
mp 352 971 886
mp 339 972 886
intro 973
mp 874 886 886
intro 975
intro 976
mp 876 886 977
intro 978
dne 979
mp 874 974 980
intro 981
mp 352 886 886
intro 983
intro 984
mp 876 886 985
intro 986
dne 987
mp 352 982 988
intro 989
mp 877 886 886
intro 991
intro 992
mp 879 886 993
intro 994
dne 995
mp 877 990 996
intro 997
mp 339 886 886
intro 999
intro 1000
mp 879 886 1001
intro 1002
dne 1003
mp 339 998 1004
intro 1005
mp 880 1006 886
mp 600 886 1007
intro 1008
gen 1009
mp 882 886 1010
intro 1011
dne 1012
mp 887 886 1013
intro 1014
gen 1015
mp 885 886 1016
intro 1017
dne 1018
intro 1019
gen 1020
gen 1021
gen 1022
gen 1023
gen 1024
gen 1025
intro 1026
* 291 1
+ 1028 5
= 1029 208
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 308 1034
imp 1035 89
+ 1028 17
= 1037 208
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 295 1042
imp 1043 89
* 206 208
s 1045
= 340 1046
imp 1047 89
all 1048
imp 1049 89
* 1046 1
+ 1051 107
= 1052 536
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
= 7 1046
imp 1060 89
all 1061
imp 1062 89
+ 1051 5
= 1064 536
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
= 17 1
imp 1071 1072
imp 1059 1073
* 209 536
s 1075
= 155 1076
imp 1077 89
all 1078
imp 1079 89
* 1076 1
+ 1081 17
= 1082 565
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1080 1087
imp 1088 89
= 7 1076
imp 1090 89
all 1091
imp 1092 89
+ 1081 5
= 1094 565
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 1101 99
imp 1089 1102
all 1103
= 235 379
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 233 1109
imp 1110 89
= 247 379
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 246 1116
imp 1117 89
imp 1118 99
imp 1111 1119
all 1120
all 1121
spec 259 122 886
spec 1122 261 1123
spec 1104 5 1124
spec 1074 1 1125
* 1 1046
+ 1127 5
= 536 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1063 1133
imp 1134 89
imp 1135 1071
* 154 536
s 1137
= 7 1138
imp 1139 89
all 1140
imp 1141 89
* 1 1138
+ 1143 5
= 565 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1142 1149
imp 1150 89
* 1138 1
+ 1152 5
= 1153 565
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1142 1158
imp 1159 89
imp 1151 1160
all 1161
= 379 268
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 266 1167
imp 1168 89
= 277 379
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 266 1174
imp 1175 89
imp 1169 1176
all 1177
all 1178
spec 288 122 886
spec 1179 107 1180
spec 1162 17 1181
spec 1136 5 1182
mp 304 1183 886
mp 1044 1126 1184
spec 1136 1 1182
mp 316 1186 886
mp 1036 1185 1187
intro 1188
intro 1189
gen 1190
gen 1191
gen 1192
gen 1193
gen 1194
mp 323 1027 1195
intro 1196
mp 266 886 886
intro 1198
intro 1199
mp 274 886 1200
intro 1201
dne 1202
mp 266 886 1203
mp 272 886 886
intro 1205
intro 1206
mp 274 886 1207
intro 1208
dne 1209
spec 1039 1 886
* 291 5
+ 1212 17
= 1213 1
= 1 208
refl 122
law 1216
subst 1215 122 268 886 1217
= 1213 42
= 1028 296
spec 66 262 886
spec 1220 1 1221
refl 277
law 1223
subst 1219 276 267 1222 1224
subst 1214 268 122 1218 1225
mp 278 1211 1226
intro 1227
mp 1041 886 1228
intro 1229
gen 1230
mp 271 1210 1231
intro 1232
dne 1233
mp 281 1204 1234
intro 1235
intro 1236
gen 1237
gen 1238
gen 1239
gen 1240
mp 289 1197 1241
intro 1242
imp 219 89
all 1244
= 107 17
+ 214 17
= 215 1247
+ 1 122
+ 1 107
= 1249 1250
= 122 107
imp 1251 1252
+ 1 208
= 1254 13
= 208 5
imp 1255 1256
all 1257
spec 46 107 886
spec 1258 17 1259
spec 1253 214 1260
* 209 17
+ 1262 122
= 1263 1
= 536 1
* 209 1
+ 1266 107
+ 1262 107
= 1267 1268
= 1 5
= 1 17
= 8 107
imp 1272 89
all 1273
imp 1274 89
imp 1275 1072
imp 116 1276
spec 197 5 886
spec 1277 1 1278
= 340 209
imp 1280 89
all 1281
imp 1282 89
= 207 537
imp 1284 89
all 1285
imp 1286 89
* 209 5
+ 1288 107
= 1289 536
+ 1266 122
= 1291 536
imp 1292 182
imp 1290 1293
imp 1287 1294
s 565
= 464 1296
imp 1297 89
all 1298
imp 1299 89
+ 538 122
= 1301 565
* 537 1
+ 1303 208
= 1304 565
imp 1305 182
imp 1302 1306
imp 1300 1307
all 1308
+ 537 1
s 379
= 1310 1311
imp 1312 89
all 1313
imp 1314 89
* 1296 5
+ 1316 208
= 1317 379
* 1296 1
+ 1319 17
= 1320 379
imp 1321 182
imp 1318 1322
imp 1315 1323
all 1324
all 1325
= 207 358
imp 1327 89
all 1328
imp 1329 89
* 1311 5
+ 1331 107
= 1332 357
* 1311 1
+ 1334 17
= 1335 357
imp 1336 182
imp 1333 1337
imp 1330 1338
all 1339
all 1340
all 1341
= 215 374
= 218 374
imp 1344 182
imp 1343 1345
imp 213 1346
all 1347
all 1348
all 1349
all 1350
spec 227 208 886
spec 1351 122 1352
spec 1342 17 1353
spec 1326 107 1354
spec 1309 1 1355
spec 1295 5 1356
mp 1283 1357 886
mp 219 1358 886
mp 216 1359 886
mp 103 1279 1360
= 464 537
imp 1362 89
all 1363
imp 1364 89
= 1263 536
= 1267 536
imp 1367 1275
imp 1366 1368
imp 1365 1369
= 1310 1296
imp 1371 89
all 1372
imp 1373 89
+ 538 208
= 1375 565
+ 1303 122
= 1377 565
imp 1378 182
imp 1376 1379
imp 1374 1380
all 1381
+ 1296 1
= 1383 1311
imp 1384 89
all 1385
imp 1386 89
+ 1316 536
= 1388 379
imp 1389 1322
imp 1387 1390
all 1391
all 1392
spec 1342 107 1353
spec 1393 17 1394
spec 1382 5 1395
spec 1370 1 1396
mp 213 1397 886
mp 216 1398 886
mp 219 1399 886
mp 182 1361 1400
refl 5
law 1402
subst 1271 5 1 1401 1403
refl 1
law 1405
subst 1270 1 5 1404 1406
refl 1247
law 1408
subst 1269 5 1 1407 1409
= 1 1289
refl 218
law 1412
subst 1411 218 208 886 1413
subst 1265 218 1247 1410 1414
subst 1264 208 1247 1415 886
mp 1248 1261 1416
mp 1246 886 1417
intro 1418
gen 1419
mp 1245 886 1420
intro 1421
dne 1422
mp 37 886 1423
intro 1424
gen 1425
mp 238 886 1426
intro 1427
dne 1428
intro 1429
mp 251 886 886
intro 1431
intro 1432
mp 253 886 1433
intro 1434
dne 1435
mp 251 1430 1436
intro 1437
mp 246 886 886
intro 1439
intro 1440
mp 253 886 1441
intro 1442
dne 1443
mp 246 1438 1444
intro 1445
mp 254 1446 886
intro 1447
mp 239 886 886
intro 1449
intro 1450
mp 241 886 1451
intro 1452
dne 1453
mp 239 1448 1454
intro 1455
mp 233 886 886
intro 1457
intro 1458
mp 241 886 1459
intro 1460
dne 1461
mp 233 1456 1462
intro 1463
mp 242 1464 886
intro 1465
intro 1466
gen 1467
gen 1468
gen 1469
gen 1470
mp 260 1243 1471
intro 1472
s 1263
+ 1474 1
= 1475 1263
imp 1476 89
all 1477
imp 1478 89
spec 167 215 886
+ 1289 1
= 1481 1263
imp 1482 89
all 1483
imp 1484 89
= 1475 1289
imp 1486 89
all 1487
imp 1488 89
* 537 107
+ 1490 208
s 1491
+ 1492 1
* 537 17
+ 1494 122
= 1493 1495
imp 1496 89
all 1497
imp 1498 89
+ 1495 1
= 1500 5
imp 1501 89
all 1502
imp 1503 89
= 1493 5
imp 1505 89
all 1506
imp 1507 89
imp 1504 1508
imp 1499 1509
* 1296 122
+ 1511 536
s 1512
+ 1513 1
= 1514 17
imp 1515 89
all 1516
imp 1517 89
= 1514 5
imp 1519 89
all 1520
imp 1521 89
imp 103 1522
imp 1518 1523
all 1524
s 215
spec 120 1526 886
spec 1525 218 1527
spec 1510 215 1528
+ 1262 209
+ 1530 1
= 1531 1289
imp 1532 89
all 1533
imp 1534 89
= 1475 1530
imp 1536 89
all 1537
imp 1538 89
+ 1490 537
= 1493 1540
imp 1541 89
all 1542
imp 1543 89
+ 1540 1
= 1545 5
imp 1546 89
all 1547
imp 1548 89
imp 1549 1508
imp 1544 1550
+ 214 206
spec 1525 1552 1527
spec 1551 218 1553
+ 1262 206
+ 1555 1
= 1556 1530
imp 1557 89
all 1558
imp 1559 89
= 1475 1555
imp 1561 89
all 1562
imp 1563 89
+ 1490 209
= 1493 1565
imp 1566 89
all 1567
imp 1568 89
+ 1565 1
= 1570 5
imp 1571 89
all 1572
imp 1573 89
imp 1574 1508
imp 1569 1575
+ 214 229
spec 1525 1577 1527
spec 1576 1552 1578
= 1526 1577
= 1474 1
imp 1581 1508
spec 105 1526 886
spec 1582 1577 1583
= 1 1555
addS 214 107
law 1586
refl 1577
law 1588
subst 1585 1577 1526 1587 1589
mp 1580 1584 1590
mp 1564 1579 1591
+ 1262 1
= 1593 1262
imp 1594 89
all 1595
imp 1596 89
+ 1490 1
= 1598 1490
imp 1599 89
all 1600
imp 1601 89
= 464 5
imp 1603 89
all 1604
imp 1605 89
+ 1490 5
= 1570 1607
imp 1608 89
all 1609
imp 1610 89
imp 1606 1611
imp 1602 1612
+ 1511 1
= 1614 1511
imp 1615 89
all 1616
imp 1617 89
+ 1511 17
+ 1619 1
+ 1511 5
= 1620 1621
imp 1622 89
all 1623
imp 1624 89
imp 103 1625
imp 1618 1626
all 1627
* 1311 208
+ 1629 1
= 1630 107
imp 1631 89
all 1632
imp 1633 89
+ 1629 17
+ 1635 1
= 1636 130
imp 1637 89
all 1638
imp 1639 89
imp 103 1640
imp 1634 1641
all 1642
all 1643
spec 139 214 886
spec 1644 214 1645
spec 1628 229 1646
spec 1613 206 1647
spec 92 214 886
mp 1597 1648 1649
mp 213 1650 886
mp 1560 1592 1651
mp 1539 1554 1652
+ 1288 1
= 1654 1289
imp 1655 89
all 1656
imp 1657 89
= 1531 1288
imp 1659 89
all 1660
imp 1661 89
= 1545 1494
imp 1663 89
all 1664
imp 1665 89
+ 1494 1
= 1667 5
imp 1668 89
all 1669
imp 1670 89
imp 1671 1549
imp 1666 1672
+ 1511 1296
+ 1674 1
= 1675 17
imp 1676 89
all 1677
imp 1678 89
= 1675 5
imp 1680 89
all 1681
imp 1682 89
imp 103 1683
imp 1679 1684
all 1685
spec 120 1552 886
spec 1686 217 1687
spec 1673 218 1688
* 209 154
+ 1690 1
= 1691 1288
imp 1692 89
all 1693
imp 1694 89
= 1531 1690
imp 1696 89
all 1697
imp 1698 89
* 537 229
= 1545 1700
imp 1701 89
all 1702
imp 1703 89
+ 1700 1
= 1705 5
imp 1706 89
all 1707
imp 1708 89
imp 1709 1549
imp 1704 1710
* 206 6
spec 1686 1712 1687
spec 1711 217 1713
= 1552 1712
= 1530 1
imp 1716 1549
spec 105 1552 886
spec 1717 1712 1718
= 1 1690
mulS 206 5
law 1721
refl 1712
law 1723
subst 1720 1712 1552 1722 1724
mp 1715 1719 1725
mp 1699 1714 1726
= 464 209
imp 1728 89
all 1729
imp 1730 89
= 1310 537
imp 1732 89
all 1733
imp 1734 89
= 340 5
imp 1736 89
all 1737
imp 1738 89
= 1705 538
imp 1740 89
all 1741
imp 1742 89
imp 1739 1743
imp 1735 1744
= 1383 1296
imp 1746 89
all 1747
imp 1748 89
* 1296 17
+ 1750 1
= 1751 1316
imp 1752 89
all 1753
imp 1754 89
imp 103 1755
imp 1749 1756
all 1757
+ 1311 1
= 1759 107
imp 1760 89
all 1761
imp 1762 89
* 1311 17
+ 1764 1
= 1765 143
imp 1766 89
all 1767
imp 1768 89
imp 103 1769
imp 1763 1770
all 1771
all 1772
spec 152 206 886
spec 1773 206 1774
spec 1758 6 1775
spec 1745 1 1776
spec 92 206 886
mp 1731 1777 1778
mp 190 1779 886
mp 1695 1727 1780
mp 1662 1689 1781
= 218 218
spec 1656 17 886
mp 1783 1784 1413
intro 1785
mp 1658 1782 1786
mp 1535 1653 1787
mp 1489 1529 1788
= 218 215
= 1289 1
imp 1791 1504
spec 105 218 886
spec 1792 215 1793
= 1 1263
refl 215
law 1796
subst 1795 215 208 886 1797
subst 1791 208 215 1798 886
mp 1790 1794 1799
mp 1485 1789 1800
mp 1479 1480 1801
intro 1802
imp 182 89
spec 204 1 886
spec 203 5 1805
mp 1804 1806 886
mp 190 1803 1807
intro 1808
dne 1809
intro 1810
intro 1811
intro 1812
gen 1813
gen 1814
gen 1815
gen 1816
gen 1817
gen 1818
mp 228 1473 1819
intro 1820
imp 1270 89
spec 193 1 886
spec 192 5 1823
imp 116 89
imp 1825 1275
spec 184 5 886
spec 1826 1 1827
mp 178 1828 886
mp 182 1824 1829
imp 1072 116
spec 105 5 886
spec 1831 1 1832
subst 1270 1 5 886 1406
mp 99 1833 1834
mp 103 886 1835
intro 1836
mp 1822 1830 1837
intro 1838
gen 1839
gen 1840
mp 205 1821 1841
intro 1842
= 155 17
imp 1844 89
all 1845
imp 1846 89
spec 167 5 886
= 340 17
imp 1849 89
all 1850
imp 1851 89
imp 103 1739
imp 1852 1853
= 207 17
imp 1855 89
all 1856
imp 1857 89
= 207 5
imp 1859 89
all 1860
imp 1861 89
imp 103 1862
imp 1858 1863
all 1864
spec 120 6 886
spec 1865 1 1866
spec 1854 5 1867
imp 1072 89
imp 1869 1739
imp 116 1870
spec 193 5 886
spec 1871 1 1872
mp 103 1873 886
mp 186 1874 886
mp 190 1868 1875
mp 182 1876 886
mp 1847 1848 1877
intro 1878
dne 1879
intro 1880
intro 1881
gen 1882
gen 1883
mp 198 1843 1884
intro 1885
spec 176 1 886
mp 170 1887 886
= 207 107
imp 1889 89
all 1890
imp 1891 89
spec 1890 1 886
+ 206 5
= 1894 1
= 1 107
= 1 128
refl 130
law 1898
subst 1897 130 17 886 1899
refl 17
law 1901
subst 1896 17 130 1900 1902
= 1894 123
subst 1271 5 171 886 1403
+ 51 1250
+ 107 171
+ 122 6
= 1 1908
= 1908 1
+ 107 324
+ 51 5
+ 122 1912
= 1913 1
+ 51 108
+ 122 5
+ 51 1916
= 1917 324
= 123 1249
spec 15 107 886
spec 1919 1 1920
refl 1915
law 1922
subst 1918 108 1250 1921 1923
+ 122 324
+ 51 123
= 1925 1926
+ 208 8
+ 208 1
+ 5 1929
= 1928 1930
all 1931
spec 34 107 886
spec 1932 51 1933
spec 1927 1 1934
subst 1914 1915 1906 1924 1935
= 1908 123
= 6 1
+ 1 51
spec 15 1 886
spec 14 51 1940
+ 5 51
= 1 1942
= 1942 1
+ 1 0
s 1945
+ 5 0
s 1947
= 1948 171
add0 1
law 1950
refl 1946
law 1952
subst 1949 1945 1 1951 1953
addS 1 0
law 1955
subst 1944 1946 171 1954 1956
refl 1939
law 1958
subst 1943 1939 171 1957 1959
subst 1938 1939 324 1941 1960
refl 1907
law 1962
subst 1937 171 324 1961 1963
subst 1910 1911 1906 1936 1964
subst 1909 1907 1906 1965 1963
+ 51 107
+ 1967 1
+ 51 122
+ 1969 5
= 1970 1
+ 1969 1
= 1972 1926
+ 1912 1
+ 51 8
= 1974 1975
all 1976
spec 23 51 886
spec 1977 107 1978
spec 1973 1 1979
subst 1971 1915 1906 1924 1980
= 1894 13
= 206 1
+ 107 51
spec 1919 51 1920
+ 122 51
= 1 1986
= 1986 1
+ 107 0
s 1989
+ 122 0
s 1991
= 1992 171
add0 107
law 1994
refl 1990
law 1996
subst 1993 1989 107 1995 1997
addS 107 0
law 1999
subst 1988 1990 229 1998 2000
refl 1984
law 2002
subst 1987 1984 229 2001 2003
subst 1983 1984 1967 1985 2004
refl 340
law 2006
subst 1982 229 1967 2005 2007
subst 1895 1968 1906 1981 2008
subst 1895 1906 1907 1966 2009
subst 1904 171 5 1905 2010
subst 1895 130 17 1903 2011
mp 1849 1893 2012
intro 2013
mp 1892 886 2014
intro 2015
gen 2016
mp 174 1888 2017
intro 2018
dne 2019
mp 1852 886 2020
intro 2021
= 107 108
subst 1270 1 0 886 1406
= 1 1989
+ 17 0
add0 17
law 2027
refl 2026
law 2029
subst 2025 2026 17 2028 2030
subst 2023 0 1 2024 2031
subst 915 25 5 886 2032
mp 37 886 2033
intro 2034
dne 2035
mp 1852 886 2036
intro 2037
mp 170 2022 2038
intro 2039
dne 2040
mp 1852 886 2041
intro 2042
gen 2043
mp 102 886 2044
intro 2045
dne 2046
intro 2047
intro 2048
gen 2049
gen 2050
mp 194 1886 2051
intro 2052
imp 190 89
= 8 154
imp 2055 89
all 2056
imp 2057 89
imp 2054 2058
all 2059
imp 184 2060
all 2061
imp 97 89
= 8 0
imp 2064 89
all 2065
imp 2066 89
imp 2063 2067
all 2068
ind 184
spec 97 1 886
mp 97 886 2071
intro 2072
dne 2073
intro 2074
gen 2075
mp 2069 2070 2076
= 25 229
imp 2078 89
all 2079
imp 2080 89
= 8 206
imp 2082 89
all 2083
imp 2084 89
spec 161 1 886
spec 160 17 2086
= 123 5
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
= 8 122
imp 2093 89
all 2094
imp 2095 89
imp 2092 2096
spec 2097 1 886
= 207 6
imp 2099 89
all 2100
imp 2101 89
imp 2091 2102
spec 161 17 886
spec 2103 1 2104
mp 116 2105 886
subst 1862 171 5 1905 2106
mp 1852 886 2107
intro 2108
mp 1825 2098 2109
mp 1275 2087 2110
subst 2085 171 5 1905 2111
mp 2081 886 2112
intro 2113
gen 2114
mp 174 1888 2115
intro 2116
dne 2117
mp 2058 886 2118
intro 2119
= 8 229
imp 2121 89
all 2122
imp 2123 89
spec 97 6 886
subst 2124 0 1 2024 2125
mp 2058 886 2126
intro 2127
mp 170 2120 2128
intro 2129
dne 2130
intro 2131
gen 2132
intro 2133
gen 2134
mp 2062 2077 2135
mp 185 2053 2136
intro 2137
= 171 0
imp 2139 89
= 6 171
imp 2141 89
all 2142
imp 2143 89
imp 2140 2144
imp 176 2145
all 2146
= 0 0
imp 2148 89
= 0 171
imp 2150 89
all 2151
imp 2152 89
imp 2149 2153
ind 176
refl 0
law 2156
mp 2148 886 2157
intro 2158
dne 2159
intro 2160
mp 2154 2155 2161
= 171 171
spec 2142 1 886
refl 171
law 2165
mp 2163 2164 2166
intro 2167
intro 2168
intro 2169
gen 2170
mp 2147 2162 2171
mp 177 2138 2172
intro 2173
nz 1
law 2175
+ 5 171
= 2177 1947
+ 1 6
= 2179 1945
= 6 0
imp 2180 2181
+ 1 154
= 2183 13
= 154 5
imp 2184 2185
all 2186
spec 46 171 886
spec 2187 0 2188
spec 2182 5 2189
+ 17 6
= 2191 1
+ 154 5
= 2193 1
= 1 2026
add0 5
law 2196
refl 1947
law 2198
subst 2195 1947 5 2197 2199
subst 2194 5 1947 2200 886
+ 51 13
= 1 2193
+ 51 17
+ 2204 5
= 2205 1
+ 51 18
= 2207 324
= 25 42
spec 15 5 886
spec 2209 1 2210
refl 1975
law 2212
subst 2208 8 13 2211 2213
+ 2204 1
+ 51 25
= 2215 2216
spec 1977 5 1978
spec 2217 1 2218
subst 2206 1975 2202 2214 2219
= 2193 13
= 154 1
spec 2209 51 2210
+ 17 51
= 1 2224
= 2224 1
s 2026
= 2227 171
refl 1948
law 2229
subst 2228 1947 5 2197 2230
addS 5 0
law 2232
subst 2226 1948 6 2231 2233
refl 1942
law 2235
subst 2225 1942 6 2234 2236
subst 2222 1942 1912 2223 2237
refl 7
law 2239
subst 2221 6 1912 2238 2240
subst 2194 1974 2202 2220 2241
subst 2203 7 2202 2242 2240
+ 5 324
+ 17 1912
= 2245 1
+ 17 324
= 2247 2216
+ 107 8
+ 5 108
= 2249 2250
all 2251
spec 34 5 886
spec 2252 51 2253
spec 2248 1 2254
subst 2246 1975 2202 2214 2255
= 2191 25
refl 2177
law 2258
subst 2257 171 324 1961 2259
subst 2192 2244 2202 2256 2260
subst 2192 2202 7 2243 2261
subst 2192 7 1947 2201 2262
mp 2178 2190 2263
mp 2139 2176 2264
mp 89 886 2265
intro 2266
gen 2267
mp 165 886 2268
intro 2269
dne 2270
intro 2271
gen 2272
mp 168 2174 2273
intro 2274
= 340 154
imp 2276 89
all 2277
imp 2278 89
spec 2277 1 886
+ 229 5
= 2281 171
= 1 130
refl 25
law 2284
subst 2283 25 5 886 2285
subst 1271 5 25 2286 1403
= 2281 1
+ 51 42
s 25
s 130
= 1 2291
= 2291 1
+ 42 51
+ 5 107
+ 2295 51
= 2296 1
+ 1 2204
= 2244 1975
spec 34 1 886
spec 33 51 2300
spec 2299 17 2301
+ 1 2224
+ 5 1984
= 2304 8
= 108 1250
spec 15 17 886
spec 2306 51 2307
refl 2303
law 2309
subst 2305 2224 2204 2308 2310
+ 2295 1
= 2312 2250
spec 23 1 886
spec 22 17 2314
spec 2313 51 2315
subst 2297 2303 2298 2311 2316
subst 2297 2298 2289 2302 2317
s 42
= 1 2296
+ 42 0
s 2321
+ 2295 0
s 2323
= 2324 171
add0 42
law 2326
refl 2322
law 2328
subst 2325 2321 42 2327 2329
addS 42 0
law 2331
subst 2297 2322 2319 2330 2332
refl 2294
law 2334
subst 2320 2294 2319 2333 2335
= 2291 171
spec 2306 1 2307
refl 2290
law 2339
subst 2337 25 42 2338 2340
subst 2293 2319 2294 2336 2341
subst 2293 2294 2289 2318 2342
subst 2292 2290 2289 2343 2340
+ 1967 5
= 2345 1
+ 51 130
= 2347 324
refl 2216
law 2349
subst 2348 25 42 2338 2350
= 1968 1915
spec 1977 17 1978
spec 2352 1 2353
subst 2346 2216 2289 2351 2354
= 2281 13
= 229 1
= 1 1984
= 1984 1
= 1990 171
refl 2227
law 2361
subst 2360 2026 17 2028 2362
addS 17 0
law 2364
subst 2359 2227 154 2363 2365
refl 2224
law 2367
subst 2358 2224 154 2366 2368
subst 2357 2224 2204 2308 2369
refl 155
law 2371
subst 2356 154 2204 2370 2372
subst 2288 2215 2289 2355 2373
subst 2288 2289 2290 2344 2374
subst 2282 25 5 2287 2375
mp 156 2280 2376
intro 2377
mp 2279 886 2378
intro 2379
gen 2380
mp 102 886 2381
intro 2382
dne 2383
intro 2384
gen 2385
gen 2386
mp 162 2275 2387
intro 2388
* 208 107
+ 2390 1
= 2391 141
imp 2392 89
all 2393
imp 2394 89
* 536 122
+ 2396 1
= 2397 2390
imp 2398 89
all 2399
imp 2400 89
* 5 107
* 122 1
+ 2402 2403
+ 2390 2404
= 2405 141
spec 2399 2404 886
* 17 122
+ 2408 64
+ 2396 2409
* 1 107
= 2410 2411
+ 208 5
+ 536 17
= 1 2414
refl 2413
law 2416
subst 2415 2413 122 886 2417
subst 1215 122 2413 2418 1217
* 2414 5
+ 2408 2420
+ 2396 2421
* 2414 1
= 2422 2423
= 1 1916
refl 108
law 2426
subst 2425 108 17 886 2427
subst 1896 17 108 2428 1902
= 2422 1
* 1 208
* 107 208
+ 2402 2432
+ 2431 2433
+ 64 2434
* 2413 108
* 2414 1916
= 1 2437
= 2437 1
+ 5 208
* 2440 1250
+ 17 536
+ 5 122
* 2442 2443
= 2444 1
+ 64 2402
+ 2431 2432
+ 2446 2447
* 5 17
+ 2449 2408
* 5 536
* 122 536
+ 2451 2452
+ 2450 2453
= 2454 1
+ 2402 2447
+ 64 2456
+ 2408 2453
+ 2449 2458
+ 2449 1
= 2459 2460
+ 2451 1
+ 2408 2462
+ 2408 1
+ 2451 2464
= 2463 2465
+ 2432 8
+ 2432 1
+ 5 2468
= 2467 2469
all 2470
spec 34 2402 886
spec 2471 2431 2472
spec 2466 2432 2473
refl 2457
law 2475
subst 2461 2456 2434 2474 2476
+ 2450 1
+ 2449 2464
= 2478 2479
* 17 107
+ 2481 5
+ 2482 1
+ 2481 8
= 2483 2484
all 2485
spec 23 64 886
spec 2486 2402 2487
spec 2480 2447 2488
subst 2455 2457 2435 2477 2489
* 5 1250
* 208 1250
+ 2491 2492
* 17 2443
* 536 2443
+ 2494 2495
= 2496 1
+ 2446 2492
+ 2450 2495
= 2499 2478
= 2495 1
* 208 1
+ 2502 2390
* 536 5
+ 2504 2396
= 2505 1
+ 2431 2390
+ 2451 2396
= 2508 2462
* 536 1
* 1 536
= 2510 2511
spec 66 208 886
spec 2512 107 2513
refl 2507
law 2515
subst 2509 2390 2432 2514 2516
+ 1 2396
= 2505 2518
spec 2512 1 2513
refl 2503
law 2521
subst 2519 2502 2431 2520 2522
subst 2506 2507 2447 2517 2523
* 536 8
+ 2504 2510
= 2525 2526
* 565 8
* 565 5
* 565 1
+ 2529 2530
= 2528 2531
all 2532
spec 74 208 886
spec 2533 1 2534
spec 2527 107 2535
subst 2501 2503 2447 2524 2536
refl 2498
law 2538
subst 2500 2492 2447 2537 2539
+ 1 2495
= 2496 2541
= 2494 1
+ 59 2402
+ 69 2408
+ 1 2408
= 2545 2546
* 1 17
= 70 2548
spec 66 5 886
spec 2549 1 2550
refl 2544
law 2552
subst 2547 59 64 2551 2553
* 107 8
* 107 1
+ 143 2556
= 2555 2557
all 2558
spec 74 5 886
spec 2559 1 2560
spec 72 107 2561
subst 2543 2544 2446 2554 2562
refl 2493
law 2564
subst 2542 2491 2446 2563 2565
subst 2497 2498 2448 2540 2566
* 2442 1
+ 70 2510
= 2568 2569
* 130 1
+ 2556 59
= 2571 2572
all 2573
spec 80 5 886
spec 2574 208 2575
spec 2570 1250 2576
subst 2445 2493 2448 2567 2577
subst 2445 2448 2435 2490 2578
* 2440 108
* 2442 1916
= 2581 2568
refl 2580
law 2583
subst 2582 108 1250 1921 2584
* 1 1916
= 2437 2586
+ 536 1
+ 1 536
= 2588 2589
spec 15 208 886
spec 2590 5 2591
refl 2436
law 2593
subst 2587 2413 2440 2592 2594
subst 2439 2580 2441 2585 2595
subst 2439 2441 2435 2579 2596
subst 2438 2436 2435 2597 2594
+ 2431 2402
+ 64 2599
+ 2432 2600
+ 2451 2408
+ 2449 2602
+ 2452 2603
= 2604 1
+ 2432 2599
+ 64 2606
+ 2452 2602
+ 2449 2608
= 2609 2460
= 2608 1
+ 2432 2402
+ 2431 2612
+ 2452 2408
+ 2451 2614
= 2615 2462
+ 2452 1
+ 1 2452
= 2617 2618
spec 15 2432 886
spec 2619 2402 2620
refl 2613
law 2622
subst 2616 2612 2433 2621 2623
+ 2452 2462
+ 2451 2617
= 2625 2626
* 208 565
+ 2628 8
+ 2628 1
+ 5 2630
= 2629 2631
all 2632
spec 34 2432 886
spec 2633 2431 2634
spec 2627 2402 2635
subst 2611 2613 2434 2624 2636
refl 2607
law 2638
subst 2610 2606 2434 2637 2639
+ 2452 2460
+ 2449 2617
= 2641 2642
spec 2633 64 2634
spec 2643 2599 2644
subst 2605 2607 2435 2640 2645
* 2413 1
+ 2402 2647
+ 2432 2648
+ 2452 2421
= 2650 2617
= 2421 1
+ 64 2431
+ 2402 2653
+ 2449 2451
+ 2408 2655
= 2656 1
+ 2402 2431
+ 64 2658
+ 2408 2451
+ 2449 2660
= 2661 2460
= 2464 2546
spec 15 2402 886
spec 2663 2431 2664
refl 2659
law 2666
subst 2662 2658 2599 2665 2667
+ 2408 2460
= 2669 2479
spec 2471 64 2472
spec 2670 2431 2671
subst 2657 2659 2600 2668 2672
= 2421 2464
= 2420 1
* 2440 1
* 2442 5
= 2677 1
+ 59 2502
+ 69 2504
= 2680 1
+ 64 2502
+ 2449 2504
= 2683 2460
refl 2682
law 2685
subst 2684 2502 2431 2520 2686
+ 1 2504
= 2680 2688
refl 2679
law 2690
subst 2689 59 64 2551 2691
subst 2681 2682 2653 2687 2692
spec 2570 1 2576
subst 2678 2679 2653 2693 2694
= 2420 64
refl 2647
law 2697
subst 2696 2413 2440 2592 2698
subst 2675 2676 2653 2695 2699
refl 2648
law 2701
subst 2674 2647 2653 2700 2702
subst 2652 2654 2600 2673 2703
refl 2649
law 2705
subst 2651 2648 2600 2704 2706
+ 1 2421
= 2422 2708
+ 2390 2648
refl 2710
law 2711
subst 2709 2390 2432 2514 2712
subst 2430 2649 2601 2707 2713
subst 2430 2601 2435 2646 2714
subst 2430 2435 2436 2598 2715
subst 2424 108 17 2429 2716
subst 2412 2413 122 2419 2717
mp 2406 2407 2718
intro 2719
mp 2401 886 2720
intro 2721
gen 2722
mp 111 886 2723
intro 2724
dne 2725
mp 2395 886 2726
intro 2727
gen 2728
mp 126 886 2729
intro 2730
dne 2731
intro 2732
intro 2733
gen 2734
gen 2735
gen 2736
gen 2737
mp 153 2389 2738
intro 2739
+ 208 107
+ 2741 1
= 2742 128
imp 2743 89
all 2744
imp 2745 89
+ 536 122
+ 2747 1
= 2748 2741
imp 2749 89
all 2750
imp 2751 89
+ 2741 8
= 2753 128
spec 2750 8 886
+ 2747 18
= 2756 1250
+ 2414 1
= 2756 2758
= 2756 1
+ 107 208
+ 5 2761
+ 1 2762
+ 2413 108
+ 2414 1916
= 1 2765
= 2765 1
+ 2440 1250
+ 2442 2443
= 2769 1
+ 1 2761
+ 5 2771
spec 2252 1 2253
spec 32 2761 2773
+ 208 1250
+ 5 2775
+ 536 2443
+ 17 2777
= 2778 25
= 2777 1
+ 1 2741
+ 5 2747
= 2782 8
spec 2590 107 2591
refl 2781
law 2785
subst 2783 2741 2761 2784 2786
+ 536 8
+ 5 2588
= 2788 2789
+ 565 8
+ 565 1
+ 5 2792
= 2791 2793
all 2794
spec 34 208 886
spec 2795 1 2796
spec 2790 107 2797
subst 2780 2781 2771 2787 2798
refl 2776
law 2800
subst 2779 2775 2771 2799 2801
+ 2442 1
+ 17 2588
= 2803 2804
+ 130 1
= 2806 2249
all 2807
spec 23 5 886
spec 2808 208 2809
spec 2805 1250 2810
subst 2770 2776 2772 2802 2811
subst 2770 2772 2763 2774 2812
+ 2440 108
+ 2442 1916
= 2815 2803
refl 2814
law 2817
subst 2816 108 1250 1921 2818
+ 1 1916
= 2765 2820
refl 2764
law 2822
subst 2821 2413 2440 2592 2823
subst 2767 2814 2768 2819 2824
subst 2767 2768 2763 2813 2825
subst 2766 2764 2763 2826 2823
+ 2761 13
+ 122 536
+ 5 17
+ 2829 2830
= 2831 1
+ 1 2440
+ 107 2833
+ 5 2442
+ 122 2835
= 2836 1
+ 107 2440
+ 1 2838
+ 122 2442
+ 5 2840
= 2841 8
+ 122 25
+ 17 123
= 2843 2844
spec 1932 5 1933
spec 2845 208 2846
refl 2839
law 2848
subst 2842 2838 2762 2847 2849
+ 122 8
+ 5 123
= 2851 2852
spec 1932 1 1933
spec 2853 2440 2854
subst 2837 2839 2763 2850 2855
+ 208 13
+ 107 2857
+ 536 2830
+ 122 2859
= 2860 123
= 2859 1
+ 1 2413
+ 5 2414
= 2864 8
refl 2863
law 2866
subst 2865 2413 2440 2592 2867
spec 2790 5 2797
subst 2862 2863 2833 2868 2869
refl 2858
law 2871
subst 2861 2857 2833 2870 2872
+ 2829 1
+ 122 2588
= 2874 2875
+ 2413 1
= 2877 1928
all 2878
spec 23 107 886
spec 2879 208 2880
spec 2876 13 2881
subst 2832 2858 2834 2873 2882
subst 2832 2834 2763 2856 2883
+ 2761 8
+ 2829 18
= 2886 2874
refl 2885
law 2888
subst 2887 8 13 2211 2889
+ 1 18
= 2756 2891
refl 2753
law 2893
subst 2892 2741 2761 2784 2894
subst 2760 2885 2828 2890 2895
subst 2760 2828 2763 2884 2896
subst 2760 2763 2764 2827 2897
subst 2759 108 17 2429 2898
subst 2757 2413 122 2419 2899
mp 2754 2755 2900
intro 2901
mp 2752 886 2902
intro 2903
gen 2904
mp 111 886 2905
intro 2906
dne 2907
mp 2746 886 2908
intro 2909
gen 2910
mp 126 886 2911
intro 2912
dne 2913
intro 2914
intro 2915
gen 2916
gen 2917
gen 2918
gen 2919
mp 140 2740 2920
intro 2921
= 123 17
imp 2923 89
all 2924
imp 2925 89
= 1929 107
imp 2927 89
all 2928
imp 2929 89
= 2851 17
spec 2928 8 886
+ 208 18
= 2933 1
= 2933 13
= 1 122
+ 208 17
= 1 2937
refl 1916
law 2939
subst 2938 1916 107 886 2940
refl 107
law 2942
subst 2936 107 1916 2941 2943
+ 1 2443
+ 1916 1
+ 2937 5
= 1 2947
= 2947 1
+ 2443 1
+ 17 208
+ 2951 5
= 2952 1
+ 5 1249
spec 32 122 2773
+ 17 2413
= 2956 25
= 1929 1254
spec 15 122 886
spec 2958 1 2959
refl 2852
law 2961
subst 2957 123 1249 2960 2962
+ 2951 1
+ 17 1929
= 2964 2965
spec 2808 122 2809
spec 2966 1 2967
subst 2953 2852 2954 2963 2968
subst 2953 2954 2945 2955 2969
= 2947 13
spec 2958 5 2959
refl 2946
law 2973
subst 2971 1916 2443 2972 2974
subst 2949 2950 2945 2970 2975
subst 2948 2946 2945 2976 2974
+ 122 13
+ 208 2830
= 2979 1
+ 5 2937
= 2981 8
refl 2820
law 2983
subst 2982 1916 2443 2972 2984
all 2790
spec 34 122 886
spec 2986 1 2987
spec 1931 5 2988
subst 2980 2820 2945 2985 2989
= 2933 1929
refl 2851
law 2992
subst 2991 8 13 2211 2993
subst 2934 2978 2945 2990 2994
subst 2934 2945 2946 2977 2995
subst 2935 1916 107 2944 2996
subst 2934 108 17 2429 2997
mp 2931 2932 2998
intro 2999
mp 2930 886 3000
intro 3001
gen 3002
mp 111 886 3003
intro 3004
dne 3005
mp 2926 886 3006
intro 3007
gen 3008
mp 111 886 3009
intro 3010
dne 3011
intro 3012
intro 3013
gen 3014
gen 3015
gen 3016
mp 121 2922 3017
intro 3018
= 1947 1
spec 101 0 886
= 2026 1
subst 3022 5 1 886 2197
mp 3020 3021 3023
intro 3024
intro 3025
gen 3026
gen 3027
mp 106 3019 3028
intro 3029
spec 95 1 886
spec 3 1 886
mp 3 3031 3032
intro 3033
gen 3034
mp 98 3030 3035
intro 3036
= 1945 1
spec 90 0 886
mp 3038 3039 1951
intro 3040
gen 3041
mp 93 3037 3042
intro 3043
* 69 171
* 5 171
* 17 3046
= 3045 3047
imp 84 3048
all 3049
* 59 0
* 1 0
* 5 3052
= 3051 3053
ind 84
* 69 0
= 3056 1
= 0 1
* 5 0
* 17 0
= 3060 70
= 1 3059
mul0 1
law 3063
refl 3052
law 3065
subst 3062 3052 0 3064 3066
refl 3059
law 3068
subst 3061 0 3052 3067 3069
= 1 3060
mul0 5
law 3072
subst 3071 3059 0 3073 3069
subst 3058 3059 3053 3070 3074
mul0 59
law 3076
subst 3057 0 3053 3075 3077
mp 3054 3055 3078
* 778 6
= 3080 1
+ 82 69
+ 779 778
= 3083 1
+ 83 69
* 107 69
+ 3086 778
= 3087 1
+ 59 5
* 17 3089
+ 69 17
* 107 3091
= 3092 2556
* 17 6
= 1 3094
mulS 5 1
law 3096
refl 3046
law 3098
subst 3095 3046 3089 3097 3099
refl 3090
law 3101
subst 3093 3089 3046 3100 3102
= 1 3092
+ 69 1
* 107 3105
+ 3086 2556
= 3106 3107
* 122 8
* 122 5
+ 3110 2403
= 3109 3111
all 3112
spec 74 17 886
spec 3113 59 3114
spec 3108 5 3115
subst 3104 3090 3085 3116 3102
subst 3088 3090 3047 3103 3117
+ 1 778
= 3083 3119
refl 3082
law 3121
subst 3120 82 83 886 3122
subst 3084 3085 3047 3118 3123
mulS 69 1
law 3125
subst 3081 3082 3047 3124 3126
intro 3127
gen 3128
mp 3050 3079 3129
gen 3130
gen 3131
mp 87 3044 3132
intro 3133
+ 107 17
* 3135 5
= 3136 1
* 1 18
* 5 3135
= 3139 1
+ 2548 64
+ 2402 2449
= 3142 1
+ 70 64
+ 143 2449
+ 143 1
= 3145 3146
spec 66 1 886
spec 65 5 3148
refl 3144
law 3150
subst 3147 64 59 3149 3151
+ 1 2449
= 3142 3153
spec 65 17 3148
refl 3141
law 3156
subst 3154 2548 70 3155 3157
subst 3143 3144 77 3152 3158
* 5 108
+ 2402 59
= 3160 3161
spec 74 1 886
spec 73 17 3163
spec 3162 5 3164
subst 3140 3141 77 3159 3165
* 3135 1
* 1 3135
= 3167 3168
spec 66 18 886
spec 3169 1 3170
subst 3137 3138 77 3166 3171
gen 3172
gen 3173
gen 3174
mp 81 3134 3175
intro 3176
* 17 2177
* 17 171
+ 69 3179
= 3178 3180
imp 72 3181
all 3182
* 5 1945
+ 59 3059
= 3184 3185
ind 72
* 17 1947
= 3188 1
= 69 1
+ 59 0
+ 69 0
= 3192 3105
refl 3191
law 3194
subst 3193 0 3059 3074 3195
= 1 3192
add0 59
law 3198
subst 3197 3191 59 3199 3195
subst 3190 3191 3185 3196 3200
= 3188 70
refl 3184
law 3203
subst 3202 1945 1 1951 3204
subst 3189 59 3185 3201 3205
mp 3186 3187 3206
* 107 2191
= 3208 1
* 17 9
* 107 818
= 3211 1
+ 68 17
* 107 18
+ 3214 107
= 3215 1
+ 71 17
+ 778 143
+ 3218 107
= 3219 1
+ 70 17
+ 69 3221
+ 143 107
+ 778 3223
+ 778 1
= 3224 3225
* 107 6
= 1 3227
mulS 17 1
law 3229
refl 3179
law 3231
subst 3228 3179 3221 3230 3232
refl 3222
law 3234
subst 3226 3221 3179 3233 3235
+ 3218 1
+ 778 3146
= 3237 3238
* 122 107
+ 3240 5
+ 3241 1
+ 3240 8
= 3242 3243
all 3244
spec 23 69 886
spec 3245 70 3246
spec 3239 17 3247
subst 3220 3222 3180 3236 3248
= 3215 1250
refl 3213
law 3251
subst 3250 68 71 886 3252
subst 3216 3217 3180 3249 3253
mulS 17 8
law 3255
subst 3212 3213 3180 3254 3256
= 3208 2556
addS 5 1
law 3259
refl 3178
law 3261
subst 3258 2177 9 3260 3262
subst 3209 3210 3180 3257 3263
intro 3264
gen 3265
mp 3183 3207 3266
gen 3267
gen 3268
mp 75 3177 3269
intro 3270
* 171 5
= 3046 3272
imp 65 3273
all 3274
= 3052 48
ind 65
= 3059 1
* 0 5
= 1 3279
spec 49 1 886
refl 48
law 3282
subst 3280 48 0 3281 3283
subst 3278 0 48 3284 3064
mp 3276 3277 3285
= 3094 1
= 3091 1
+ 64 5
* 6 17
= 1 3290
spec 62 1 886
spec 61 5 3292
refl 3272
law 3294
subst 3291 3272 3289 3293 3295
= 3091 42
refl 3089
law 3298
subst 3297 59 64 886 3299
subst 3288 3289 3272 3296 3300
subst 3287 3089 3272 3301 3097
intro 3302
gen 3303
mp 3275 3286 3304
gen 3305
mp 67 3271 3306
intro 3307
* 6 171
+ 3046 171
= 3309 3310
imp 61 3311
all 3312
* 171 0
+ 3052 0
= 3314 3315
ind 61
* 6 0
= 3318 1
+ 3059 0
= 1 3320
add0 3052
law 3322
refl 3315
law 3324
subst 3321 3315 3052 3323 3325
subst 3058 3052 3315 3326 3067
mul0 171
law 3328
subst 3319 0 3315 3327 3329
mp 3316 3317 3330
* 154 6
= 3332 1
+ 58 6
+ 441 154
= 3335 1
+ 60 6
+ 69 5
+ 3338 154
= 3339 1
+ 60 5
s 3341
+ 3338 17
s 3343
= 3344 1
+ 3089 1
s 3346
+ 3091 5
s 3348
= 3349 1
+ 3089 171
+ 3091 6
= 3352 2179
refl 3351
law 3354
subst 3353 3089 3046 3100 3355
= 1 3352
addS 3089 1
law 3358
subst 3357 3351 3347 3359 3355
subst 3350 3351 3310 3356 3360
= 3344 171
+ 3338 1
+ 3105 5
= 3363 3364
+ 778 5
+ 3366 1
+ 3225 5
= 3367 3368
all 3369
spec 29 59 886
spec 3370 1 3371
spec 3365 5 3372
refl 3342
law 3374
subst 3362 3341 3346 3373 3375
subst 3345 3347 3310 3361 3376
addS 60 5
law 3378
subst 3340 3342 3310 3377 3379
= 3335 2183
refl 3334
law 3382
subst 3381 58 60 886 3383
subst 3336 3337 3310 3380 3384
mulS 6 1
law 3386
subst 3333 3334 3310 3385 3387
intro 3388
gen 3389
mp 3313 3331 3390
gen 3391
mp 63 3308 3392
intro 3393
* 51 171
= 3395 171
imp 56 3396
all 3397
* 51 0
= 3399 0
ind 56
mul0 51
law 3402
mp 3400 3401 3403
* 51 6
= 3405 1
+ 55 51
+ 325 51
= 3408 1
+ 55 0
s 3410
+ 325 0
s 3412
= 3413 1
s 55
= 326 171
refl 3415
law 3417
subst 3416 55 1 886 3418
= 3413 171
add0 55
law 3421
refl 3411
law 3423
subst 3420 3410 55 3422 3424
subst 3414 3415 171 3419 3425
addS 55 0
law 3427
subst 3409 3411 171 3426 3428
mulS 51 1
law 3430
subst 3406 3407 171 3429 3431
intro 3432
gen 3433
mp 3398 3404 3434
mp 57 3394 3435
intro 3436
* 5 51
= 3438 1
+ 3052 1
+ 3059 5
= 3441 1
= 3441 13
refl 3440
law 3444
subst 3443 3052 0 3064 3445
subst 3442 2 1 3032 3446
mulS 1 0
law 3448
subst 3439 3440 1 3447 3449
gen 3450
mp 54 3437 3451
intro 3452
* 0 171
= 3454 0
imp 49 3455
all 3456
* 0 0
= 3458 0
ind 49
mul0 0
law 3461
mp 3459 3460 3462
* 0 6
= 3464 1
+ 48 0
+ 3279 0
= 3467 1
add0 48
law 3469
subst 3468 48 0 886 3470
mulS 0 1
law 3472
subst 3465 3466 0 3471 3473
intro 3474
gen 3475
mp 3457 3463 3476
mp 50 3453 3477
intro 3478
= 108 25
imp 3480 1246
= 123 8
= 122 5
imp 3482 3483
all 3484
spec 40 17 886
spec 3485 5 3486
spec 3481 1 3487
= 130 1
= 2295 1
spec 14 5 1940
subst 3490 13 8 3491 886
subst 3489 42 8 3492 2338
mp 36 3488 3493
intro 3494
gen 3495
gen 3496
gen 3497
mp 47 3479 3498
intro 3499
+ 17 171
= 3501 2177
imp 3502 37
imp 38 3503
all 3504
= 1947 1945
imp 3506 99
ind 38
subst 3022 1945 1 1951 886
subst 1072 1947 1 3509 2200
intro 3510
mp 3507 3508 3511
= 2290 9
inj 25 8
law 3514
+ 107 6
= 3516 1
subst 3517 2177 9 3260 886
= 1 3516
addS 17 1
law 3520
refl 3501
law 3522
subst 3519 3501 2290 3521 3523
subst 2293 3501 9 3518 3524
mp 3513 3515 3525
mp 36 886 3526
intro 3527
intro 3528
gen 3529
mp 3505 3512 3530
gen 3531
gen 3532
mp 41 3500 3533
intro 3534
+ 107 18
= 3536 1
+ 3135 5
= 3538 1
+ 2830 1
+ 17 107
+ 3541 1
+ 17 108
= 3542 3543
spec 2808 17 2809
spec 3544 1 3545
= 3538 13
spec 2306 5 2307
refl 19
law 3549
subst 3547 18 2830 3548 3550
subst 3539 3540 31 3546 3551
= 1 3538
+ 3135 1
+ 107 25
= 3554 3555
= 2946 2851
all 3557
spec 23 17 886
spec 3558 5 3559
spec 3556 1 3560
subst 3553 19 20 3561 3550
subst 3537 19 31 3552 3562
gen 3563
gen 3564
gen 3565
mp 35 3535 3566
intro 3567
+ 17 13
+ 130 17
= 1 3570
spec 3558 1 3559
spec 2807 5 3572
refl 26
law 3574
subst 3571 26 3569 3573 3575
= 3536 108
refl 20
law 3578
subst 3577 8 13 2211 3579
subst 3537 3569 26 3576 3580
subst 3539 20 26 3581 3561
gen 3582
gen 3583
gen 3584
mp 30 3568 3585
intro 3586
+ 18 171
+ 17 2177
= 3588 3589
imp 21 3590
all 3591
+ 8 0
+ 5 1945
= 3593 3594
ind 21
+ 18 0
= 3597 1
= 18 25
= 1 1947
refl 1945
law 3601
subst 3600 1945 1 1951 3602
refl 8
law 3604
subst 3599 1 1945 3603 3605
add0 8
law 3607
subst 3598 8 3594 3606 3608
mp 3595 3596 3609
+ 3135 6
= 3611 1
s 19
s 3538
= 3614 1
s 20
s 3536
= 3617 1
+ 17 9
+ 107 818
= 3620 108
= 1 2191
subst 3622 2177 9 3260 2259
refl 3619
law 3624
subst 3621 9 2177 3623 3625
= 1 3620
addS 17 8
law 3628
subst 3627 3619 3616 3629 3625
subst 3618 3619 3589 3626 3630
= 3614 171
refl 3613
law 3633
subst 3632 19 20 886 3634
subst 3615 3616 3589 3631 3635
addS 18 1
law 3637
subst 3612 3613 3589 3636 3638
intro 3639
gen 3640
mp 3592 3610 3641
gen 3642
gen 3643
mp 24 3587 3644
intro 3645
+ 171 5
= 2177 3647
imp 14 3648
all 3649
= 1945 2
ind 14
+ 0 5
= 1 3653
refl 2
law 3655
subst 3654 2 1 3032 3656
subst 3020 1 2 3657 1951
mp 3651 3652 3658
= 818 1
s 13
+ 6 17
= 1 3662
spec 11 1 886
spec 10 5 3664
refl 3647
law 3666
subst 3663 3647 3661 3665 3667
= 818 171
refl 9
law 3670
subst 3669 8 13 886 3671
subst 3660 3661 3647 3668 3672
subst 2192 9 3647 3673 3260
intro 3674
gen 3675
mp 3650 3659 3676
gen 3677
mp 16 3646 3678
intro 3679
+ 6 171
s 2177
= 3681 3682
imp 10 3683
all 3684
+ 171 0
= 3686 1946
ind 10
+ 6 0
= 3689 1
subst 2141 1 1945 3603 2166
add0 171
law 3692
subst 3690 171 1946 3691 3693
mp 3687 3688 3694
+ 154 6
= 3696 1
s 7
s 2193
= 3699 1
s 9
s 818
= 3702 171
refl 3701
law 3704
subst 3703 9 2177 3623 3705
= 3699 171
refl 3698
law 3708
subst 3707 7 9 886 3709
subst 3700 3701 3682 3706 3710
addS 6 1
law 3712
subst 3697 3698 3682 3711 3713
intro 3714
gen 3715
mp 3685 3695 3716
gen 3717
mp 12 3680 3718
intro 3719
+ 0 171
= 3721 171
imp 3 3722
all 3723
+ 0 0
= 3725 0
ind 3
add0 0
law 3728
mp 3726 3727 3729
+ 0 6
= 3731 1
s 2
s 3653
= 3734 171
refl 3733
law 3736
subst 3735 2 1 886 3737
addS 0 1
law 3739
subst 3732 3733 171 3738 3740
intro 3741
gen 3742
mp 3724 3730 3743
mp 4 3720 3744"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = 0) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n4) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((((((∀ n16 : Nat, ((((Nat.succ (n8 + n13)) + n16) = n2) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, ((((((((∀ n21 : Nat, (((n8 + n21) = n2) → False)) → False) → ((n8 + n16) = n2)) → ((((∀ n21 : Nat, (((n2 + n21) = n8) → False)) → False) → (n16 = 0)) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n2) + n21) = n8) → False)) → False) → (n17 = 0)) → ((((∀ n21 : Nat, (((n8 + n21) = n2) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n8 + n21) = n2) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n2) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n2) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n2) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n8) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n8) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n8) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n17) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = n13) → False)) → False) → (n18 = 0)) → ((((∀ n21 : Nat, (((n13 + n21) = n16) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n13 + n21) = n16) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n16) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n16) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n16) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n13) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n13) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n13) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n18) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n13) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * n3)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n13) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n13) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n21 : Nat, ((n0 = ((n21 * (Nat.succ ((Nat.succ n8) * n1))) + n20)) → False)) → False) → False)) → False) → ((n15 = (((n17 * n18) * n19) * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n16 : Nat, ((((Nat.succ (n8 + n13)) + n16) = n2) → False)) → False) → False) → (n15 = 0)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = 0)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n4)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((((∃ n16 : Nat, (((Nat.succ (n8 + n13)) + n16) = n2)) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((((∃ n21 : Nat, ((n8 + n21) = n2)) → ((n8 + n16) = n2)) ∧ ((∃ n21 : Nat, ((n2 + n21) = n8)) → (n16 = 0))) ∧ ((((∃ n21 : Nat, (((Nat.succ n2) + n21) = n8)) → (n17 = 0)) ∧ ((∃ n21 : Nat, ((n8 + n21) = n2)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n8 + n21) = n2) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n2)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n2) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n2) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n8)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n8) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n8) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n17) = n22))))))))))) ∧ ((((∃ n21 : Nat, (((Nat.succ n16) + n21) = n13)) → (n18 = 0)) ∧ ((∃ n21 : Nat, ((n13 + n21) = n16)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n13 + n21) = n16) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n16)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n16) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n16) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n13)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n13) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n13) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n18) = n22))))))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n13)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * n3)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n3))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n13) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n13) * n22))) + n19)))))))) ∧ (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n21 : Nat, (n0 = ((n21 * (Nat.succ ((Nat.succ n8) * n1))) + n20)))) ∧ (n15 = (((n17 * n18) * n19) * n20))))))))))))) ∧ (((∃ n16 : Nat, (((Nat.succ (n8 + n13)) + n16) = n2)) → False) → (n15 = 0))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (n5 = 0)))))))) :=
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
