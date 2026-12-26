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
  peanis_table% "v n6
v n0
+ 0 1
v n8
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
v n3
+ 9 10
v n7
= 11 12
imp 8 13
+ 3 1
= 15 0
imp 16 5
all 17
imp 18 5
z
= 10 20
imp 19 21
imp 22 5
imp 14 23
imp 24 5
s 10
+ 26 1
s 0
v n9
* 28 29
s 30
= 27 31
imp 32 5
all 33
imp 34 5
v n10
* 1 31
+ 37 10
= 36 38
imp 39 5
all 40
imp 41 5
imp 42 5
imp 35 43
imp 44 5
s 3
+ 46 1
= 47 0
imp 48 5
all 49
imp 50 5
v n1
= 52 20
imp 51 53
+ 29 10
v n11
= 55 56
s 20
s 58
+ 59 1
* 58 52
s 61
= 60 62
imp 63 5
all 64
imp 65 5
v n2
* 1 62
+ 68 58
= 67 69
imp 70 5
all 71
imp 72 5
imp 73 5
imp 66 74
imp 75 5
s 67
+ 77 1
v n16
= 78 79
imp 80 5
all 81
imp 82 5
s 52
+ 84 1
* 77 10
s 86
= 85 87
imp 88 5
all 89
imp 90 5
v n4
* 1 87
+ 93 52
= 92 94
imp 95 5
all 96
imp 97 5
imp 98 5
imp 91 99
imp 100 5
* 77 52
s 102
+ 103 1
s 77
* 105 10
s 106
= 104 107
imp 108 5
all 109
imp 110 5
* 1 107
+ 112 102
= 92 113
imp 114 5
all 115
imp 116 5
imp 117 5
imp 111 118
imp 119 5
imp 101 120
imp 83 121
all 122
all 123
s 9
+ 125 1
v n14
s 127
* 128 52
s 129
= 126 130
imp 131 5
all 132
imp 133 5
* 1 130
+ 135 9
= 67 136
imp 137 5
all 138
imp 139 5
imp 140 5
imp 134 141
imp 142 5
imp 143 5
imp 124 144
imp 145 5
imp 146 5
imp 76 147
imp 148 5
imp 149 5
all 150
imp 151 5
imp 152 5
all 153
imp 154 5
= 78 127
imp 156 5
all 157
imp 158 5
imp 159 121
all 160
all 161
s 92
+ 163 1
v n12
s 165
* 166 52
s 167
= 164 168
imp 169 5
all 170
imp 171 5
* 1 168
+ 173 92
= 67 174
imp 175 5
all 176
imp 177 5
imp 178 5
imp 172 179
imp 180 5
imp 181 5
imp 162 182
imp 183 5
imp 184 5
imp 76 185
imp 186 5
imp 187 5
all 188
imp 189 5
imp 190 5
all 191
imp 192 5
= 78 3
imp 194 5
all 195
imp 196 5
imp 197 121
all 198
all 199
* 28 52
s 201
= 27 202
imp 203 5
all 204
imp 205 5
* 1 202
+ 207 10
= 67 208
imp 209 5
all 210
imp 211 5
imp 212 5
imp 206 213
imp 214 5
imp 215 5
imp 200 216
imp 217 5
imp 218 5
imp 76 219
imp 220 5
imp 221 5
all 222
imp 223 5
imp 224 5
all 225
imp 226 5
* 52 1
* 228 9
= 229 67
imp 230 5
imp 227 231
imp 232 5
imp 233 5
imp 193 234
imp 235 5
imp 236 5
imp 155 237
imp 238 5
imp 239 5
imp 57 240
imp 241 5
imp 242 5
all 243
imp 244 5
imp 245 5
all 246
imp 247 5
imp 248 5
all 249
imp 250 5
imp 251 5
all 252
imp 253 5
imp 8 254
imp 255 5
imp 54 256
imp 257 5
* 52 56
s 259
+ 260 1
= 261 107
imp 262 5
all 263
imp 264 5
+ 112 259
= 92 266
imp 267 5
all 268
imp 269 5
imp 270 5
imp 265 271
imp 272 5
imp 101 273
imp 197 274
all 275
all 276
imp 277 216
imp 278 5
imp 279 5
imp 76 280
imp 281 5
imp 282 5
all 283
imp 284 5
imp 285 5
all 286
imp 287 5
* 67 52
* 289 1
= 92 290
imp 291 5
imp 288 292
imp 293 5
imp 294 5
imp 258 295
imp 296 5
imp 297 5
imp 45 298
imp 299 5
imp 300 5
imp 25 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
imp 309 5
all 310
imp 311 5
imp 312 5
all 313
imp 314 5
imp 315 5
all 316
imp 317 5
all 318
all 319
all 320
all 321
all 322
+ 58 1
= 324 62
imp 325 5
all 326
imp 327 5
+ 68 20
= 67 329
imp 330 5
all 331
imp 332 5
imp 333 5
imp 328 334
imp 335 5
* 163 52
s 337
= 27 338
imp 339 5
all 340
imp 341 5
* 1 338
+ 343 10
= 67 344
imp 345 5
all 346
imp 347 5
imp 348 5
imp 342 349
imp 350 5
= 85 9
imp 352 5
all 353
imp 354 5
* 26 92
s 356
= 78 357
imp 358 5
all 359
imp 360 5
* 1 357
+ 362 67
= 9 363
imp 364 5
all 365
imp 366 5
imp 367 5
imp 361 368
imp 369 5
+ 12 1
v n13
= 371 372
imp 373 5
all 374
imp 375 5
+ 0 10
= 377 165
imp 376 378
+ 372 1
= 380 12
imp 381 5
all 382
imp 383 5
imp 384 21
imp 385 5
imp 379 386
imp 387 5
s 12
* 389 127
s 390
= 27 391
imp 392 5
all 393
imp 394 5
v n15
* 1 391
+ 397 10
= 396 398
imp 399 5
all 400
imp 401 5
imp 402 5
imp 395 403
imp 404 5
s 372
+ 406 1
= 407 12
imp 408 5
all 409
imp 410 5
imp 411 53
+ 36 10
= 413 79
v n21
= 78 415
imp 416 5
all 417
imp 418 5
imp 419 121
all 420
all 421
v n19
s 423
* 424 52
s 425
= 126 426
imp 427 5
all 428
imp 429 5
* 1 426
+ 431 9
= 67 432
imp 433 5
all 434
imp 435 5
imp 436 5
imp 430 437
imp 438 5
imp 439 5
imp 422 440
imp 441 5
imp 442 5
imp 76 443
imp 444 5
imp 445 5
all 446
imp 447 5
imp 448 5
all 449
imp 450 5
= 78 396
imp 452 5
all 453
imp 454 5
imp 455 121
all 456
all 457
* 406 52
s 459
= 164 460
imp 461 5
all 462
imp 463 5
* 1 460
+ 465 92
= 67 466
imp 467 5
all 468
imp 469 5
imp 470 5
imp 464 471
imp 472 5
imp 473 5
imp 458 474
imp 475 5
imp 476 5
imp 76 477
imp 478 5
imp 479 5
all 480
imp 481 5
imp 482 5
all 483
imp 484 5
imp 485 234
imp 486 5
imp 487 5
imp 451 488
imp 489 5
imp 490 5
imp 414 491
imp 492 5
imp 493 5
all 494
imp 495 5
imp 496 5
all 497
imp 498 5
imp 499 5
all 500
imp 501 5
imp 502 5
all 503
imp 504 5
imp 376 505
imp 506 5
imp 412 507
imp 508 5
* 52 79
s 510
+ 511 1
= 512 107
imp 513 5
all 514
imp 515 5
+ 112 510
= 92 517
imp 518 5
all 519
imp 520 5
imp 521 5
imp 516 522
imp 523 5
imp 101 524
imp 197 525
all 526
all 527
imp 528 216
imp 529 5
imp 530 5
imp 76 531
imp 532 5
imp 533 5
all 534
imp 535 5
imp 536 5
all 537
imp 538 5
imp 539 292
imp 540 5
imp 541 5
imp 509 542
imp 543 5
imp 544 5
imp 405 545
imp 546 5
imp 547 5
imp 388 548
imp 549 5
imp 550 5
all 551
imp 552 5
imp 553 5
all 554
imp 555 5
imp 556 5
all 557
imp 558 5
imp 559 5
all 560
imp 561 5
+ 67 52
s 563
+ 564 1
s 26
* 566 92
s 567
= 565 568
imp 569 5
all 570
imp 571 5
* 1 568
+ 573 563
= 9 574
imp 575 5
all 576
imp 577 5
imp 578 5
imp 572 579
imp 580 5
imp 581 5
imp 562 582
imp 583 5
imp 584 5
imp 370 585
imp 586 5
imp 587 5
all 588
imp 589 5
imp 590 5
all 591
imp 592 5
imp 355 593
all 594
imp 595 5
imp 351 596
imp 597 5
imp 598 5
imp 336 599
imp 600 5
imp 601 5
all 602
imp 603 5
imp 604 5
all 605
imp 606 5
imp 607 5
all 608
imp 609 5
all 610
all 611
all 612
all 613
all 614
imp 323 615"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
* 51 5
s 222
= 216 223
imp 224 89
all 225
imp 226 89
* 1 223
+ 228 0
= 17 229
imp 230 89
all 231
imp 232 89
imp 233 89
imp 227 234
imp 235 89
= 7 0
imp 237 89
all 238
imp 239 89
s 112
* 241 127
s 242
= 169 243
imp 244 89
all 245
imp 246 89
v n5
* 1 243
+ 249 17
= 248 250
imp 251 89
all 252
imp 253 89
imp 254 89
imp 247 255
imp 256 89
v n7
+ 258 1
v n11
= 259 260
imp 261 89
all 262
imp 263 89
v n6
+ 265 112
v n10
= 266 267
imp 264 268
+ 260 1
= 270 258
imp 271 89
all 272
imp 273 89
= 112 0
imp 274 275
imp 276 89
imp 269 277
imp 278 89
+ 241 1
s 258
v n12
* 281 282
s 283
= 280 284
imp 285 89
all 286
imp 287 89
v n13
* 1 284
+ 290 112
= 289 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 288 296
imp 297 89
s 260
+ 299 1
= 300 258
imp 301 89
all 302
imp 303 89
= 5 0
imp 304 305
+ 267 112
v n14
= 307 308
s 51
+ 310 1
= 311 223
imp 312 89
all 313
imp 314 89
+ 228 51
= 17 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 315 321
imp 322 89
v n19
= 169 324
imp 325 89
all 326
imp 327 89
* 168 112
s 329
= 7 330
imp 331 89
all 332
imp 333 89
* 1 330
+ 335 5
= 127 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
* 168 5
s 344
+ 345 1
s 168
* 347 112
s 348
= 346 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 344
= 127 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
imp 343 362
imp 328 363
all 364
all 365
s 248
+ 367 1
v n17
s 369
* 370 5
s 371
= 368 372
imp 373 89
all 374
imp 375 89
* 1 372
+ 377 248
= 17 378
imp 379 89
all 380
imp 381 89
imp 382 89
imp 376 383
imp 384 89
imp 385 89
imp 366 386
imp 387 89
imp 388 89
imp 323 389
imp 390 89
imp 391 89
all 392
imp 393 89
imp 394 89
all 395
imp 396 89
v n15
= 169 398
imp 399 89
all 400
imp 401 89
imp 402 363
all 403
all 404
s 127
+ 406 1
s 289
* 408 5
s 409
= 407 410
imp 411 89
all 412
imp 413 89
* 1 410
+ 415 127
= 17 416
imp 417 89
all 418
imp 419 89
imp 420 89
imp 414 421
imp 422 89
imp 423 89
imp 405 424
imp 425 89
imp 426 89
imp 323 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 432 89
all 433
imp 434 89
v n8
= 169 436
imp 437 89
all 438
imp 439 89
imp 440 363
all 441
all 442
s 265
* 444 5
s 445
= 280 446
imp 447 89
all 448
imp 449 89
* 1 446
+ 451 112
= 17 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 450 457
imp 458 89
imp 459 89
imp 443 460
imp 461 89
imp 462 89
imp 323 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
* 59 248
= 472 17
imp 473 89
imp 471 474
imp 475 89
imp 476 89
imp 435 477
imp 478 89
imp 479 89
imp 397 480
imp 481 89
imp 482 89
imp 309 483
imp 484 89
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 494 89
all 495
imp 496 89
imp 264 497
imp 498 89
imp 306 499
imp 500 89
* 5 308
s 502
+ 503 1
= 504 349
imp 505 89
all 506
imp 507 89
+ 354 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 343 516
imp 440 517
all 518
all 519
imp 520 460
imp 521 89
imp 522 89
imp 323 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
= 127 82
imp 532 89
imp 531 533
imp 534 89
imp 535 89
imp 501 536
imp 537 89
imp 538 89
imp 298 539
imp 540 89
imp 541 89
imp 279 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
imp 553 89
all 554
imp 555 89
s 18
+ 557 1
s 241
* 559 127
s 560
= 558 561
imp 562 89
all 563
imp 564 89
* 1 561
+ 566 18
= 248 567
imp 568 89
all 569
imp 570 89
imp 571 89
imp 565 572
imp 573 89
imp 574 89
imp 556 575
imp 576 89
imp 577 89
imp 257 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 240 586
all 587
imp 588 89
imp 236 589
imp 590 89
imp 591 89
imp 236 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
all 600
all 601
all 602
all 603
+ 265 1
= 605 436
imp 606 89
all 607
imp 608 89
+ 248 112
= 610 258
imp 609 611
+ 436 1
= 613 265
imp 614 89
all 615
imp 616 89
imp 617 275
imp 618 89
imp 612 619
imp 620 89
v n9
* 444 622
s 623
= 280 624
imp 625 89
all 626
imp 627 89
* 1 624
+ 629 112
= 267 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 628 635
imp 636 89
s 436
+ 638 1
= 639 265
imp 640 89
all 641
imp 642 89
imp 643 305
+ 622 112
= 645 260
v n16
= 169 647
imp 648 89
all 649
imp 650 89
imp 651 363
all 652
all 653
s 308
* 655 5
s 656
= 368 657
imp 658 89
all 659
imp 660 89
* 1 657
+ 662 248
= 17 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 661 668
imp 669 89
imp 670 89
imp 654 671
imp 672 89
imp 673 89
imp 323 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
= 169 308
imp 683 89
all 684
imp 685 89
imp 686 363
all 687
all 688
s 282
* 690 5
s 691
= 407 692
imp 693 89
all 694
imp 695 89
* 1 692
+ 697 127
= 17 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 696 703
imp 704 89
imp 705 89
imp 689 706
imp 707 89
imp 708 89
imp 323 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 477
imp 718 89
imp 719 89
imp 682 720
imp 721 89
imp 722 89
imp 646 723
imp 724 89
imp 725 89
all 726
imp 727 89
imp 728 89
all 729
imp 730 89
imp 731 89
all 732
imp 733 89
imp 734 89
all 735
imp 736 89
imp 609 737
imp 738 89
imp 644 739
imp 740 89
* 5 260
s 742
+ 743 1
= 744 349
imp 745 89
all 746
imp 747 89
+ 354 742
= 127 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 748 754
imp 755 89
imp 343 756
imp 440 757
all 758
all 759
imp 760 460
imp 761 89
imp 762 89
imp 323 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 771 533
imp 772 89
imp 773 89
imp 741 774
imp 775 89
imp 776 89
imp 637 777
imp 778 89
imp 779 89
imp 621 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
all 797
all 798
all 799
all 800
all 801
imp 802 802
= 216 17
imp 804 89
all 805
imp 806 89
= 216 5
imp 808 89
all 809
imp 810 89
= 216 69
imp 812 89
all 813
imp 814 89
imp 811 815
imp 807 816
all 817
all 818
* 112 1
= 820 17
imp 821 89
all 822
imp 823 89
= 820 69
imp 825 89
all 826
imp 827 89
imp 824 828
all 829
all 830
all 831
imp 173 108
all 833
all 834
= 25 69
imp 836 89
all 837
imp 838 89
imp 811 839
all 840
all 841
= 8 112
imp 843 89
all 844
imp 845 89
= 59 17
imp 847 89
all 848
imp 849 89
imp 846 850
imp 811 851
all 852
imp 121 89
imp 853 854
imp 855 89
imp 856 89
imp 811 857
imp 858 89
imp 859 89
all 860
imp 861 89
all 862
all 863
= 7 241
imp 865 89
all 866
imp 867 89
* 241 1
+ 869 5
= 870 17
imp 871 89
all 872
imp 873 89
imp 874 89
imp 868 875
imp 876 89
imp 877 89
all 878
imp 879 89
all 880
all 881
* 330 1
+ 883 5
= 884 127
imp 885 89
all 886
imp 887 89
imp 888 89
imp 334 889
imp 890 89
imp 891 343
all 892
all 893
all 894
all 895
imp 343 89
all 897
imp 898 89
all 899
all 900
all 901
imp 811 197
all 903
* 5 5
* 5 905
s 906
= 58 907
imp 908 89
all 909
imp 910 89
imp 811 911
all 912
* 112 17
* 914 59
* 148 70
= 915 916
all 917
all 918
all 919
all 920
= 216 127
imp 922 89
all 923
imp 924 89
= 8 127
imp 926 89
all 927
imp 928 89
= 59 248
imp 930 89
all 931
imp 932 89
imp 929 933
imp 811 934
all 935
= 25 112
imp 937 89
all 938
imp 939 89
= 7 17
imp 941 89
all 942
imp 943 89
* 168 248
s 945
* 946 5
* 241 248
s 948
* 949 1
s 950
= 947 951
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 944 958
imp 940 959
imp 936 960
imp 925 961
all 962
all 963
all 964
all 965
s 70
* 5 967
+ 968 1
* 17 969
s 970
s 69
* 972 967
= 971 973
all 974
all 975
all 976
= 59 112
imp 978 89
all 979
imp 980 89
imp 204 981
imp 811 982
all 983
= 7 112
imp 985 89
all 986
imp 987 89
* 6 127
s 989
* 990 1
* 243 17
s 992
= 991 993
imp 994 89
all 995
imp 996 89
imp 988 997
all 998
imp 999 89
all 1000
imp 1001 89
imp 984 1002
imp 807 1003
all 1004
all 1005
s 869
+ 914 5
* 1007 1008
+ 17 1009
* 1 1008
+ 1011 17
* 1012 241
+ 1013 5
= 1010 1014
all 1015
all 1016
all 1017
all 1018
* 243 1
= 1020 5
imp 1021 89
all 1022
imp 1023 89
+ 248 5
= 1025 250
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 247 1030
imp 1031 89
imp 1024 1032
imp 257 1033
all 1034
all 1035
all 1036
all 1037
all 1038
= 216 112
imp 1040 89
all 1041
imp 1042 89
= 59 127
imp 1044 89
all 1045
imp 1046 89
imp 846 1047
imp 811 1048
all 1049
= 5 250
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 247 1055
imp 1056 89
= 169 248
imp 1058 89
all 1059
imp 1060 89
* 168 265
s 1062
= 7 1063
imp 1064 89
all 1065
imp 1066 89
* 1 1063
+ 1068 5
= 258 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1067 1074
imp 1075 89
= 112 1069
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1067 1081
imp 1082 89
imp 1076 1083
imp 1061 1084
all 1085
all 1086
imp 1087 89
imp 1057 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 846 1093
imp 1050 1094
imp 1043 1095
all 1096
all 1097
all 1098
all 1099
imp 343 929
all 1101
all 1102
all 1103
all 1104
imp 200 944
all 1106
all 1107
= 407 367
imp 1109 89
all 1110
imp 1111 89
* 406 5
+ 1113 112
= 1114 248
* 406 1
+ 1116 17
= 1117 248
imp 1118 204
imp 1115 1119
imp 1112 1120
all 1121
all 1122
all 1123
all 1124
all 1125
all 1126
= 169 241
imp 1128 89
all 1129
imp 1130 89
+ 869 17
= 1132 127
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1131 1137
imp 1138 89
= 870 127
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 868 1144
imp 1145 89
imp 1146 104
imp 1139 1147
all 1148
all 1149
all 1150
all 1151
imp 343 891
all 1153
all 1154
all 1155
all 1156
= 7 243
imp 1158 89
all 1159
imp 1160 89
+ 249 5
= 248 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 1169 104
imp 257 1170
all 1171
all 1172
all 1173
all 1174
all 1175
= 128 5
imp 1177 89
all 1178
imp 1179 89
* 168 127
s 1181
= 7 1182
imp 1183 89
all 1184
imp 1185 89
* 1 1182
+ 1187 5
= 112 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1186 1193
imp 1194 89
imp 1076 1195
imp 1061 1196
all 1197
all 1198
imp 1199 89
all 1200
imp 1201 89
imp 1180 1202
imp 853 1203
imp 811 1204
all 1205
all 1206
all 1207
all 1208
s 1113
= 280 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 112
= 17 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
= 169 265
imp 1224 89
all 1225
imp 1226 89
* 168 258
s 1228
= 7 1229
imp 1230 89
all 1231
imp 1232 89
* 1 1229
+ 1234 5
= 436 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1233 1240
imp 1241 89
imp 1242 343
imp 1227 1243
all 1244
all 1245
imp 1246 89
imp 1223 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
all 1255
all 1256
all 1257
all 1258
* 367 5
s 1260
= 407 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 127
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
= 7 265
imp 1275 89
all 1276
imp 1277 89
= 259 308
imp 1279 89
all 1280
imp 1281 89
= 266 289
imp 1282 1283
+ 308 1
= 1285 258
imp 1286 89
all 1287
imp 1288 89
imp 1289 275
imp 1290 89
imp 1284 1291
imp 1292 89
* 281 398
s 1294
= 280 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 112
= 647 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
+ 655 1
= 1309 258
imp 1310 89
all 1311
imp 1312 89
imp 1313 305
= 307 369
v n22
= 169 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 363
all 1321
all 1322
v n20
s 1324
* 1325 5
s 1326
= 368 1327
imp 1328 89
all 1329
imp 1330 89
* 1 1327
+ 1332 248
= 17 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1331 1338
imp 1339 89
imp 1340 89
imp 1323 1341
imp 1342 89
imp 1343 89
imp 323 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 480
imp 1353 89
imp 1354 89
imp 1315 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1282 1369
imp 1370 89
imp 1314 1371
imp 1372 89
* 5 369
s 1374
+ 1375 1
= 1376 349
imp 1377 89
all 1378
imp 1379 89
+ 354 1374
= 127 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1380 1386
imp 1387 89
imp 343 1388
imp 440 1389
all 1390
all 1391
imp 1392 460
imp 1393 89
imp 1394 89
imp 323 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 533
imp 1404 89
imp 1405 89
imp 1373 1406
imp 1407 89
imp 1408 89
imp 1308 1409
imp 1410 89
imp 1411 89
imp 1293 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 575
imp 1427 89
imp 1428 89
imp 257 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1278 1437
all 1438
imp 1439 89
imp 1274 1440
imp 1441 89
imp 1442 89
imp 236 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 259 622
imp 1452 89
all 1453
imp 1454 89
= 266 436
imp 1455 1456
+ 622 1
= 1458 258
imp 1459 89
all 1460
imp 1461 89
imp 1462 275
imp 1463 89
imp 1457 1464
imp 1465 89
* 281 267
s 1467
= 280 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 112
= 260 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
s 622
+ 1482 1
= 1483 258
imp 1484 89
all 1485
imp 1486 89
imp 1487 305
= 307 282
= 169 369
imp 1490 89
all 1491
imp 1492 89
imp 1493 363
all 1494
all 1495
s 398
* 1497 5
s 1498
= 368 1499
imp 1500 89
all 1501
imp 1502 89
* 1 1499
+ 1504 248
= 17 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1503 1510
imp 1511 89
imp 1512 89
imp 1496 1513
imp 1514 89
imp 1515 89
imp 323 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 480
imp 1525 89
imp 1526 89
imp 1489 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1455 1541
imp 1542 89
imp 1488 1543
imp 1544 89
* 5 282
s 1546
+ 1547 1
= 1548 349
imp 1549 89
all 1550
imp 1551 89
+ 354 1546
= 127 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
imp 343 1560
imp 440 1561
all 1562
all 1563
imp 1564 460
imp 1565 89
imp 1566 89
imp 323 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 533
imp 1576 89
imp 1577 89
imp 1545 1578
imp 1579 89
imp 1580 89
imp 1481 1581
imp 1582 89
imp 1583 89
imp 1466 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
+ 127 112
s 1599
+ 1600 1
s 367
* 1602 5
s 1603
= 1601 1604
imp 1605 89
all 1606
imp 1607 89
* 1 1604
+ 1609 1599
= 17 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 1608 1615
imp 1616 89
= 7 444
imp 1618 89
all 1619
imp 1620 89
imp 1621 1437
all 1622
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 236 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1598 1635
imp 1451 1636
all 1637
all 1638
all 1639
all 1640
all 1641
all 1642
all 1643
= 7 248
imp 1645 89
all 1646
imp 1647 89
= 259 289
imp 1649 89
all 1650
imp 1651 89
= 266 282
imp 1652 1653
+ 289 1
= 1655 258
imp 1656 89
all 1657
imp 1658 89
imp 1659 275
imp 1660 89
imp 1654 1661
imp 1662 89
* 281 308
s 1664
= 280 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 112
= 398 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
+ 408 1
= 1679 258
imp 1680 89
all 1681
imp 1682 89
imp 1683 305
= 307 647
v n21
= 169 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 363
all 1691
all 1692
s 324
* 1694 5
s 1695
= 368 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 248
= 17 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
imp 1709 89
imp 1693 1710
imp 1711 89
imp 1712 89
imp 323 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 480
imp 1722 89
imp 1723 89
imp 1685 1724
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
imp 1735 89
all 1736
imp 1737 89
imp 1652 1738
imp 1739 89
imp 1684 1740
imp 1741 89
* 5 647
s 1743
+ 1744 1
= 1745 349
imp 1746 89
all 1747
imp 1748 89
+ 354 1743
= 127 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1749 1755
imp 1756 89
imp 343 1757
imp 440 1758
all 1759
all 1760
imp 1761 460
imp 1762 89
imp 1763 89
imp 323 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 533
imp 1773 89
imp 1774 89
imp 1742 1775
imp 1776 89
imp 1777 89
imp 1678 1778
imp 1779 89
imp 1780 89
imp 1663 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 575
imp 1796 89
imp 1797 89
imp 257 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1648 1806
all 1807
imp 1808 89
imp 1223 1809
imp 1810 89
imp 1811 89
imp 236 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
s 406
* 1824 5
s 1825
= 280 1826
imp 1827 89
all 1828
imp 1829 89
* 1 1826
+ 1831 112
= 17 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1830 1837
imp 1838 89
= 7 367
imp 1840 89
all 1841
imp 1842 89
imp 1843 1806
all 1844
imp 1845 89
imp 1839 1846
imp 1847 89
imp 1848 89
imp 236 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1823 1860
all 1861
= 280 223
imp 1863 89
all 1864
imp 1865 89
+ 228 112
= 17 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1866 1872
imp 1873 89
= 259 282
imp 1875 89
all 1876
imp 1877 89
= 266 260
imp 1878 1879
+ 282 1
= 1881 258
imp 1882 89
all 1883
imp 1884 89
imp 1885 275
imp 1886 89
imp 1880 1887
imp 1888 89
* 281 289
s 1890
= 280 1891
imp 1892 89
all 1893
imp 1894 89
* 1 1891
+ 1896 112
= 308 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1895 1902
imp 1903 89
+ 690 1
= 1905 258
imp 1906 89
all 1907
imp 1908 89
imp 1909 305
= 307 398
= 169 1324
imp 1912 89
all 1913
imp 1914 89
imp 1915 363
all 1916
all 1917
v n18
s 1919
* 1920 5
s 1921
= 368 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 248
= 17 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
imp 1935 89
imp 1918 1936
imp 1937 89
imp 1938 89
imp 323 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 480
imp 1948 89
imp 1949 89
imp 1911 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1878 1964
imp 1965 89
imp 1910 1966
imp 1967 89
* 5 398
s 1969
+ 1970 1
= 1971 349
imp 1972 89
all 1973
imp 1974 89
+ 354 1969
= 127 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1975 1981
imp 1982 89
imp 343 1983
imp 440 1984
all 1985
all 1986
imp 1987 460
imp 1988 89
imp 1989 89
imp 323 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 533
imp 1999 89
imp 2000 89
imp 1968 2001
imp 2002 89
imp 2003 89
imp 1904 2004
imp 2005 89
imp 2006 89
imp 1889 2007
imp 2008 89
imp 2009 89
all 2010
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
imp 2021 575
imp 2022 89
imp 2023 89
imp 257 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 240 2032
all 2033
imp 2034 89
imp 1874 2035
imp 2036 89
imp 2037 89
imp 236 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
ind 1823
hyp
spec 2047 0 2051
imp 1968 536
imp 2053 89
imp 2054 89
imp 1904 2055
imp 2056 89
imp 2057 89
imp 1889 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 575
imp 2073 89
imp 2074 89
imp 257 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 240 2083
all 2084
imp 2085 89
imp 236 2086
imp 2087 89
imp 2088 89
imp 236 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 1678 539
imp 2098 89
imp 2099 89
imp 279 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 575
imp 2115 89
imp 2116 89
imp 257 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 240 2125
all 2126
imp 2127 89
imp 236 2128
imp 2129 89
imp 2130 89
imp 236 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
all 2139
= 647 291
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 288 2145
imp 2146 89
imp 2147 539
imp 2148 89
imp 2149 89
imp 279 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 575
imp 2165 89
imp 2166 89
imp 257 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 240 2175
all 2176
imp 2177 89
imp 236 2178
imp 2179 89
imp 2180 89
imp 236 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
all 2189
all 2190
spec 603 112 2051
spec 2191 17 2192
spec 2140 5 2193
spec 2097 1 2194
mp 600 2052 2195
intro 2196
mp 2049 2050 2197
= 280 1604
imp 2199 89
all 2200
imp 2201 89
+ 1609 112
= 17 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2202 2208
imp 2209 89
imp 2210 1624
imp 2211 89
imp 2212 89
imp 236 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 1598 89
all 2225
= 605 267
imp 2227 89
all 2228
imp 2229 89
= 610 622
imp 2230 2231
+ 267 1
= 2233 265
imp 2234 89
all 2235
imp 2236 89
imp 2237 275
imp 2238 89
imp 2232 2239
imp 2240 89
* 444 260
s 2242
= 280 2243
imp 2244 89
all 2245
imp 2246 89
* 1 2243
+ 2248 112
= 282 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2247 2254
imp 2255 89
s 267
+ 2257 1
= 2258 265
imp 2259 89
all 2260
imp 2261 89
imp 2262 305
= 645 289
= 169 1919
imp 2265 89
all 2266
imp 2267 89
imp 2268 363
all 2269
all 2270
s 647
* 2272 5
s 2273
= 368 2274
imp 2275 89
all 2276
imp 2277 89
* 1 2274
+ 2279 248
= 17 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
imp 2287 89
imp 2271 2288
imp 2289 89
imp 2290 89
imp 323 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 720
imp 2300 89
imp 2301 89
imp 2264 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2230 2316
imp 2317 89
imp 2263 2318
imp 2319 89
* 5 289
s 2321
+ 2322 1
= 2323 349
imp 2324 89
all 2325
imp 2326 89
+ 354 2321
= 127 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2334 89
imp 343 2335
imp 440 2336
all 2337
all 2338
imp 2339 460
imp 2340 89
imp 2341 89
imp 323 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 533
imp 2351 89
imp 2352 89
imp 2320 2353
imp 2354 89
imp 2355 89
imp 2256 2356
imp 2357 89
imp 2358 89
imp 2241 2359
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
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
= 605 260
imp 2377 89
all 2378
imp 2379 89
= 610 267
imp 2380 2381
= 270 265
imp 2383 89
all 2384
imp 2385 89
imp 2386 275
imp 2387 89
imp 2382 2388
imp 2389 89
* 444 282
s 2391
= 280 2392
imp 2393 89
all 2394
imp 2395 89
* 1 2392
+ 2397 112
= 289 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2396 2403
imp 2404 89
= 300 265
imp 2406 89
all 2407
imp 2408 89
imp 2409 305
= 645 308
imp 397 720
imp 2412 89
imp 2413 89
imp 2411 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2380 2428
imp 2429 89
imp 2410 2430
imp 2431 89
imp 2432 774
imp 2433 89
imp 2434 89
imp 2405 2435
imp 2436 89
imp 2437 89
imp 2390 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
all 2455
* 444 289
s 2457
= 280 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 112
= 308 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
imp 2471 777
imp 2472 89
imp 2473 89
imp 621 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
all 2491
all 2492
= 398 630
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 628 2498
imp 2499 89
imp 2500 777
imp 2501 89
imp 2502 89
imp 621 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
all 2520
all 2521
all 2522
mp 802 2051 2051
spec 801 248 2524
spec 2523 127 2525
spec 2493 112 2526
spec 2456 17 2527
spec 2376 5 2528
s 444
* 2530 5
s 2531
= 280 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 112
= 17 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
= 7 281
imp 2546 89
all 2547
imp 2548 89
= 259 398
imp 2550 89
all 2551
imp 2552 89
= 266 308
imp 2553 2554
+ 398 1
= 2556 258
imp 2557 89
all 2558
imp 2559 89
imp 2560 275
imp 2561 89
imp 2555 2562
imp 2563 89
* 281 647
s 2565
= 280 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 112
= 369 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
+ 1497 1
= 2580 258
imp 2581 89
all 2582
imp 2583 89
imp 2584 305
= 307 1919
v n23
= 169 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 363
all 2592
all 2593
s 1686
* 2595 5
s 2596
= 368 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 248
= 17 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
imp 2610 89
imp 2594 2611
imp 2612 89
imp 2613 89
imp 323 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 480
imp 2623 89
imp 2624 89
imp 2586 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2553 2639
imp 2640 89
imp 2585 2641
imp 2642 89
* 5 1919
s 2644
+ 2645 1
= 2646 349
imp 2647 89
all 2648
imp 2649 89
+ 354 2644
= 127 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2650 2656
imp 2657 89
imp 343 2658
imp 440 2659
all 2660
all 2661
imp 2662 460
imp 2663 89
imp 2664 89
imp 323 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 533
imp 2674 89
imp 2675 89
imp 2643 2676
imp 2677 89
imp 2678 89
imp 2579 2679
imp 2680 89
imp 2681 89
imp 2564 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 575
imp 2697 89
imp 2698 89
imp 257 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2549 2707
all 2708
imp 2709 89
imp 2545 2710
imp 2711 89
imp 2712 89
imp 236 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
spec 2722 8 2051
= 368 446
imp 2726 89
all 2727
imp 2728 89
+ 451 248
= 17 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2729 2735
imp 2736 89
= 7 258
imp 2738 89
all 2739
imp 2740 89
imp 2741 2707
all 2742
imp 2743 89
imp 2737 2744
imp 2745 89
imp 2746 89
imp 236 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
= 613 267
imp 2756 89
all 2757
imp 2758 89
+ 258 112
= 2760 622
imp 2759 2761
= 2233 436
imp 2763 89
all 2764
imp 2765 89
imp 2766 275
imp 2767 89
imp 2762 2768
imp 2769 89
* 638 260
s 2771
= 280 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 112
= 282 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
= 2258 436
imp 2786 89
all 2787
imp 2788 89
imp 2789 305
+ 260 112
= 2791 289
= 407 657
imp 2793 89
all 2794
imp 2795 89
+ 662 127
= 17 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2796 2802
imp 2803 89
imp 2804 89
imp 654 2805
imp 2806 89
imp 2807 89
imp 323 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 477
imp 2817 89
imp 2818 89
imp 2299 2819
imp 2820 89
imp 2821 89
imp 2792 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2759 2836
imp 2837 89
imp 2790 2838
imp 2839 89
imp 2840 2353
imp 2841 89
imp 2842 89
imp 2785 2843
imp 2844 89
imp 2845 89
imp 2770 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
s 610
+ 2861 1
= 2862 2532
imp 2863 89
all 2864
imp 2865 89
+ 2537 610
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 2710
imp 2875 89
imp 2876 89
imp 236 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2860 2885
imp 2755 2886
* 281 5
s 2888
= 407 2889
imp 2890 89
all 2891
imp 2892 89
* 1 2889
+ 2894 127
= 17 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2893 2900
imp 2901 89
= 7 436
imp 2903 89
all 2904
imp 2905 89
= 259 647
imp 2907 89
all 2908
imp 2909 89
= 266 398
imp 2910 2911
+ 647 1
= 2913 258
imp 2914 89
all 2915
imp 2916 89
imp 2917 275
imp 2918 89
imp 2912 2919
imp 2920 89
* 281 369
s 2922
= 280 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 112
= 1919 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
+ 2272 1
= 2937 258
imp 2938 89
all 2939
imp 2940 89
imp 2941 305
= 307 324
v n24
= 169 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 363
all 2949
all 2950
s 1316
* 2952 5
s 2953
= 368 2954
imp 2955 89
all 2956
imp 2957 89
* 1 2954
+ 2959 248
= 17 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2958 2965
imp 2966 89
imp 2967 89
imp 2951 2968
imp 2969 89
imp 2970 89
imp 323 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 480
imp 2980 89
imp 2981 89
imp 2943 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2910 2996
imp 2997 89
imp 2942 2998
imp 2999 89
* 5 324
s 3001
+ 3002 1
= 3003 349
imp 3004 89
all 3005
imp 3006 89
+ 354 3001
= 127 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3007 3013
imp 3014 89
imp 343 3015
imp 440 3016
all 3017
all 3018
imp 3019 460
imp 3020 89
imp 3021 89
imp 323 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 533
imp 3031 89
imp 3032 89
imp 3000 3033
imp 3034 89
imp 3035 89
imp 2936 3036
imp 3037 89
imp 3038 89
imp 2921 3039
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
imp 3050 89
all 3051
imp 3052 89
imp 3053 575
imp 3054 89
imp 3055 89
imp 257 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 2906 3064
all 3065
imp 3066 89
imp 2902 3067
imp 3068 89
imp 3069 89
imp 236 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
= 1458 260
imp 3079 89
all 3080
imp 3081 89
+ 436 112
= 3083 267
imp 3082 3084
= 270 622
imp 3086 89
all 3087
imp 3088 89
imp 3089 275
imp 3090 89
imp 3085 3091
imp 3092 89
* 1482 282
s 3094
= 280 3095
imp 3096 89
all 3097
imp 3098 89
* 1 3095
+ 3100 112
= 289 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3099 3106
imp 3107 89
= 300 622
imp 3109 89
all 3110
imp 3111 89
imp 3112 305
+ 282 112
= 3114 308
= 407 1499
imp 3116 89
all 3117
imp 3118 89
+ 1504 127
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
imp 3127 89
imp 1496 3128
imp 3129 89
imp 3130 89
imp 323 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 477
imp 3140 89
imp 3141 89
imp 397 3142
imp 3143 89
imp 3144 89
imp 3115 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3082 3159
imp 3160 89
imp 3113 3161
imp 3162 89
imp 3163 536
imp 3164 89
imp 3165 89
imp 3108 3166
imp 3167 89
imp 3168 89
imp 3093 3169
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
imp 3180 89
all 3181
imp 3182 89
s 281
* 3184 5
s 3185
= 1601 3186
imp 3187 89
all 3188
imp 3189 89
* 1 3186
+ 3191 1599
= 17 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 3190 3197
imp 3198 89
= 7 638
imp 3200 89
all 3201
imp 3202 89
imp 3203 3064
all 3204
imp 3205 89
imp 3199 3206
imp 3207 89
imp 3208 89
imp 236 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3183 3217
imp 3078 3218
all 3219
= 259 369
imp 3221 89
all 3222
imp 3223 89
= 266 647
imp 3224 3225
+ 369 1
= 3227 258
imp 3228 89
all 3229
imp 3230 89
imp 3231 275
imp 3232 89
imp 3226 3233
imp 3234 89
* 281 1919
s 3236
= 280 3237
imp 3238 89
all 3239
imp 3240 89
* 1 3237
+ 3242 112
= 324 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3241 3248
imp 3249 89
+ 370 1
= 3251 258
imp 3252 89
all 3253
imp 3254 89
imp 3255 305
= 307 1324
v n25
= 169 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 363
all 3263
all 3264
s 2587
* 3266 5
s 3267
= 368 3268
imp 3269 89
all 3270
imp 3271 89
* 1 3268
+ 3273 248
= 17 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3272 3279
imp 3280 89
imp 3281 89
imp 3265 3282
imp 3283 89
imp 3284 89
imp 323 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 480
imp 3294 89
imp 3295 89
imp 3257 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3224 3310
imp 3311 89
imp 3256 3312
imp 3313 89
* 5 1324
s 3315
+ 3316 1
= 3317 349
imp 3318 89
all 3319
imp 3320 89
+ 354 3315
= 127 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3321 3327
imp 3328 89
imp 343 3329
imp 440 3330
all 3331
all 3332
imp 3333 460
imp 3334 89
imp 3335 89
imp 323 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 533
imp 3345 89
imp 3346 89
imp 3314 3347
imp 3348 89
imp 3349 89
imp 3250 3350
imp 3351 89
imp 3352 89
imp 3235 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 575
imp 3368 89
imp 3369 89
imp 257 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 1278 3378
all 3379
imp 3380 89
imp 1274 3381
imp 3382 89
imp 3383 89
imp 236 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 1621 3378
all 3393
imp 3394 89
imp 1617 3395
imp 3396 89
imp 3397 89
imp 236 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 2021 3406
imp 3392 3407
all 3408
all 3409
= 259 1919
imp 3411 89
all 3412
imp 3413 89
= 266 369
imp 3414 3415
+ 1919 1
= 3417 258
imp 3418 89
all 3419
imp 3420 89
imp 3421 275
imp 3422 89
imp 3416 3423
imp 3424 89
* 281 324
s 3426
= 280 3427
imp 3428 89
all 3429
imp 3430 89
* 1 3427
+ 3432 112
= 1324 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3431 3438
imp 3439 89
+ 1920 1
= 3441 258
imp 3442 89
all 3443
imp 3444 89
imp 3445 305
= 307 1686
v n26
= 169 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 363
all 3453
all 3454
s 2944
* 3456 5
s 3457
= 368 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 248
= 17 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
imp 3471 89
imp 3455 3472
imp 3473 89
imp 3474 89
imp 323 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 480
imp 3484 89
imp 3485 89
imp 3447 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3414 3500
imp 3501 89
imp 3446 3502
imp 3503 89
imp 3504 1406
imp 3505 89
imp 3506 89
imp 3440 3507
imp 3508 89
imp 3509 89
imp 3425 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 575
imp 3525 89
imp 3526 89
imp 257 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 1278 3535
all 3536
imp 3537 89
imp 1274 3538
imp 3539 89
imp 3540 89
imp 236 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 1742 1578
imp 3550 89
imp 3551 89
imp 1678 3552
imp 3553 89
imp 3554 89
imp 1663 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 1621 3535
all 3570
imp 3571 89
imp 1617 3572
imp 3573 89
imp 3574 89
imp 236 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3569 3583
imp 3549 3584
all 3585
all 3586
all 3587
* 281 1324
s 3589
= 280 3590
imp 3591 89
all 3592
imp 3593 89
* 1 3590
+ 3595 112
= 1686 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3594 3601
imp 3602 89
imp 3603 1409
imp 3604 89
imp 3605 89
imp 1293 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 575
imp 3621 89
imp 3622 89
imp 257 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 1278 3631
all 3632
imp 3633 89
imp 1274 3634
imp 3635 89
imp 3636 89
imp 236 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 1308 1581
imp 3646 89
imp 3647 89
imp 1466 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 1621 3631
all 3663
imp 3664 89
imp 1617 3665
imp 3666 89
imp 3667 89
imp 236 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3662 3676
imp 3645 3677
all 3678
all 3679
all 3680
all 3681
= 1316 1301
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 1299 3687
imp 3688 89
imp 3689 1409
imp 3690 89
imp 3691 89
imp 1293 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 575
imp 3707 89
imp 3708 89
imp 257 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 1278 3717
all 3718
imp 3719 89
imp 1274 3720
imp 3721 89
imp 3722 89
imp 236 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
= 369 1474
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 1472 3736
imp 3737 89
imp 3738 1581
imp 3739 89
imp 3740 89
imp 1466 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 1621 3717
all 3756
imp 3757 89
imp 1617 3758
imp 3759 89
imp 3760 89
imp 236 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3755 3769
imp 3731 3770
all 3771
all 3772
all 3773
all 3774
all 3775
spec 1643 265 2051
spec 3776 248 3777
spec 3682 127 3778
spec 3588 112 3779
spec 3410 17 3780
spec 3220 5 3781
spec 2887 1 3782
mp 1451 3783 2051
mp 1598 3784 2051
mp 1635 2725 3785
intro 3786
mp 2724 2051 3787
intro 3788
gen 3789
mp 2226 2529 3790
intro 3791
dne 3792
mp 2224 2051 3793
intro 3794
gen 3795
mp 1822 2051 3796
intro 3797
dne 3798
intro 3799
gen 3800
mp 1862 2198 3801
gen 3802
gen 3803
gen 3804
gen 3805
intro 3806
intro 3807
+ 248 127
s 3809
+ 3810 1
= 3811 2532
imp 3812 89
all 3813
imp 3814 89
+ 2537 3809
= 17 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3815 3821
imp 3822 89
imp 3823 2710
imp 3824 89
imp 3825 89
imp 236 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
+ 265 248
s 3835
+ 3836 1
= 3837 3186
imp 3838 89
all 3839
imp 3840 89
+ 3191 3835
= 17 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
imp 3849 3206
imp 3850 89
imp 3851 89
imp 236 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
= 169 1482
imp 3861 89
all 3862
imp 3863 89
= 7 946
imp 3865 89
all 3866
imp 3867 89
* 1 946
+ 3869 5
= 265 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3868 3875
imp 3876 89
imp 3877 343
imp 3864 3878
all 3879
all 3880
imp 3881 89
imp 3849 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
s 638
* 3890 5
s 3891
= 280 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 112
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
= 169 2257
imp 3906 89
all 3907
imp 3908 89
imp 1076 343
imp 3909 3910
all 3911
all 3912
imp 3913 89
imp 3905 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
+ 112 17
= 622 1235
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 1233 3928
imp 3929 89
imp 3930 343
imp 1227 3931
all 3932
all 3933
imp 3934 89
imp 1223 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
all 3943
all 3944
spec 1258 5 2051
spec 3945 1 3946
spec 1256 406 3947
spec 3922 3923 3948
+ 258 265
s 3950
+ 3951 1
= 3952 3892
imp 3953 89
all 3954
imp 3955 89
+ 3897 3950
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3956 3962
imp 3963 89
= 7 1482
imp 3965 89
all 3966
imp 3967 89
imp 3968 3378
all 3969
imp 3970 89
imp 3964 3971
imp 3972 89
imp 3973 89
imp 236 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
+ 436 258
s 3983
+ 3984 1
s 1482
* 3986 5
s 3987
= 3985 3988
imp 3989 89
all 3990
imp 3991 89
* 1 3988
+ 3993 3983
= 17 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3992 3999
imp 4000 89
= 7 2257
imp 4002 89
all 4003
imp 4004 89
* 5 1686
s 4006
+ 4007 1
= 4008 349
imp 4009 89
all 4010
imp 4011 89
+ 354 4006
= 127 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4012 4018
imp 4019 89
imp 343 4020
imp 440 4021
all 4022
all 4023
imp 4024 460
imp 4025 89
imp 4026 89
imp 323 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 533
imp 4036 89
imp 4037 89
imp 3504 4038
imp 4039 89
imp 4040 89
imp 3440 4041
imp 4042 89
imp 4043 89
imp 3425 4044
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
imp 4058 575
imp 4059 89
imp 4060 89
imp 257 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4005 4069
all 4070
imp 4071 89
imp 4001 4072
imp 4073 89
imp 4074 89
imp 236 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
= 112 229
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 227 4088
imp 4089 89
= 112 3957
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 3956 4095
imp 4096 89
= 265 250
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 247 4102
imp 4103 89
= 265 567
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 565 4109
imp 4110 89
imp 4111 89
imp 3367 4112
imp 4113 89
imp 4114 89
imp 4104 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 3968 4123
all 4124
imp 4125 89
imp 4097 4126
imp 4127 89
imp 4128 89
imp 4090 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
spec 4081 5 2051
spec 4132 1 2051
* 51 112
s 4137
= 216 4138
imp 4139 89
all 4140
imp 4141 89
* 1 4138
+ 4143 0
= 127 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4142 4149
imp 4150 89
= 216 281
imp 4152 89
all 4153
imp 4154 89
= 216 638
imp 4156 89
all 4157
imp 4158 89
* 51 127
s 4160
= 7 4161
imp 4162 89
all 4163
imp 4164 89
* 1 4161
+ 4166 5
= 248 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4165 4172
imp 4173 89
* 51 17
s 4175
= 7 4176
imp 4177 89
all 4178
imp 4179 89
* 1 4176
+ 4181 5
= 112 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4180 4187
imp 4188 89
imp 4174 4189
imp 4159 4190
spec 3880 0 2051
spec 4191 0 4192
spec 220 265 2051
mp 4155 4193 4194
mp 4151 4195 2051
mp 236 2051 4196
mp 3849 2051 2051
= 1 258
imp 4199 89
* 241 265
s 4201
= 169 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 17
= 258 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
* 559 265
s 4216
= 558 4217
imp 4218 89
all 4219
imp 4220 89
* 1 4217
+ 4222 18
= 258 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4221 4228
imp 4229 89
imp 4230 89
imp 3053 4231
imp 4232 89
imp 4233 89
imp 4215 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
= 7 622
imp 4242 89
all 4243
imp 4244 89
* 241 258
s 4246
= 169 4247
imp 4248 89
all 4249
imp 4250 89
* 1 4247
+ 4252 17
= 436 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4251 4258
imp 4259 89
* 559 258
s 4261
= 558 4262
imp 4263 89
all 4264
imp 4265 89
* 1 4262
+ 4267 18
= 436 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4266 4273
imp 4274 89
imp 4275 89
imp 3367 4276
imp 4277 89
imp 4278 89
imp 4260 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4245 4287
spec 4288 1 2051
mp 2906 4289 2051
* 406 248
s 4291
= 169 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 17
= 265 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
= 613 369
imp 4306 89
all 4307
imp 4308 89
= 2760 647
imp 4309 4310
= 3227 436
imp 4312 89
all 4313
imp 4314 89
imp 4315 275
imp 4316 89
imp 4311 4317
imp 4318 89
* 638 1919
s 4320
= 280 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 112
= 324 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
= 3251 436
imp 4335 89
all 4336
imp 4337 89
imp 4338 305
= 2791 1324
imp 3293 2819
imp 4341 89
imp 4342 89
imp 4340 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4309 4357
imp 4358 89
imp 4339 4359
imp 4360 89
imp 4361 3347
imp 4362 89
imp 4363 89
imp 4334 4364
imp 4365 89
imp 4366 89
imp 4319 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
* 1824 248
s 4382
= 558 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 18
= 265 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
imp 4396 89
imp 4381 4397
imp 4398 89
imp 4399 89
imp 4305 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
* 367 265
s 4409
= 169 4410
imp 4411 89
all 4412
imp 4413 89
* 1 4410
+ 4415 17
= 258 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4414 4421
imp 4422 89
= 1458 1919
imp 4424 89
all 4425
imp 4426 89
= 3083 369
imp 4427 4428
= 3417 622
imp 4430 89
all 4431
imp 4432 89
imp 4433 275
imp 4434 89
imp 4429 4435
imp 4436 89
* 1482 324
s 4438
= 280 4439
imp 4440 89
all 4441
imp 4442 89
* 1 4439
+ 4444 112
= 1324 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4443 4450
imp 4451 89
= 3441 622
imp 4453 89
all 4454
imp 4455 89
imp 4456 305
= 3114 1686
imp 3483 3142
imp 4459 89
imp 4460 89
imp 4458 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4427 4475
imp 4476 89
imp 4457 4477
imp 4478 89
imp 4479 4038
imp 4480 89
imp 4481 89
imp 4452 4482
imp 4483 89
imp 4484 89
imp 4437 4485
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
* 1602 265
s 4500
= 558 4501
imp 4502 89
all 4503
imp 4504 89
* 1 4501
+ 4506 18
= 258 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4505 4512
imp 4513 89
imp 4514 89
imp 4499 4515
imp 4516 89
imp 4517 89
imp 4423 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
= 280 4292
imp 4527 89
all 4528
imp 4529 89
+ 4297 112
= 265 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4530 4536
imp 4537 89
s 135
+ 4539 1
= 4540 4383
imp 4541 89
all 4542
imp 4543 89
+ 4388 135
= 265 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 4544 4550
imp 4551 89
imp 4552 89
imp 4381 4553
imp 4554 89
imp 4555 89
imp 4538 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
spec 4524 5 2051
spec 4559 1 2051
= 280 2257
imp 4564 89
all 4565
imp 4566 89
= 407 299
imp 4568 89
all 4569
imp 4570 89
* 406 258
s 4572
= 7 4573
imp 4574 89
all 4575
imp 4576 89
* 1 4573
+ 4578 5
= 436 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4577 4584
imp 4585 89
= 7 4292
imp 4587 89
all 4588
imp 4589 89
+ 4297 5
= 265 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4586 4598
imp 4571 4599
= 169 690
imp 4601 89
all 4602
imp 4603 89
* 168 436
s 4605
= 7 4606
imp 4607 89
all 4608
imp 4609 89
* 1 4606
+ 4611 5
= 622 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4610 4617
imp 4618 89
imp 4619 1076
imp 4604 4620
all 4621
spec 4622 17 2051
spec 4600 5 4623
mp 4567 4624 2051
mp 4215 4625 2051
mp 257 2051 4626
mp 3053 2051 2051
+ 559 1
= 4629 2257
imp 4630 89
all 4631
imp 4632 89
+ 1824 1
= 4634 299
imp 4635 89
all 4636
imp 4637 89
* 1824 258
s 4639
= 7 4640
imp 4641 89
all 4642
imp 4643 89
* 1 4640
+ 4645 5
= 436 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4644 4651
imp 4652 89
= 7 4383
imp 4654 89
all 4655
imp 4656 89
+ 4388 5
= 265 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4657 4663
imp 4664 89
imp 4653 4665
imp 4638 4666
spec 4622 168 2051
spec 4667 8 4668
= 280 267
imp 4670 89
all 4671
imp 4672 89
= 407 5
imp 4674 89
all 4675
imp 4676 89
= 4634 6
imp 4678 89
all 4679
imp 4680 89
imp 4677 4681
spec 175 168 2051
spec 4682 622 4683
mp 4673 4684 2051
mp 4633 4669 4685
mp 4230 4686 2051
mp 574 4628 4687
intro 4688
mp 3055 4627 4689
intro 4690
mp 3058 4563 4691
intro 4692
mp 4561 4562 4693
intro 4694
intro 4695
mp 4230 2051 2051
intro 4697
intro 4698
mp 4232 2051 4699
intro 4700
dne 4701
mp 4230 4696 4702
intro 4703
intro 4628
intro 4705
mp 4232 2051 4706
intro 4707
dne 4708
mp 3053 4704 4709
intro 4710
mp 4233 2051 2051
intro 4712
intro 4713
mp 4235 2051 4714
intro 4715
dne 4716
mp 4233 4711 4717
intro 4718
mp 4215 2051 2051
intro 4720
intro 4721
mp 4235 2051 4722
intro 4723
dne 4724
mp 4215 4719 4725
intro 4726
mp 4236 4727 2051
mp 4526 2051 4728
intro 4729
gen 4730
mp 4238 2051 4731
intro 4732
dne 4733
mp 4408 2051 4734
intro 4735
gen 4736
mp 4241 4290 4737
intro 4738
dne 4739
intro 4740
= 8 436
imp 4742 89
all 4743
imp 4744 89
spec 210 1 2051
spec 209 258 4746
spec 834 1 2051
spec 833 258 4748
mp 3203 4749 2051
mp 4745 4747 4750
mp 4200 4751 2051
mp 2906 4741 4752
mp 3064 2051 4753
intro 4754
= 169 949
imp 4756 89
all 4757
imp 4758 89
* 1 949
+ 4760 17
= 265 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4759 4766
imp 4767 89
* 559 248
s 4769
= 558 4770
imp 4771 89
all 4772
imp 4773 89
* 1 4770
+ 4775 18
= 265 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 4774 4781
imp 4782 89
imp 4783 89
imp 3367 4784
imp 4785 89
imp 4786 89
imp 4768 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
= 1 5
refl 1
law 4797
subst 4796 1 258 2051 4798
* 1482 112
s 4800
= 639 4801
imp 4802 89
all 4803
imp 4804 89
* 1 4801
+ 4806 436
= 127 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4805 4812
imp 4813 89
= 1655 398
imp 4815 89
all 4816
imp 4817 89
imp 4818 3115
= 2556 289
imp 4820 89
all 4821
imp 4822 89
imp 4823 275
imp 4824 89
imp 4819 4825
imp 4826 89
* 408 647
s 4828
= 280 4829
imp 4830 89
all 4831
imp 4832 89
* 1 4829
+ 4834 112
= 369 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4833 4840
imp 4841 89
= 2580 289
imp 4843 89
all 4844
imp 4845 89
imp 4846 305
+ 647 112
= 4848 1919
= 407 1696
imp 4850 89
all 4851
imp 4852 89
+ 1701 127
= 17 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4853 4859
imp 4860 89
imp 4861 89
imp 1693 4862
imp 4863 89
imp 4864 89
imp 323 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 477
imp 4874 89
imp 4875 89
imp 2622 4876
imp 4877 89
imp 4878 89
imp 4849 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4818 4893
imp 4894 89
imp 4847 4895
imp 4896 89
imp 4897 2676
imp 4898 89
imp 4899 89
imp 4842 4900
imp 4901 89
imp 4902 89
imp 4827 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
+ 436 5
s 4918
+ 4919 1
* 3986 112
s 4921
= 4920 4922
imp 4923 89
all 4924
imp 4925 89
* 1 4922
+ 4927 4918
= 127 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4926 4933
imp 4934 89
imp 4935 89
imp 4917 4936
imp 4937 89
imp 4938 89
imp 4814 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
* 2257 127
s 4945
= 169 4946
imp 4947 89
all 4948
imp 4949 89
* 1 4946
+ 4951 17
= 248 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4950 4957
imp 4958 89
= 1285 647
imp 4960 89
all 4961
imp 4962 89
+ 289 112
= 4964 398
imp 4963 4965
= 2913 308
imp 4967 89
all 4968
imp 4969 89
imp 4970 275
imp 4971 89
imp 4966 4972
imp 4973 89
* 655 369
s 4975
= 280 4976
imp 4977 89
all 4978
imp 4979 89
* 1 4976
+ 4981 112
= 1919 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 4980 4987
imp 4988 89
= 2937 308
imp 4990 89
all 4991
imp 4992 89
imp 4993 305
+ 369 112
= 4995 324
= 407 1327
imp 4997 89
all 4998
imp 4999 89
+ 1332 127
= 17 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 5000 5006
imp 5007 89
imp 5008 89
imp 1323 5009
imp 5010 89
imp 5011 89
imp 323 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 477
imp 5021 89
imp 5022 89
imp 2979 5023
imp 5024 89
imp 5025 89
imp 4996 5026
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
imp 4963 5040
imp 5041 89
imp 4994 5042
imp 5043 89
imp 5044 3033
imp 5045 89
imp 5046 89
imp 4989 5047
imp 5048 89
imp 5049 89
imp 4974 5050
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
imp 5061 89
all 5062
imp 5063 89
s 2257
* 5065 127
s 5066
= 558 5067
imp 5068 89
all 5069
imp 5070 89
* 1 5067
+ 5072 18
= 248 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5071 5078
imp 5079 89
imp 5080 89
imp 5064 5081
imp 5082 89
imp 5083 89
imp 4959 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
spec 5090 265 2051
+ 281 1
* 638 17
s 5093
= 5092 5094
imp 5095 89
all 5096
imp 5097 89
* 1 5094
+ 5099 258
= 112 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5098 5105
imp 5106 89
= 1881 308
imp 5108 89
all 5109
imp 5110 89
imp 5111 2792
= 1285 282
imp 5113 89
all 5114
imp 5115 89
imp 5116 275
imp 5117 89
imp 5112 5118
imp 5119 89
* 690 398
s 5121
= 280 5122
imp 5123 89
all 5124
imp 5125 89
* 1 5122
+ 5127 112
= 647 5128
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 5126 5133
imp 5134 89
= 1309 282
imp 5136 89
all 5137
imp 5138 89
imp 5139 305
+ 398 112
= 5141 369
= 407 1922
imp 5143 89
all 5144
imp 5145 89
+ 1927 127
= 17 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5146 5152
imp 5153 89
imp 5154 89
imp 1918 5155
imp 5156 89
imp 5157 89
imp 323 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 477
imp 5167 89
imp 5168 89
imp 1352 5169
imp 5170 89
imp 5171 89
imp 5142 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5111 5186
imp 5187 89
imp 5140 5188
imp 5189 89
= 622 82
imp 5191 89
imp 1403 5192
imp 5193 89
imp 5194 89
imp 5190 5195
imp 5196 89
imp 5197 89
imp 5135 5198
imp 5199 89
imp 5200 89
imp 5120 5201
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
imp 5212 89
all 5213
imp 5214 89
* 3890 17
s 5216
= 3952 5217
imp 5218 89
all 5219
imp 5220 89
* 1 5217
+ 5222 3950
= 112 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 5221 5228
imp 5229 89
imp 5230 89
imp 5215 5231
imp 5232 89
imp 5233 89
imp 5107 5234
imp 5235 89
spec 4942 248 2051
* 638 127
s 5238
= 5092 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 258
= 248 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
= 639 638
imp 5253 89
all 5254
imp 5255 89
= 1483 1482
imp 5257 89
all 5258
imp 5259 89
* 1482 248
s 5261
= 7 5262
imp 5263 89
all 5264
imp 5265 89
* 1 5262
+ 5267 5
= 265 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5266 5273
imp 5274 89
= 7 4801
imp 5276 89
all 5277
imp 5278 89
+ 4806 5
= 127 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5275 5287
imp 5260 5288
= 248 1188
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 1186 5294
imp 5295 89
imp 1076 5296
imp 3909 5297
all 5298
spec 5299 258 2051
spec 5289 265 5300
spec 92 281 2051
mp 5256 5301 5302
mp 5252 5303 2051
mp 5107 2051 5304
mp 5215 2051 2051
mp 5230 5306 2051
intro 5307
mp 5233 5305 5308
intro 5309
mp 5236 5237 5310
intro 5311
mp 4944 5091 5312
intro 5313
subst 4795 258 1 4799 5314
mp 3064 2051 5315
intro 5316
mp 4200 4755 5317
intro 5318
dne 5319
intro 5320
gen 5321
mp 3205 4198 5322
intro 5323
mp 3851 4197 5324
intro 5325
mp 3854 4136 5326
intro 5327
mp 4134 4135 5328
intro 5329
intro 5330
mp 3881 2051 2051
intro 5332
intro 5333
mp 3883 2051 5334
intro 5335
dne 5336
mp 3881 5331 5337
intro 5338
intro 4198
intro 5340
mp 3883 2051 5341
intro 5342
dne 5343
mp 3849 5339 5344
intro 5345
mp 3884 5346 2051
mp 4083 2051 5347
intro 5348
gen 5349
mp 3886 2051 5350
intro 5351
dne 5352
mp 3982 2051 5353
intro 5354
gen 5355
mp 3889 3949 5356
intro 5357
dne 5358
intro 5359
mp 1439 2051 2051
intro 5361
intro 5362
mp 1441 2051 5363
intro 5364
dne 5365
mp 1439 5360 5366
intro 5367
mp 1274 2051 2051
intro 5369
intro 5370
mp 1441 2051 5371
intro 5372
dne 5373
mp 1274 5368 5374
intro 5375
mp 1442 2051 2051
intro 5377
intro 5378
mp 1444 2051 5379
intro 5380
dne 5381
mp 1442 5376 5382
intro 5383
mp 236 2051 2051
intro 5385
intro 5386
mp 1444 2051 5387
intro 5388
dne 5389
mp 236 5384 5390
intro 5391
mp 1445 5392 2051
mp 3860 2051 5393
intro 5394
gen 5395
mp 1447 2051 5396
intro 5397
dne 5398
mp 3834 2051 5399
intro 5400
gen 5401
mp 1450 2051 5402
intro 5403
dne 5404
intro 5405
intro 5406
gen 5407
gen 5408
gen 5409
gen 5410
gen 5411
gen 5412
gen 5413
mp 1644 3808 5414
intro 5415
imp 929 850
imp 811 5417
all 5418
+ 248 17
+ 5420 1
= 5421 5
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 5419 5426
imp 5427 89
imp 5428 89
imp 811 5429
imp 5430 89
imp 5431 89
all 5432
+ 266 1
= 5434 5
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
imp 853 5439
imp 5440 89
imp 5441 89
imp 811 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
spec 863 113 2051
spec 5447 5 5448
= 169 258
imp 5450 89
all 5451
imp 5452 89
imp 4619 343
imp 5453 5454
all 5455
all 5456
imp 5457 89
imp 1274 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 1242 1195
imp 1227 5467
all 5468
all 5469
imp 5470 89
all 5471
+ 248 1
= 5473 5
imp 5474 89
all 5475
imp 5476 89
= 8 248
imp 5478 89
all 5479
imp 5480 89
imp 5481 850
imp 811 5482
all 5483
= 605 5
imp 5485 89
all 5486
imp 5487 89
imp 4619 1195
imp 5453 5489
all 5490
all 5491
imp 5492 89
all 5493
imp 5494 89
imp 5488 5495
imp 5484 5496
imp 811 5497
= 259 5
imp 5499 89
all 5500
imp 5501 89
* 168 622
s 5503
= 7 5504
imp 5505 89
all 5506
imp 5507 89
* 1 5504
+ 5509 5
= 267 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5508 5515
imp 5516 89
imp 5517 1195
imp 1061 5518
all 5519
all 5520
imp 5521 89
all 5522
imp 5523 89
imp 5502 5524
imp 853 5525
imp 811 5526
all 5527
= 613 5
imp 5529 89
all 5530
imp 5531 89
= 260 1069
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 1067 5537
imp 5538 89
imp 5539 1195
imp 1061 5540
all 5541
all 5542
imp 5543 89
all 5544
imp 5545 89
imp 5532 5546
imp 853 5547
imp 811 5548
all 5549
all 5550
spec 1208 127 2051
spec 5551 112 5552
spec 5528 17 5553
spec 5498 1 5554
mp 811 5555 2051
mp 5419 5556 2051
= 5473 5420
imp 5558 89
all 5559
imp 5560 89
= 605 266
imp 5562 89
all 5563
imp 5564 89
imp 5438 5488
imp 5565 5566
= 259 17
imp 5568 89
all 5569
imp 5570 89
imp 108 5502
imp 5571 5572
all 5573
+ 127 5
spec 125 127 2051
spec 5574 5575 5576
spec 5567 1 5577
= 5575 5575
spec 5559 5 2051
refl 5575
law 5581
mp 5579 5580 5582
intro 5583
mp 5561 5578 5584
mp 5425 5585 2051
mp 5477 5557 5586
imp 5517 343
imp 440 5588
all 5589
all 5590
imp 5591 89
imp 2737 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
* 367 112
s 5601
= 407 5602
imp 5603 89
all 5604
imp 5605 89
* 1 5602
+ 5607 127
= 5 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5606 5613
imp 5614 89
= 127 3870
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 3868 5620
imp 5621 89
= 112 3870
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 3868 5627
imp 5628 89
imp 5622 5629
imp 5453 5630
all 5631
all 5632
imp 5633 89
imp 5615 5634
imp 5635 89
imp 5636 89
all 5637
imp 5481 981
imp 811 5639
all 5640
= 8 265
imp 5642 89
all 5643
imp 5644 89
imp 5645 1047
imp 811 5646
all 5647
* 444 127
s 5649
= 169 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 17
= 5 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
= 248 1069
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 1067 5668
imp 5669 89
imp 5670 1083
imp 440 5671
all 5672
all 5673
imp 5674 89
imp 5663 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 846 5680
imp 5648 5681
imp 1043 5682
imp 846 933
imp 811 5684
all 5685
= 5 4761
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 4759 5691
imp 5692 89
= 265 1235
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 1233 5698
imp 5699 89
= 112 1235
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 1233 5705
imp 5706 89
imp 5700 5707
imp 1061 5708
all 5709
all 5710
imp 5711 89
imp 5693 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 929 5717
imp 5686 5718
imp 925 5719
all 5720
spec 1099 1 2051
spec 1098 5 5722
spec 5721 112 5723
spec 5683 17 5724
mp 807 5725 2051
mp 5641 5726 2051
= 5434 17
imp 5728 89
all 5729
imp 5730 89
= 113 266
imp 5732 89
all 5733
imp 5734 89
+ 258 127
= 128 5736
imp 5737 89
all 5738
imp 5739 89
+ 5736 1
= 5741 5
imp 5742 89
all 5743
imp 5744 89
imp 5745 1180
imp 5740 5746
= 5473 17
imp 5748 89
all 5749
imp 5750 89
imp 108 5477
imp 5751 5752
all 5753
spec 125 17 2051
spec 5754 5420 5755
spec 5747 5 5756
+ 17 248
= 5758 5420
spec 5733 248 2051
+ 1 112
= 113 5761
spec 15 17 2051
spec 5762 248 5763
mp 5759 5760 5764
intro 5765
mp 5735 5757 5766
mp 5731 5767 2051
mp 117 5727 5768
+ 444 1
= 5770 2889
imp 5771 89
all 5772
imp 5773 89
+ 2894 265
= 17 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5774 5780
imp 5781 89
= 169 622
imp 5783 89
all 5784
imp 5785 89
* 168 267
s 5787
= 7 5788
imp 5789 89
all 5790
imp 5791 89
* 1 5788
+ 5793 5
= 260 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5792 5799
imp 5800 89
imp 5801 343
imp 5786 5802
all 5803
all 5804
imp 5805 89
imp 5782 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
spec 5812 1 2051
imp 4619 5629
imp 5453 5816
all 5817
all 5818
imp 5819 89
imp 5615 5820
imp 5821 89
spec 5595 17 2051
mp 5615 2051 2051
= 280 436
imp 5825 89
all 5826
imp 5827 89
= 7 4202
imp 5829 89
all 5830
imp 5831 89
+ 4207 5
= 248 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5832 5838
imp 5839 89
= 127 5833
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5832 5845
imp 5846 89
imp 5840 5847
imp 5828 5848
= 248 1235
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 1233 5854
imp 5855 89
imp 5700 5856
imp 5786 5857
all 5858
spec 5859 5 2051
spec 5849 1 5860
mp 5453 5861 2051
* 241 622
s 5863
= 7 5864
imp 5865 89
all 5866
imp 5867 89
* 1 5864
+ 5869 5
= 267 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5868 5875
imp 5876 89
imp 5877 5840
imp 5828 5878
imp 5801 5700
imp 5786 5880
all 5881
spec 5882 5 2051
spec 5879 1 5883
mp 5453 5884 2051
mp 4619 5885 2051
mp 5622 5862 5886
intro 5887
intro 5888
gen 5889
gen 5890
mp 5819 5824 5891
intro 5892
mp 5822 5823 5893
intro 5894
mp 5597 5815 5895
intro 5896
intro 5897
mp 5633 2051 2051
intro 5899
intro 5900
mp 5635 2051 5901
intro 5902
dne 5903
mp 5633 5898 5904
intro 5905
intro 5824
intro 5907
mp 5635 2051 5908
intro 5909
dne 5910
mp 5615 5906 5911
intro 5912
mp 5636 5913 2051
mp 5814 2051 5914
intro 5915
gen 5916
mp 5638 5769 5917
intro 5918
dne 5919
mp 5600 2051 5920
intro 5921
gen 5922
mp 5472 5587 5923
intro 5924
dne 5925
intro 5926
mp 5425 2051 2051
intro 5928
intro 5929
mp 5427 2051 5930
intro 5931
dne 5932
mp 5425 5927 5933
intro 5934
mp 5419 2051 2051
intro 5936
intro 5937
mp 5427 2051 5938
intro 5939
dne 5940
mp 5419 5935 5941
intro 5942
mp 5428 2051 2051
intro 5944
intro 5945
mp 5430 2051 5946
intro 5947
dne 5948
mp 5428 5943 5949
intro 5950
mp 811 2051 2051
intro 5952
intro 5953
mp 5430 2051 5954
intro 5955
dne 5956
mp 811 5951 5957
intro 5958
mp 5431 5959 2051
mp 5466 2051 5960
intro 5961
gen 5962
mp 5433 5449 5963
intro 5964
dne 5965
gen 5966
gen 5967
gen 5968
gen 5969
mp 1259 5416 5970
intro 5971
= 169 127
imp 5973 89
all 5974
imp 5975 89
imp 1242 5629
imp 5976 5977
all 5978
all 5979
imp 5980 89
all 5981
imp 5982 89
imp 846 5983
all 5984
= 25 17
imp 5986 89
all 5987
imp 5988 89
spec 5984 5 2051
spec 92 5 2051
mp 5989 5990 5991
intro 5992
= 169 406
imp 5994 89
all 5995
imp 5996 89
imp 5997 5977
all 5998
all 5999
imp 6000 89
all 6001
imp 6002 89
imp 988 6003
imp 5984 6004
all 6005
= 2 17
imp 6007 89
all 6008
imp 6009 89
= 169 0
imp 6011 89
all 6012
imp 6013 89
imp 6014 1196
all 6015
all 6016
imp 6017 89
all 6018
imp 6019 89
imp 6010 6020
ind 5984
= 0 336
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 334 6027
imp 6028 89
imp 3877 6029
imp 6014 6030
all 6031
all 6032
spec 6018 0 2051
= 169 17
imp 6035 89
all 6036
imp 6037 89
spec 181 5 2051
= 280 0
imp 6040 89
all 6041
imp 6042 89
= 280 5
imp 6044 89
all 6045
imp 6046 89
imp 97 6047
imp 6043 6048
= 407 17
imp 6050 89
all 6051
imp 6052 89
imp 108 4677
imp 6053 6054
all 6055
spec 125 6 2051
spec 6056 0 6057
spec 6049 5 6058
mp 6014 6059 2051
spec 97 5 2051
mp 6010 6060 6061
mp 6038 6039 6062
intro 6063
dne 6064
intro 6065
intro 6066
gen 6067
gen 6068
mp 6033 6034 6069
intro 6070
intro 6071
mp 6021 6022 6072
mp 846 2051 2051
= 169 367
imp 6075 89
all 6076
imp 6077 89
imp 4619 1083
imp 6078 6079
all 6080
all 6081
imp 6082 89
all 6083
imp 6084 89
= 258 5833
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 5832 6090
imp 6091 89
imp 6092 89
all 6093
imp 1242 89
all 6095
imp 6096 89
= 622 336
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 334 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
all 6107
spec 901 248 2051
spec 6108 127 6109
spec 6097 5 6110
= 169 444
imp 6112 89
all 6113
imp 6114 89
imp 5517 5707
imp 6115 6116
all 6117
all 6118
imp 6119 89
all 6120
imp 6121 89
= 5 4298
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 4296 6127
imp 6128 89
imp 5856 5707
imp 1227 6130
all 6131
all 6132
imp 6133 89
imp 6129 6134
imp 6135 89
imp 6136 89
all 6137
= 216 248
imp 6139 89
all 6140
imp 6141 89
= 59 265
imp 6143 89
all 6144
imp 6145 89
imp 5481 6146
imp 811 6147
all 6148
= 5 4416
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 4414 6154
imp 6155 89
= 265 4612
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 4610 6161
imp 6162 89
= 112 4612
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 4610 6168
imp 6169 89
imp 6163 6170
imp 5453 6171
all 6172
all 6173
imp 6174 89
imp 6156 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 5481 6180
imp 6149 6181
imp 6142 6182
= 216 265
imp 6184 89
all 6185
imp 6186 89
= 59 258
imp 6188 89
all 6189
imp 6190 89
imp 846 6191
imp 811 6192
all 6193
= 5 4253
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 4251 6199
imp 6200 89
= 258 5510
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 5508 6206
imp 6207 89
= 112 5510
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 5508 6213
imp 6214 89
imp 6208 6215
imp 1061 6216
all 6217
all 6218
imp 6219 89
imp 6201 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 5645 6225
imp 6194 6226
imp 6187 6227
all 6228
= 436 1069
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 1067 6234
imp 6235 89
imp 6236 1083
imp 1061 6237
all 6238
all 6239
imp 6240 89
imp 1057 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 846 6246
imp 1050 6247
imp 1043 6248
all 6249
all 6250
spec 1099 5 2051
spec 6251 112 6252
spec 6229 17 6253
spec 6183 1 6254
mp 925 6255 2051
= 8 258
imp 6257 89
all 6258
imp 6259 89
imp 6260 6146
imp 811 6261
spec 6262 1 2051
mp 811 6263 2051
= 128 265
imp 6265 89
all 6266
imp 6267 89
= 25 248
imp 6269 89
all 6270
imp 6271 89
imp 5477 108
imp 6272 6273
spec 125 1 2051
spec 124 112 6275
spec 6274 248 6276
mp 929 6277 2051
mp 6268 6278 2051
mp 5645 6264 6279
intro 6280
intro 6281
gen 6282
mp 936 6256 6283
= 259 127
imp 6285 89
all 6286
imp 6287 89
= 25 436
imp 6289 89
all 6290
imp 6291 89
imp 5532 108
imp 6292 6293
spec 124 265 6275
spec 6294 112 6295
imp 4586 4745
= 8 622
imp 6298 89
all 6299
imp 6300 89
imp 4619 6301
all 6302
= 267 336
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 334 6308
imp 6309 89
= 8 267
imp 6311 89
all 6312
imp 6313 89
imp 6310 6314
all 6315
all 6316
spec 1104 265 2051
spec 6317 248 6318
spec 6303 17 6319
spec 6297 1 6320
mp 6092 6321 2051
mp 6260 6296 6322
mp 6288 6323 2051
mp 929 6284 6324
= 169 281
imp 6326 89
all 6327
imp 6328 89
imp 5801 6170
imp 6329 6330
all 6331
all 6332
imp 6333 89
all 6334
imp 6335 89
spec 6334 1 2051
= 5 248
imp 6338 89
= 280 258
imp 6340 89
all 6341
imp 6342 89
* 241 436
s 6344
= 7 6345
imp 6346 89
all 6347
imp 6348 89
* 1 6345
+ 6350 5
= 265 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6349 6356
imp 6357 89
= 127 6351
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6349 6363
imp 6364 89
imp 6358 6365
imp 6343 6366
= 248 5510
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 5508 6372
imp 6373 89
imp 6208 6374
imp 440 6375
all 6376
spec 6377 5 2051
spec 6367 1 6378
mp 1227 6379 2051
* 241 267
s 6381
= 7 6382
imp 6383 89
all 6384
imp 6385 89
* 1 6382
+ 6387 5
= 260 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6386 6393
imp 6394 89
imp 6395 6358
imp 6343 6396
* 168 260
s 6398
= 7 6399
imp 6400 89
all 6401
imp 6402 89
* 1 6399
+ 6404 5
= 282 6405
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
imp 6403 6410
imp 6411 89
imp 6412 6208
imp 440 6413
all 6414
spec 6415 5 2051
spec 6397 1 6416
mp 1227 6417 2051
mp 5517 6418 2051
mp 5856 6380 6419
intro 6420
= 25 265
imp 6422 89
all 6423
imp 6424 89
= 17 1
imp 6426 89
imp 6427 6047
imp 121 6428
spec 210 5 2051
spec 6429 248 6430
= 280 6
imp 6432 89
all 6433
imp 6434 89
imp 6435 121
spec 834 5 2051
spec 6436 248 6437
mp 6115 6438 2051
mp 6425 6431 6439
mp 6339 6440 2051
mp 1227 6421 6441
mp 5707 2051 6442
intro 6443
* 6 436
s 6445
= 169 6446
imp 6447 89
all 6448
imp 6449 89
* 1 6446
+ 6451 17
= 127 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6450 6457
imp 6458 89
= 1 17
refl 5
law 6461
subst 6460 5 248 2051 6462
= 7 624
imp 6464 89
all 6465
imp 6466 89
+ 629 5
= 267 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 6467 6473
imp 6474 89
* 281 436
s 6476
= 7 6477
imp 6478 89
all 6479
imp 6480 89
* 1 6477
+ 6482 5
= 127 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
= 407 624
imp 6491 89
all 6492
imp 6493 89
+ 629 127
= 267 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6494 6500
imp 6501 89
= 368 1468
imp 6503 89
all 6504
imp 6505 89
+ 1473 248
= 260 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6506 6512
imp 6513 89
= 7 1468
imp 6515 89
all 6516
imp 6517 89
+ 1473 5
= 260 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6518 6524
imp 6525 89
= 127 1
imp 6526 6527
imp 6514 6528
= 169 2772
imp 6530 89
all 6531
imp 6532 89
+ 2777 17
= 282 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6533 6539
imp 6540 89
= 7 2772
imp 6542 89
all 6543
imp 6544 89
+ 2777 5
= 282 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6545 6551
imp 6552 89
imp 6553 104
imp 6541 6554
all 6555
* 241 282
s 6557
= 169 6558
imp 6559 89
all 6560
imp 6561 89
* 1 6558
+ 6563 17
= 289 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6562 6569
imp 6570 89
= 7 6558
imp 6572 89
all 6573
imp 6574 89
+ 6563 5
= 289 6576
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 6575 6581
imp 6582 89
imp 6583 104
imp 6571 6584
all 6585
all 6586
= 308 250
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 247 6592
imp 6593 89
= 308 1162
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 1161 6599
imp 6600 89
imp 6601 104
imp 6594 6602
all 6603
all 6604
all 6605
spec 1175 622 2051
spec 6606 436 6607
spec 6587 248 6608
spec 6556 112 6609
spec 6529 1 6610
mp 6502 6611 2051
mp 6475 6612 2051
subst 6490 112 1 6613 2051
intro 6614
* 6 267
s 6616
= 169 6617
imp 6618 89
all 6619
imp 6620 89
* 1 6617
+ 6622 17
= 260 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6621 6628
imp 6629 89
= 1 265
refl 248
law 6632
subst 6631 248 5 6463 6633
subst 6630 5 248 6634 2051
mp 6475 6615 6635
subst 6459 248 5 6463 6636
mp 5707 2051 6637
intro 6638
mp 6339 6444 6639
intro 6640
dne 6641
intro 6642
intro 6643
gen 6644
gen 6645
mp 6119 6337 6646
intro 6647
intro 6648
mp 6133 2051 2051
intro 6650
intro 6651
mp 6135 2051 6652
intro 6653
dne 6654
mp 6133 6649 6655
intro 6656
mp 6129 2051 2051
intro 6658
intro 6659
mp 6135 2051 6660
intro 6661
dne 6662
mp 6129 6657 6663
intro 6664
mp 6136 6665 2051
mp 6336 2051 6666
intro 6667
gen 6668
mp 6138 6325 6669
intro 6670
dne 6671
mp 6122 2051 6672
intro 6673
gen 6674
mp 6094 6111 6675
intro 6676
dne 6677
mp 6085 2051 6678
intro 6679
gen 6680
mp 5982 6074 6681
intro 6682
dne 6683
intro 6684
= 25 168
imp 6686 89
all 6687
imp 6688 89
imp 186 108
imp 6689 6690
spec 124 193 6275
spec 6691 17 6692
spec 102 1 2051
mp 102 6693 6694
mp 988 6695 2051
mp 846 6685 6696
intro 6697
intro 6698
gen 6699
mp 6006 6073 6700
mp 5985 5993 6701
intro 6702
intro 6703
intro 6704
gen 6705
gen 6706
gen 6707
gen 6708
mp 1209 5972 6709
intro 6710
+ 1020 5
= 6712 248
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 1161 6717
imp 6718 89
+ 1020 17
= 6720 248
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 247 6725
imp 6726 89
* 4292 1
+ 6728 112
= 6729 265
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 4530 6734
imp 6735 89
+ 6728 5
= 6737 265
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 4590 6742
imp 6743 89
imp 6744 6426
imp 6736 6745
* 4410 1
+ 6747 17
= 6748 258
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 4414 6753
imp 6754 89
= 7 4410
imp 6756 89
all 6757
imp 6758 89
+ 6747 5
= 6760 258
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6759 6765
imp 6766 89
imp 6767 104
imp 6755 6768
all 6769
= 1132 436
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 1131 6775
imp 6776 89
= 870 436
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 868 6782
imp 6783 89
imp 6784 104
imp 6777 6785
all 6786
all 6787
spec 1151 127 2051
spec 6788 329 6789
spec 6770 5 6790
spec 6746 1 6791
imp 4598 6744
* 1063 1
+ 6794 5
= 6795 258
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 1067 6800
imp 6801 89
imp 1076 6802
all 6803
= 436 336
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 334 6809
imp 6810 89
= 884 436
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 334 6816
imp 6817 89
imp 6811 6818
all 6819
all 6820
spec 1156 127 2051
spec 6821 112 6822
spec 6804 17 6823
spec 6793 5 6824
mp 257 6825 2051
mp 6727 6792 6826
spec 6793 1 6824
mp 1169 6828 2051
mp 6719 6827 6829
intro 6830
intro 6831
gen 6832
gen 6833
gen 6834
gen 6835
gen 6836
mp 1176 6711 6837
intro 6838
mp 334 2051 2051
intro 6840
intro 6841
mp 342 2051 6842
intro 6843
dne 6844
mp 334 2051 6845
mp 340 2051 2051
intro 6847
intro 6848
mp 342 2051 6849
intro 6850
dne 6851
spec 6722 1 2051
* 243 5
+ 6854 17
= 6855 1
= 1 248
refl 127
law 6858
subst 6857 127 336 2051 6859
= 6855 42
= 1020 249
spec 66 330 2051
spec 6862 1 6863
refl 884
law 6865
subst 6861 883 335 6864 6866
subst 6856 336 127 6860 6867
mp 885 6853 6868
intro 6869
mp 6724 2051 6870
intro 6871
gen 6872
mp 339 6852 6873
intro 6874
dne 6875
mp 888 6846 6876
intro 6877
intro 6878
gen 6879
gen 6880
gen 6881
gen 6882
mp 1157 6839 6883
intro 6884
imp 1118 89
all 6886
= 112 17
+ 1113 17
= 1114 6889
+ 1 127
= 6891 5761
= 127 112
imp 6892 6893
+ 1 248
= 6895 13
= 248 5
imp 6896 6897
all 6898
spec 46 112 2051
spec 6899 17 6900
spec 6894 1113 6901
* 367 17
+ 6903 127
= 6904 1
= 265 1
* 367 1
+ 6907 112
+ 6903 112
= 6908 6909
imp 846 6426
imp 121 6911
spec 214 5 2051
spec 6912 1 6913
= 280 367
imp 6915 89
all 6916
imp 6917 89
= 407 444
imp 6919 89
all 6920
imp 6921 89
+ 1260 112
= 6923 265
+ 6907 127
= 6925 265
imp 6926 204
imp 6924 6927
imp 6922 6928
= 368 281
imp 6930 89
all 6931
imp 6932 89
+ 445 127
= 6934 258
* 444 1
+ 6936 248
= 6937 258
imp 6938 204
imp 6935 6939
imp 6933 6940
all 6941
= 5770 638
imp 6943 89
all 6944
imp 6945 89
+ 2888 248
= 6947 436
* 281 1
+ 6949 17
= 6950 436
imp 6951 204
imp 6948 6952
imp 6946 6953
all 6954
all 6955
= 407 1482
imp 6957 89
all 6958
imp 6959 89
* 638 5
+ 6961 112
= 6962 622
* 638 1
+ 6964 17
= 6965 622
imp 6966 204
imp 6963 6967
imp 6960 6968
all 6969
all 6970
all 6971
= 1114 267
= 1117 267
imp 6974 204
imp 6973 6975
imp 1112 6976
all 6977
all 6978
all 6979
all 6980
spec 1126 248 2051
spec 6981 127 6982
spec 6972 17 6983
spec 6956 112 6984
spec 6942 1 6985
spec 6929 5 6986
mp 6918 6987 2051
mp 1118 6988 2051
mp 1115 6989 2051
mp 108 6914 6990
= 368 444
imp 6992 89
all 6993
imp 6994 89
= 6904 265
= 6908 265
imp 6997 846
imp 6996 6998
imp 6995 6999
= 5770 281
imp 7001 89
all 7002
imp 7003 89
+ 445 248
= 7005 258
+ 6936 127
= 7007 258
imp 7008 204
imp 7006 7009
imp 7004 7010
all 7011
= 5092 638
imp 7013 89
all 7014
imp 7015 89
+ 2888 265
= 7017 436
imp 7018 6952
imp 7016 7019
all 7020
all 7021
spec 6972 112 6983
spec 7022 17 7023
spec 7012 5 7024
spec 7000 1 7025
mp 1112 7026 2051
mp 1115 7027 2051
mp 1118 7028 2051
mp 204 6991 7029
subst 6460 5 1 7030 6462
subst 4796 1 5 7031 4798
refl 6889
law 7033
subst 6910 5 1 7032 7034
= 1 6923
refl 1117
law 7037
subst 7036 1117 248 2051 7038
subst 6906 1117 6889 7035 7039
subst 6905 248 6889 7040 2051
mp 6890 6902 7041
mp 6888 2051 7042
intro 7043
gen 7044
mp 6887 2051 7045
intro 7046
dne 7047
mp 37 2051 7048
intro 7049
gen 7050
mp 1135 2051 7051
intro 7052
dne 7053
intro 7054
mp 1143 2051 2051
intro 7056
intro 7057
mp 1145 2051 7058
intro 7059
dne 7060
mp 1143 7055 7061
intro 7062
mp 868 2051 2051
intro 7064
intro 7065
mp 1145 2051 7066
intro 7067
dne 7068
mp 868 7063 7069
intro 7070
mp 1146 7071 2051
intro 7072
mp 1136 2051 2051
intro 7074
intro 7075
mp 1138 2051 7076
intro 7077
dne 7078
mp 1136 7073 7079
intro 7080
mp 1131 2051 2051
intro 7082
intro 7083
mp 1138 2051 7084
intro 7085
dne 7086
mp 1131 7081 7087
intro 7088
mp 1139 7089 2051
intro 7090
intro 7091
gen 7092
gen 7093
gen 7094
gen 7095
mp 1152 6885 7096
intro 7097
s 6904
+ 7099 1
= 7100 6904
imp 7101 89
all 7102
imp 7103 89
spec 181 1114 2051
+ 6923 1
= 7106 6904
imp 7107 89
all 7108
imp 7109 89
= 7100 6923
imp 7111 89
all 7112
imp 7113 89
* 444 112
+ 7115 248
s 7116
+ 7117 1
* 444 17
+ 7119 127
= 7118 7120
imp 7121 89
all 7122
imp 7123 89
+ 7120 1
= 7125 5
imp 7126 89
all 7127
imp 7128 89
= 7118 5
imp 7130 89
all 7131
imp 7132 89
imp 7129 7133
imp 7124 7134
* 281 127
+ 7136 265
s 7137
+ 7138 1
= 7139 17
imp 7140 89
all 7141
imp 7142 89
= 7139 5
imp 7144 89
all 7145
imp 7146 89
imp 108 7147
imp 7143 7148
all 7149
s 1114
spec 125 7151 2051
spec 7150 1117 7152
spec 7135 1114 7153
+ 6903 367
+ 7155 1
= 7156 6923
imp 7157 89
all 7158
imp 7159 89
= 7100 7155
imp 7161 89
all 7162
imp 7163 89
+ 7115 444
= 7118 7165
imp 7166 89
all 7167
imp 7168 89
+ 7165 1
= 7170 5
imp 7171 89
all 7172
imp 7173 89
imp 7174 7133
imp 7169 7175
+ 1113 406
spec 7150 7177 7152
spec 7176 1117 7178
+ 6903 406
+ 7180 1
= 7181 7155
imp 7182 89
all 7183
imp 7184 89
= 7100 7180
imp 7186 89
all 7187
imp 7188 89
+ 7115 367
= 7118 7190
imp 7191 89
all 7192
imp 7193 89
+ 7190 1
= 7195 5
imp 7196 89
all 7197
imp 7198 89
imp 7199 7133
imp 7194 7200
+ 1113 241
spec 7150 7202 7152
spec 7201 7177 7203
= 7151 7202
= 7099 1
imp 7206 7133
spec 110 7151 2051
spec 7207 7202 7208
= 1 7180
addS 1113 112
law 7211
refl 7202
law 7213
subst 7210 7202 7151 7212 7214
mp 7205 7209 7215
mp 7189 7204 7216
+ 6903 1
= 7218 6903
imp 7219 89
all 7220
imp 7221 89
+ 7115 1
= 7223 7115
imp 7224 89
all 7225
imp 7226 89
= 368 5
imp 7228 89
all 7229
imp 7230 89
+ 7115 5
= 7195 7232
imp 7233 89
all 7234
imp 7235 89
imp 7231 7236
imp 7227 7237
+ 7136 1
= 7239 7136
imp 7240 89
all 7241
imp 7242 89
+ 7136 17
+ 7244 1
+ 7136 5
= 7245 7246
imp 7247 89
all 7248
imp 7249 89
imp 108 7250
imp 7243 7251
all 7252
* 638 248
+ 7254 1
= 7255 112
imp 7256 89
all 7257
imp 7258 89
+ 7254 17
+ 7260 1
= 7261 135
imp 7262 89
all 7263
imp 7264 89
imp 108 7265
imp 7259 7266
all 7267
all 7268
spec 144 1113 2051
spec 7269 1113 7270
spec 7253 241 7271
spec 7238 406 7272
spec 92 1113 2051
mp 7222 7273 7274
mp 1112 7275 2051
mp 7185 7217 7276
mp 7164 7179 7277
+ 1260 1
= 7279 6923
imp 7280 89
all 7281
imp 7282 89
= 7156 1260
imp 7284 89
all 7285
imp 7286 89
= 7170 7119
imp 7288 89
all 7289
imp 7290 89
+ 7119 1
= 7292 5
imp 7293 89
all 7294
imp 7295 89
imp 7296 7174
imp 7291 7297
+ 7136 281
+ 7299 1
= 7300 17
imp 7301 89
all 7302
imp 7303 89
= 7300 5
imp 7305 89
all 7306
imp 7307 89
imp 108 7308
imp 7304 7309
all 7310
spec 125 7177 2051
spec 7311 1116 7312
spec 7298 1117 7313
* 367 168
+ 7315 1
= 7316 1260
imp 7317 89
all 7318
imp 7319 89
= 7156 7315
imp 7321 89
all 7322
imp 7323 89
* 444 241
= 7170 7325
imp 7326 89
all 7327
imp 7328 89
+ 7325 1
= 7330 5
imp 7331 89
all 7332
imp 7333 89
imp 7334 7174
imp 7329 7335
* 406 6
spec 7311 7337 7312
spec 7336 1116 7338
= 7177 7337
= 7155 1
imp 7341 7174
spec 110 7177 2051
spec 7342 7337 7343
= 1 7315
mulS 406 5
law 7346
refl 7337
law 7348
subst 7345 7337 7177 7347 7349
mp 7340 7344 7350
mp 7324 7339 7351
= 368 367
imp 7353 89
all 7354
imp 7355 89
= 5770 444
imp 7357 89
all 7358
imp 7359 89
= 7330 445
imp 7361 89
all 7362
imp 7363 89
imp 6047 7364
imp 7360 7365
= 5092 281
imp 7367 89
all 7368
imp 7369 89
* 281 17
+ 7371 1
= 7372 2888
imp 7373 89
all 7374
imp 7375 89
imp 108 7376
imp 7370 7377
all 7378
= 639 112
imp 7380 89
all 7381
imp 7382 89
+ 5093 1
= 7384 148
imp 7385 89
all 7386
imp 7387 89
imp 108 7388
imp 7383 7389
all 7390
all 7391
spec 157 406 2051
spec 7392 406 7393
spec 7379 6 7394
spec 7366 1 7395
spec 92 406 2051
mp 7356 7396 7397
mp 186 7398 2051
mp 7320 7352 7399
mp 7287 7314 7400
= 1117 1117
spec 7281 17 2051
mp 7402 7403 7038
intro 7404
mp 7283 7401 7405
mp 7160 7278 7406
mp 7114 7154 7407
= 1117 1114
= 6923 1
imp 7410 7129
spec 110 1117 2051
spec 7411 1114 7412
= 1 6904
refl 1114
law 7415
subst 7414 1114 248 2051 7416
subst 7410 248 1114 7417 2051
mp 7409 7413 7418
mp 7110 7408 7419
mp 7104 7105 7420
intro 7421
imp 204 89
spec 1107 1 2051
spec 1106 5 7424
mp 7423 7425 2051
mp 186 7422 7426
intro 7427
dne 7428
intro 7429
intro 7430
intro 7431
gen 7432
gen 7433
gen 7434
gen 7435
gen 7436
gen 7437
mp 1127 7098 7438
intro 7439
imp 4796 89
spec 209 5 4746
imp 854 846
spec 206 5 2051
spec 7443 1 7444
mp 200 7445 2051
mp 204 7442 7446
imp 6426 121
spec 110 5 2051
spec 7448 1 7449
subst 4796 1 5 2051 4798
mp 104 7450 7451
mp 108 2051 7452
intro 7453
mp 7441 7447 7454
intro 7455
gen 7456
gen 7457
mp 1108 7440 7458
intro 7459
+ 5 335
= 7461 127
spec 6270 335 2051
* 5 243
+ 17 7464
= 7465 1
= 25 42
spec 15 5 2051
spec 7467 335 7468
subst 7466 336 127 6860 7469
mp 7462 7463 7470
intro 7471
mp 6272 2051 7472
intro 7473
gen 7474
mp 339 6852 7475
intro 7476
dne 7477
intro 7478
gen 7479
gen 7480
gen 7481
gen 7482
mp 1105 7460 7483
intro 7484
= 7 127
imp 7486 89
all 7487
imp 7488 89
* 6 248
s 7490
* 7491 1
* 4292 17
s 7493
= 7492 7494
imp 7495 89
all 7496
imp 7497 89
imp 7489 7498
all 7499
imp 7500 89
all 7501
imp 204 933
imp 811 7503
all 7504
* 6 265
s 7506
* 7507 1
* 4202 17
s 7509
= 7508 7510
imp 7511 89
all 7512
imp 7513 89
imp 988 7514
all 7515
imp 7516 89
all 7517
imp 7518 89
imp 7505 7519
imp 925 7520
spec 1005 17 2051
spec 7521 5 7522
mp 1043 7523 2051
mp 1050 7524 2051
= 5 4531
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 4530 7530
imp 7531 89
imp 1242 5707
imp 1227 7533
all 7534
all 7535
imp 7536 89
imp 7532 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
s 6854
* 242 248
+ 7544 17
* 7543 7545
+ 248 7546
= 7547 250
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 247 7552
imp 7553 89
* 4410 112
s 7555
* 4409 258
+ 7557 127
* 7556 7558
+ 258 7559
= 7560 1069
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 1067 7565
imp 7566 89
imp 1076 7567
imp 1061 7568
all 7569
all 7570
imp 7571 89
imp 7554 7572
imp 7573 89
s 883
* 329 127
+ 7576 5
* 7575 7577
+ 127 7578
spec 7540 7579 2051
= 25 242
imp 7581 89
all 7582
imp 7583 89
imp 121 6435
spec 175 5 2051
spec 7585 329 7586
= 128 242
imp 7588 89
all 7589
imp 7590 89
= 25 127
imp 7592 89
all 7593
imp 7594 89
= 113 248
imp 7596 89
all 7597
imp 7598 89
imp 5477 121
imp 7599 7600
= 128 17
imp 7602 89
all 7603
imp 7604 89
imp 108 1180
imp 7605 7606
all 7607
spec 125 5 2051
spec 7608 112 7609
spec 7601 329 7610
mp 7595 7611 2051
+ 4160 1
= 7613 242
imp 7614 89
all 7615
imp 7616 89
= 128 4160
imp 7618 89
all 7619
imp 7620 89
* 51 248
= 5473 7622
imp 7623 89
all 7624
imp 7625 89
+ 7622 1
= 7627 5
imp 7628 89
all 7629
imp 7630 89
imp 7631 5477
imp 7626 7632
= 605 17
imp 7634 89
all 7635
imp 7636 89
imp 108 5488
imp 7637 7638
all 7639
spec 125 112 2051
spec 7640 4137 7641
spec 7633 329 7642
= 112 4137
imp 6527 5477
spec 110 112 2051
spec 7645 4137 7646
= 1 4160
spec 56 112 2051
refl 4137
law 7650
subst 7648 4137 112 7649 7651
mp 7644 7647 7652
mp 7621 7643 7653
= 128 127
imp 7655 89
all 7656
imp 7657 89
= 216 241
imp 7659 89
all 7660
imp 7661 89
= 216 406
imp 7663 89
all 7664
imp 7665 89
= 7627 1113
imp 7667 89
all 7668
imp 7669 89
imp 5477 7670
imp 7666 7671
= 216 367
imp 7673 89
all 7674
imp 7675 89
+ 4175 1
= 7677 1260
imp 7678 89
all 7679
imp 7680 89
imp 108 7681
imp 7676 7682
all 7683
= 7677 148
imp 7685 89
all 7686
imp 7687 89
imp 108 7688
imp 1043 7689
all 7690
all 7691
spec 157 51 2051
spec 7692 168 7693
spec 7684 112 7694
spec 7672 112 7695
spec 220 17 2051
mp 7662 7696 7697
spec 92 112 2051
mp 7658 7698 7699
mp 7617 7654 7700
mp 7591 7612 7701
mp 7584 7587 7702
mp 247 2051 7703
* 1 7577
+ 7705 127
* 7706 330
+ 7707 5
= 7579 7708
spec 7549 7706 2051
s 1020
* 7711 7545
+ 248 7712
* 1 7545
+ 7714 248
* 7715 243
+ 7716 17
= 7713 7717
s 6728
* 4291 265
+ 7720 5
* 7719 7721
+ 265 7722
* 1 7721
+ 7724 265
* 7725 4292
+ 7726 5
= 7723 7727
all 7728
s 6747
* 4409 17
+ 7731 5
* 7730 7732
+ 17 7733
* 1 7732
+ 7735 17
* 7736 4410
+ 7737 5
= 7734 7738
all 7739
all 7740
spec 1018 329 2051
spec 7741 127 7742
spec 7729 5 7743
spec 7718 1 7744
mp 7709 7710 7745
intro 7746
mp 7551 7704 7747
intro 7748
mp 7554 2051 7749
= 6794 7559
imp 7751 89
all 7752
imp 7753 89
* 4247 1
= 7755 5
imp 7756 89
all 7757
imp 7758 89
= 4918 4253
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 4251 7764
imp 7765 89
imp 7759 7766
imp 4260 7767
+ 7720 112
* 7494 7769
* 406 436
s 7771
= 169 7772
imp 7773 89
all 7774
imp 7775 89
* 1 7772
+ 7777 17
= 622 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7776 7783
imp 7784 89
* 7772 1
= 7786 5
imp 7787 89
all 7788
imp 7789 89
+ 622 5
= 7791 7778
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7776 7796
imp 7797 89
imp 7790 7798
imp 7785 7799
all 7800
= 169 5864
imp 7802 89
all 7803
imp 7804 89
+ 5869 17
= 267 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7805 7811
imp 7812 89
* 5864 1
= 7814 5
imp 7815 89
all 7816
imp 7817 89
+ 267 5
= 7819 7806
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7805 7824
imp 7825 89
imp 7818 7826
imp 7813 7827
all 7828
all 7829
= 260 250
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 247 7835
imp 7836 89
+ 260 5
= 7838 250
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 247 7843
imp 7844 89
imp 1024 7845
imp 7837 7846
all 7847
all 7848
all 7849
spec 1038 265 2051
spec 7850 248 7851
spec 7830 5 7852
spec 7801 1 7853
spec 7768 7770 7854
mp 1076 7855 2051
= 6794 7556
imp 7857 89
all 7858
imp 7859 89
* 444 258
s 7861
* 7862 127
s 7863
= 7755 7864
imp 7865 89
all 7866
imp 7867 89
* 7864 5
= 7755 7869
imp 7870 89
all 7871
imp 7872 89
imp 7868 7873
= 7786 17
imp 7875 89
all 7876
imp 7877 89
= 7786 69
imp 7879 89
all 7880
imp 7881 89
imp 7878 7882
all 7883
spec 831 7491 2051
spec 7884 7494 7885
spec 7874 7769 7886
* 6 258
s 7888
* 7889 1
= 7890 7864
imp 7891 89
all 7892
imp 7893 89
imp 1278 7894
spec 7895 5 2051
mp 1061 7896 2051
mp 7860 7887 7897
mp 7754 7856 7898
intro 7899
intro 7900
gen 7901
gen 7902
mp 7571 7750 7903
intro 7904
mp 7574 7580 7905
intro 7906
mp 7542 2051 7907
intro 7908
gen 7909
mp 7502 7525 7910
intro 7911
dne 7912
intro 7913
intro 7914
intro 7915
gen 7916
gen 7917
gen 7918
gen 7919
mp 1100 7485 7920
intro 7921
mp 247 2051 2051
intro 7923
intro 7924
mp 256 2051 7925
intro 7926
dne 7927
mp 247 2051 7928
mp 254 2051 2051
intro 7930
intro 7931
mp 256 2051 7932
intro 7933
dne 7934
+ 265 17
= 7936 4531
imp 7937 89
all 7938
imp 7939 89
= 6728 17
imp 7941 89
all 7942
+ 4415 127
= 2760 7944
imp 7945 89
all 7946
imp 7947 89
* 8 4292
+ 7949 112
= 7936 7950
spec 7946 8 2051
* 18 4410
+ 7953 127
= 5761 7954
* 5 4292
+ 7956 112
refl 265
law 7958
subst 4199 265 7957 2051 7959
* 17 4410
+ 7961 127
+ 7962 1
= 7963 7954
= 1 112
* 4410 5
= 1 7966
refl 6728
law 7968
subst 7967 6728 17 2051 7969
refl 17
law 7971
subst 7965 17 6728 7970 7972
+ 7962 7966
= 7974 1
* 127 248
* 1 7976
* 1 248
* 5 7976
* 5 248
+ 7980 112
+ 7979 7981
+ 5 7982
+ 7978 7983
+ 7977 7984
+ 1 7985
= 1 7954
= 7954 1
+ 7979 7980
+ 5 7989
+ 7978 7990
+ 7977 7991
+ 1 7992
+ 7993 112
* 248 265
* 5 7995
* 5 265
* 17 7995
* 17 265
+ 7998 7999
+ 17 8000
+ 7997 8001
+ 7996 8002
+ 5 8003
+ 8004 127
= 8005 1
+ 7992 112
+ 1 8007
+ 8003 127
+ 5 8009
= 8010 8
= 8009 1
+ 7991 112
+ 7977 8013
+ 8002 127
+ 7996 8015
+ 7996 1
= 8016 8017
= 8015 1
+ 7990 112
+ 7978 8020
+ 8001 127
+ 7997 8022
+ 7997 1
= 8023 8024
= 8022 1
+ 7989 112
+ 5 8027
+ 8000 127
+ 17 8029
= 8030 25
+ 8000 1
+ 7999 1
+ 7998 8033
= 8032 8034
* 265 258
* 112 8036
+ 8037 5
+ 8038 1
+ 8037 8
= 8039 8040
all 8041
spec 23 7979 2051
spec 8042 7980 8043
spec 8035 112 8044
refl 8028
law 8046
subst 8031 8027 7982 8045 8047
+ 8001 1
+ 17 8032
= 8049 8050
+ 112 8
= 159 8052
all 8053
spec 23 5 2051
spec 8054 7989 8055
spec 8051 112 8056
subst 8026 8028 7983 8048 8057
refl 8021
law 8059
subst 8025 8020 7983 8058 8060
+ 8002 1
+ 7997 8049
= 8062 8063
* 17 258
+ 8065 5
+ 8066 1
+ 8065 8
= 8067 8068
all 8069
spec 23 7978 2051
spec 8070 7990 8071
spec 8064 112 8072
subst 8019 8021 7984 8061 8073
refl 8014
law 8075
subst 8018 8013 7984 8074 8076
+ 8003 1
+ 7996 8062
= 8078 8079
* 17 8036
+ 8081 5
+ 8082 1
+ 8081 8
= 8083 8084
all 8085
spec 23 7977 2051
spec 8086 7991 8087
spec 8080 112 8088
subst 8012 8014 7985 8077 8089
refl 8008
law 8091
subst 8011 8007 7985 8090 8092
+ 8004 1
+ 5 8078
= 8094 8095
spec 23 1 2051
spec 22 7992 8097
spec 8096 112 8098
subst 8006 8008 7986 8093 8099
= 7954 6891
= 7953 1
+ 7976 248
+ 51 8103
* 13 8104
+ 5 17
+ 7995 265
+ 51 8107
* 8106 8108
= 8109 1
+ 7977 7978
+ 1 8111
+ 8112 7990
+ 7996 7997
+ 5 8114
+ 8115 8001
= 8116 1
+ 8111 7990
+ 1 8118
+ 8114 8001
+ 5 8120
= 8121 8
+ 8114 1
+ 7996 8024
= 8123 8124
spec 8086 7978 8087
spec 8125 7990 8126
refl 8119
law 8128
subst 8122 8118 7992 8127 8129
+ 8115 1
+ 5 8123
= 8131 8132
spec 22 8111 8097
spec 8133 7990 8134
subst 8117 8119 7993 8130 8135
* 1 8104
* 5 8104
+ 8137 8138
* 5 8108
* 17 8108
+ 8140 8141
= 8142 1
+ 8112 8138
+ 8115 8141
= 8145 8131
= 8141 1
* 5 51
* 5 8103
+ 8148 8149
* 17 51
* 17 8107
+ 8151 8152
= 8153 1
+ 5 8149
+ 17 8152
= 8156 25
+ 7995 1
* 17 8158
+ 7998 70
= 8159 8160
* 112 8
+ 148 820
= 8162 8163
all 8164
spec 74 5 2051
spec 8165 7976 8166
spec 8161 248 8167
refl 8155
law 8169
subst 8157 8149 7989 8168 8170
+ 1 8152
= 8153 8172
spec 53 5 2051
refl 8150
law 8175
subst 8173 8148 5 8174 8176
subst 8154 8155 7990 8171 8177
* 17 216
+ 8151 70
= 8179 8180
spec 8165 51 8166
spec 8181 8103 8182
subst 8147 8150 7990 8178 8183
refl 8144
law 8185
subst 8146 8138 7990 8184 8186
+ 1 8141
= 8142 8188
= 8140 1
* 1 8103
+ 52 8191
* 5 8107
+ 8148 8193
= 8194 1
+ 1 8191
+ 5 8193
= 8197 8
* 5 8158
+ 7996 59
= 8199 8200
spec 74 1 2051
spec 73 7976 8202
spec 8201 248 8203
refl 8196
law 8205
subst 8198 8191 8111 8204 8206
+ 1 8193
= 8194 8208
spec 53 1 2051
refl 8192
law 8211
subst 8209 52 1 8210 8212
subst 8195 8196 8112 8207 8213
* 5 216
+ 8148 59
= 8215 8216
spec 73 51 8202
spec 8217 8103 8218
subst 8190 8192 8112 8214 8219
refl 8139
law 8221
subst 8189 8137 8112 8220 8222
subst 8143 8144 8113 8187 8223
* 8106 1
+ 59 70
= 8225 8226
spec 80 1 2051
spec 79 5 8228
spec 8227 8104 8229
subst 8110 8139 8113 8224 8230
subst 8110 8113 7993 8136 8231
* 13 4292
* 8106 4410
= 8234 8225
= 4410 1
+ 8103 51
+ 8107 51
= 8238 1
+ 51 248
+ 7976 8240
+ 7995 216
+ 51 8158
= 8242 8243
+ 8036 8
+ 8036 1
+ 5 8246
= 8245 8247
all 8248
spec 34 7976 2051
spec 8249 51 8250
spec 8244 248 8251
+ 248 51
+ 7976 8253
+ 265 51
+ 7995 8255
= 8256 8158
+ 1 265
= 605 8258
spec 15 248 2051
spec 8259 51 8260
refl 8254
law 8262
subst 8257 8253 8240 8261 8263
+ 8107 1
+ 7995 605
= 8265 8266
+ 8036 5
+ 8268 1
= 8269 8245
all 8270
spec 23 7976 2051
spec 8271 248 8272
spec 8267 51 8273
subst 8239 8254 8241 8264 8274
subst 8239 8241 8104 8252 8275
s 8103
= 1 8238
+ 8103 0
s 8279
+ 8107 0
s 8281
= 8282 193
add0 8103
law 8284
refl 8280
law 8286
subst 8283 8279 8103 8285 8287
addS 8103 0
law 8289
subst 8239 8280 8277 8288 8290
refl 8237
law 8292
subst 8278 8237 8277 8291 8293
= 4410 193
= 4409 1
+ 51 127
* 8297 248
* 8240 265
= 8299 1
+ 248 7976
spec 8259 7976 8260
+ 7622 7976
* 51 265
+ 8304 7995
+ 1 7995
= 8305 8306
spec 56 248 2051
refl 8303
law 8309
subst 8307 7622 248 8308 8310
* 8240 1
* 248 1
+ 55 8313
= 8312 8314
+ 51 5
* 8316 1
+ 55 59
= 8317 8318
all 8319
spec 80 51 2051
spec 8320 127 8321
spec 8315 248 8322
subst 8300 8303 8301 8311 8323
subst 8300 8301 8103 8302 8324
* 1 265
= 4409 8326
= 367 1
+ 127 51
= 5473 6895
spec 15 127 2051
spec 8330 51 8331
= 1 8253
= 8253 1
+ 127 0
s 8335
+ 248 0
s 8337
= 8338 193
add0 127
law 8340
refl 8336
law 8342
subst 8339 8335 127 8341 8343
addS 127 0
law 8345
subst 8334 8336 406 8344 8346
refl 8329
law 8348
subst 8333 8329 406 8347 8349
subst 8328 8329 8297 8332 8350
refl 4291
law 8352
subst 8327 406 8297 8351 8353
subst 8296 8298 8103 8325 8354
refl 4292
law 8356
subst 8295 4291 8103 8355 8357
subst 8236 8277 8237 8294 8358
subst 8236 8237 8104 8276 8359
refl 8233
law 8361
subst 8235 4292 8104 8360 8362
= 7953 4415
spec 7467 1 7468
refl 7949
law 8366
subst 8364 8 13 8365 8367
subst 8102 8233 8105 8363 8368
subst 8102 8105 7993 8232 8369
refl 7950
law 8371
subst 8101 7949 7993 8370 8372
subst 7988 7994 7986 8100 8373
subst 7987 7950 7986 8374 8372
+ 7983 8112
+ 7999 127
+ 7998 8377
+ 17 8378
+ 8379 8115
= 8380 1
+ 7978 7982
+ 7977 8382
+ 1 8383
+ 5 8384
+ 7997 8378
+ 7996 8386
+ 5 8387
+ 17 8388
= 8389 1
+ 5 8383
+ 1 8391
+ 17 8387
+ 5 8393
= 8394 8
= 8393 1
+ 5 8382
+ 7977 8397
+ 17 8386
+ 7996 8399
= 8400 8017
+ 17 8024
+ 7997 25
= 8402 8403
+ 5 113
= 8052 8405
all 8406
spec 34 5 2051
spec 8407 7978 8408
spec 8404 7982 8409
refl 8398
law 8411
subst 8401 8397 7984 8410 8412
+ 17 8017
+ 7996 25
= 8414 8415
spec 8407 7977 8408
spec 8416 8382 8417
subst 8396 8398 7985 8413 8418
refl 8392
law 8420
subst 8395 8391 7985 8419 8421
spec 8407 1 8408
spec 32 8383 8423
subst 8390 8392 7986 8422 8424
+ 7982 8112
+ 5 8426
+ 8378 8115
+ 17 8428
= 8429 25
= 8428 1
+ 7978 7981
+ 7977 8432
+ 1 8433
+ 7979 8434
+ 7997 8377
+ 7996 8436
+ 5 8437
+ 7998 8438
= 8439 1
+ 7979 8433
+ 1 8441
+ 7998 8437
+ 5 8443
= 8444 8
= 8443 1
+ 7979 8432
+ 7977 8447
+ 7998 8436
+ 7996 8449
= 8450 8017
+ 7998 8024
+ 7998 1
+ 7997 8453
= 8452 8454
+ 8037 1
+ 5 8456
= 8040 8457
all 8458
spec 34 7979 2051
spec 8459 7978 8460
spec 8455 7981 8461
refl 8448
law 8463
subst 8451 8447 8382 8462 8464
+ 7998 8017
+ 7996 8453
= 8466 8467
spec 8459 7977 8460
spec 8468 8432 8469
subst 8446 8448 8383 8465 8470
refl 8442
law 8472
subst 8445 8441 8383 8471 8473
+ 7998 8
+ 5 8453
= 8475 8476
spec 8459 1 8460
spec 8477 8433 8478
subst 8440 8442 8384 8474 8479
+ 7981 8112
+ 7979 8481
+ 8377 8115
+ 7998 8483
= 8484 8453
= 8483 1
+ 7978 112
+ 7977 8487
+ 1 8488
+ 7980 8489
+ 7997 127
+ 7996 8491
+ 5 8492
+ 7999 8493
= 8494 1
+ 7980 8488
+ 1 8496
+ 7999 8492
+ 5 8498
= 8499 8
= 8498 1
+ 7980 8487
+ 7977 8502
+ 7999 8491
+ 7996 8504
= 8505 8017
+ 7999 8024
+ 7997 8033
= 8507 8508
* 112 258
+ 8510 8
+ 8510 1
+ 5 8512
= 8511 8513
all 8514
spec 34 7980 2051
spec 8515 7978 8516
spec 8509 112 8517
refl 8503
law 8519
subst 8506 8502 8432 8518 8520
+ 7999 8017
+ 7996 8033
= 8522 8523
spec 8515 7977 8516
spec 8524 8487 8525
subst 8501 8503 8433 8521 8526
refl 8497
law 8528
subst 8500 8496 8433 8527 8529
+ 7999 8
+ 5 8033
= 8531 8532
spec 8515 1 8516
spec 8533 8488 8534
subst 8495 8497 8434 8530 8535
+ 112 8112
+ 7980 8537
+ 127 8115
+ 7999 8539
= 8540 8033
= 8539 1
+ 112 8111
+ 1 8543
+ 127 8114
+ 5 8545
= 8546 8
= 8545 1
+ 112 7978
+ 7977 8549
+ 127 7997
+ 7996 8551
= 8552 8017
= 128 6891
spec 15 112 2051
spec 8554 7978 8555
refl 8550
law 8557
subst 8553 8549 8487 8556 8558
+ 127 8017
+ 7996 128
= 8560 8561
+ 248 8
+ 5 5473
= 8563 8564
all 8565
spec 34 112 2051
spec 8566 7977 8567
spec 8562 7978 8568
subst 8548 8550 8488 8559 8569
refl 8544
law 8571
subst 8547 8543 8488 8570 8572
+ 127 8
+ 5 128
= 8574 8575
spec 8566 1 8567
spec 8576 8111 8577
subst 8542 8544 8489 8573 8578
refl 8538
law 8580
subst 8541 8537 8489 8579 8581
+ 8377 1
+ 7999 128
= 8583 8584
+ 8510 5
+ 8586 1
= 8587 8511
all 8588
spec 23 7980 2051
spec 8589 112 8590
spec 8585 8112 8591
subst 8486 8538 8490 8582 8592
subst 8486 8490 8434 8536 8593
refl 8482
law 8595
subst 8485 8481 8434 8594 8596
+ 8378 1
+ 7998 8583
= 8598 8599
spec 8042 7981 8043
spec 8600 8112 8601
subst 8431 8482 8435 8597 8602
subst 8431 8435 8384 8480 8603
refl 8427
law 8605
subst 8430 8426 8384 8604 8606
+ 8379 1
+ 17 8598
= 8608 8609
spec 8054 7982 8055
spec 8610 8112 8611
subst 8381 8427 8385 8607 8612
subst 8381 8385 7986 8425 8613
+ 7983 6728
+ 8379 7966
= 8616 8608
= 7966 1
* 8104 1
* 8108 5
= 8620 1
* 8103 1
+ 55 8622
* 8107 5
+ 222 8624
= 8625 1
+ 1 8622
+ 5 8624
= 8628 8
= 8624 1
* 7976 1
+ 8631 8313
* 7995 5
* 265 5
+ 8633 8634
= 8635 1
+ 7977 8313
+ 7996 8634
= 8638 8017
* 265 1
= 8640 8326
spec 66 248 2051
spec 8641 1 8642
refl 8637
law 8644
subst 8639 8313 7978 8643 8645
+ 1 8634
= 8635 8647
= 8633 1
* 127 7978
* 248 7997
= 8651 1
* 1 127
* 8653 248
* 7980 1
* 5 8313
= 8655 8656
spec 86 1 2051
spec 85 127 8658
spec 8657 248 8659
* 127 1
* 8661 248
* 248 5
* 8663 265
= 8664 8326
= 8313 7978
spec 66 127 2051
spec 8666 1 8667
refl 8662
law 8669
subst 8665 8661 8653 8668 8670
= 1 8664
* 8663 1
* 248 59
= 8673 8674
* 8634 1
* 265 59
= 8676 8677
all 8678
spec 86 127 2051
spec 8679 1 8680
spec 8675 248 8681
subst 8672 8662 8650 8682 8670
subst 8652 8662 8654 8671 8683
subst 8652 8654 7977 8660 8684
* 127 8313
* 248 8634
= 8687 8313
refl 8686
law 8689
subst 8688 8313 7978 8643 8690
* 7995 1
* 248 8640
= 8692 8693
spec 8679 248 8680
spec 8694 1 8695
subst 8649 8686 8650 8691 8696
subst 8649 8650 7977 8685 8697
refl 8632
law 8699
subst 8648 8631 7977 8698 8700
subst 8636 8637 8111 8646 8701
* 8107 1
+ 8692 8640
= 8703 8704
* 8268 1
* 8036 1
+ 8707 59
= 8706 8708
all 8709
spec 80 7976 2051
spec 8710 248 8711
spec 8705 1 8712
subst 8630 8632 8111 8702 8713
refl 8627
law 8715
subst 8629 8622 8111 8714 8716
+ 1 8624
= 8625 8718
spec 56 1 2051
refl 8623
law 8721
subst 8719 55 1 8720 8722
subst 8626 8627 8112 8717 8723
* 8108 1
+ 55 8703
= 8725 8726
spec 8320 8103 8321
spec 8727 1 8728
subst 8621 8623 8112 8724 8729
= 7966 64
subst 8731 4292 8104 8360 7969
subst 8618 8619 8112 8730 8732
refl 8615
law 8734
subst 8617 6728 8112 8733 8735
+ 1 7966
= 7974 8737
= 7962 1
= 7962 6891
= 7961 1
= 7961 70
refl 7956
law 8743
subst 8742 4292 8104 8360 8744
subst 8741 8138 7990 8184 8745
refl 7957
law 8747
subst 8740 7956 7990 8746 8748
subst 8739 8020 7983 8058 8749
+ 7957 6728
refl 8751
law 8752
subst 8738 7957 7983 8750 8753
subst 7975 8615 8376 8736 8754
subst 7975 8376 7986 8614 8755
subst 7975 7986 7950 8375 8756
subst 7964 6728 17 7973 8757
subst 7955 7957 265 7960 8758
mp 7951 7952 8759
intro 8760
mp 7948 2051 8761
intro 8762
gen 8763
mp 7943 2051 8764
intro 8765
dne 8766
mp 7940 2051 8767
intro 8768
gen 8769
mp 253 7935 8770
intro 8771
dne 8772
mp 1029 7929 8773
intro 8774
intro 8775
intro 8776
gen 8777
gen 8778
gen 8779
gen 8780
gen 8781
mp 1039 7922 8782
intro 8783
* 127 112
+ 8785 17
* 1210 8786
+ 112 8787
= 8788 1
* 5 112
* 1 8790
* 17 112
* 1 8792
* 112 112
* 17 8794
* 1 8795
+ 17 8792
+ 5 8797
+ 8796 8798
+ 8793 8799
+ 8791 8800
+ 64 8801
* 5 8786
+ 8803 112
* 8804 406
+ 8805 17
= 1 8806
= 8806 1
+ 8796 8797
+ 8793 8809
+ 8791 8810
+ 64 8811
+ 8812 5
* 5 17
* 17 127
* 5 8815
* 112 127
* 5 8817
* 127 127
* 112 8819
* 5 8820
+ 112 8817
+ 8821 8822
+ 8818 8823
+ 8816 8824
+ 8814 8825
+ 8826 17
= 8827 1
+ 8811 5
+ 64 8829
+ 8825 17
+ 8814 8831
+ 8814 1
= 8832 8833
= 8831 1
+ 8810 5
+ 8791 8836
+ 8824 17
+ 8816 8838
+ 8816 1
= 8839 8840
= 8838 1
+ 8809 5
+ 8793 8843
+ 8823 17
+ 8818 8845
+ 8818 1
= 8846 8847
= 8845 1
+ 8797 5
+ 8796 8850
+ 8822 17
+ 8821 8852
+ 8821 1
= 8853 8854
= 8852 1
+ 5 8792
+ 17 8857
+ 112 25
+ 17 113
= 8859 8860
all 8576
spec 34 17 2051
spec 8862 5 8863
spec 8861 8792 8864
+ 8792 5
+ 17 8866
+ 8817 17
+ 112 8868
= 8869 113
+ 8817 1
+ 1 8817
= 8871 8872
spec 15 8792 2051
spec 8873 5 8874
refl 8867
law 8876
subst 8870 8866 8857 8875 8877
+ 8822 1
+ 112 8871
= 8879 8880
+ 5575 1
= 8882 8574
all 8883
spec 23 17 2051
spec 8884 8792 8885
spec 8881 5 8886
subst 8856 8867 8858 8878 8887
subst 8856 8858 8798 8865 8888
refl 8851
law 8890
subst 8855 8850 8798 8889 8891
+ 8823 1
+ 8821 8879
= 8893 8894
* 248 248
* 127 8896
* 17 8897
+ 8898 5
+ 8899 1
+ 8898 8
= 8900 8901
all 8902
spec 23 8796 2051
spec 8903 8797 8904
spec 8895 5 8905
subst 8849 8851 8799 8892 8906
refl 8844
law 8908
subst 8848 8843 8799 8907 8909
+ 8824 1
+ 8818 8893
= 8911 8912
* 17 7976
+ 8914 5
+ 8915 1
+ 8914 8
= 8916 8917
all 8918
spec 23 8793 2051
spec 8919 8809 8920
spec 8913 5 8921
subst 8842 8844 8800 8910 8922
refl 8837
law 8924
subst 8841 8836 8800 8923 8925
+ 8825 1
+ 8816 8911
= 8927 8928
* 112 248
* 17 8930
+ 8931 5
+ 8932 1
+ 8931 8
= 8933 8934
all 8935
spec 23 8791 2051
spec 8936 8810 8937
spec 8929 5 8938
subst 8835 8837 8801 8926 8939
refl 8830
law 8941
subst 8834 8829 8801 8940 8942
+ 8826 1
+ 8814 8927
= 8944 8945
+ 8866 1
+ 8792 8
= 8947 8948
all 8949
spec 23 64 2051
spec 8950 8811 8951
spec 8946 5 8952
subst 8828 8830 8802 8943 8953
= 8806 42
= 8805 1
+ 8793 17
+ 64 8957
+ 51 112
* 8958 8959
+ 8818 112
+ 8814 8961
* 8962 8297
= 8963 1
+ 64 8791
+ 8965 8810
+ 8814 8816
+ 8967 1
+ 8814 8840
= 8968 8969
spec 8950 8791 8951
spec 8970 8810 8971
* 64 8959
* 8957 8959
+ 8973 8974
* 8814 8297
* 8961 8297
+ 8976 8977
= 8978 1
+ 8965 8974
+ 8967 8977
= 8981 8968
= 8977 1
+ 8793 8796
+ 8984 8797
+ 8818 8821
+ 8986 1
+ 8818 8854
= 8987 8988
spec 8919 8796 8920
spec 8989 8797 8990
* 8793 8959
* 17 8959
+ 8992 8993
* 8818 8297
* 112 8297
+ 8995 8996
= 8997 1
+ 8984 8993
+ 8986 8996
= 9000 8987
= 8996 1
+ 8151 8792
* 112 51
+ 9004 8817
= 9005 8872
spec 53 17 2051
refl 9003
law 9008
subst 9006 8151 17 9007 9009
* 112 216
+ 9004 820
= 9011 9012
* 127 8
* 127 5
+ 9015 8661
= 9014 9016
all 9017
spec 74 17 2051
spec 9018 51 9019
spec 9013 112 9020
subst 9002 9003 8797 9010 9021
refl 8999
law 9023
subst 9001 8993 8797 9022 9024
+ 1 8996
= 8997 9026
= 8995 1
* 8793 51
* 8793 112
+ 9029 9030
* 8818 51
* 8818 127
+ 9032 9033
= 9034 1
+ 8793 9030
+ 8818 9033
= 9037 8847
= 9033 1
* 8792 112
* 1 9040
* 8817 127
* 5 9042
= 9043 59
* 8817 1
* 112 8661
= 9045 9046
* 9015 1
* 127 59
= 9048 9049
all 9050
spec 86 17 2051
spec 9051 112 9052
spec 9047 112 9053
refl 9041
law 9055
subst 9044 9040 8795 9054 9056
* 8818 1
* 5 9045
= 9058 9059
spec 85 8792 8658
spec 9060 112 9061
subst 9039 9041 8796 9057 9062
refl 9036
law 9064
subst 9038 9030 8796 9063 9065
+ 1 9033
= 9034 9067
spec 53 8793 2051
refl 9031
law 9070
subst 9068 9029 8793 9069 9071
subst 9035 9036 8984 9066 9072
* 8818 216
+ 9032 9058
= 9074 9075
* 8914 8
* 8914 5
* 8914 1
+ 9078 9079
= 9077 9080
all 9081
spec 74 8793 2051
spec 9082 51 9083
spec 9076 112 9084
subst 9028 9031 8984 9073 9085
refl 8994
law 9087
subst 9027 8992 8984 9086 9088
subst 8998 8999 8985 9025 9089
* 8961 1
+ 9058 820
= 9091 9092
* 8915 1
+ 9079 59
= 9094 9095
all 9096
spec 80 8793 2051
spec 9097 17 9098
spec 9093 8959 9099
subst 8983 8994 8985 9090 9100
subst 8983 8985 8810 8991 9101
refl 8980
law 9103
subst 8982 8974 8810 9102 9104
+ 1 8977
= 8978 9106
= 8976 1
* 64 51
* 64 112
+ 9109 9110
* 8814 51
* 8814 127
+ 9112 9113
= 9114 1
+ 64 9110
+ 8814 9113
= 9117 8833
* 8814 1
* 5 70
= 9119 9120
spec 85 5 8658
spec 9121 112 9122
refl 9116
law 9124
subst 9118 9110 8791 9123 9125
+ 1 9113
= 9114 9127
spec 53 64 2051
refl 9111
law 9130
subst 9128 9109 64 9129 9131
subst 9115 9116 8965 9126 9132
* 8814 216
+ 9112 9119
= 9134 9135
* 8792 8
* 8792 5
* 8792 1
+ 9138 9139
= 9137 9140
all 9141
spec 74 64 2051
spec 9142 51 9143
spec 9136 112 9144
subst 9108 9111 8965 9133 9145
refl 8975
law 9147
subst 9107 8973 8965 9146 9148
subst 8979 8980 8966 9105 9149
* 8962 1
+ 9119 9091
= 9151 9152
* 8866 1
+ 9139 59
= 9154 9155
all 9156
spec 80 64 2051
spec 9157 8957 9158
spec 9153 8959 9159
subst 8964 8975 8966 9150 9160
subst 8964 8966 8812 8972 9161
* 8958 241
* 8962 406
= 9164 9151
= 406 1
+ 112 51
spec 8554 51 8555
= 1 8329
= 8329 1
+ 112 0
s 9171
= 8336 193
add0 112
law 9174
refl 9172
law 9176
subst 9173 9171 112 9175 9177
addS 112 0
law 9179
subst 9170 9172 241 9178 9180
refl 9167
law 9182
subst 9169 9167 241 9181 9183
subst 9166 9167 8959 9168 9184
refl 9163
law 9186
subst 9165 241 8959 9185 9187
* 1 406
= 8805 9189
= 8804 1
+ 64 8793
+ 9192 17
+ 8814 8818
+ 9194 1
+ 8814 8847
= 9195 9196
spec 8950 8793 8951
spec 9197 17 9198
= 8804 5761
= 8803 1
* 1 8857
* 5 25
+ 8814 59
= 9203 9204
spec 73 5 8202
spec 9205 8792 9206
= 8803 59
= 8786 1
= 8786 42
= 8661 8653
spec 66 112 2051
spec 9211 17 9212
refl 1008
law 9214
subst 9210 914 8792 9213 9215
subst 9209 8866 8857 8875 9216
refl 1011
law 9218
subst 9208 1008 8857 9217 9219
subst 9201 9202 9192 9207 9220
refl 1012
law 9222
subst 9200 1011 9192 9221 9223
subst 9191 9193 8958 9199 9224
refl 1013
law 9226
subst 9190 1012 8958 9225 9227
subst 8956 9163 8960 9188 9228
subst 8956 8960 8812 9162 9229
refl 1014
law 9231
subst 8955 1013 8812 9230 9232
subst 8808 8813 8802 8954 9233
subst 8807 1014 8802 9234 9232
+ 8796 8857
+ 8793 9236
+ 8791 9237
+ 64 9238
+ 17 9239
+ 17 8817
+ 8821 9241
+ 8818 9242
+ 8816 9243
+ 8814 9244
+ 112 9245
= 9246 1
+ 17 9238
+ 64 9248
+ 112 9244
+ 8814 9250
= 9251 8833
= 9250 1
+ 17 9237
+ 8791 9254
+ 112 9243
+ 8816 9256
= 9257 8840
= 9256 1
+ 17 9236
+ 8793 9260
+ 112 9242
+ 8818 9262
= 9263 8847
= 9262 1
+ 8796 8858
+ 112 9241
+ 8821 9267
= 9268 8854
refl 9266
law 9270
subst 9269 8858 8798 8865 9271
+ 112 8854
+ 8821 113
= 9273 9274
spec 8862 8796 8863
spec 9275 8857 9276
subst 9265 9266 8799 9272 9277
refl 9261
law 9279
subst 9264 9260 8799 9278 9280
+ 112 8847
+ 8818 113
= 9282 9283
spec 8862 8793 8863
spec 9284 9236 9285
subst 9259 9261 8800 9281 9286
refl 9255
law 9288
subst 9258 9254 8800 9287 9289
+ 112 8840
+ 8816 113
= 9291 9292
spec 8862 8791 8863
spec 9293 9237 9294
subst 9253 9255 8801 9290 9295
refl 9249
law 9297
subst 9252 9248 8801 9296 9298
+ 112 8833
+ 8814 113
= 9300 9301
spec 8862 64 8863
spec 9302 9238 9303
subst 9247 9249 8802 9299 9304
= 8788 113
= 8787 1
* 1 112
+ 1 9308
+ 51 9309
* 9310 8857
* 5 127
+ 5 9312
+ 51 9313
* 9314 9241
= 9315 1
+ 8791 8984
+ 64 9317
+ 8857 9318
+ 8816 8986
+ 8814 9320
+ 9241 9321
= 9322 1
+ 8796 8792
+ 8793 9324
+ 8791 9325
+ 64 9326
+ 5 9327
+ 8821 8817
+ 8818 9329
+ 8816 9330
+ 8814 9331
+ 17 9332
= 9333 1
+ 5 9326
+ 64 9335
+ 17 9331
+ 8814 9337
= 9338 8833
= 9337 1
+ 5 9325
+ 8791 9341
+ 17 9330
+ 8816 9343
= 9344 8840
= 9343 1
+ 5 9324
+ 8793 9347
+ 17 9329
+ 8818 9349
= 9350 8847
+ 17 8854
+ 8821 25
= 9352 9353
spec 8407 8796 8408
spec 9354 8792 9355
refl 9348
law 9357
subst 9351 9347 9236 9356 9358
+ 17 8847
+ 8818 25
= 9360 9361
spec 8407 8793 8408
spec 9362 9324 9363
subst 9346 9348 9237 9359 9364
refl 9342
law 9366
subst 9345 9341 9237 9365 9367
+ 17 8840
+ 8816 25
= 9369 9370
spec 8407 8791 8408
spec 9371 9325 9372
subst 9340 9342 9238 9368 9373
refl 9336
law 9375
subst 9339 9335 9238 9374 9376
+ 17 8833
+ 8814 25
= 9378 9379
spec 8407 64 8408
spec 9380 9326 9381
subst 9334 9336 9239 9377 9382
+ 8792 9318
+ 5 9384
+ 8817 9321
+ 17 9386
= 9387 25
= 9386 1
+ 8792 9317
+ 64 9390
+ 8817 9320
+ 8814 9392
= 9393 8833
= 9392 1
+ 8792 8984
+ 8791 9396
+ 8817 8986
+ 8816 9398
= 9399 8840
= 9398 1
+ 8792 8796
+ 8793 9402
+ 8817 8821
+ 8818 9404
= 9405 8847
spec 8873 8796 8874
refl 9403
law 9408
subst 9406 9402 9324 9407 9409
+ 8817 8847
+ 8818 8871
= 9411 9412
+ 7976 8
+ 7976 1
+ 5 9415
= 9414 9416
all 9417
spec 34 8792 2051
spec 9418 8793 9419
spec 9413 8796 9420
subst 9401 9403 9325 9410 9421
refl 9397
law 9423
subst 9400 9396 9325 9422 9424
+ 8817 8840
+ 8816 8871
= 9426 9427
spec 9418 8791 9419
spec 9428 8984 9429
subst 9395 9397 9326 9425 9430
refl 9391
law 9432
subst 9394 9390 9326 9431 9433
+ 8817 8833
+ 8814 8871
= 9435 9436
spec 9418 64 9419
spec 9437 9317 9438
subst 9389 9391 9327 9434 9439
refl 9385
law 9441
subst 9388 9384 9327 9440 9442
+ 9241 1
+ 17 8871
= 9444 9445
spec 8054 8792 8055
spec 9446 9318 9447
subst 9323 9385 9328 9443 9448
subst 9323 9328 9239 9383 9449
* 51 8857
* 9309 8857
+ 9451 9452
* 51 9241
* 9313 9241
+ 9454 9455
= 9456 1
+ 8857 9452
+ 9241 9455
= 9459 9444
= 9455 1
+ 8791 8796
+ 9192 9462
+ 8816 8821
+ 9194 9464
= 9465 1
+ 8793 9462
+ 64 9467
+ 8818 9464
+ 8814 9469
= 9470 8833
+ 8818 8840
+ 8816 8847
= 9472 9473
+ 8914 1
+ 5 9475
= 8917 9476
all 9477
spec 34 8793 2051
spec 9478 8791 9479
spec 9474 8796 9480
refl 9468
law 9482
subst 9471 9467 9317 9481 9483
spec 9197 9462 9198
subst 9466 9468 9318 9484 9485
* 9308 8857
+ 9202 9487
* 5 9241
* 9312 9241
+ 9489 9490
= 9491 1
+ 9192 9487
+ 9194 9490
= 9494 9195
= 9490 1
* 9308 5
* 9308 8792
+ 9497 9498
* 9312 17
* 9312 8817
+ 9500 9501
= 9502 1
+ 8791 9498
+ 8816 9501
= 9505 8840
= 9501 1
* 112 8792
* 1 9508
* 127 8817
* 5 9510
= 9511 59
= 9510 1
* 914 112
* 8785 127
= 9515 8653
refl 9514
law 9517
subst 9516 914 8792 9213 9518
= 1 9515
* 8785 1
* 127 820
= 9521 9522
all 8675
spec 86 112 2051
spec 9524 17 9525
spec 9523 112 9526
subst 9520 9514 9508 9527 9518
subst 9513 9514 9040 9519 9528
subst 9513 9040 8795 9054 9529
refl 9509
law 9531
subst 9512 9508 8795 9530 9532
* 9312 1
* 5 8661
= 9534 9535
spec 85 112 8658
spec 9536 8792 9537
subst 9507 9509 8796 9533 9538
refl 9504
law 9540
subst 9506 9498 8796 9539 9541
+ 1 9501
= 9502 9543
= 9500 1
* 1 148
* 5 146
= 9547 59
spec 9211 5 9212
refl 9546
law 9550
subst 9548 148 8790 9549 9551
spec 9536 5 9537
subst 9545 9546 8791 9552 9553
refl 9499
law 9555
subst 9544 9497 8791 9554 9556
subst 9503 9504 9462 9542 9557
* 9312 25
+ 9500 9534
= 9559 9560
* 17 248
* 9562 8
* 9562 5
* 9562 1
+ 9564 9565
= 9563 9566
all 9567
spec 74 9308 2051
spec 9568 5 9569
spec 9561 8792 9570
subst 9496 9499 9462 9558 9571
refl 9493
law 9573
subst 9495 9487 9462 9572 9574
+ 1 9490
= 9491 9576
refl 9488
law 9578
subst 9577 9202 9192 9207 9579
subst 9492 9493 9463 9575 9580
* 9313 1
+ 59 9534
= 9582 9583
spec 79 9308 8228
spec 9584 8857 9585
subst 9461 9488 9463 9581 9586
subst 9461 9463 9318 9486 9587
refl 9458
law 9589
subst 9460 9452 9318 9588 9590
+ 1 9455
= 9456 9592
= 9454 1
* 51 8792
+ 222 9595
* 51 8817
+ 4175 9597
= 9598 1
+ 5 9595
+ 17 9597
= 9601 25
spec 56 8792 2051
refl 9600
law 9604
subst 9602 9595 8792 9603 9605
+ 1 9597
= 9598 9607
spec 56 5 2051
refl 9596
law 9610
subst 9608 222 5 9609 9611
subst 9599 9600 8857 9606 9612
* 51 25
+ 4175 55
= 9614 9615
* 51 8
+ 222 55
= 9617 9618
all 9619
spec 74 51 2051
spec 9620 5 9621
spec 9616 8792 9622
subst 9594 9596 8857 9613 9623
refl 9453
law 9625
subst 9593 9451 8857 9624 9626
subst 9457 9458 9319 9591 9627
* 9314 1
+ 55 9582
= 9629 9630
spec 8320 9309 8321
spec 9631 8857 9632
subst 9316 9453 9319 9628 9633
subst 9316 9319 9239 9450 9634
* 9310 1008
* 9314 8786
= 9637 9629
refl 9636
law 9639
subst 9638 1008 8857 9217 9640
* 1 8786
= 8787 9642
= 1210 1
+ 9309 51
+ 9313 51
= 9646 1
+ 51 9308
+ 1 9648
+ 5 216
+ 51 8
= 9650 9651
spec 34 1 2051
spec 33 51 9653
spec 9652 9308 9654
+ 9308 51
+ 1 9656
+ 9312 51
+ 5 9658
= 9659 8
+ 9312 1
+ 1 9312
= 9661 9662
spec 15 9308 2051
spec 9663 51 9664
refl 9657
law 9666
subst 9660 9656 9648 9665 9667
+ 9313 1
+ 5 9661
= 9669 9670
spec 22 9308 8097
spec 9671 51 9672
subst 9647 9657 9649 9668 9673
subst 9647 9649 9310 9655 9674
s 9309
= 1 9646
+ 9309 0
s 9678
+ 9313 0
s 9680
= 9681 193
add0 9309
law 9683
refl 9679
law 9685
subst 9682 9678 9309 9684 9686
addS 9309 0
law 9688
subst 9647 9679 9676 9687 9689
refl 9645
law 9691
subst 9677 9645 9676 9690 9692
= 1210 193
= 1113 1
* 8959 1
* 8297 5
= 9697 1
+ 55 820
+ 222 9015
= 9700 1
+ 1 820
+ 5 9015
= 9703 8
spec 9211 1 9212
refl 9702
law 9706
subst 9704 820 9308 9705 9707
+ 1 9015
= 9700 9709
refl 9699
law 9711
subst 9710 55 1 8720 9712
subst 9701 9702 9309 9708 9713
* 8297 1
+ 55 8661
= 9715 9716
spec 8320 112 8321
spec 9717 1 9718
subst 9698 9699 9309 9714 9719
= 1113 64
refl 869
law 9722
subst 9721 241 8959 9185 9723
subst 9695 9696 9309 9720 9724
refl 1007
law 9726
subst 9694 869 9309 9725 9727
subst 9644 9676 9645 9693 9728
subst 9644 9645 9310 9675 9729
refl 1009
law 9731
subst 9643 1007 9310 9730 9732
subst 9307 9636 9311 9641 9733
subst 9307 9311 9239 9635 9734
refl 1010
law 9736
subst 9306 1009 9239 9735 9737
subst 8789 9240 8802 9305 9738
subst 8789 8802 1014 9235 9739
gen 9740
gen 9741
gen 9742
gen 9743
mp 1019 8784 9744
intro 9745
imp 988 7498
all 9747
imp 9748 89
all 9749
imp 9750 89
imp 204 9751
all 9752
spec 9752 1 2051
spec 92 1 2051
mp 92 9754 9755
intro 9756
imp 868 7498
all 9758
imp 9759 89
all 9760
imp 9761 89
imp 944 9762
imp 9752 9763
all 9764
imp 240 997
all 9766
imp 9767 89
all 9768
imp 9769 89
imp 97 9770
ind 9752
* 6 112
s 9773
* 9774 1
* 330 0
s 9776
= 9775 9777
imp 9778 89
all 9779
imp 9780 89
imp 240 9781
all 9782
spec 9768 0 2051
spec 181 1 2051
imp 97 186
imp 6014 9786
= 280 17
imp 9788 89
all 9789
imp 9790 89
imp 108 6047
imp 9791 9792
all 9793
spec 125 193 2051
spec 9794 0 9795
spec 9787 1 9796
mp 240 9797 2051
spec 97 1 2051
mp 97 9798 9799
mp 180 9785 9800
intro 9801
dne 9802
intro 9803
gen 9804
mp 9783 9784 9805
intro 9806
intro 9807
mp 9771 9772 9808
spec 6691 5 6692
mp 102 9810 6694
mp 944 9811 2051
mp 204 2051 9812
= 7 406
imp 9814 89
all 9815
imp 9816 89
* 4410 17
s 9818
= 7508 9819
imp 9820 89
all 9821
imp 9822 89
imp 9817 9823
all 9824
imp 9825 89
all 9826
imp 9827 89
* 949 5
= 9829 7719
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
= 169 112
imp 9836 89
all 9837
imp 9838 89
= 113 112
imp 9840 89
all 9841
imp 9842 89
* 1063 5
= 9844 7730
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 7489 9851
imp 7658 9852
imp 6149 9853
imp 6142 9854
imp 5645 6191
imp 811 9856
all 9857
* 1229 5
s 7755
= 9859 9860
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 944 9867
imp 6272 9868
imp 9858 9869
imp 6187 9870
all 9871
= 216 258
imp 9873 89
all 9874
imp 9875 89
= 59 436
imp 9877 89
all 9878
imp 9879 89
imp 929 9880
imp 811 9881
all 9882
* 4606 5
* 6345 1
s 9885
= 9884 9886
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 944 9893
imp 940 9894
imp 9883 9895
imp 9876 9896
all 9897
all 9898
spec 965 112 2051
spec 9899 17 9900
spec 9872 17 9901
spec 9855 5 9902
mp 925 9903 2051
mp 936 9904 2051
spec 92 17 2051
mp 9843 9905 9906
mp 9839 9907 2051
* 7862 17
s 9909
= 7890 9910
imp 9911 89
all 9912
imp 9913 89
imp 1843 9914
all 9915
imp 9916 89
all 9917
imp 9918 89
* 6446 1
* 6477 17
s 9921
= 9920 9922
imp 9923 89
all 9924
imp 9925 89
imp 1621 9926
all 9927
imp 9928 89
all 9929
imp 9930 89
* 127 9910
+ 9932 17
* 7862 9933
s 9934
= 7890 9935
imp 9936 89
all 9937
imp 9938 89
imp 1843 9939
all 9940
* 17 7719
+ 9942 1
spec 9929 9943 2051
* 4606 1
= 9945 5
imp 9946 89
all 9947
imp 9948 89
s 7966
* 7556 9950
* 112 9950
+ 9952 5
* 4410 9953
s 9954
= 1 9935
* 7862 1
s 9957
* 127 9958
+ 9959 1
* 7862 9960
s 9961
* 7864 9958
= 9962 9963
* 6477 1
s 9965
* 5 9966
+ 9967 1
* 6477 9968
s 9969
* 6477 5
s 9971
* 9972 9966
= 9970 9973
all 9974
spec 976 4410 2051
spec 9975 112 9976
spec 9964 5 9977
refl 9955
law 9979
subst 9956 9955 9951 9978 9980
= 1 127
imp 9982 89
* 7864 9910
= 7890 9984
imp 9985 89
all 9986
imp 9987 89
* 6477 248
s 9989
= 9945 9990
imp 9991 89
all 9992
imp 9993 89
* 9990 5
= 9945 9995
imp 9996 89
all 9997
imp 9998 89
imp 9994 9999
= 7814 17
imp 10001 89
all 10002
imp 10003 89
= 7814 69
imp 10005 89
all 10006
imp 10007 89
imp 10004 10008
all 10009
* 193 265
s 10011
spec 831 10012 2051
spec 10010 7556 10013
spec 10000 9950 10014
= 9920 9990
imp 10016 89
all 10017
imp 10018 89
imp 1278 10019
spec 10020 1 2051
spec 209 127 4746
spec 833 127 4748
mp 1843 10023 2051
mp 5481 10022 10024
mp 9983 10025 2051
mp 1648 10021 10026
mp 7894 10015 10027
mp 9988 2051 10028
intro 10029
* 6477 112
s 10031
* 9990 10032
= 9920 10033
imp 10034 89
all 10035
imp 10036 89
subst 4796 1 127 2051 4798
* 444 436
s 10039
* 10040 1
= 10041 5
imp 10042 89
all 10043
imp 10044 89
* 9950 7556
= 1 9984
* 7864 1
* 1 7864
= 10048 10049
spec 66 7556 2051
spec 10050 9950 10051
refl 9951
law 10053
subst 10047 9951 10046 10052 10054
* 367 258
s 10056
* 10057 1
= 10058 9910
imp 10059 89
all 10060
imp 10061 89
= 10041 10032
imp 10063 89
all 10064
imp 10065 89
* 10032 5
= 10041 10067
imp 10068 89
all 10069
imp 10070 89
imp 10066 10071
* 281 622
s 10073
* 10074 1
= 10075 17
imp 10076 89
all 10077
imp 10078 89
= 10075 69
imp 10080 89
all 10081
imp 10082 89
imp 10079 10083
all 10084
* 406 265
s 10086
spec 831 10087 2051
spec 10085 9950 10088
spec 10072 7556 10089
* 10087 17
= 10091 9950
spec 10060 17 2051
mp 10092 10093 2051
intro 10094
mp 10062 10090 10095
subst 10045 10046 9951 10055 10096
subst 10037 127 1 10038 10097
mp 9988 2051 10098
intro 10099
mp 9983 10030 10100
intro 10101
dne 10102
subst 9949 9951 9955 9981 10103
intro 10104
gen 10105
mp 9941 9944 10106
intro 10107
mp 9931 2051 10108
intro 10109
gen 10110
mp 9832 2051 10111
intro 10112
dne 10113
mp 9919 2051 10114
intro 10115
gen 10116
mp 9835 9908 10117
intro 10118
dne 10119
mp 9828 2051 10120
intro 10121
gen 10122
mp 9750 9813 10123
intro 10124
dne 10125
intro 10126
intro 10127
gen 10128
mp 9765 9809 10129
mp 9753 9757 10130
intro 10131
intro 10132
gen 10133
gen 10134
mp 1006 9746 10135
intro 10136
s 148
* 17 10138
+ 10139 5
* 112 10140
s 10141
= 10142 1
* 17 17
* 5 10144
* 1 10145
* 1 17
+ 10147 8814
+ 10146 10148
+ 51 10149
s 914
* 10151 10138
= 1 10152
= 10152 1
+ 51 8814
+ 51 10147
* 10155 10156
+ 51 8792
+ 51 8790
* 10158 10159
= 10160 1
+ 10146 8814
+ 10156 10162
* 5 8795
+ 10164 8792
+ 10159 10165
= 10166 1
+ 10147 10162
+ 51 10168
+ 8790 10165
+ 51 10170
= 10171 216
+ 10164 1
+ 8790 10173
+ 8790 1
+ 10164 10175
= 10174 10176
+ 8815 8
+ 8815 1
+ 5 10179
= 10178 10180
all 10181
spec 34 10147 2051
spec 10182 10146 10183
spec 10177 8814 10184
refl 10169
law 10186
subst 10172 10168 10149 10185 10187
+ 10159 1
+ 51 10175
= 10189 10190
+ 8316 1
= 10192 9651
all 10193
spec 23 51 2051
spec 10194 10147 10195
spec 10191 10162 10196
subst 10167 10169 10150 10188 10197
* 51 10156
* 8814 10156
+ 10199 10200
* 51 10159
* 8792 10159
+ 10202 10203
= 10204 1
+ 10156 10200
+ 10159 10203
= 10207 10189
= 10203 1
+ 8814 10146
+ 8792 1
+ 1 8792
= 10211 10212
spec 15 8814 2051
spec 10213 10146 10214
* 8814 10147
+ 9112 10216
* 8792 51
* 8792 8790
+ 10218 10219
= 10220 1
+ 8814 10216
+ 8792 10219
= 10223 10211
= 10219 1
* 1 10144
* 5 10226
* 5 8794
* 17 10228
= 10229 1
* 64 10144
spec 9121 10144 9122
* 59 10144
* 69 8794
* 1 8794
= 10234 10235
= 70 10147
spec 66 5 2051
spec 10237 1 10238
refl 10233
law 10240
subst 10236 59 64 10239 10241
= 1 10234
* 148 1
* 112 59
= 10244 10245
all 10246
spec 86 5 2051
spec 10247 1 10248
spec 84 10144 10249
subst 10243 10233 10227 10250 10241
subst 10230 10233 10231 10242 10251
subst 10230 10231 10146 10232 10252
* 17 10147
* 5 10254
* 112 8790
* 17 10256
= 10257 70
= 10256 1
* 10147 17
* 8790 1
* 5 820
= 10261 10262
spec 85 17 8658
spec 10263 17 10264
* 70 17
* 148 112
= 10267 9308
= 820 9308
spec 66 17 2051
spec 10269 1 10270
refl 10266
law 10272
subst 10268 70 10147 10271 10273
= 1 10267
spec 9051 1 9052
spec 10246 17 10276
subst 10275 10266 10254 10277 10273
subst 10259 10266 10260 10274 10278
subst 10259 10260 10226 10265 10279
refl 10255
law 10281
subst 10258 10254 10226 10280 10282
* 17 820
= 9139 10284
spec 10247 17 10248
spec 10285 10147 10286
subst 10225 10255 10227 10283 10287
subst 10225 10227 10146 10253 10288
refl 10222
law 10290
subst 10224 10216 10146 10289 10291
+ 1 10219
= 10220 10293
spec 53 8814 2051
refl 10217
law 10296
subst 10294 9112 8814 10295 10297
subst 10221 10222 10210 10292 10298
* 8792 216
+ 10218 9139
= 10300 10301
* 8817 8
* 8817 5
+ 10304 9045
= 10303 10305
all 10306
spec 74 8814 2051
spec 10307 51 10308
spec 10302 10147 10309
subst 10209 10217 10210 10299 10310
subst 10209 10210 10162 10215 10311
refl 10206
law 10313
subst 10208 10200 10162 10312 10314
+ 1 10203
= 10204 10316
= 10202 1
* 51 51
* 51 10147
+ 10319 10320
* 51 8790
+ 10319 10322
= 10323 1
+ 51 10320
+ 51 10322
= 10326 216
spec 56 10147 2051
refl 10325
law 10329
subst 10327 10320 10147 10328 10330
+ 1 10322
= 10323 10332
spec 56 51 2051
refl 10321
law 10335
subst 10333 10319 51 10334 10336
subst 10324 10325 10156 10331 10337
* 51 216
+ 10319 55
= 10339 10340
spec 9620 51 9621
spec 10341 10147 10342
subst 10318 10321 10156 10338 10343
refl 10201
law 10345
subst 10317 10199 10156 10344 10346
subst 10205 10206 10163 10315 10347
* 10158 1
+ 55 9139
= 10349 10350
spec 8320 8814 8321
spec 10351 10156 10352
subst 10161 10201 10163 10348 10353
subst 10161 10163 10150 10198 10354
* 10155 967
* 10158 10138
= 10357 10349
= 10138 1
+ 10147 51
+ 1 8790
= 10175 10361
spec 15 10147 2051
spec 10362 51 10363
s 10147
+ 8790 51
= 1 10366
= 10366 1
+ 10147 0
s 10369
+ 8790 0
s 10371
= 10372 193
add0 10147
law 10374
refl 10370
law 10376
subst 10373 10369 10147 10375 10377
addS 10147 0
law 10379
subst 10368 10370 10365 10378 10380
refl 10360
law 10382
subst 10367 10360 10365 10381 10383
= 10138 193
refl 967
law 10386
subst 10385 70 10147 10271 10387
subst 10359 10365 10360 10384 10388
subst 10359 10360 10156 10364 10389
refl 10356
law 10391
subst 10358 967 10156 10390 10392
* 1 10138
= 10152 10394
= 10151 1
+ 8814 51
spec 10213 51 10214
s 8814
+ 8792 51
= 1 10400
= 10400 1
+ 8814 0
s 10403
+ 8792 0
s 10405
= 10406 193
add0 8814
law 10408
refl 10404
law 10410
subst 10407 10403 8814 10409 10411
addS 8814 0
law 10413
subst 10402 10404 10399 10412 10414
refl 10397
law 10416
subst 10401 10397 10399 10415 10417
= 10151 193
spec 10269 5 10270
refl 972
law 10421
subst 10419 69 8814 10420 10422
subst 10396 10399 10397 10418 10423
subst 10396 10397 10155 10398 10424
refl 973
law 10426
subst 10395 972 10155 10425 10427
subst 10154 10356 10157 10393 10428
subst 10154 10157 10150 10355 10429
subst 10153 973 10150 10430 10427
+ 10149 51
+ 8790 8792
+ 10164 10433
+ 10434 51
= 10435 1
+ 51 10148
+ 10146 10437
+ 10164 216
+ 51 10173
= 10439 10440
* 17 8820
+ 10442 8
+ 10442 1
+ 5 10444
= 10443 10445
all 10446
spec 34 10146 2051
spec 10447 51 10448
spec 10441 10148 10449
+ 10148 51
+ 10146 10451
+ 10433 51
+ 10164 10453
= 10454 10173
= 10453 1
+ 10147 10155
+ 8790 216
= 10458 10190
spec 10182 51 10183
spec 10459 8814 10460
+ 10147 10397
+ 8790 10400
= 10463 10175
refl 10462
law 10465
subst 10464 10397 10155 10398 10466
+ 10433 1
+ 8790 10211
= 10468 10469
+ 8815 5
+ 10471 1
= 10472 10178
all 10473
spec 23 10147 2051
spec 10474 8814 10475
spec 10470 51 10476
subst 10456 10462 10457 10467 10477
subst 10456 10457 10437 10461 10478
refl 10452
law 10480
subst 10455 10451 10437 10479 10481
+ 10434 1
+ 10164 10468
= 10483 10484
+ 10442 5
+ 10486 1
= 10487 10443
all 10488
spec 23 10146 2051
spec 10489 10148 10490
spec 10485 51 10491
subst 10436 10452 10438 10482 10492
subst 10436 10438 10150 10450 10493
s 10149
= 1 10435
+ 10149 0
s 10497
+ 10434 0
s 10499
= 10500 193
add0 10149
law 10502
refl 10498
law 10504
subst 10501 10497 10149 10503 10505
addS 10149 0
law 10507
subst 10436 10498 10495 10506 10508
refl 10432
law 10510
subst 10496 10432 10495 10509 10511
= 10142 193
= 10141 1
* 1 8814
+ 10515 5
+ 1 10516
* 17 10517
* 5 8792
+ 10519 17
+ 5 10520
* 112 10521
= 10522 1
* 17 10516
+ 70 10524
* 112 10520
+ 148 10526
= 10527 1
+ 10147 10524
+ 8790 10526
= 10530 10175
= 10526 1
* 17 10515
+ 10533 69
* 112 10519
+ 10535 914
= 10536 1
+ 10146 69
+ 10164 914
= 10539 10173
refl 10538
law 10541
subst 10540 69 8814 10420 10542
+ 1 914
= 10536 10544
= 10535 1
* 17 8814
* 1 10547
* 5 9508
= 10549 59
= 9508 1
* 8814 17
spec 10285 17 10286
* 69 17
= 9514 9308
refl 10554
law 10556
subst 10555 69 8814 10420 10557
= 1 9514
* 914 1
* 112 70
= 10560 10561
spec 9051 5 9052
spec 10562 17 10563
subst 10559 10554 10547 10564 10557
subst 10551 10554 10552 10558 10565
subst 10551 10552 10145 10553 10566
refl 10548
law 10568
subst 10550 10547 10145 10567 10569
* 10147 8814
spec 10263 8814 10264
* 70 8814
* 148 8792
= 10574 8793
refl 10573
law 10576
subst 10575 70 10147 10271 10577
= 1 10574
spec 10246 8814 10276
subst 10579 10573 10533 10580 10577
subst 10546 10573 10571 10578 10581
subst 10546 10571 10548 10572 10582
subst 10546 10548 10146 10570 10583
refl 10534
law 10585
subst 10545 10533 10146 10584 10586
subst 10537 10538 10162 10543 10587
+ 10519 1
* 112 10589
+ 10535 820
= 10590 10591
spec 9018 10515 9019
spec 10592 5 10593
subst 10532 10534 10162 10588 10594
refl 10529
law 10596
subst 10531 10524 10162 10595 10597
+ 1 10526
= 10527 10599
refl 10525
law 10601
subst 10600 70 10147 10271 10602
subst 10528 10529 10168 10598 10603
spec 9018 1 9019
spec 8164 10516 10605
subst 10523 10525 10168 10604 10606
subst 10523 10168 10149 10185 10607
= 10141 820
= 10140 1
+ 10516 1
+ 10520 5
= 10612 1
+ 10515 13
+ 10519 8
+ 5 10589
= 10615 10616
* 17 8817
+ 10618 8
+ 10618 1
+ 5 10620
= 10619 10621
all 10622
spec 34 10515 2051
spec 10623 1 10624
spec 10617 5 10625
+ 10515 8
+ 10519 18
= 10628 10589
refl 10627
law 10630
subst 10629 8 13 8365 10631
+ 10520 1
+ 10519 25
= 10633 10634
+ 10618 5
+ 10636 1
= 10637 10619
all 10638
spec 23 10515 2051
spec 10639 5 10640
spec 10635 1 10641
subst 10613 10627 10614 10632 10642
subst 10613 10614 10517 10626 10643
= 10140 13
= 10139 1
* 5 10156
* 17 10159
= 10648 1
+ 5 10515
spec 7467 10515 7468
* 5 10147
+ 8148 10652
* 17 8790
+ 8151 10654
= 10655 1
+ 5 10652
+ 17 10654
= 10658 25
= 10654 1
* 64 17
spec 9121 17 9122
* 59 17
* 69 112
= 10664 9308
refl 10663
law 10666
subst 10665 59 64 10239 10667
= 1 10664
spec 84 17 10249
subst 10669 10663 10652 10670 10667
subst 10660 10663 10661 10668 10671
subst 10660 10661 10515 10662 10672
refl 10657
law 10674
subst 10659 10652 10515 10673 10675
+ 1 10654
= 10655 10677
refl 10653
law 10679
subst 10678 8148 5 8174 10680
subst 10656 10657 10650 10676 10681
spec 8181 10147 8182
subst 10649 10653 10650 10682 10683
subst 10649 10650 10516 10651 10684
= 10139 70
refl 968
law 10687
subst 10686 967 10156 10390 10688
subst 10646 10647 10516 10685 10689
refl 969
law 10691
subst 10645 968 10516 10690 10692
subst 10610 10611 10517 10644 10693
refl 970
law 10695
subst 10609 969 10517 10694 10696
subst 10514 10518 10149 10608 10697
refl 971
law 10699
subst 10513 970 10149 10698 10700
subst 10143 10495 10432 10512 10701
subst 10143 10432 10150 10494 10702
subst 10143 10150 973 10431 10703
gen 10704
gen 10705
gen 10706
mp 977 10137 10707
intro 10708
* 4202 5
* 10087 1
s 10711
= 10710 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
= 58 248
imp 10720 89
all 10721
spec 6148 193 2051
spec 220 1 2051
mp 220 10723 10724
= 113 127
imp 10726 89
all 10727
imp 10728 89
imp 1180 186
imp 5976 10730
spec 9794 17 9795
spec 10731 112 10732
+ 193 5
= 10734 17
spec 986 5 2051
+ 6 17
= 10737 1
+ 51 13
+ 168 5
= 1 10740
= 10740 1
+ 51 17
+ 10743 5
= 10744 1
+ 51 18
= 10746 216
refl 9651
law 10748
subst 10747 8 13 8365 10749
+ 10743 1
+ 51 25
= 10751 10752
spec 10194 5 10195
spec 10753 1 10754
subst 10745 9651 10739 10750 10755
= 10740 13
= 168 1
+ 5 51
spec 7467 51 7468
+ 17 51
= 1 10761
= 10761 1
+ 5 0
s 10764
+ 17 0
s 10766
= 10767 193
add0 5
law 10769
refl 10765
law 10771
subst 10768 10764 5 10770 10772
addS 5 0
law 10774
subst 10763 10765 6 10773 10775
refl 10759
law 10777
subst 10762 10759 6 10776 10778
subst 10758 10759 8316 10760 10779
refl 7
law 10781
subst 10757 6 8316 10780 10782
subst 10742 10192 10739 10756 10783
subst 10741 7 10739 10784 10782
+ 216 5
spec 10194 1 10195
spec 10193 5 10787
= 10737 42
= 6 1
+ 1 51
spec 15 1 2051
spec 14 51 10792
= 1 10759
= 10759 1
+ 1 0
s 10796
= 10765 193
add0 1
law 10799
refl 10797
law 10801
subst 10798 10796 1 10800 10802
addS 1 0
law 10804
subst 10795 10797 193 10803 10805
refl 10791
law 10807
subst 10794 10791 193 10806 10808
subst 10790 10791 216 10793 10809
refl 10734
law 10811
subst 10789 193 216 10810 10812
subst 10738 10786 10739 10788 10813
subst 10738 10739 7 10785 10814
subst 10738 7 17 2051 10815
mp 10735 10736 10816
intro 10817
mp 988 10733 10818
mp 10729 10819 2051
mp 7489 10725 10820
* 4573 5
s 10058
= 10822 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
* 4202 1
* 4201 4201
* 4201 10832
s 10833
= 10831 10834
imp 10835 89
all 10836
= 216 4201
imp 10838 89
all 10839
imp 10840 89
spec 912 945 2051
= 216 1113
imp 10843 89
all 10844
imp 10845 89
imp 811 10846
imp 7666 10847
spec 818 168 2051
spec 10848 248 10849
mp 7662 10850 7697
mp 6187 10851 2051
mp 10841 10842 10852
* 367 436
s 10854
* 10855 5
s 10041
= 10856 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
* 406 17
* 406 4572
* 10865 10866
+ 10867 5
* 4573 10868
= 10869 10823
imp 10870 89
all 10871
imp 10872 89
* 241 5
* 241 4201
* 10874 10875
+ 10876 1
spec 10862 10877 2051
* 4202 10877
* 10087 10876
s 10880
= 10879 10881
spec 10871 10876 2051
= 10869 1
* 4202 10876
+ 10885 10831
* 4573 10867
+ 10887 10822
= 10888 1
+ 10885 10834
* 4572 4572
* 4572 10891
s 10892
+ 10887 10893
= 10894 1
* 1062 10876
s 10896
+ 10885 10897
* 4246 10867
s 10899
+ 10887 10900
= 10901 1
+ 4202 1062
* 10903 10876
s 10904
+ 4573 4246
* 10906 10867
s 10907
* 1 10867
s 10909
= 10908 10910
= 1 10057
= 10057 1
+ 241 168
* 10914 265
s 10915
+ 406 241
* 10917 258
s 10918
= 10919 1
+ 4201 1062
s 10921
= 1 10906
+ 4573 1
+ 4572 1
s 10925
= 10924 10926
spec 11 4201 2051
spec 10927 1062 10928
refl 10903
law 10930
subst 10923 10903 10922 10929 10931
= 10919 193
* 10917 1
+ 1116 869
= 10934 10935
+ 367 5
* 10937 1
+ 6907 59
= 10938 10939
all 10940
spec 80 241 2051
spec 10941 168 10942
spec 10936 265 10943
refl 10916
law 10945
subst 10933 10915 10921 10944 10946
subst 10920 10922 10903 10932 10947
* 1 258
s 10949
= 10057 10950
+ 241 17
s 10952
= 1 10917
addS 241 17
law 10955
refl 10914
law 10957
subst 10954 10914 10953 10956 10958
= 367 193
+ 406 112
= 1 10961
refl 10952
law 10963
subst 10962 10952 127 2051 10964
refl 406
law 10966
subst 10960 127 10952 10965 10967
subst 8328 10953 10914 10959 10968
refl 10087
law 10970
subst 10951 406 10914 10969 10971
subst 10913 10916 10903 10948 10972
subst 10912 10087 10903 10973 10971
refl 10905
law 10975
subst 10911 10903 10087 10974 10976
+ 10885 10896
s 10978
+ 10887 10899
s 10980
= 10981 193
= 1 10907
* 10906 1
* 4573 1
* 4246 1
+ 10985 10986
= 10984 10987
+ 10855 5
* 10989 1
* 10855 1
+ 10991 59
= 10990 10992
all 10993
spec 80 4202 2051
spec 10994 1062 10995
spec 10988 10876 10996
refl 10904
law 10998
subst 10983 10904 10978 10997 10999
refl 10979
law 11001
subst 10982 10978 10904 11000 11002
addS 10885 10896
law 11004
subst 10902 10979 10905 11003 11005
subst 10902 10905 10881 10977 11006
+ 10887 193
= 10894 11008
= 1 10899
= 10899 1
* 168 10874
* 265 10875
* 11012 11013
* 258 10866
* 1 11015
= 11016 10892
* 241 10865
= 1 11018
= 11018 1
* 241 344
* 241 17
* 406 11022
= 11023 1116
refl 11021
law 11025
subst 11024 344 265 2051 11026
+ 10519 8790
+ 8814 11028
+ 5 11029
= 1 11023
= 11023 1
+ 5 8814
* 8959 11033
* 8297 8797
= 11035 1
+ 11033 11028
+ 8797 1
+ 17 10211
= 11038 11039
spec 8054 8814 8055
spec 11040 11028 11041
* 51 11033
* 112 11033
+ 11043 11044
* 51 8797
* 127 8797
+ 11046 11047
= 11048 1
+ 11033 11044
+ 8797 11047
= 11051 11038
= 11047 1
+ 8790 10519
+ 1 8815
= 10179 11055
spec 15 8790 2051
spec 11056 10519 11057
* 112 8814
+ 148 11059
* 127 8792
+ 146 11061
= 11062 1
+ 8790 11059
+ 8815 11061
= 11065 10179
= 11061 1
* 5 914
* 17 8785
= 11069 70
refl 11068
law 11071
subst 11070 914 8792 9213 11072
* 8790 17
* 8815 1
* 17 8661
= 11075 11076
spec 10247 112 10248
spec 11077 17 11078
* 148 17
* 146 112
= 11081 9308
refl 11080
law 11083
subst 11082 148 8790 9549 11084
= 1 11081
* 146 1
* 127 70
= 11087 11088
spec 9524 5 9525
spec 11089 17 11090
subst 11086 11080 11059 11091 11084
subst 11067 11080 11074 11085 11092
subst 11067 11074 11068 11079 11093
subst 11067 11068 10519 11073 11094
refl 11064
law 11096
subst 11066 11059 10519 11095 11097
+ 1 11061
= 11062 11099
refl 11060
law 11101
subst 11100 148 8790 9549 11102
subst 11063 11064 11054 11098 11103
* 127 25
+ 146 8661
= 11105 11106
* 248 8
+ 8663 8313
= 11108 11109
all 11110
spec 74 112 2051
spec 11111 5 11112
spec 11107 8814 11113
subst 11053 11060 11054 11104 11114
subst 11053 11054 11028 11058 11115
refl 11050
law 11117
subst 11052 11044 11028 11116 11118
+ 1 11047
= 11048 11120
= 11046 1
* 51 8814
+ 222 11123
+ 4175 9595
= 11125 1
+ 5 11123
+ 17 9595
= 11128 25
spec 56 8814 2051
refl 11127
law 11131
subst 11129 11123 8814 11130 11132
+ 1 9595
= 11125 11134
refl 11124
law 11136
subst 11135 222 5 9609 11137
subst 11126 11127 11033 11133 11138
spec 9616 8814 9622
subst 11122 11124 11033 11139 11140
refl 11045
law 11142
subst 11121 11043 11033 11141 11143
subst 11049 11050 11037 11119 11144
spec 9717 11033 9718
subst 11036 11045 11037 11145 11146
subst 11036 11037 11030 11042 11147
* 8959 344
* 8297 11022
= 11150 9715
= 11022 1
* 10743 5
* 8959 17
= 11154 1
+ 222 69
+ 4175 914
= 11157 1
+ 5 69
+ 17 914
= 11160 25
refl 11159
law 11162
subst 11161 69 8814 10420 11163
= 11157 10544
refl 11156
law 11166
subst 11165 222 5 9609 11167
subst 11158 11159 11033 11164 11168
= 9696 9699
spec 8320 17 8321
spec 11170 5 11171
subst 11155 11156 11033 11169 11172
= 11022 10147
= 241 1
spec 5762 51 5763
= 1 9167
= 9167 1
= 9172 193
add0 17
law 11180
refl 10767
law 11182
subst 11179 10766 17 11181 11183
addS 17 0
law 11185
subst 11178 10767 168 11184 11186
refl 10761
law 11188
subst 11177 10761 168 11187 11189
subst 11175 10761 10743 11176 11190
refl 344
law 11192
subst 11174 168 10743 11191 11193
subst 11152 11153 11033 11173 11194
refl 11149
law 11196
subst 11151 344 11033 11195 11197
* 1 11022
= 11023 11199
subst 11200 241 8959 9185 11026
subst 11032 11149 11034 11198 11201
subst 11032 11034 11030 11148 11202
subst 11031 11021 11030 11203 11026
+ 5 8790
* 10743 11205
+ 17 8815
* 8959 11207
= 11208 1
+ 8814 10519
+ 11205 11210
+ 8792 10618
+ 11207 11212
= 11213 1
+ 8790 11210
+ 5 11215
+ 8815 11212
+ 17 11217
= 11218 25
= 11217 1
+ 8814 11054
+ 8815 10618
+ 8792 11222
= 11223 10211
refl 11221
law 11225
subst 11224 11054 11028 11058 11226
+ 8815 10211
+ 8792 10179
= 11228 11229
+ 8930 8
+ 8930 1
+ 5 11232
= 11231 11233
all 11234
spec 34 8790 2051
spec 11235 8814 11236
spec 11230 10519 11237
subst 11220 11221 11029 11227 11238
refl 11216
law 11240
subst 11219 11215 11029 11239 11241
+ 11207 1
+ 17 10179
= 11243 11244
spec 8054 8790 8055
spec 11245 11210 11246
subst 11214 11216 11030 11242 11247
* 51 11205
* 17 11205
+ 11249 11250
* 51 11207
* 112 11207
+ 11252 11253
= 11254 1
+ 11205 11250
+ 11207 11253
= 11257 11243
= 11253 1
+ 69 10654
* 112 8815
+ 914 11261
= 11262 1
+ 8814 10654
+ 8792 11261
= 11265 10211
= 11261 1
* 8814 112
spec 10285 112 10286
* 914 127
= 11270 8653
refl 10664
law 11272
subst 11271 69 8814 10420 11273
= 1 11270
spec 10562 112 10563
subst 11275 10664 10654 11276 11273
subst 11267 10664 11268 11274 11277
subst 11267 11268 10519 11269 11278
refl 11264
law 11280
subst 11266 10654 10519 11279 11281
+ 1 11261
= 11262 11283
refl 11260
law 11285
subst 11284 69 8814 10420 11286
subst 11263 11264 11210 11282 11287
* 112 25
+ 914 820
= 11289 11290
spec 9018 5 9019
spec 11291 8790 11292
subst 11259 11260 11210 11288 11293
refl 11256
law 11295
subst 11258 11250 11210 11294 11296
+ 1 11253
= 11254 11298
= 11252 1
+ 222 10322
* 51 8815
+ 4175 11302
= 11303 1
+ 5 10322
+ 17 11302
= 11306 25
spec 56 8790 2051
refl 11305
law 11309
subst 11307 10322 8790 11308 11310
+ 1 11302
= 11303 11312
refl 11301
law 11314
subst 11313 222 5 9609 11315
subst 11304 11305 11205 11311 11316
spec 9616 8790 9622
subst 11300 11301 11205 11317 11318
refl 11251
law 11320
subst 11299 11249 11205 11319 11321
subst 11255 11256 11211 11297 11322
spec 11170 11205 11171
subst 11209 11251 11211 11323 11324
subst 11209 11211 11030 11248 11325
* 10743 10874
* 8959 10865
= 11328 9696
= 10865 1
* 8959 5
* 8297 17
= 11332 1
+ 222 148
+ 4175 146
= 11335 1
+ 5 148
+ 17 146
= 11338 25
refl 11337
law 11340
subst 11339 148 8790 9549 11341
+ 1 146
= 11335 11343
refl 11334
law 11345
subst 11344 222 5 9609 11346
subst 11336 11337 11205 11342 11347
spec 9717 5 9718
subst 11333 11334 11205 11348 11349
= 10865 10147
refl 10874
law 11352
subst 11351 241 8959 9185 11353
subst 11330 11331 11205 11350 11354
refl 11327
law 11356
subst 11329 10874 11205 11355 11357
* 1 10865
= 11018 11359
refl 11012
law 11361
subst 11360 168 10743 11191 11362
subst 11020 11327 11206 11358 11363
subst 11020 11206 11030 11326 11364
subst 11020 11030 11021 11204 11365
subst 11020 11021 4201 11027 11366
subst 11019 11012 4201 11367 11362
* 4572 1
= 11369 10892
= 1 11015
= 11015 1
* 265 241
* 11373 4201
* 258 406
* 11375 4572
* 1 4572
= 11376 11377
* 258 1
= 11379 10949
spec 66 265 2051
spec 11380 241 11381
refl 11374
law 11383
subst 11378 11373 4201 11382 11384
= 1 11376
* 11375 1
* 258 1116
= 11387 11388
* 436 5
* 11390 1
* 436 59
= 11391 11392
all 11393
spec 86 265 2051
spec 11394 241 11395
spec 11389 4201 11396
subst 11386 11374 11013 11397 11384
subst 11372 11374 10832 11385 11398
refl 11013
law 11400
subst 11371 11013 10832 11399 11401
refl 10833
law 11403
subst 11370 10832 11013 11402 11404
subst 11017 4201 11012 11368 11405
* 10865 1
* 4246 11407
* 11018 11379
= 11408 11409
* 7771 59
* 436 1
* 1113 11412
= 11411 11413
all 11414
* 6903 59
* 1260 70
= 11416 11417
all 11418
all 11419
spec 920 168 2051
spec 11420 265 11421
spec 11415 10874 11422
spec 11410 10875 11423
subst 11011 11014 10833 11406 11424
refl 10896
law 11426
subst 11010 10896 10833 11425 11427
refl 10890
law 11429
subst 11009 10833 10896 11428 11430
subst 10895 10898 10881 11007 11431
+ 10887 1
= 10888 11433
refl 10886
law 11435
subst 11434 10831 10834 2051 11436
subst 10889 10890 10881 11432 11437
+ 10867 1
* 4573 11439
+ 10887 10985
= 11440 11441
* 10855 8
+ 10856 10991
= 11443 11444
all 11445
spec 74 4202 2051
spec 11446 10876 11447
spec 11442 1 11448
subst 10884 10886 10881 11438 11449
mp 10882 10883 11450
intro 11451
mp 10873 10878 11452
intro 11453
mp 10864 2051 11454
intro 11455
gen 11456
mp 10837 10853 11457
intro 11458
dne 11459
mp 10830 2051 11460
intro 11461
gen 11462
mp 10722 10821 11463
intro 11464
dne 11465
mp 10719 2051 11466
intro 11467
gen 11468
mp 943 2051 11469
intro 11470
dne 11471
intro 11472
intro 11473
intro 11474
intro 11475
gen 11476
gen 11477
gen 11478
gen 11479
mp 966 10709 11480
intro 11481
* 8785 69
= 11483 1
* 112 83
* 112 69
* 127 11486
= 11487 1
* 112 9120
* 146 148
= 1 11490
spec 11089 70 11090
refl 916
law 11493
subst 11491 916 11489 11492 11494
= 11487 8661
= 11486 1
* 17 148
= 1 11498
= 11498 1
= 11498 70
refl 9120
law 11502
subst 11501 70 10147 10271 11503
subst 11500 10652 10515 10673 11504
subst 11499 9120 10515 11505 11503
* 17 64
= 11059 1
* 1 69
= 11068 59
refl 11509
law 11511
subst 11510 69 8814 10420 11512
* 10147 5
spec 10263 5 10264
* 70 5
= 11080 10147
refl 11516
law 11518
subst 11517 70 10147 10271 11519
= 1 11080
spec 10246 5 10276
subst 11521 11516 11507 11522 11519
subst 11508 11516 11514 11520 11523
subst 11508 11514 11509 11515 11524
subst 11508 11509 10515 11513 11525
= 11486 820
refl 83
law 11528
subst 11527 59 64 10239 11529
subst 11497 11507 10515 11526 11530
subst 11497 10515 9120 11506 11531
refl 11485
law 11533
subst 11496 83 9120 11532 11534
subst 11488 11489 916 11495 11535
spec 9523 59 9526
subst 11484 11485 916 11536 11537
gen 11538
gen 11539
gen 11540
gen 11541
mp 921 11482 11542
intro 11543
spec 903 1 2051
mp 811 11545 2051
* 168 1
* 17 10144
s 11548
= 11547 11549
imp 11550 89
all 11551
imp 11552 89
s 59
* 6 11554
= 11555 907
spec 11551 11554 2051
s 64
* 193 11558
* 1 1
* 1 11560
s 11561
= 11559 11562
subst 6460 5 193 2051 6462
s 6
* 6 5
s 11566
* 11565 11567
= 11568 1
+ 11560 11561
+ 11560 11570
+ 11560 11571
+ 1 11572
+ 1 11573
+ 1 11574
+ 51 11575
+ 51 11576
* 193 193
* 193 11578
s 11579
* 6 6
* 6 11581
s 11582
= 1 11583
= 11583 1
+ 11576 51
+ 905 906
+ 905 11587
+ 905 11588
+ 5 11589
+ 5 11590
+ 5 11591
+ 51 11592
+ 11593 51
= 11594 1
+ 11575 51
+ 51 11596
+ 11592 51
+ 51 11598
= 11599 216
= 11598 1
+ 51 11574
+ 1 11602
spec 9652 11574 9654
+ 11574 51
+ 1 11605
+ 11591 51
+ 5 11607
= 11608 8
= 11607 1
+ 51 11573
+ 1 11611
spec 9652 11573 9654
+ 11573 51
+ 1 11614
+ 11590 51
+ 5 11616
= 11617 8
= 11616 1
+ 51 11572
+ 1 11620
spec 9652 11572 9654
+ 11572 51
+ 1 11623
+ 11589 51
+ 5 11625
= 11626 8
= 11625 1
+ 51 11571
+ 11560 11629
+ 905 216
+ 905 1
+ 51 11632
= 11631 11633
+ 10144 8
+ 10144 1
+ 5 11636
= 11635 11637
all 11638
spec 34 11560 2051
spec 11639 51 11640
spec 11634 11571 11641
+ 11571 51
+ 11560 11643
+ 11588 51
+ 905 11645
= 11646 11632
= 11645 1
+ 51 11570
+ 11560 11649
spec 11634 11570 11641
+ 11570 51
+ 11560 11652
+ 11587 51
+ 905 11654
= 11655 11632
= 11654 1
+ 51 11561
+ 11560 11658
spec 11634 11561 11641
+ 11561 51
+ 11560 11661
+ 906 51
+ 905 11663
= 11664 11632
+ 906 1
+ 1 906
= 11666 11667
spec 15 11561 2051
spec 11668 51 11669
refl 11662
law 11671
subst 11665 11661 11658 11670 11672
+ 11587 1
+ 905 11666
= 11674 11675
+ 10144 5
+ 11677 1
= 11678 11635
all 11679
spec 23 11560 2051
spec 11680 11561 11681
spec 11676 51 11682
subst 11657 11662 11659 11673 11683
subst 11657 11659 11649 11660 11684
refl 11653
law 11686
subst 11656 11652 11649 11685 11687
+ 11588 1
+ 905 11674
= 11689 11690
spec 11680 11570 11681
spec 11691 51 11692
subst 11648 11653 11650 11688 11693
subst 11648 11650 11629 11651 11694
refl 11644
law 11696
subst 11647 11643 11629 11695 11697
+ 11589 1
+ 905 11689
= 11699 11700
spec 11680 11571 11681
spec 11701 51 11702
subst 11628 11644 11630 11698 11703
subst 11628 11630 11620 11642 11704
refl 11624
law 11706
subst 11627 11623 11620 11705 11707
+ 11590 1
+ 5 11699
= 11709 11710
spec 22 11572 8097
spec 11711 51 11712
subst 11619 11624 11621 11708 11713
subst 11619 11621 11611 11622 11714
refl 11615
law 11716
subst 11618 11614 11611 11715 11717
+ 11591 1
+ 5 11709
= 11719 11720
spec 22 11573 8097
spec 11721 51 11722
subst 11610 11615 11612 11718 11723
subst 11610 11612 11602 11613 11724
refl 11606
law 11726
subst 11609 11605 11602 11725 11727
+ 11592 1
+ 5 11719
= 11729 11730
spec 22 11574 8097
spec 11731 51 11732
subst 11601 11606 11603 11728 11733
subst 11601 11603 11576 11604 11734
refl 11597
law 11736
subst 11600 11596 11576 11735 11737
+ 11593 1
+ 51 11729
= 11739 11740
spec 10194 11575 10195
spec 11741 51 11742
subst 11595 11597 11577 11738 11743
s 11576
= 1 11594
+ 11576 0
s 11747
+ 11593 0
s 11749
= 11750 193
add0 11576
law 11752
refl 11748
law 11754
subst 11751 11747 11576 11753 11755
addS 11576 0
law 11757
subst 11595 11748 11745 11756 11758
refl 11586
law 11760
subst 11746 11586 11745 11759 11761
= 11583 193
= 11582 1
+ 1 11560
+ 1 11765
+ 51 11766
* 216 11767
+ 5 905
+ 5 11769
+ 51 11770
* 8316 11771
= 11772 1
+ 1 11571
+ 11767 11774
+ 5 11588
+ 11771 11776
= 11777 1
+ 11766 11774
+ 51 11779
+ 11770 11776
+ 51 11781
= 11782 216
= 11781 1
+ 11765 11774
+ 1 11785
+ 11769 11776
+ 5 11787
= 11788 8
= 11787 1
+ 11560 11774
+ 1 11791
+ 905 11776
+ 5 11793
= 11794 8
+ 905 8
+ 5 11632
= 11796 11797
spec 11639 1 11640
spec 11798 11571 11799
refl 11792
law 11801
subst 11795 11791 11573 11800 11802
+ 11769 1
= 11804 11797
spec 22 11560 8097
spec 11805 11774 11806
subst 11790 11792 11574 11803 11807
refl 11786
law 11809
subst 11789 11785 11574 11808 11810
+ 11770 1
+ 5 11804
= 11812 11813
spec 22 11765 8097
spec 11814 11774 11815
subst 11784 11786 11575 11811 11816
refl 11780
law 11818
subst 11783 11779 11575 11817 11819
+ 11771 1
+ 51 11812
= 11821 11822
spec 10194 11766 10195
spec 11823 11774 11824
subst 11778 11780 11576 11820 11825
* 51 11767
* 1 11767
+ 11827 11828
* 51 11771
* 5 11771
+ 11830 11831
= 11832 1
+ 11767 11828
+ 11771 11831
= 11835 11821
= 11831 1
* 1 11766
+ 52 11838
* 5 11770
+ 8148 11840
= 11841 1
+ 1 11838
+ 5 11840
= 11844 8
= 11840 1
* 1 11765
+ 11560 11847
* 5 11769
+ 905 11849
= 11850 11632
* 5 8
+ 905 59
= 11852 11853
spec 73 1 8202
spec 11854 11560 11855
refl 11848
law 11857
subst 11851 11847 11570 11856 11858
spec 11854 11765 11855
subst 11846 11848 11571 11859 11860
refl 11843
law 11862
subst 11845 11838 11571 11861 11863
+ 1 11840
= 11841 11865
refl 11839
law 11867
subst 11866 52 1 8210 11868
subst 11842 11843 11774 11864 11869
spec 8217 11766 8218
subst 11837 11839 11774 11870 11871
refl 11834
law 11873
subst 11836 11828 11774 11872 11874
+ 1 11831
= 11832 11876
= 11830 1
* 51 11766
+ 10319 11879
* 51 11770
+ 10319 11881
= 11882 1
+ 51 11879
+ 51 11881
= 11885 216
= 11881 1
* 51 11765
+ 55 11888
* 51 11769
+ 222 11890
= 11891 1
+ 1 11888
+ 5 11890
= 11894 8
= 11890 1
* 51 11560
+ 55 11897
* 51 905
+ 222 11899
= 11900 1
+ 1 11897
+ 5 11899
= 11903 8
spec 56 11560 2051
refl 11902
law 11906
subst 11904 11897 11560 11905 11907
+ 1 11899
= 11900 11909
refl 11898
law 11911
subst 11910 55 1 8720 11912
subst 11901 11902 11765 11908 11913
spec 9620 1 9621
spec 9619 11560 11915
subst 11896 11898 11765 11914 11916
refl 11893
law 11918
subst 11895 11888 11765 11917 11919
+ 1 11890
= 11891 11921
refl 11889
law 11923
subst 11922 55 1 8720 11924
subst 11892 11893 11766 11920 11925
spec 9619 11765 11915
subst 11887 11889 11766 11926 11927
refl 11884
law 11929
subst 11886 11879 11766 11928 11930
+ 1 11881
= 11882 11932
refl 11880
law 11934
subst 11933 10319 51 10334 11935
subst 11883 11884 11767 11931 11936
spec 10341 11766 10342
subst 11878 11880 11767 11937 11938
refl 11829
law 11940
subst 11877 11827 11767 11939 11941
subst 11833 11834 11775 11875 11942
spec 8320 1 8321
spec 8319 11767 11944
subst 11773 11829 11775 11943 11945
subst 11773 11775 11576 11826 11946
* 216 11578
* 8316 11581
= 11949 8317
= 11581 1
* 216 216
* 8316 8316
= 11953 1
+ 216 11765
spec 10193 11765 10787
* 1 216
+ 10339 11957
* 51 8316
* 5 8316
+ 11959 11960
= 11961 1
+ 216 11957
+ 8316 11960
= 11964 10192
= 11960 1
+ 52 11560
+ 8148 905
+ 1 905
= 11968 11969
refl 11967
law 11971
subst 11970 52 1 8210 11972
spec 8217 1 8218
subst 11966 11967 11765 11973 11974
refl 11963
law 11976
subst 11965 11957 11765 11975 11977
+ 1 11960
= 11961 11979
= 11959 1
+ 10319 222
= 11982 1
+ 51 55
+ 51 222
= 11985 216
refl 11984
law 11987
subst 11986 55 1 8720 11988
+ 1 222
= 11982 11990
refl 10340
law 11992
subst 11991 10319 51 10334 11993
subst 11983 11984 216 11989 11994
spec 10341 1 10342
subst 11981 10340 216 11995 11996
refl 11958
law 11998
subst 11980 10339 216 11997 11999
subst 11962 11963 11955 11978 12000
spec 8319 216 11944
subst 11954 11958 11955 12001 12002
subst 11954 11955 11767 11956 12003
* 216 193
* 8316 6
= 12006 8317
refl 12005
law 12008
subst 12007 193 216 10810 12009
* 1 6
= 11581 12011
refl 11578
law 12013
subst 12012 193 216 10810 12014
subst 11951 12005 11952 12010 12015
subst 11951 11952 11767 12004 12016
refl 11948
law 12018
subst 11950 11578 11767 12017 12019
* 1 11581
= 11582 12021
refl 11579
law 12023
subst 12022 193 216 10810 12024
subst 11764 11948 11768 12020 12025
subst 11764 11768 11576 11947 12026
refl 11580
law 12028
subst 11763 11579 11576 12027 12029
subst 11585 11745 11586 11762 12030
subst 11585 11586 11577 11744 12031
subst 11584 11580 11577 12032 12029
+ 51 216
+ 51 11765
* 12034 12035
+ 51 8316
+ 51 11769
* 12037 12038
= 12039 1
+ 1 11774
+ 51 12041
+ 12035 12042
+ 5 11776
+ 51 12044
+ 12038 12045
= 12046 1
+ 11765 12042
+ 51 12048
+ 11769 12045
+ 51 12050
= 12051 216
= 12050 1
+ 11560 12042
+ 1 12054
+ 905 12045
+ 5 12056
= 12057 8
= 12056 1
+ 11560 12041
+ 51 12060
+ 905 12044
+ 51 12062
= 12063 216
= 12062 1
spec 11798 11774 11799
subst 12065 11792 11574 11803 12066
refl 12061
law 12068
subst 12064 12060 11574 12067 12069
spec 11634 12041 11641
subst 12059 12061 11602 12070 12071
refl 12055
law 12073
subst 12058 12054 11602 12072 12074
spec 11805 12042 11806
subst 12053 12055 11603 12075 12076
subst 12053 11603 11576 11604 12077
refl 12049
law 12079
subst 12052 12048 11576 12078 12080
+ 12038 1
+ 51 11804
= 12082 12083
spec 10194 11765 10195
spec 12084 12042 12085
subst 12047 12049 11577 12081 12086
* 51 12035
* 216 12035
+ 12088 12089
* 51 12038
* 8316 12038
+ 12091 12092
= 12093 1
+ 12035 12089
+ 12038 12092
= 12096 12082
= 12092 1
+ 1 11570
+ 12035 12099
+ 5 11587
+ 12038 12101
= 12102 1
+ 11765 12099
+ 51 12104
+ 11769 12101
+ 51 12106
= 12107 216
= 12106 1
+ 11560 12099
+ 1 12110
+ 905 12101
+ 5 12112
= 12113 8
spec 11798 11570 11799
refl 12111
law 12116
subst 12114 12110 11774 12115 12117
spec 11805 12099 11806
subst 12109 12111 12041 12118 12119
refl 12105
law 12121
subst 12108 12104 12041 12120 12122
spec 12084 12099 12085
subst 12103 12105 12042 12123 12124
* 1 12035
+ 12088 12126
* 5 12038
+ 12091 12128
= 12129 1
+ 12035 12126
+ 12038 12128
= 12132 12082
= 12128 1
+ 52 11847
+ 8148 11849
= 12136 1
+ 1 11847
+ 5 11849
= 12139 8
refl 12138
law 12141
subst 12140 11847 11570 11856 12142
+ 1 11849
= 12136 12144
refl 12135
law 12146
subst 12145 52 1 8210 12147
subst 12137 12138 12099 12143 12148
spec 8217 11765 8218
subst 12134 12135 12099 12149 12150
refl 12131
law 12152
subst 12133 12126 12099 12151 12153
+ 1 12128
= 12129 12155
= 12091 1
+ 10319 11888
+ 10319 11890
= 12159 1
+ 51 11888
+ 51 11890
= 12162 216
refl 12161
law 12164
subst 12163 11888 11765 11917 12165
= 12159 11921
refl 12158
law 12168
subst 12167 10319 51 10334 12169
subst 12160 12161 12035 12166 12170
spec 10341 11765 10342
subst 12157 12158 12035 12171 12172
refl 12127
law 12174
subst 12156 12088 12035 12173 12175
subst 12130 12131 12100 12154 12176
spec 8319 12035 11944
subst 12098 12127 12100 12177 12178
subst 12098 12100 12042 12125 12179
refl 12095
law 12181
subst 12097 12089 12042 12180 12182
+ 1 12092
= 12093 12184
refl 12090
law 12186
subst 12185 12088 12035 12173 12187
subst 12094 12095 12043 12183 12188
* 12037 1
+ 55 8317
= 12190 12191
spec 8320 216 8321
spec 12192 12035 12193
subst 12040 12090 12043 12189 12194
subst 12040 12043 11577 12087 12195
* 193 1
s 12197
* 12034 12198
* 12037 11567
= 12200 12190
= 11567 1
+ 11765 51
+ 11769 51
= 12204 1
+ 51 11560
+ 1 12206
spec 9652 11560 9654
+ 11560 51
+ 1 12209
+ 905 51
+ 5 12211
= 12212 8
= 11632 11969
spec 15 11560 2051
spec 12214 51 12215
refl 12210
law 12217
subst 12213 12209 12206 12216 12218
spec 11805 51 11806
subst 12205 12210 12207 12219 12220
subst 12205 12207 12035 12208 12221
s 11765
= 1 12204
+ 11765 0
s 12225
+ 11769 0
s 12227
= 12228 193
add0 11765
law 12230
refl 12226
law 12232
subst 12229 12225 11765 12231 12233
addS 11765 0
law 12235
subst 12205 12226 12223 12234 12236
refl 12203
law 12238
subst 12224 12203 12223 12237 12239
= 11567 193
= 11566 1
* 216 1
* 8316 5
= 12244 1
+ 55 11560
+ 222 905
= 12247 11969
refl 12246
law 12249
subst 12248 55 1 8720 12250
spec 8319 1 11944
subst 12245 12246 11765 12251 12252
= 11566 64
refl 12197
law 12255
subst 12254 193 216 10810 12256
subst 12242 12243 11765 12253 12257
refl 12198
law 12259
subst 12241 12197 11765 12258 12260
subst 12202 12223 12203 12240 12261
subst 12202 12203 12035 12222 12262
refl 12199
law 12264
subst 12201 12198 12035 12263 12265
* 1 11567
= 11568 12267
s 193
= 11565 1
+ 216 51
+ 8316 51
= 12272 1
+ 51 10791
+ 51 10759
= 12275 216
refl 12274
law 12277
subst 12276 10791 216 10793 12278
spec 10193 51 10787
subst 12273 12274 12034 12279 12280
s 216
= 1 12272
+ 216 0
s 12284
+ 8316 0
s 12286
= 12287 193
add0 216
law 12289
refl 12285
law 12291
subst 12288 12284 216 12290 12292
addS 216 0
law 12294
subst 12273 12285 12282 12293 12295
refl 12271
law 12297
subst 12283 12271 12282 12296 12298
= 11565 193
refl 12269
law 12301
subst 12300 193 216 10810 12302
subst 12270 12282 12271 12299 12303
subst 12270 12271 12034 12281 12304
* 12269 12198
refl 12306
law 12307
subst 12268 12269 12034 12305 12308
subst 11569 12199 12036 12266 12309
subst 11569 12036 11577 12196 12310
subst 11569 11577 11580 12033 12311
subst 11563 193 5 11564 12312
mp 11556 11557 12313
intro 12314
mp 11553 2051 12315
intro 12316
gen 12317
mp 196 11546 12318
intro 12319
dne 12320
intro 12321
gen 12322
mp 913 11544 12323
intro 12324
spec 198 1 2051
= 0 1
imp 12327 89
imp 811 12328
spec 189 0 2051
spec 12329 1 12330
mp 811 12331 2051
subst 4796 1 0 2051 4798
mp 12327 12332 12333
intro 12334
mp 192 12326 12335
intro 12336
gen 12337
mp 904 12325 12338
intro 12339
imp 891 89
all 12341
= 6712 17
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 1161 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
* 193 5
spec 881 12353 2051
spec 12352 17 12354
imp 1169 89
all 12356
imp 12357 89
spec 12356 1 2051
imp 6719 1169
* 946 1
+ 12361 5
= 12362 265
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 3868 12367
imp 12368 89
imp 12369 3877
all 12370
= 884 258
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 334 12376
imp 12377 89
= 258 336
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 334 12383
imp 12384 89
imp 12378 12385
all 12386
all 12387
spec 895 112 2051
spec 12388 17 12389
spec 12371 5 12390
spec 12360 1 12391
mp 891 12392 2051
mp 343 12359 12393
intro 12394
mp 12358 2051 12395
intro 12396
gen 12397
mp 12342 12355 12398
intro 12399
dne 12400
gen 12401
gen 12402
gen 12403
mp 902 12340 12404
intro 12405
mp 890 2051 6842
intro 12407
dne 12408
mp 334 2051 12409
mp 888 2051 2051
intro 12411
intro 12412
mp 890 2051 12413
intro 12414
dne 12415
spec 252 1 2051
= 248 1
= 1 6855
subst 12419 884 127 2051 6866
subst 12418 884 336 6867 12420
mp 337 12417 12421
intro 12422
mp 254 2051 12423
intro 12424
gen 12425
mp 887 12416 12426
intro 12427
dne 12428
mp 340 12410 12429
intro 12430
intro 12431
gen 12432
gen 12433
gen 12434
gen 12435
mp 896 12406 12436
intro 12437
= 870 168
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 868 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 880 12448
all 12449
= 7 168
imp 12451 89
all 12452
imp 12453 89
+ 11547 5
= 12455 0
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 12454 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
ind 880
+ 58 0
= 12467 0
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 220 12472
imp 12473 89
spec 12463 0 2051
mp 220 2051 10724
* 193 0
+ 12477 0
= 12478 0
spec 12469 0 2051
* 6 0
+ 12481 0
= 12482 1
mul0 193
law 12484
add0 12477
law 12486
subst 12483 12477 0 12485 12487
mp 12479 12480 12488
intro 12489
mp 12471 12476 12490
intro 12491
mp 12474 12475 12492
intro 12493
mp 12465 12466 12494
+ 1116 5
= 12496 241
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
imp 9817 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
mp 874 2051 2051
intro 12507
intro 12508
mp 876 2051 12509
intro 12510
dne 12511
+ 6907 5
= 12513 406
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 1843 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
= 6 241
imp 12524 89
+ 347 1
= 12526 406
imp 12527 89
all 12528
imp 12529 89
+ 1116 168
= 12531 241
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
imp 12530 12536
imp 12537 89
spec 12521 6 2051
imp 10758 89
= 4629 5
imp 12541 89
all 12542
imp 12543 89
imp 12540 12544
imp 6047 12545
spec 210 6 2051
spec 12546 241 12547
mp 5997 12548 2051
mp 12525 12549 2051
mp 12530 2051 12550
+ 869 6
= 12552 168
spec 12533 1 2051
+ 1113 168
= 12555 1
s 870
s 6889
= 12558 193
refl 12557
law 12560
subst 12559 870 17 2051 12561
addS 869 5
law 12563
subst 12556 12557 168 12562 12564
mp 12553 12554 12565
intro 12566
mp 12535 12551 12567
intro 12568
mp 12538 12539 12569
intro 12570
mp 12523 2051 12571
intro 12572
+ 1116 0
= 12574 241
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 7666 12579
imp 12580 89
spec 12521 0 2051
spec 220 112 2051
mp 7666 2051 12583
* 241 193
+ 12585 0
= 12586 168
spec 12576 193 2051
+ 7337 0
= 12589 1
+ 869 241
= 7177 1
+ 64 1
+ 64 168
= 12593 12594
= 1 406
= 1 168
refl 6
law 12598
subst 12597 6 241 2051 12599
refl 241
law 12601
subst 12596 241 6 12600 12602
+ 58 6
refl 12604
law 12605
subst 12595 6 241 12603 12606
subst 12592 12552 168 12565 12607
mulS 241 1
law 12609
add0 12585
law 12611
subst 12590 12585 12591 12610 12612
subst 12590 12591 168 12608 12613
mp 12587 12588 12614
intro 12615
mp 12578 12584 12616
intro 12617
mp 12581 12582 12618
intro 12619
mp 12523 2051 12620
intro 12621
mp 12525 12573 12622
intro 12623
dne 12624
mp 12523 2051 12625
intro 12626
gen 12627
mp 873 12512 12628
intro 12629
dne 12630
intro 12631
mp 876 2051 7066
intro 12633
dne 12634
mp 868 12632 12635
mp 12506 2051 12636
intro 12637
gen 12638
mp 879 2051 12639
intro 12640
dne 12641
intro 12642
gen 12643
mp 12450 12495 12644
gen 12645
mp 882 12438 12646
intro 12647
= 8 241
imp 12649 89
all 12650
imp 12651 89
imp 12652 850
imp 811 12653
all 12654
imp 12655 854
imp 12656 89
imp 12657 89
imp 811 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 862 12663
all 12664
= 8 0
imp 12666 89
all 12667
imp 12668 89
imp 12669 850
imp 811 12670
all 12671
imp 12672 200
imp 12673 89
imp 12674 89
imp 811 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
ind 862
= 59 168
imp 12682 89
all 12683
imp 12684 89
imp 12669 12685
imp 811 12686
all 12687
imp 102 89
imp 12688 12689
imp 12690 89
imp 12691 89
imp 220 12692
imp 12693 89
spec 12678 193 2051
= 216 0
imp 12696 89
all 12697
imp 12698 89
spec 181 0 2051
imp 108 811
imp 807 12701
all 12702
spec 125 51 2051
spec 12703 1 12704
spec 12702 0 12705
mp 811 12706 2051
mp 12669 12707 2051
mp 12699 12700 12708
intro 12709
dne 12710
intro 12711
intro 12712
gen 12713
mp 12688 2051 12714
mp 102 12715 6694
intro 12716
mp 12691 12476 12717
intro 12718
mp 12694 12695 12719
intro 12720
mp 12680 12681 12721
= 8 406
imp 12723 89
all 12724
imp 12725 89
imp 12726 850
imp 811 12727
all 12728
imp 1180 89
imp 12729 12730
imp 12731 89
imp 12732 89
imp 811 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
* 5 168
= 216 12739
imp 12740 89
all 12741
imp 12742 89
* 17 241
= 59 12744
imp 12745 89
all 12746
imp 12747 89
imp 12652 12748
imp 811 12749
all 12750
= 113 12739
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 12751 12756
imp 12757 89
imp 12758 89
imp 12743 12759
imp 12760 89
spec 12736 12011 2051
= 216 168
imp 12763 89
all 12764
imp 12765 89
spec 818 1 2051
spec 817 6 12767
mp 811 12768 2051
spec 220 5 2051
mp 12766 12769 12770
mp 12743 2051 12771
imp 12597 89
= 70 112
imp 12774 89
all 12775
imp 12776 89
= 70 148
imp 12778 89
all 12779
imp 12780 89
imp 12777 12781
spec 831 1 2051
spec 830 5 12783
spec 12782 168 12784
imp 929 981
imp 811 12786
spec 12787 1 2051
mp 811 12788 2051
spec 833 17 4748
spec 209 168 4746
mp 12652 12791 2051
mp 12773 12792 2051
mp 868 12790 12793
mp 846 12789 12794
mp 850 12785 12795
mp 12748 2051 12796
intro 12797
= 64 12739
spec 12746 5 2051
= 10147 12744
subst 4796 1 168 2051 4798
* 1 241
= 869 12803
spec 66 168 2051
spec 12804 5 12805
subst 12801 168 1 12802 12806
mp 12799 12800 12807
intro 12808
mp 12748 2051 12809
intro 12810
mp 12773 12798 12811
intro 12812
dne 12813
intro 12814
intro 12815
gen 12816
mp 12751 2051 12817
= 8 12739
imp 12819 89
all 12820
imp 12821 89
spec 5754 1 5755
spec 7607 12011 12823
mp 121 12824 2051
spec 841 1 2051
spec 840 6 12826
mp 12766 12827 12770
mp 12822 12825 12828
mp 12755 12818 12829
intro 12830
mp 12758 12772 12831
intro 12832
mp 12761 12762 12833
intro 12834
intro 12835
mp 121 2051 2051
intro 12837
intro 12838
mp 855 2051 12839
intro 12840
dne 12841
mp 121 12836 12842
intro 12843
mp 853 2051 2051
intro 12845
intro 12846
mp 855 2051 12847
intro 12848
dne 12849
mp 853 12844 12850
intro 12851
mp 856 2051 2051
intro 12853
intro 12854
mp 858 2051 12855
intro 12856
dne 12857
mp 856 12852 12858
intro 12859
mp 858 2051 5954
intro 12861
dne 12862
mp 811 12860 12863
intro 12864
mp 859 12865 2051
mp 12738 2051 12866
intro 12867
gen 12868
mp 861 2051 12869
intro 12870
dne 12871
intro 12872
gen 12873
mp 12665 12722 12874
gen 12875
mp 864 12648 12876
intro 12877
+ 8151 1
= 12879 69
imp 12880 89
all 12881
imp 12882 89
= 25 8151
imp 12884 89
all 12885
imp 12886 89
= 113 9004
imp 12888 89
all 12889
imp 12890 89
+ 9004 1
= 12892 5
imp 12893 89
all 12894
imp 12895 89
imp 12896 121
imp 12891 12897
spec 7608 8148 7609
spec 12898 59 12899
= 5 8148
spec 7448 8148 7449
= 1 8151
refl 8148
law 12904
subst 12903 8148 5 8174 12905
mp 12901 12902 12906
mp 12887 12900 12907
= 12892 148
imp 12909 89
all 12910
imp 12911 89
imp 811 12912
imp 9843 12913
= 147 9015
imp 12915 89
all 12916
imp 12917 89
imp 108 12918
imp 7658 12919
all 12920
= 5473 112
imp 12922 89
all 12923
imp 12924 89
* 248 17
+ 12926 1
= 12927 148
imp 12928 89
all 12929
imp 12930 89
imp 108 12931
imp 12925 12932
all 12933
all 12934
spec 157 5 2051
spec 12935 5 12936
spec 12921 51 12937
spec 12914 1 12938
mp 5989 12939 5991
mp 811 12940 2051
mp 12883 12908 12941
intro 12942
gen 12943
gen 12944
mp 842 12878 12945
intro 12946
+ 10761 1
= 12948 10759
imp 12949 89
all 12950
imp 12951 89
= 8882 18
imp 12953 89
all 12954
imp 12955 89
imp 12956 7605
all 12957
spec 166 5 2051
spec 12958 1 12959
spec 164 51 12960
= 169 10759
imp 12962 89
all 12963
imp 12964 89
= 12948 168
imp 12966 89
all 12967
imp 12968 89
+ 9167 1
= 12970 241
imp 12971 89
all 12972
imp 12973 89
= 12970 5
imp 12975 89
all 12976
imp 12977 89
imp 6047 12978
imp 12974 12979
+ 8329 1
= 12981 17
imp 12982 89
all 12983
imp 12984 89
= 12981 5
imp 12986 89
all 12987
imp 12988 89
imp 108 12989
imp 12985 12990
all 12991
spec 125 10759 2051
spec 12992 6 12993
spec 12980 10791 12994
= 10759 6
imp 10763 12978
spec 110 10759 2051
spec 12997 6 12998
subst 12597 6 8316 10780 12599
subst 10763 8316 6 13000 10760
mp 12996 12999 13001
mp 12969 12995 13002
= 7 10759
imp 13004 89
all 13005
imp 13006 89
= 280 168
imp 13008 89
all 13009
imp 13010 89
imp 186 6047
imp 13011 13012
spec 6056 193 6057
spec 13013 10791 13014
mp 173 13015 2051
= 193 10791
imp 10790 186
spec 110 193 2051
spec 13018 10791 13019
subst 10794 10791 216 10793 10808
subst 10790 216 10791 13021 10810
mp 13017 13020 13022
mp 13007 13016 13023
mp 12965 13003 13024
mp 12952 12961 13025
intro 13026
gen 13027
gen 13028
mp 835 12947 13029
intro 13030
= 8661 914
imp 13032 89
all 13033
imp 13034 89
* 112 64
= 13036 69
spec 13033 64 2051
* 127 8814
= 13039 1
* 820 5
* 9015 17
= 13042 10147
refl 13041
law 13044
subst 13043 820 17 2051 13045
= 1 13042
spec 9524 1 9525
spec 9050 5 13048
subst 13047 13041 13036 13049 13045
subst 13040 13041 69 13046 13050
mp 13037 13038 13051
intro 13052
mp 13035 2051 13053
intro 13054
gen 13055
mp 823 2051 13056
intro 13057
dne 13058
intro 13059
gen 13060
gen 13061
gen 13062
mp 832 13031 13063
intro 13064
+ 10319 1
= 13066 69
imp 13067 89
all 13068
imp 13069 89
= 216 10319
imp 13071 89
all 13072
imp 13073 89
= 13066 5
imp 13075 89
all 13076
imp 13077 89
imp 13078 811
imp 13074 13079
spec 12703 10319 12704
spec 13080 59 13081
= 51 10319
= 51 1
imp 13084 811
spec 110 51 2051
spec 13085 10319 13086
= 1 10319
refl 10319
law 13089
subst 13088 10319 51 10334 13090
mp 13083 13087 13091
mp 13074 13082 13092
= 13066 148
imp 13094 89
all 13095
imp 13096 89
imp 811 13097
imp 1043 13098
= 7677 9015
imp 13100 89
all 13101
imp 13102 89
imp 108 13103
imp 925 13104
all 13105
spec 7692 5 7693
spec 13106 51 13107
spec 13099 1 13108
mp 807 13109 2051
mp 811 13110 2051
mp 13070 13093 13111
intro 13112
intro 13113
gen 13114
gen 13115
mp 819 13065 13116
intro 13117
intro 2051
mp 803 13118 13119
intro 13120
= 0 229
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 227 13126
imp 13127 89
= 0 250
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 247 13133
imp 13134 89
= 259 267
imp 13136 89
all 13137
imp 13138 89
= 266 622
imp 13139 13140
= 2233 258
imp 13142 89
all 13143
imp 13144 89
imp 13145 275
imp 13146 89
imp 13141 13147
imp 13148 89
* 281 260
s 13150
= 280 13151
imp 13152 89
all 13153
imp 13154 89
* 1 13151
+ 13156 112
= 282 13157
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
imp 13155 13162
imp 13163 89
= 2258 258
imp 13165 89
all 13166
imp 13167 89
imp 13168 305
= 307 289
imp 2299 480
imp 13171 89
imp 13172 89
imp 13170 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 13139 13187
imp 13188 89
imp 13169 13189
imp 13190 89
imp 13191 2353
imp 13192 89
imp 13193 89
imp 13164 13194
imp 13195 89
imp 13196 89
imp 13149 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
= 0 567
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 565 13216
imp 13217 89
imp 13218 89
imp 13211 13219
imp 13220 89
imp 13221 89
imp 13135 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 240 13230
all 13231
imp 13232 89
imp 13128 13233
imp 13234 89
imp 13235 89
imp 13128 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
spec 598 0 2051
* 51 0
s 13243
= 216 13244
imp 13245 89
all 13246
imp 13247 89
* 1 13244
+ 13249 0
= 0 13250
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 13248 13255
imp 13256 89
* 241 0
s 13258
= 169 13259
imp 13260 89
all 13261
imp 13262 89
* 1 13259
+ 13264 17
= 0 13265
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 13263 13270
imp 13271 89
* 559 0
s 13273
= 558 13274
imp 13275 89
all 13276
imp 13277 89
* 1 13274
+ 13279 18
= 0 13280
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 13278 13285
imp 13286 89
imp 13287 89
imp 1598 13288
imp 13289 89
imp 13290 89
imp 13272 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 240 13299
all 13300
imp 13301 89
imp 13257 13302
imp 13303 89
imp 13304 89
imp 13257 13305
imp 13306 89
spec 13239 0 2051
spec 220 13243 2051
mp 13248 2051 13309
* 0 13244
+ 13311 0
= 0 13312
spec 13252 0 2051
= 1 13312
= 13312 1
+ 0 0
add0 0
law 13318
= 13312 10796
= 13311 1
* 0 51
spec 49 51 2051
= 13311 48
= 13244 193
mul0 51
law 13326
refl 13244
law 13328
subst 13325 13243 0 13327 13329
refl 13311
law 13331
subst 13324 13244 51 13330 13332
subst 13321 13322 0 13323 13333
refl 13312
law 13335
subst 13320 13311 0 13334 13336
subst 13316 13317 0 13319 13337
subst 13315 13312 0 13338 13336
mp 13313 13314 13339
intro 13340
mp 13254 13310 13341
intro 13342
mp 13257 2051 13343
mp 13301 13344 9805
intro 13345
mp 13304 13344 13346
intro 13347
mp 13307 13308 13348
intro 13349
mp 13241 13242 13350
intro 13351
gen 13352
gen 13353
gen 13354
gen 13355
mp 604 13121 13356
intro 13357
imp 97 220
spec 175 0 2051
spec 13359 1 13360
mp 97 13361 9799
gen 13362
mp 221 13358 13363
intro 13364
spec 6056 1 6057
spec 9793 5 13366
spec 6429 1 6430
mp 108 13368 2051
mp 187 13369 2051
mp 186 13367 13370
mp 204 13371 2051
mp 6038 6039 13372
intro 13373
dne 13374
intro 13375
intro 13376
gen 13377
gen 13378
mp 215 13365 13379
intro 13380
mp 192 12326 2051
= 407 112
imp 13383 89
all 13384
imp 13385 89
spec 13384 1 2051
+ 406 5
= 13388 1
= 1 133
refl 135
law 13391
subst 13390 135 17 2051 13392
subst 7965 17 135 13393 7972
= 13388 128
+ 51 5761
+ 112 193
+ 127 6
= 1 13398
= 13398 1
+ 112 216
+ 127 8316
= 13402 1
+ 51 113
+ 51 5575
= 13405 216
spec 8554 1 8555
refl 13404
law 13408
subst 13406 113 5761 13407 13409
+ 127 216
+ 51 128
= 13411 13412
spec 8566 51 8567
spec 13413 1 13414
subst 13403 13404 13396 13410 13415
= 13398 128
refl 13397
law 13418
subst 13417 193 216 10810 13419
subst 13400 13401 13396 13416 13420
subst 13399 13397 13396 13421 13419
+ 8959 1
+ 8297 5
= 13424 1
+ 8297 1
= 13426 13412
spec 10194 112 10195
spec 13427 1 13428
subst 13425 13404 13396 13410 13429
= 13388 13
refl 280
law 13432
subst 13431 241 8959 9185 13433
subst 13389 13423 13396 13430 13434
subst 13389 13396 13397 13422 13435
subst 13395 193 5 11564 13436
subst 13389 135 17 13394 13437
mp 9788 13387 13438
intro 13439
mp 13386 2051 13440
intro 13441
gen 13442
mp 196 13382 13443
intro 13444
dne 13445
mp 9791 2051 13446
intro 13447
= 112 1
= 112 113
= 1 9171
refl 10766
law 13452
subst 13451 10766 17 11181 13453
subst 13450 0 1 12333 13454
subst 13449 25 5 2051 13455
mp 37 2051 13456
intro 13457
dne 13458
mp 9791 2051 13459
intro 13460
mp 192 13448 13461
intro 13462
dne 13463
mp 9791 2051 13464
intro 13465
gen 13466
mp 107 2051 13467
intro 13468
dne 13469
intro 13470
intro 13471
gen 13472
gen 13473
mp 211 13381 13474
intro 13475
imp 186 89
= 8 168
imp 13478 89
all 13479
imp 13480 89
imp 13477 13481
all 13482
imp 206 13483
all 13484
imp 97 89
imp 13486 12669
all 13487
ind 206
mp 97 2051 9799
intro 13490
dne 13491
intro 13492
gen 13493
mp 13488 13489 13494
= 25 241
imp 13496 89
all 13497
imp 13498 89
spec 175 1 2051
spec 174 17 13500
imp 12730 929
spec 13502 1 2051
= 407 6
imp 13504 89
all 13505
imp 13506 89
imp 1180 13507
spec 175 17 2051
spec 13508 1 13509
mp 121 13510 2051
subst 4677 193 5 11564 13511
mp 9791 2051 13512
intro 13513
mp 854 13503 13514
mp 846 13501 13515
subst 12726 193 5 11564 13516
mp 13499 2051 13517
intro 13518
gen 13519
mp 196 13382 13520
intro 13521
dne 13522
mp 13481 2051 13523
intro 13524
spec 97 6 2051
subst 12652 0 1 12333 13526
mp 13481 2051 13527
intro 13528
mp 192 13525 13529
intro 13530
dne 13531
intro 13532
gen 13533
intro 13534
gen 13535
mp 13485 13495 13536
mp 207 13476 13537
intro 13538
= 193 0
imp 13540 89
= 6 193
imp 13542 89
all 13543
imp 13544 89
imp 13541 13545
imp 198 13546
all 13547
= 0 0
imp 13549 89
= 0 193
imp 13551 89
all 13552
imp 13553 89
imp 13550 13554
ind 198
refl 0
law 13557
mp 13549 2051 13558
intro 13559
dne 13560
intro 13561
mp 13555 13556 13562
= 193 193
spec 13543 1 2051
refl 193
law 13566
mp 13564 13565 13567
intro 13568
intro 13569
intro 13570
gen 13571
mp 13548 13563 13572
mp 199 13539 13573
intro 13574
mp 186 13367 2051
spec 110 1 2051
spec 109 5 13577
subst 6460 5 1 2051 6462
mp 4796 13578 13579
mp 204 13576 13580
mp 6038 6039 13581
intro 13582
intro 13583
gen 13584
gen 13585
mp 190 13575 13586
intro 13587
nz 1
law 13589
+ 5 193
= 13591 10764
+ 1 6
= 13593 10796
= 6 0
imp 13594 13595
+ 1 168
= 13597 13
= 168 5
imp 13598 13599
all 13600
spec 46 193 2051
spec 13601 0 13602
spec 13596 5 13603
+ 17 6
= 13605 1
= 1 10766
refl 10764
law 13608
subst 13607 10764 5 10770 13609
subst 10742 5 10764 13610 2051
+ 17 8316
= 13612 1
+ 17 216
= 13614 10752
spec 8407 51 8408
spec 13615 1 13616
subst 13613 9651 10739 10750 13617
= 13605 25
refl 13591
law 13620
subst 13619 193 216 10810 13621
subst 13606 9650 10739 13618 13622
subst 13606 10739 7 10785 13623
subst 13606 7 10764 13611 13624
mp 13592 13604 13625
mp 13540 13590 13626
mp 89 2051 13627
intro 13628
gen 13629
mp 179 2051 13630
intro 13631
dne 13632
intro 13633
gen 13634
mp 182 13588 13635
intro 13636
spec 13009 1 2051
+ 241 5
= 13639 193
= 1 135
refl 25
law 13642
subst 13641 25 5 2051 13643
subst 6460 5 25 13644 6462
= 13639 1
+ 51 42
s 25
= 1 4539
= 4539 1
+ 42 51
+ 5 112
+ 13652 51
= 13653 1
+ 1 10743
spec 9652 17 9654
+ 1 10761
+ 5 9167
= 13658 8
refl 13657
law 13660
subst 13659 10761 10743 11176 13661
+ 13652 1
= 13663 8405
spec 22 17 8097
spec 13664 51 13665
subst 13654 13657 13655 13662 13666
subst 13654 13655 13647 13656 13667
s 42
= 1 13653
+ 42 0
s 13671
+ 13652 0
s 13673
= 13674 193
add0 42
law 13676
refl 13672
law 13678
subst 13675 13671 42 13677 13679
addS 42 0
law 13681
subst 13654 13672 13669 13680 13682
refl 13651
law 13684
subst 13670 13651 13669 13683 13685
= 4539 193
spec 5762 1 5763
refl 13648
law 13689
subst 13687 25 42 13688 13690
subst 13650 13669 13651 13686 13691
subst 13650 13651 13647 13668 13692
subst 13649 13648 13647 13693 13690
+ 8959 5
= 13695 1
+ 51 135
= 13697 216
refl 10752
law 13699
subst 13698 25 42 13688 13700
= 13423 13404
spec 10194 17 10195
spec 13702 1 13703
subst 13696 10752 13647 13701 13704
= 13639 13
refl 169
law 13707
subst 13706 168 10743 11191 13708
subst 13646 10751 13647 13705 13709
subst 13646 13647 13648 13694 13710
subst 13640 25 5 13645 13711
mp 170 13638 13712
intro 13713
mp 13011 2051 13714
intro 13715
gen 13716
mp 107 2051 13717
intro 13718
dne 13719
intro 13720
gen 13721
gen 13722
mp 176 13637 13723
intro 13724
spec 130 1 2051
+ 113 5
= 13727 18
= 8882 113
= 5575 112
imp 13729 13730
= 5421 8
= 5420 5
imp 13732 13733
all 13734
spec 40 113 2051
spec 13735 17 13736
spec 13731 5 13737
+ 5575 17
= 13739 1
+ 1 13652
+ 133 5
= 1 13742
= 13742 1
+ 17 127
+ 13745 5
= 13746 1
+ 5 5761
spec 32 112 8423
+ 17 5575
= 13750 25
refl 8405
law 13752
subst 13751 113 5761 13407 13753
+ 13745 1
+ 17 128
= 13755 13756
spec 8054 112 8055
spec 13757 1 13758
subst 13747 8405 13748 13754 13759
subst 13747 13748 13741 13749 13760
= 13742 13
spec 8554 5 8555
refl 159
law 13764
subst 13762 135 13652 13763 13765
subst 13744 13663 13741 13761 13766
subst 13743 159 13741 13767 13765
+ 5761 5
+ 5 127
+ 13770 17
= 13771 1
+ 1 135
+ 5 133
= 13774 8
refl 13773
law 13776
subst 13775 135 13652 13763 13777
+ 13770 1
= 13779 8575
spec 22 112 8097
spec 13780 5 13781
subst 13772 13773 13741 13778 13782
= 13739 42
refl 13727
law 13785
subst 13784 113 5761 13407 13786
subst 13740 13769 13741 13783 13787
subst 13740 13741 159 13768 13788
subst 13740 159 18 2051 13789
mp 13728 13738 13790
mp 114 13726 13791
intro 13792
mp 132 2051 13793
intro 13794
gen 13795
mp 162 2051 13796
intro 13797
dne 13798
intro 13799
gen 13800
gen 13801
gen 13802
mp 167 13725 13803
intro 13804
* 248 112
+ 13806 1
= 13807 146
imp 13808 89
all 13809
imp 13810 89
* 265 127
+ 13812 1
= 13813 13806
imp 13814 89
all 13815
imp 13816 89
+ 8790 8661
+ 13806 13818
= 13819 146
spec 13815 13818 2051
+ 8815 64
+ 13812 13822
= 13823 9308
= 1 7936
refl 1025
law 13826
subst 13825 1025 127 2051 13827
subst 6857 127 1025 13828 6859
* 7936 5
+ 8815 13830
+ 13812 13831
* 7936 1
= 13832 13833
= 1 5575
refl 113
law 13836
subst 13835 113 17 2051 13837
subst 7965 17 113 13838 7972
= 13832 1
+ 8790 8930
+ 7978 13841
+ 64 13842
* 1025 113
* 7936 5575
= 1 13845
= 13845 1
+ 5 248
* 13848 5761
+ 17 265
* 13850 13770
= 13851 1
+ 64 8790
+ 7978 8930
+ 13853 13854
+ 8814 8815
* 127 265
+ 7997 13857
+ 13856 13858
= 13859 1
+ 8790 13854
+ 64 13861
+ 8815 13858
+ 8814 13863
= 13864 8833
+ 8815 8024
+ 7997 10179
= 13866 13867
spec 11235 7978 11236
spec 13868 8930 13869
refl 13862
law 13871
subst 13865 13861 13842 13870 13872
+ 13856 1
+ 8814 10179
= 13874 13875
spec 8950 8790 8951
spec 13876 13854 13877
subst 13860 13862 13843 13873 13878
* 5 5761
* 248 5761
+ 13880 13881
* 17 13770
* 265 13770
+ 13883 13884
= 13885 1
+ 13853 13881
+ 13856 13884
= 13888 13874
= 13884 1
+ 8313 13806
+ 8634 13812
= 13892 1
+ 7978 13806
+ 7997 13812
= 13895 8024
spec 8641 112 8642
refl 13894
law 13898
subst 13896 13806 8930 13897 13899
+ 1 13812
= 13892 13901
refl 13891
law 13903
subst 13902 8313 7978 8643 13904
subst 13893 13894 13854 13900 13905
* 265 8
+ 8634 8640
= 13907 13908
* 258 8
* 258 5
+ 13911 11379
= 13910 13912
all 13913
spec 74 248 2051
spec 13914 1 13915
spec 13909 112 13916
subst 13890 13891 13854 13906 13917
refl 13887
law 13919
subst 13889 13881 13854 13918 13920
+ 1 13884
= 13885 13922
= 13883 1
+ 59 8790
+ 69 8815
= 13926 11055
refl 13925
law 13928
subst 13927 59 64 10239 13929
spec 8165 1 8166
spec 72 112 13931
subst 13924 13925 13853 13930 13932
refl 13882
law 13934
subst 13923 13880 13853 13933 13935
subst 13886 13887 13855 13921 13936
* 13850 1
+ 70 8640
= 13938 13939
* 135 1
+ 820 59
= 13941 13942
all 13943
spec 80 5 2051
spec 13944 248 13945
spec 13940 5761 13946
subst 13852 13882 13855 13937 13947
subst 13852 13855 13843 13879 13948
* 13848 113
* 13850 5575
= 13951 13938
refl 13950
law 13953
subst 13952 113 5761 13407 13954
* 1 5575
= 13845 13956
spec 8259 5 8260
refl 13844
law 13959
subst 13957 1025 13848 13958 13960
subst 13847 13950 13849 13955 13961
subst 13847 13849 13843 13949 13962
subst 13846 13844 13843 13963 13960
+ 7978 8790
+ 64 13965
+ 8930 13966
+ 7997 8815
+ 8814 13968
+ 13857 13969
= 13970 1
+ 8930 13965
+ 64 13972
+ 13857 13968
+ 8814 13974
= 13975 8833
= 13974 1
+ 8930 8790
+ 7978 13978
+ 13857 8815
+ 7997 13980
= 13981 8024
+ 13857 1
+ 1 13857
= 13983 13984
spec 15 8930 2051
spec 13985 8790 13986
refl 13979
law 13988
subst 13982 13978 13841 13987 13989
+ 13857 8024
+ 7997 13983
= 13991 13992
* 248 258
+ 13994 8
+ 13994 1
+ 5 13996
= 13995 13997
all 13998
spec 34 8930 2051
spec 13999 7978 14000
spec 13993 8790 14001
subst 13977 13979 13842 13990 14002
refl 13973
law 14004
subst 13976 13972 13842 14003 14005
+ 13857 8833
+ 8814 13983
= 14007 14008
spec 13999 64 14000
spec 14009 13965 14010
subst 13971 13973 13843 14006 14011
* 1025 1
+ 8790 14013
+ 8930 14014
+ 13857 13831
= 14016 13983
= 13831 1
+ 64 7978
+ 8790 14019
+ 8814 7997
+ 8815 14021
= 14022 1
+ 8790 7978
+ 64 14024
+ 8815 7997
+ 8814 14026
= 14027 8833
spec 11056 7978 11057
refl 14025
law 14030
subst 14028 14024 13965 14029 14031
+ 8815 8833
= 14033 13875
spec 11235 64 11236
spec 14034 7978 14035
subst 14023 14025 13966 14032 14036
= 13831 10179
= 13830 1
* 13848 1
* 13850 5
= 14041 1
+ 59 8313
+ 69 8634
= 14044 1
+ 64 8313
+ 8814 8634
= 14047 8833
refl 14046
law 14049
subst 14048 8313 7978 8643 14050
= 14044 8647
refl 14043
law 14053
subst 14052 59 64 10239 14054
subst 14045 14046 14019 14051 14055
spec 13940 1 13946
subst 14042 14043 14019 14056 14057
= 13830 64
refl 14013
law 14060
subst 14059 1025 13848 13958 14061
subst 14039 14040 14019 14058 14062
refl 14014
law 14064
subst 14038 14013 14019 14063 14065
subst 14018 14020 13966 14037 14066
refl 14015
law 14068
subst 14017 14014 13966 14067 14069
+ 1 13831
= 13832 14071
+ 13806 14014
refl 14073
law 14074
subst 14072 13806 8930 13897 14075
subst 13840 14015 13967 14070 14076
subst 13840 13967 13843 14012 14077
subst 13840 13843 13844 13964 14078
subst 13834 113 17 13839 14079
subst 13824 1025 127 13829 14080
mp 13820 13821 14081
intro 14082
mp 13817 2051 14083
intro 14084
gen 14085
mp 116 2051 14086
intro 14087
dne 14088
mp 13811 2051 14089
intro 14090
gen 14091
mp 131 2051 14092
intro 14093
dne 14094
intro 14095
intro 14096
gen 14097
gen 14098
gen 14099
gen 14100
mp 158 13805 14101
intro 14102
+ 610 1
= 14104 133
imp 14105 89
all 14106
imp 14107 89
+ 265 127
+ 14109 1
= 14110 610
imp 14111 89
all 14112
imp 14113 89
+ 610 8
= 14115 133
spec 14112 8 2051
+ 14109 18
= 14118 5761
+ 7936 1
= 14118 14120
= 14118 1
+ 112 248
+ 5 14123
+ 1 14124
+ 1025 113
+ 7936 5575
= 1 14127
= 14127 1
+ 13848 5761
+ 13850 13770
= 14131 1
+ 1 14123
+ 5 14133
spec 32 14123 8423
+ 248 5761
+ 5 14136
+ 265 13770
+ 17 14138
= 14139 25
= 14138 1
+ 1 610
+ 5 14109
= 14143 8
spec 8259 112 8260
refl 14142
law 14146
subst 14144 610 14123 14145 14147
+ 265 8
+ 5 605
= 14149 14150
+ 258 8
+ 5 259
= 14152 14153
all 14154
spec 34 248 2051
spec 14155 1 14156
spec 14151 112 14157
subst 14141 14142 14133 14148 14158
refl 14137
law 14160
subst 14140 14136 14133 14159 14161
+ 13850 1
+ 17 605
= 14163 14164
spec 8054 248 8055
spec 14165 5761 14166
subst 14132 14137 14134 14162 14167
subst 14132 14134 14125 14135 14168
+ 13848 113
+ 13850 5575
= 14171 14163
refl 14170
law 14173
subst 14172 113 5761 13407 14174
+ 1 5575
= 14127 14176
refl 14126
law 14178
subst 14177 1025 13848 13958 14179
subst 14129 14170 14130 14175 14180
subst 14129 14130 14125 14169 14181
subst 14128 14126 14125 14182 14179
+ 14123 13
+ 127 265
+ 14185 8106
= 14186 1
+ 1 13848
+ 112 14188
+ 5 13850
+ 127 14190
= 14191 1
+ 112 13848
+ 1 14193
+ 127 13850
+ 5 14195
= 14196 8
+ 127 25
= 14198 13756
spec 8566 5 8567
spec 14199 248 14200
refl 14194
law 14202
subst 14197 14193 14124 14201 14203
spec 8576 13848 8577
subst 14192 14194 14125 14204 14205
+ 248 13
+ 112 14207
+ 265 8106
+ 127 14209
= 14210 128
= 14209 1
+ 1 1025
+ 5 7936
= 14214 8
refl 14213
law 14216
subst 14215 1025 13848 13958 14217
spec 14151 5 14157
subst 14212 14213 14188 14218 14219
refl 14208
law 14221
subst 14211 14207 14188 14220 14222
+ 14185 1
+ 127 605
= 14224 14225
+ 1025 1
= 14227 8563
all 14228
spec 23 112 2051
spec 14229 248 14230
spec 14226 13 14231
subst 14187 14208 14189 14223 14232
subst 14187 14189 14125 14206 14233
+ 14123 8
+ 14185 18
= 14236 14224
refl 14235
law 14238
subst 14237 8 13 8365 14239
+ 1 18
= 14118 14241
refl 14115
law 14243
subst 14242 610 14123 14145 14244
subst 14122 14235 14184 14240 14245
subst 14122 14184 14125 14234 14246
subst 14122 14125 14126 14183 14247
subst 14121 113 17 13839 14248
subst 14119 1025 127 13829 14249
mp 14116 14117 14250
intro 14251
mp 14114 2051 14252
intro 14253
gen 14254
mp 116 2051 14255
intro 14256
dne 14257
mp 14108 2051 14258
intro 14259
gen 14260
mp 131 2051 14261
intro 14262
dne 14263
intro 14264
intro 14265
gen 14266
gen 14267
gen 14268
gen 14269
mp 145 14103 14270
intro 14271
= 8574 17
spec 12923 8 2051
+ 248 18
= 14275 1
= 14275 13
= 1 5420
subst 14278 5575 112 2051 5582
refl 112
law 14280
subst 9982 112 5575 14279 14281
+ 1 13770
+ 5420 5
= 1 14284
= 14284 1
+ 5758 5
= 14287 1
+ 5 6891
spec 32 127 8423
+ 17 1025
= 14291 25
spec 8330 1 8331
refl 8575
law 14294
subst 14292 128 6891 14293 14295
+ 5758 1
+ 17 5473
= 14297 14298
spec 8054 127 8055
spec 14299 1 14300
subst 14288 8575 14289 14296 14301
subst 14288 14289 14283 14290 14302
= 14284 13
spec 8330 5 8331
refl 8882
law 14306
subst 14304 5575 13770 14305 14307
subst 14286 13779 14283 14303 14308
subst 14285 8882 14283 14309 14307
+ 127 13
+ 248 8106
= 14312 1
+ 5 5420
= 14314 8
refl 14176
law 14316
subst 14315 5575 13770 14305 14317
all 14151
spec 34 127 2051
spec 14319 1 14320
spec 8565 5 14321
subst 14313 14176 14283 14318 14322
= 14275 5473
refl 8574
law 14325
subst 14324 8 13 8365 14326
subst 14276 14311 14283 14323 14327
subst 14276 14283 8882 14310 14328
subst 14277 5575 112 14282 14329
subst 14276 113 17 13839 14330
mp 14273 14274 14331
intro 14332
mp 12925 2051 14333
intro 14334
gen 14335
mp 116 2051 14336
intro 14337
dne 14338
mp 7605 2051 14339
intro 14340
gen 14341
mp 116 2051 14342
intro 14343
dne 14344
intro 14345
intro 14346
gen 14347
gen 14348
gen 14349
mp 126 14272 14350
intro 14351
= 10764 1
spec 106 0 2051
= 10766 1
subst 14355 5 1 2051 10770
mp 14353 14354 14356
intro 14357
intro 14358
gen 14359
gen 14360
mp 111 14352 14361
intro 14362
= 10791 193
spec 100 51 2051
= 1 6
subst 14366 193 216 10810 13567
subst 10795 216 193 14367 10793
mp 14364 14365 14368
intro 14369
gen 14370
mp 103 14363 14371
intro 14372
spec 95 1 2051
spec 3 1 2051
mp 3 14374 14375
intro 14376
gen 14377
mp 98 14373 14378
intro 14379
= 10796 1
spec 90 0 2051
mp 14381 14382 10800
intro 14383
gen 14384
mp 93 14380 14385
intro 14386
* 69 193
* 5 193
* 17 14389
= 14388 14390
imp 84 14391
all 14392
* 59 0
* 1 0
* 5 14395
= 14394 14396
ind 84
* 69 0
= 14399 1
* 5 0
* 17 0
= 14402 70
= 1 14401
mul0 1
law 14405
refl 14395
law 14407
subst 14404 14395 0 14406 14408
refl 14401
law 14410
subst 14403 0 14395 14409 14411
= 1 14402
mul0 5
law 14414
subst 14413 14401 0 14415 14411
subst 12327 14401 14396 14412 14416
mul0 59
law 14418
subst 14400 0 14396 14417 14419
mp 14397 14398 14420
* 914 6
= 14422 1
+ 82 69
* 914 5
+ 14425 914
= 14426 1
+ 83 69
+ 11486 914
= 14429 1
+ 59 5
* 17 14431
+ 69 17
* 112 14433
= 14434 820
* 17 6
= 1 14436
mulS 5 1
law 14438
refl 14389
law 14440
subst 14437 14389 14431 14439 14441
refl 14432
law 14443
subst 14435 14431 14389 14442 14444
= 1 14434
+ 69 1
* 112 14447
+ 11486 820
= 14448 14449
spec 9018 59 9019
spec 14450 5 14451
subst 14446 14432 14428 14452 14444
subst 14430 14432 14390 14445 14453
= 14426 10544
refl 14424
law 14456
subst 14455 82 83 2051 14457
subst 14427 14428 14390 14454 14458
mulS 69 1
law 14460
subst 14423 14424 14390 14459 14461
intro 14462
gen 14463
mp 14393 14421 14464
gen 14465
gen 14466
mp 87 14387 14467
intro 14468
* 3923 5
= 14470 1
* 1 18
* 5 3923
= 14473 1
+ 10147 64
+ 8790 8814
= 14476 1
+ 70 64
+ 148 8814
+ 148 1
= 14479 14480
spec 66 1 2051
spec 65 5 14482
refl 14478
law 14484
subst 14481 64 59 14483 14485
+ 1 8814
= 14476 14487
spec 65 17 14482
refl 14475
law 14490
subst 14488 10147 70 14489 14491
subst 14477 14478 77 14486 14492
* 5 113
+ 8790 59
= 14494 14495
spec 73 17 8202
spec 14496 5 14497
subst 14474 14475 77 14493 14498
* 3923 1
* 1 3923
= 14500 14501
spec 66 18 2051
spec 14502 1 14503
subst 14471 14472 77 14499 14504
gen 14505
gen 14506
gen 14507
mp 81 14469 14508
intro 14509
* 17 13591
* 17 193
+ 69 14512
= 14511 14513
imp 72 14514
all 14515
* 5 10796
+ 59 14401
= 14517 14518
ind 72
* 17 10764
= 14521 1
= 69 1
+ 59 0
+ 69 0
= 14525 14447
refl 14524
law 14527
subst 14526 0 14401 14416 14528
= 1 14525
add0 59
law 14531
subst 14530 14524 59 14532 14528
subst 14523 14524 14518 14529 14533
= 14521 70
refl 14517
law 14536
subst 14535 10796 1 10800 14537
subst 14522 59 14518 14534 14538
mp 14519 14520 14539
* 112 13605
= 14541 1
* 17 9
* 112 557
= 14544 1
+ 68 17
* 112 18
+ 14547 112
= 14548 1
+ 71 17
+ 914 148
+ 14551 112
= 14552 1
+ 70 17
+ 69 14554
+ 148 112
+ 914 14556
+ 914 1
= 14557 14558
* 112 6
= 1 14560
mulS 17 1
law 14562
refl 14512
law 14564
subst 14561 14512 14554 14563 14565
refl 14555
law 14567
subst 14559 14554 14512 14566 14568
+ 14551 1
+ 914 14480
= 14570 14571
+ 8785 5
+ 14573 1
+ 8785 8
= 14574 14575
all 14576
spec 23 69 2051
spec 14577 70 14578
spec 14572 17 14579
subst 14553 14555 14513 14569 14580
= 14548 5761
refl 14546
law 14583
subst 14582 68 71 2051 14584
subst 14549 14550 14513 14581 14585
mulS 17 8
law 14587
subst 14545 14546 14513 14586 14588
= 14541 820
addS 5 1
law 14591
refl 14511
law 14593
subst 14590 13591 9 14592 14594
subst 14542 14543 14513 14589 14595
intro 14596
gen 14597
mp 14516 14540 14598
gen 14599
gen 14600
mp 75 14510 14601
intro 14602
= 14389 12353
imp 65 14604
all 14605
= 14395 48
ind 65
= 14401 1
* 0 5
= 1 14610
spec 49 1 2051
refl 48
law 14613
subst 14611 48 0 14612 14614
subst 14609 0 48 14615 14406
mp 14607 14608 14616
= 14436 1
= 14433 1
+ 64 5
* 6 17
= 1 14621
spec 62 1 2051
spec 61 5 14623
refl 12353
law 14625
subst 14622 12353 14620 14624 14626
= 14433 42
refl 14431
law 14629
subst 14628 59 64 2051 14630
subst 14619 14620 12353 14627 14631
subst 14618 14431 12353 14632 14439
intro 14633
gen 14634
mp 14606 14617 14635
gen 14636
mp 67 14603 14637
intro 14638
* 6 193
+ 14389 193
= 14640 14641
imp 61 14642
all 14643
+ 14395 0
= 12477 14645
ind 61
= 12481 1
+ 14401 0
= 1 14649
add0 14395
law 14651
refl 14645
law 14653
subst 14650 14645 14395 14652 14654
subst 12327 14395 14645 14655 14409
subst 14648 0 14645 14656 12485
mp 14646 14647 14657
* 168 6
= 14659 1
+ 344 168
= 14661 1
+ 60 6
+ 69 5
+ 14664 168
= 14665 1
+ 60 5
s 14667
+ 14664 17
s 14669
= 14670 1
+ 14431 1
s 14672
+ 14433 5
s 14674
= 14675 1
+ 14431 193
+ 14433 6
= 14678 13593
refl 14677
law 14680
subst 14679 14431 14389 14442 14681
= 1 14678
addS 14431 1
law 14684
subst 14683 14677 14673 14685 14681
subst 14676 14677 14641 14682 14686
= 14670 193
+ 14664 1
+ 14447 5
= 14689 14690
+ 1008 1
+ 14558 5
= 14692 14693
all 14694
spec 29 59 2051
spec 14695 1 14696
spec 14691 5 14697
refl 14668
law 14699
subst 14688 14667 14672 14698 14700
subst 14671 14673 14641 14687 14701
addS 60 5
law 14703
subst 14666 14668 14641 14702 14704
= 14661 13597
subst 14706 58 60 2051 12606
subst 14662 14663 14641 14705 14707
mulS 6 1
law 14709
subst 14660 12604 14641 14708 14710
intro 14711
gen 14712
mp 14644 14658 14713
gen 14714
mp 63 14639 14715
intro 14716
* 51 193
= 14718 193
imp 56 14719
all 14720
= 13243 0
ind 56
mp 14722 14723 13327
* 51 6
= 14725 1
+ 55 51
+ 222 51
= 14728 1
+ 55 0
s 14730
+ 222 0
s 14732
= 14733 1
s 55
= 223 193
refl 14735
law 14737
subst 14736 55 1 2051 14738
= 14733 193
add0 55
law 14741
refl 14731
law 14743
subst 14740 14730 55 14742 14744
subst 14734 14735 193 14739 14745
addS 55 0
law 14747
subst 14729 14731 193 14746 14748
mulS 51 1
law 14750
subst 14726 14727 193 14749 14751
intro 14752
gen 14753
mp 14721 14724 14754
mp 57 14717 14755
intro 14756
= 8148 1
+ 14395 1
+ 14401 5
= 14760 1
= 14760 13
refl 14759
law 14763
subst 14762 14395 0 14406 14764
subst 14761 2 1 14375 14765
mulS 1 0
law 14767
subst 14758 14759 1 14766 14768
gen 14769
mp 54 14757 14770
intro 14771
* 0 193
= 14773 0
imp 49 14774
all 14775
* 0 0
= 14777 0
ind 49
mul0 0
law 14780
mp 14778 14779 14781
* 0 6
= 14783 1
+ 48 0
+ 14610 0
= 14786 1
add0 48
law 14788
subst 14787 48 0 2051 14789
mulS 0 1
law 14791
subst 14784 14785 0 14790 14792
intro 14793
gen 14794
mp 14776 14782 14795
mp 50 14772 14796
intro 14797
= 113 25
imp 14799 6888
= 128 8
= 127 5
imp 14801 14802
all 14803
spec 40 17 2051
spec 14804 5 14805
spec 14800 1 14806
= 135 1
= 13652 1
spec 14 5 10792
subst 14809 13 8 14810 2051
subst 14808 42 8 14811 13688
mp 36 14807 14812
intro 14813
gen 14814
gen 14815
gen 14816
mp 47 14798 14817
intro 14818
+ 17 193
= 14820 13591
imp 14821 37
imp 38 14822
all 14823
= 10764 10796
imp 14825 104
ind 38
subst 14355 10796 1 10800 2051
subst 6426 10764 1 14828 13610
intro 14829
mp 14826 14827 14830
= 13648 9
inj 25 8
law 14833
+ 112 6
= 14835 1
subst 14836 13591 9 14592 2051
= 1 14835
addS 17 1
law 14839
refl 14820
law 14841
subst 14838 14820 13648 14840 14842
subst 13650 14820 9 14837 14843
mp 14832 14834 14844
mp 36 2051 14845
intro 14846
intro 14847
gen 14848
mp 14824 14831 14849
gen 14850
gen 14851
mp 41 14819 14852
intro 14853
+ 112 18
= 14855 1
+ 3923 5
= 14857 1
+ 8106 1
+ 17 112
+ 14860 1
= 14861 8860
spec 8054 17 8055
spec 14862 1 14863
= 14857 13
spec 5762 5 5763
refl 19
law 14867
subst 14865 18 8106 14866 14868
subst 14858 14859 31 14864 14869
= 1 14857
+ 3923 1
= 14872 8859
spec 8884 5 8885
spec 14873 1 14874
subst 14871 19 20 14875 14868
subst 14856 19 31 14870 14876
gen 14877
gen 14878
gen 14879
mp 35 14854 14880
intro 14881
+ 17 13
+ 135 17
= 1 14884
spec 8884 1 8885
spec 8053 5 14886
refl 26
law 14888
subst 14885 26 14883 14887 14889
= 14855 113
refl 20
law 14892
subst 14891 8 13 8365 14893
subst 14856 14883 26 14890 14894
subst 14858 20 26 14895 14875
gen 14896
gen 14897
gen 14898
mp 30 14882 14899
intro 14900
+ 18 193
+ 17 13591
= 14902 14903
imp 21 14904
all 14905
+ 8 0
+ 5 10796
= 14907 14908
ind 21
+ 18 0
= 14911 1
= 18 25
= 1 10764
refl 10796
law 14915
subst 14914 10796 1 10800 14916
refl 8
law 14918
subst 14913 1 10796 14917 14919
add0 8
law 14921
subst 14912 8 14908 14920 14922
mp 14909 14910 14923
+ 3923 6
= 14925 1
s 19
s 14857
= 14928 1
s 20
s 14855
= 14931 1
+ 17 9
+ 112 557
= 14934 113
= 1 13605
subst 14936 13591 9 14592 13621
refl 14933
law 14938
subst 14935 9 13591 14937 14939
= 1 14934
addS 17 8
law 14942
subst 14941 14933 14930 14943 14939
subst 14932 14933 14903 14940 14944
= 14928 193
refl 14927
law 14947
subst 14946 19 20 2051 14948
subst 14929 14930 14903 14945 14949
addS 18 1
law 14951
subst 14926 14927 14903 14950 14952
intro 14953
gen 14954
mp 14906 14924 14955
gen 14956
gen 14957
mp 24 14901 14958
intro 14959
= 13591 10734
imp 14 14961
all 14962
= 10796 2
ind 14
+ 0 5
= 1 14966
refl 2
law 14968
subst 14967 2 1 14375 14969
subst 14353 1 2 14970 10800
mp 14964 14965 14971
= 557 1
s 13
= 1 10737
spec 11 1 2051
spec 10 5 14976
subst 14975 10734 14974 14977 10812
= 557 193
refl 9
law 14980
subst 14979 8 13 2051 14981
subst 14973 14974 10734 14978 14982
subst 13606 9 10734 14983 14592
intro 14984
gen 14985
mp 14963 14972 14986
gen 14987
mp 16 14960 14988
intro 14989
+ 6 193
s 13591
= 14991 14992
imp 10 14993
all 14994
+ 193 0
= 14996 10797
ind 10
+ 6 0
= 14999 1
subst 13542 1 10796 14917 13567
add0 193
law 15002
subst 15000 193 10797 15001 15003
mp 14997 14998 15004
+ 168 6
= 15006 1
s 7
s 10740
= 15009 1
s 9
s 557
= 15012 193
refl 15011
law 15014
subst 15013 9 13591 14937 15015
= 15009 193
refl 15008
law 15018
subst 15017 7 9 2051 15019
subst 15010 15011 14992 15016 15020
addS 6 1
law 15022
subst 15007 15008 14992 15021 15023
intro 15024
gen 15025
mp 14995 15005 15026
gen 15027
mp 12 14990 15028
intro 15029
+ 0 193
= 15031 193
imp 3 15032
all 15033
= 13317 0
ind 3
mp 15035 15036 13319
+ 0 6
= 15038 1
s 2
s 14966
= 15041 193
refl 15040
law 15043
subst 15042 2 1 2051 15044
addS 0 1
law 15046
subst 15039 15040 193 15045 15047
intro 15048
gen 15049
mp 15034 15037 15050
mp 4 15030 15051"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((((∀ n10 : Nat, (((n4 + n10) = n2) → False)) → False) → ((n4 + n6) = n2)) → ((((∀ n10 : Nat, (((n2 + n10) = n4) → False)) → False) → (n6 = 0)) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = n4) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n2) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 = ((n7 * n8) * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, ((((((((∀ n15 : Nat, (((n8 + n15) = n2) → False)) → False) → ((n8 + n11) = n2)) → ((((∀ n15 : Nat, (((n2 + n15) = n8) → False)) → False) → (n11 = 0)) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n8) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ n2) + n15) = n8) → False)) → False) → (n13 = 0)) → ((((∀ n15 : Nat, (((n8 + n15) = n2) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n8 + n15) = n2) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n2) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n2) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n2) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n8) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n8) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n13) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * n3)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = ((n12 * n13) * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((∃ n10 : Nat, ((n4 + n10) = n2)) → ((n4 + n6) = n2)) ∧ ((∃ n10 : Nat, ((n2 + n10) = n4)) → (n6 = 0))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) ∧ ((((∃ n10 : Nat, (((Nat.succ n2) + n10) = n4)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n2)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n2) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (n5 = ((n7 * n8) * n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((((∃ n15 : Nat, ((n8 + n15) = n2)) → ((n8 + n11) = n2)) ∧ ((∃ n15 : Nat, ((n2 + n15) = n8)) → (n11 = 0))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n8) * n1))) + n12)))) ∧ ((((∃ n15 : Nat, (((Nat.succ n2) + n15) = n8)) → (n13 = 0)) ∧ ((∃ n15 : Nat, ((n8 + n15) = n2)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n8 + n15) = n2) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n2)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n2) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n2) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n8) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n8) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n13) = n16))))))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * n3)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n3))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (n10 = ((n12 * n13) * n14)))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10)))))))))))))))))))))) :=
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
