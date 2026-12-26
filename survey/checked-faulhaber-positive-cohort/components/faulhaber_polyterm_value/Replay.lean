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
v n4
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
s 3
+ 26 1
= 27 0
imp 28 5
all 29
imp 30 5
v n3
= 32 20
imp 31 33
v n9
+ 35 32
v n11
= 36 37
s 20
s 39
+ 40 1
v n1
* 39 42
s 43
= 41 44
imp 45 5
all 46
imp 47 5
v n2
* 1 44
+ 50 39
= 49 51
imp 52 5
all 53
imp 54 5
imp 55 5
imp 48 56
imp 57 5
s 49
+ 59 1
v n16
= 60 61
imp 62 5
all 63
imp 64 5
s 42
+ 66 1
* 59 32
s 68
= 67 69
imp 70 5
all 71
imp 72 5
* 1 69
+ 74 42
= 10 75
imp 76 5
all 77
imp 78 5
imp 79 5
imp 73 80
imp 81 5
* 59 42
s 83
+ 84 1
s 59
* 86 32
s 87
= 85 88
imp 89 5
all 90
imp 91 5
* 1 88
+ 93 83
= 10 94
imp 95 5
all 96
imp 97 5
imp 98 5
imp 92 99
imp 100 5
imp 82 101
imp 65 102
all 103
all 104
s 9
+ 106 1
v n14
s 108
* 109 42
s 110
= 107 111
imp 112 5
all 113
imp 114 5
* 1 111
+ 116 9
= 49 117
imp 118 5
all 119
imp 120 5
imp 121 5
imp 115 122
imp 123 5
imp 124 5
imp 105 125
imp 126 5
imp 127 5
imp 58 128
imp 129 5
imp 130 5
all 131
imp 132 5
imp 133 5
all 134
imp 135 5
= 60 108
imp 137 5
all 138
imp 139 5
imp 140 102
all 141
all 142
s 10
+ 144 1
v n12
s 146
* 147 42
s 148
= 145 149
imp 150 5
all 151
imp 152 5
* 1 149
+ 154 10
= 49 155
imp 156 5
all 157
imp 158 5
imp 159 5
imp 153 160
imp 161 5
imp 162 5
imp 143 163
imp 164 5
imp 165 5
imp 58 166
imp 167 5
imp 168 5
all 169
imp 170 5
imp 171 5
all 172
imp 173 5
= 60 3
imp 175 5
all 176
imp 177 5
imp 178 102
all 179
all 180
s 32
+ 182 1
s 0
* 184 42
s 185
= 183 186
imp 187 5
all 188
imp 189 5
* 1 186
+ 191 32
= 49 192
imp 193 5
all 194
imp 195 5
imp 196 5
imp 190 197
imp 198 5
imp 199 5
imp 181 200
imp 201 5
imp 202 5
imp 58 203
imp 204 5
imp 205 5
all 206
imp 207 5
imp 208 5
all 209
imp 210 5
* 42 1
* 212 12
= 213 49
imp 214 5
imp 211 215
imp 216 5
imp 217 5
imp 174 218
imp 219 5
imp 220 5
imp 136 221
imp 222 5
imp 223 5
imp 38 224
imp 225 5
imp 226 5
all 227
imp 228 5
imp 229 5
all 230
imp 231 5
imp 232 5
all 233
imp 234 5
imp 235 5
all 236
imp 237 5
imp 8 238
imp 239 5
imp 34 240
imp 241 5
* 184 35
s 243
= 183 244
imp 245 5
all 246
imp 247 5
v n10
* 1 244
+ 250 32
= 249 251
imp 252 5
all 253
imp 254 5
imp 255 5
imp 248 256
imp 257 5
= 60 35
imp 259 5
all 260
imp 261 5
* 42 37
s 263
+ 264 1
= 265 88
imp 266 5
all 267
imp 268 5
+ 93 263
= 10 270
imp 271 5
all 272
imp 273 5
imp 274 5
imp 269 275
imp 276 5
imp 82 277
imp 262 278
all 279
all 280
s 12
* 282 42
s 283
= 145 284
imp 285 5
all 286
imp 287 5
* 1 284
+ 289 10
= 49 290
imp 291 5
all 292
imp 293 5
imp 294 5
imp 288 295
imp 296 5
imp 297 5
imp 281 298
imp 299 5
imp 300 5
imp 58 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
+ 249 1
= 310 146
imp 311 5
all 312
imp 313 5
imp 314 38
+ 146 1
= 316 249
imp 317 5
all 318
imp 319 5
imp 320 33
imp 321 5
imp 315 322
imp 323 5
s 249
v n13
* 325 326
s 327
= 183 328
imp 329 5
all 330
imp 331 5
* 1 328
+ 333 32
= 108 334
imp 335 5
all 336
imp 337 5
imp 338 5
imp 332 339
imp 340 5
+ 147 1
= 342 249
imp 343 5
all 344
imp 345 5
= 42 20
imp 346 347
+ 326 32
v n15
= 349 350
v n20
= 60 352
imp 353 5
all 354
imp 355 5
imp 356 102
all 357
all 358
v n18
s 360
* 361 42
s 362
= 107 363
imp 364 5
all 365
imp 366 5
* 1 363
+ 368 9
= 49 369
imp 370 5
all 371
imp 372 5
imp 373 5
imp 367 374
imp 375 5
imp 376 5
imp 359 377
imp 378 5
imp 379 5
imp 58 380
imp 381 5
imp 382 5
all 383
imp 384 5
imp 385 5
all 386
imp 387 5
= 60 360
imp 389 5
all 390
imp 391 5
imp 392 102
all 393
all 394
s 61
* 396 42
s 397
= 145 398
imp 399 5
all 400
imp 401 5
* 1 398
+ 403 10
= 49 404
imp 405 5
all 406
imp 407 5
imp 408 5
imp 402 409
imp 410 5
imp 411 5
imp 395 412
imp 413 5
imp 414 5
imp 58 415
imp 416 5
imp 417 5
all 418
imp 419 5
imp 420 5
all 421
imp 422 5
* 212 9
= 424 49
imp 425 5
imp 211 426
imp 427 5
imp 428 5
imp 423 429
imp 430 5
imp 431 5
imp 388 432
imp 433 5
imp 434 5
imp 351 435
imp 436 5
imp 437 5
all 438
imp 439 5
imp 440 5
all 441
imp 442 5
imp 443 5
all 444
imp 445 5
imp 446 5
all 447
imp 448 5
imp 314 449
imp 450 5
imp 348 451
imp 452 5
* 42 350
s 454
+ 455 1
= 456 88
imp 457 5
all 458
imp 459 5
+ 93 454
= 10 461
imp 462 5
all 463
imp 464 5
imp 465 5
imp 460 466
imp 467 5
imp 82 468
imp 178 469
all 470
all 471
imp 472 200
imp 473 5
imp 474 5
imp 58 475
imp 476 5
imp 477 5
all 478
imp 479 5
imp 480 5
all 481
imp 482 5
* 49 42
* 484 1
= 10 485
imp 486 5
imp 483 487
imp 488 5
imp 489 5
imp 453 490
imp 491 5
imp 492 5
imp 341 493
imp 494 5
imp 495 5
imp 324 496
imp 497 5
imp 498 5
all 499
imp 500 5
imp 501 5
all 502
imp 503 5
imp 504 5
all 505
imp 506 5
imp 507 5
all 508
imp 509 5
* 32 49
* 511 42
= 1 512
imp 510 513
imp 309 514
imp 258 515
imp 242 516
imp 25 517
all 518
all 519
all 520
all 521
all 522
all 523
all 524
all 525
all 526
all 527"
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
imp 186 89
imp 356 204
all 357
all 358
s 51
+ 360 1
* 51 5
s 362
= 361 363
imp 364 89
all 365
imp 366 89
* 1 363
+ 368 51
= 17 369
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
= 169 0
imp 377 89
all 378
imp 379 89
* 168 5
s 381
+ 382 1
s 168
* 384 112
s 385
= 383 386
imp 387 89
all 388
imp 389 89
* 1 386
+ 391 381
= 127 392
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 307 399
imp 380 400
all 401
all 402
imp 376 89
imp 403 404
imp 405 89
imp 406 89
imp 376 407
imp 408 89
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
+ 51 1
= 416 6
imp 417 89
all 418
imp 419 89
all 420
= 416 17
imp 422 89
all 423
imp 424 89
= 416 5
imp 426 89
all 427
imp 428 89
= 416 69
imp 430 89
all 431
imp 432 89
imp 429 433
imp 425 434
all 435
all 436
* 112 1
= 438 17
imp 439 89
all 440
imp 441 89
= 438 69
imp 443 89
all 444
imp 445 89
imp 442 446
all 447
all 448
all 449
imp 173 108
all 451
all 452
= 25 69
imp 454 89
all 455
imp 456 89
imp 429 457
all 458
all 459
= 8 112
imp 461 89
all 462
imp 463 89
= 59 17
imp 465 89
all 466
imp 467 89
imp 464 468
imp 429 469
all 470
imp 121 89
imp 471 472
imp 473 89
imp 474 89
imp 429 475
imp 476 89
imp 477 89
all 478
imp 479 89
all 480
all 481
= 279 17
imp 483 89
all 484
imp 485 89
imp 486 89
imp 278 487
imp 488 89
imp 489 89
all 490
imp 491 89
all 492
all 493
imp 316 307
all 495
all 496
all 497
all 498
imp 307 89
all 500
imp 501 89
all 502
all 503
all 504
imp 429 197
all 506
* 5 5
* 5 508
s 509
= 58 510
imp 511 89
all 512
imp 513 89
imp 429 514
all 515
* 112 17
* 517 59
* 148 70
= 518 519
all 520
all 521
all 522
all 523
= 416 127
imp 525 89
all 526
imp 527 89
= 8 127
imp 529 89
all 530
imp 531 89
= 59 240
imp 533 89
all 534
imp 535 89
imp 532 536
imp 429 537
all 538
= 25 112
imp 540 89
all 541
imp 542 89
* 168 240
s 544
* 545 5
* 261 240
s 547
* 548 1
s 549
= 546 550
imp 551 89
all 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 234 557
imp 543 558
imp 539 559
imp 528 560
all 561
all 562
all 563
all 564
s 70
* 5 566
+ 567 1
* 17 568
s 569
s 69
* 571 566
= 570 572
all 573
all 574
all 575
= 59 112
imp 577 89
all 578
imp 579 89
imp 204 580
imp 429 581
all 582
= 7 112
imp 584 89
all 585
imp 586 89
* 6 127
s 588
* 589 1
* 323 17
s 591
= 590 592
imp 593 89
all 594
imp 595 89
imp 587 596
all 597
imp 598 89
all 599
imp 600 89
imp 583 601
imp 425 602
all 603
all 604
s 266
+ 517 5
* 606 607
+ 17 608
* 1 607
+ 610 17
* 611 261
+ 612 5
= 609 613
all 614
all 615
all 616
all 617
* 323 1
= 619 5
imp 620 89
all 621
imp 622 89
+ 240 5
= 624 329
imp 625 89
all 626
imp 627 89
imp 628 89
imp 327 629
imp 630 89
imp 623 631
imp 336 632
all 633
all 634
all 635
all 636
all 637
= 416 112
imp 639 89
all 640
imp 641 89
= 59 127
imp 643 89
all 644
imp 645 89
imp 464 646
imp 429 647
all 648
= 5 329
imp 650 89
all 651
imp 652 89
imp 653 89
imp 327 654
imp 655 89
= 169 240
imp 657 89
all 658
imp 659 89
v n6
* 168 661
s 662
= 7 663
imp 664 89
all 665
imp 666 89
v n7
* 1 663
+ 669 5
= 668 670
imp 671 89
all 672
imp 673 89
imp 674 89
imp 667 675
imp 676 89
= 112 670
imp 678 89
all 679
imp 680 89
imp 681 89
imp 667 682
imp 683 89
imp 677 684
imp 660 685
all 686
all 687
imp 688 89
imp 656 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 464 694
imp 649 695
imp 642 696
all 697
all 698
all 699
all 700
imp 307 532
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 677 725
imp 660 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 471 733
imp 429 734
all 735
all 736
all 737
all 738
+ 261 1
s 246
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 661
imp 755 89
all 756
imp 757 89
* 168 668
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 307
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 677
imp 660 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 240 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 677
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 400
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 376 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 661
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 400
all 853
all 854
* 238 112
s 856
+ 857 1
s 238
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 376 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 363
imp 894 89
all 895
imp 896 89
+ 368 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 403 906
imp 907 89
imp 908 89
imp 376 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 376 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 668
imp 945 89
all 946
imp 947 89
imp 948 400
all 949
all 950
* 241 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 376 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 429
all 990
all 991
= 239 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 376 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 668
+ 1022 1
= 1023 661
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 661 1
= 1030 668
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 400
all 1043
all 1044
+ 241 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 240
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 376 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 400
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 239 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 376 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 400
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 376 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 240 112
= 1177 661
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 400
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 240
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 376 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 400
all 1219
all 1220
s 765
* 1222 5
s 1223
= 239 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 376 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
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
imp 543 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 239 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 661 112
= 1312 668
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 400
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 240
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 376 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 239 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 376 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 240
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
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
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
* 5 661
s 1434
+ 1435 1
= 1436 386
imp 1437 89
all 1438
imp 1439 89
+ 391 1434
= 127 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1440 1446
imp 1447 89
imp 307 1448
imp 380 1449
all 1450
all 1451
imp 1452 906
imp 1453 89
imp 1454 89
imp 376 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 918
all 1464
all 1465
* 5 668
s 1467
+ 1468 1
= 1469 386
imp 1470 89
all 1471
imp 1472 89
+ 391 1467
= 127 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1473 1479
imp 1480 89
imp 307 1481
imp 852 1482
all 1483
all 1484
imp 1485 933
imp 1486 89
imp 1487 89
imp 376 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
* 5 765
s 1497
+ 1498 1
= 1499 386
imp 1500 89
all 1501
imp 1502 89
+ 391 1497
= 127 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 307 1511
imp 948 1512
all 1513
all 1514
imp 1515 967
imp 1516 89
imp 1517 89
imp 376 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
* 1 112
= 5 1527
imp 1528 89
imp 1526 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1496 1534
all 1535
all 1536
all 1537
imp 1515 1005
imp 1539 89
imp 1540 89
imp 376 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1526 104
imp 1549 1550
all 1551
all 1552
all 1553
all 1554
= 18 112
imp 1311 1556
imp 132 1306
imp 1558 89
imp 1557 1559
imp 1560 89
imp 1311 540
imp 132 191
imp 1563 89
imp 1562 1564
imp 1565 89
imp 1566 104
imp 1561 1567
all 1568
all 1569
all 1570
all 1571
+ 1036 1
= 1573 1084
imp 1574 89
all 1575
imp 1576 89
= 1035 1179
imp 1577 1578
+ 1084 1
= 1580 1036
imp 1581 89
all 1582
imp 1583 89
= 112 0
imp 1584 1585
imp 1586 89
imp 1579 1587
imp 1588 89
* 1321 1047
s 1590
= 740 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 112
= 1076 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
+ 1085 1
= 1605 1036
imp 1606 89
all 1607
imp 1608 89
imp 1609 1306
+ 1047 112
= 1611 1038
v n20
= 169 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 400
all 1618
all 1619
v n18
s 1621
* 1622 5
s 1623
= 1046 1624
imp 1625 89
all 1626
imp 1627 89
* 1 1624
+ 1629 240
= 17 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1628 1635
imp 1636 89
imp 1637 89
imp 1620 1638
imp 1639 89
imp 1640 89
imp 376 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
= 169 1621
imp 1650 89
all 1651
imp 1652 89
imp 1653 400
all 1654
all 1655
v n16
s 1657
* 1658 5
s 1659
= 239 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 127
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1656 1674
imp 1675 89
imp 1676 89
imp 376 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 1378
imp 1686 89
imp 1687 89
imp 1649 1688
imp 1689 89
imp 1690 89
imp 1612 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1577 1705
imp 1706 89
imp 1610 1707
imp 1708 89
* 5 1038
s 1710
+ 1711 1
= 1712 386
imp 1713 89
all 1714
imp 1715 89
+ 391 1710
= 127 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 307 1724
imp 1116 1725
all 1726
all 1727
imp 1728 1135
imp 1729 89
imp 1730 89
imp 376 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
= 127 82
imp 1740 89
imp 1739 1741
imp 1742 89
imp 1743 89
imp 1709 1744
imp 1745 89
imp 1746 89
imp 1604 1747
imp 1748 89
imp 1749 89
imp 1589 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
hyp
* 127 112
* 1765 17
= 5 1766
* 240 127
* 1768 112
= 17 1769
* 661 240
* 1771 127
= 112 1772
* 668 661
* 1774 240
= 127 1775
= 240 1
* 517 5
= 1778 1
* 661 668
* 1780 240
* 668 765
* 1782 661
= 1783 1
* 240 1780
* 765 668
* 1786 661
= 1 1787
= 1787 1
* 240 668
* 661 1790
* 661 765
* 668 1792
= 1793 1
* 240 661
* 1795 668
* 1780 1
* 668 1
* 661 1798
= 1797 1799
* 668 5
* 1801 1
* 668 59
= 1802 1803
all 1804
spec 86 240 1764
spec 1805 661 1806
spec 1800 668 1807
* 1771 668
* 1774 765
* 1 765
= 1810 1811
* 1 668
= 1798 1813
spec 66 661 1764
spec 1814 240 1815
refl 1809
law 1817
subst 1812 1771 1795 1816 1818
= 1 1810
* 1774 1
* 661 1
* 668 1822
= 1821 1823
* 765 5
* 1825 1
* 765 59
= 1826 1827
all 1828
spec 86 661 1764
spec 1829 240 1830
spec 1824 668 1831
subst 1820 1809 1791 1832 1818
subst 1794 1809 1796 1819 1833
subst 1794 1796 1785 1808 1834
* 668 240
* 661 1836
* 765 661
* 668 1838
= 1839 1798
* 765 1
= 1841 1811
spec 66 668 1764
spec 1842 240 1843
refl 1837
law 1845
subst 1840 1836 1790 1844 1846
* 1782 1
* 668 1841
= 1848 1849
spec 1829 668 1830
spec 1850 240 1851
subst 1784 1837 1791 1847 1852
subst 1784 1791 1785 1835 1853
* 1 661
= 1787 1855
spec 1842 661 1843
refl 1775
law 1858
subst 1856 1774 1780 1857 1859
subst 1789 1781 1785 1854 1860
subst 1788 1775 1785 1861 1859
subst 1784 1785 1775 1862 1854
* 1 17
* 1864 5
= 1865 1783
= 1 112
= 1023 1591
imp 1868 89
all 1869
imp 1870 89
+ 1596 668
= 1076 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1871 1877
imp 1878 89
s 1179
* 1880 1076
s 1881
= 239 1882
imp 1883 89
all 1884
imp 1885 89
* 1 1882
+ 1887 127
= 1038 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1886 1893
imp 1894 89
= 7 1882
imp 1896 89
all 1897
imp 1898 89
+ 1887 5
= 1038 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1899 1905
imp 1906 89
= 112 1
imp 1907 1908
imp 1895 1909
* 1085 1038
s 1911
= 169 1912
imp 1913 89
all 1914
imp 1915 89
* 1 1912
+ 1917 17
= 1657 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1916 1923
imp 1924 89
= 7 1912
imp 1926 89
all 1927
imp 1928 89
+ 1917 5
= 1657 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
imp 1937 104
imp 1925 1938
all 1939
* 261 1657
s 1941
= 169 1942
imp 1943 89
all 1944
imp 1945 89
v n17
* 1 1942
+ 1948 17
= 1947 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1946 1954
imp 1955 89
= 7 1942
imp 1957 89
all 1958
imp 1959 89
+ 1948 5
= 1947 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1960 1966
imp 1967 89
imp 1968 104
imp 1956 1969
all 1970
all 1971
= 1621 329
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 327 1977
imp 1978 89
= 1621 341
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 340 1984
imp 1985 89
imp 1986 104
imp 1979 1987
all 1988
all 1989
all 1990
spec 354 1047 1764
spec 1991 1084 1992
spec 1972 798 1993
spec 1940 17 1994
spec 1910 661 1995
mp 1604 1996 1764
mp 1879 1997 1764
refl 17
law 1999
subst 1867 17 661 1998 2000
* 1798 5
= 2002 1783
= 1 17
= 668 0
imp 1609 2005
* 59 1179
= 2007 17
imp 2008 89
imp 1146 2009
imp 2010 89
imp 2011 89
imp 1685 2012
imp 2013 89
imp 2014 89
imp 1649 2015
imp 2016 89
imp 2017 89
imp 1612 2018
imp 2019 89
imp 2020 89
all 2021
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
imp 1577 2032
imp 2033 89
imp 2006 2034
imp 2035 89
+ 1048 1
= 2037 1179
imp 2038 89
all 2039
imp 2040 89
= 17 0
imp 2041 2042
+ 1179 1
= 2044 1047
imp 2045 89
all 2046
imp 2047 89
+ 1076 112
= 2049 1657
v n21
= 169 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 400
all 2056
all 2057
v n19
s 2059
* 2060 5
s 2061
= 1046 2062
imp 2063 89
all 2064
imp 2065 89
* 1 2062
+ 2067 240
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2066 2073
imp 2074 89
imp 2075 89
imp 2058 2076
imp 2077 89
imp 2078 89
imp 376 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
= 169 2059
imp 2088 89
all 2089
imp 2090 89
imp 2091 400
all 2092
all 2093
s 1947
* 2095 5
s 2096
= 239 2097
imp 2098 89
all 2099
imp 2100 89
* 1 2097
+ 2102 127
= 17 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2101 2108
imp 2109 89
imp 2110 89
imp 2094 2111
imp 2112 89
imp 2113 89
imp 376 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
* 59 661
= 2123 17
imp 2124 89
imp 1146 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
imp 2130 89
imp 2087 2131
imp 2132 89
imp 2133 89
imp 2050 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2048 2148
imp 2149 89
imp 2043 2150
imp 2151 89
imp 2041 191
imp 2122 1272
imp 2154 89
imp 2155 89
imp 2087 2156
imp 2157 89
imp 2158 89
imp 2050 2159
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
imp 2048 2173
imp 2174 89
imp 2153 2175
imp 2176 89
= 17 1
imp 2177 2178
imp 2152 2179
s 1076
+ 2181 1
= 2182 1084
imp 2183 89
all 2184
imp 2185 89
imp 2186 1306
= 1580 1076
imp 2188 89
all 2189
imp 2190 89
+ 1038 112
= 2192 1947
v n22
= 169 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 400
all 2199
all 2200
s 1613
* 2202 5
s 2203
= 1046 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 240
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 89
imp 2201 2218
imp 2219 89
imp 2220 89
imp 376 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
= 239 1624
imp 2230 89
all 2231
imp 2232 89
+ 1629 127
= 17 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2233 2239
imp 2240 89
imp 2241 89
imp 1620 2242
imp 2243 89
imp 2244 89
imp 376 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 1378
imp 2254 89
imp 2255 89
imp 2229 2256
imp 2257 89
imp 2258 89
imp 2193 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2191 2273
imp 2274 89
imp 2187 2275
imp 2276 89
imp 2186 191
imp 2253 1272
imp 2279 89
imp 2280 89
imp 2229 2281
imp 2282 89
imp 2283 89
imp 2193 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2191 2298
imp 2299 89
imp 2278 2300
imp 2301 89
imp 2302 104
imp 2277 2303
all 2304
s 1038
+ 2306 1
= 2307 112
imp 2308 89
all 2309
imp 2310 89
imp 2311 1306
= 113 1038
imp 2313 89
all 2314
imp 2315 89
= 1312 1621
v n23
= 169 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 400
all 2323
all 2324
s 2051
* 2326 5
s 2327
= 1046 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 240
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2341 89
imp 2325 2342
imp 2343 89
imp 2344 89
imp 376 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 1381
imp 2354 89
imp 2355 89
imp 2317 2356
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
imp 2316 2370
imp 2371 89
imp 2312 2372
imp 2373 89
imp 2311 191
imp 2353 1406
imp 2376 89
imp 2377 89
imp 2317 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2316 2392
imp 2393 89
imp 2375 2394
imp 2395 89
imp 2396 104
imp 2374 2397
all 2398
all 2399
spec 1432 1179 1764
spec 2400 798 2401
spec 2305 5 2402
spec 2180 668 2403
mp 1709 2404 1764
mp 2036 2405 1764
refl 5
law 2407
subst 2004 5 668 2406 2408
= 1848 1783
= 1 5
= 169 1047
imp 2412 89
all 2413
imp 2414 89
imp 2415 1725
all 2416
all 2417
+ 1222 1
* 1880 5
s 2420
= 2419 2421
imp 2422 89
all 2423
imp 2424 89
* 1 2421
+ 2426 765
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
imp 376 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
= 740 2421
imp 2447 89
all 2448
imp 2449 89
+ 2426 112
= 17 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2450 2456
imp 2457 89
imp 2458 89
imp 2418 2459
imp 2460 89
imp 2461 89
imp 376 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
* 5 1657
s 2471
+ 2472 1
= 2473 386
imp 2474 89
all 2475
imp 2476 89
+ 391 2471
= 127 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2477 2483
imp 2484 89
imp 307 2485
imp 1080 2486
all 2487
all 2488
imp 2489 1101
imp 2490 89
imp 2491 89
imp 376 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
= 740 1087
imp 2501 89
all 2502
imp 2503 89
+ 1092 112
= 17 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2511 89
imp 2512 89
imp 2489 2513
imp 2514 89
imp 2515 89
imp 376 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 104
imp 2500 2525
* 5 1947
s 2527
+ 2528 1
= 2529 386
imp 2530 89
all 2531
imp 2532 89
+ 391 2527
= 127 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2533 2539
imp 2540 89
imp 307 2541
imp 1042 2542
all 2543
all 2544
= 239 1050
imp 2546 89
all 2547
imp 2548 89
+ 1055 127
= 17 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
imp 2557 89
imp 2545 2558
imp 2559 89
imp 2560 89
imp 376 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
= 740 1050
imp 2570 89
all 2571
imp 2572 89
+ 1055 112
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
imp 2581 89
imp 2545 2582
imp 2583 89
imp 2584 89
imp 376 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 104
imp 2569 2594
all 2595
* 5 1621
s 2597
+ 2598 1
= 2599 386
imp 2600 89
all 2601
imp 2602 89
+ 391 2597
= 127 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2603 2609
imp 2610 89
imp 307 2611
imp 948 2612
all 2613
all 2614
imp 2615 1005
imp 2616 89
imp 2617 89
imp 376 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2615 967
imp 2627 89
imp 2628 89
imp 376 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 104
imp 2626 2638
all 2639
all 2640
spec 1554 1036 1764
spec 2641 765 2642
spec 2596 1 2643
spec 2526 240 2644
imp 660 2486
all 2646
all 2647
* 261 5
s 2649
= 239 2650
imp 2651 89
all 2652
imp 2653 89
* 1 2650
+ 2655 127
= 17 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2654 2661
imp 2662 89
imp 2663 89
imp 2648 2664
imp 2665 89
imp 2666 89
imp 376 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
+ 798 765
= 2676 1179
imp 1577 2677
= 765 0
imp 1584 2679
imp 2680 89
imp 2678 2681
imp 2682 89
+ 1036 127
= 2684 1084
imp 2048 2685
+ 1047 1
= 2687 1179
imp 2688 89
all 2689
imp 2690 89
imp 2691 1028
imp 2692 89
imp 2686 2693
imp 2694 89
imp 2048 1574
imp 2691 191
imp 2697 89
imp 2696 2698
imp 2699 89
= 127 1
imp 2700 2701
imp 2695 2702
+ 1179 5
= 2704 1047
imp 2191 2705
+ 1076 1
= 2707 1084
imp 2708 89
all 2709
imp 2710 89
imp 2711 1306
imp 2712 89
imp 2706 2713
imp 2714 89
imp 2191 2045
imp 2711 191
imp 2717 89
imp 2716 2718
imp 2719 89
imp 2720 104
imp 2715 2721
all 2722
= 18 1076
imp 2316 2724
+ 1038 1
= 2726 112
imp 2727 89
all 2728
imp 2729 89
imp 2730 1306
imp 2731 89
imp 2725 2732
imp 2733 89
= 25 1076
imp 2316 2735
imp 2730 191
imp 2737 89
imp 2736 2738
imp 2739 89
imp 2740 104
imp 2734 2741
all 2742
all 2743
spec 1571 1179 1764
spec 2744 798 2745
spec 2723 112 2746
spec 2703 765 2747
mp 1589 2748 1764
mp 2683 2749 1764
subst 2675 112 765 2750 1764
mp 2470 2645 2751
mp 2446 2752 1764
refl 1
law 2754
subst 2411 1 240 2753 2755
refl 1781
law 2757
subst 2410 240 1 2756 2758
subst 2003 668 5 2409 2759
subst 1866 661 17 2001 2760
subst 1779 1781 1775 1863 2761
subst 1777 82 1775 2762 1764
intro 2763
mp 1740 1764 1764
intro 2765
intro 2766
mp 1742 1764 2767
intro 2768
dne 2769
mp 1740 2764 2770
intro 2771
mp 1739 1764 1764
intro 2773
intro 2774
mp 1742 1764 2775
intro 2776
dne 2777
mp 1739 2772 2778
intro 2779
mp 1743 1764 1764
intro 2781
intro 2782
mp 1745 1764 2783
intro 2784
dne 2785
mp 1743 2780 2786
intro 2787
mp 1709 1764 1764
intro 2789
intro 2790
mp 1745 1764 2791
intro 2792
dne 2793
mp 1709 2788 2794
intro 2795
mp 1746 1764 1764
intro 2797
intro 2798
mp 1748 1764 2799
intro 2800
dne 2801
mp 1746 2796 2802
intro 2803
mp 1604 1764 1764
intro 2805
intro 2806
mp 1748 1764 2807
intro 2808
dne 2809
mp 1604 2804 2810
intro 2811
mp 1749 1764 1764
intro 2813
intro 2814
mp 1751 1764 2815
intro 2816
dne 2817
mp 1749 2812 2818
intro 2819
mp 1589 1764 1764
intro 2821
intro 2822
mp 1751 1764 2823
intro 2824
dne 2825
mp 1589 2820 2826
intro 2827
mp 1752 2828 1764
mp 1776 1764 2829
intro 2830
gen 2831
mp 1754 1764 2832
intro 2833
dne 2834
mp 1773 1764 2835
intro 2836
gen 2837
mp 1757 1764 2838
intro 2839
dne 2840
mp 1770 1764 2841
intro 2842
gen 2843
mp 1760 1764 2844
intro 2845
dne 2846
mp 1767 1764 2847
intro 2848
gen 2849
mp 1763 1764 2850
intro 2851
dne 2852
intro 2853
intro 2854
intro 2855
intro 2856
intro 2857
gen 2858
gen 2859
gen 2860
gen 2861
gen 2862
gen 2863
gen 2864
gen 2865
gen 2866
gen 2867
intro 2868
imp 132 89
= 18 25
+ 1 112
= 2872 13
= 112 5
imp 2873 2874
all 2875
spec 46 5 1764
spec 2876 1 2877
spec 44 17 2878
+ 112 17
= 2880 1
= 1 135
mp 1562 1764 1764
intro 2883
intro 2884
mp 1565 1764 2885
intro 2886
dne 2887
+ 240 1
= 2889 5
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
= 8 240
imp 2895 89
all 2896
imp 2897 89
imp 2894 2898
spec 206 112 1764
spec 2899 17 2900
mp 2870 2901 1764
mp 1311 2888 2902
refl 25
law 2904
subst 2882 25 112 2903 2905
mp 1557 1764 1764
intro 2907
intro 2908
mp 1560 1764 2909
intro 2910
dne 2911
mp 1311 2912 2902
subst 2881 112 25 2906 2913
mp 2871 2879 2914
mp 104 1764 2915
intro 2916
mp 1563 1764 1764
intro 2918
intro 2919
mp 1565 1764 2920
intro 2921
dne 2922
mp 132 2923 1764
subst 2411 1 0 2924 2755
mp 1558 1764 1764
intro 2926
intro 2927
mp 1560 1764 2928
intro 2929
dne 2930
mp 132 2931 1764
subst 2178 0 1 2925 2932
mp 104 1764 2933
intro 2934
mp 2870 2917 2935
intro 2936
dne 2937
intro 2938
intro 2939
gen 2940
gen 2941
gen 2942
gen 2943
mp 1572 2869 2944
intro 2945
= 169 1022
imp 2947 89
all 2948
imp 2949 89
imp 2950 1512
all 2951
all 2952
s 241
* 2954 5
s 2955
= 239 2956
imp 2957 89
all 2958
imp 2959 89
* 1 2956
+ 2961 127
= 17 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2960 2967
imp 2968 89
imp 2969 89
imp 2953 2970
imp 2971 89
imp 2972 89
imp 376 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
= 740 2956
imp 2982 89
all 2983
imp 2984 89
+ 2961 112
= 17 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2985 2991
imp 2992 89
imp 2993 89
imp 2953 2994
imp 2995 89
imp 2996 89
imp 376 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 104
imp 2981 3006
all 3007
all 3008
imp 1553 3009
all 3010
imp 380 1482
all 3012
all 3013
= 239 363
imp 3015 89
all 3016
imp 3017 89
+ 368 127
= 17 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3018 3024
imp 3025 89
imp 3026 89
imp 3014 3027
imp 3028 89
imp 3029 89
imp 376 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3014 906
imp 3039 89
imp 3040 89
imp 376 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 104
imp 3038 3050
all 3051
all 3052
ind 1553
imp 380 1512
all 3055
all 3056
imp 3057 906
imp 3058 89
imp 3059 89
imp 376 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 918
spec 1465 17 1764
spec 3069 1 3070
mp 3049 3071 1764
subst 2411 1 51 3072 2755
spec 3069 5 3070
mp 3038 3074 1764
subst 2178 51 1 3073 3075
intro 3076
intro 3077
gen 3078
gen 3079
mp 3053 3054 3080
* 5 798
s 3082
+ 3083 1
= 3084 386
imp 3085 89
all 3086
imp 3087 89
+ 391 3082
= 127 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3088 3094
imp 3095 89
imp 307 3096
imp 1116 3097
all 3098
all 3099
imp 3100 1135
imp 3101 89
imp 3102 89
imp 376 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
* 1 127
= 17 3112
imp 3113 89
imp 3111 3114
imp 3115 89
imp 3116 89
all 3117
= 169 1222
imp 3119 89
all 3120
imp 3121 89
imp 3122 3097
all 3123
all 3124
s 848
* 3126 5
s 3127
= 740 3128
imp 3129 89
all 3130
imp 3131 89
* 1 3128
+ 3133 112
= 17 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3132 3139
imp 3140 89
imp 3141 89
imp 3125 3142
imp 3143 89
imp 3144 89
imp 376 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
= 169 798
imp 3154 89
all 3155
imp 3156 89
* 5 1036
s 3158
+ 3159 1
= 3160 386
imp 3161 89
all 3162
imp 3163 89
+ 391 3158
= 127 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3164 3170
imp 3171 89
imp 307 3172
imp 3157 3173
all 3174
all 3175
* 1022 5
s 3177
= 740 3178
imp 3179 89
all 3180
imp 3181 89
* 1 3178
+ 3183 112
= 17 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3182 3189
imp 3190 89
imp 3191 89
imp 3176 3192
imp 3193 89
imp 3194 89
imp 376 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
* 1 240
= 5 3204
imp 3205 89
imp 3203 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3153 3211
imp 852 3173
all 3213
all 3214
imp 3215 933
imp 3216 89
imp 3217 89
imp 376 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
* 5 1179
s 3227
+ 3228 1
= 3229 386
imp 3230 89
all 3231
imp 3232 89
+ 391 3227
= 127 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
imp 307 3241
imp 948 3242
all 3243
all 3244
imp 3245 967
imp 3246 89
imp 3247 89
imp 376 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
= 5 1855
imp 3257 89
imp 3256 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3226 3263
all 3264
spec 1537 112 1764
spec 3265 17 3266
spec 3212 5 3267
mp 2981 3268 1764
= 17 3204
imp 3270 89
imp 3203 3271
imp 3272 89
imp 3273 89
all 3274
= 239 3128
imp 3276 89
all 3277
imp 3278 89
+ 3133 127
= 17 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3279 3285
imp 3286 89
imp 3287 89
imp 3125 3288
imp 3289 89
imp 3290 89
imp 376 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
= 169 1187
imp 3300 89
all 3301
imp 3302 89
imp 3303 3173
all 3304
all 3305
s 1022
* 3307 5
s 3308
= 740 3309
imp 3310 89
all 3311
imp 3312 89
* 1 3309
+ 3314 112
= 17 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3313 3320
imp 3321 89
imp 3322 89
imp 3306 3323
imp 3324 89
imp 3325 89
imp 376 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 1218 3242
all 3335
all 3336
= 740 1224
imp 3338 89
all 3339
imp 3340 89
+ 1229 112
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 3337 3350
imp 3351 89
imp 3352 89
imp 376 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 3258
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3334 3366
imp 852 3242
all 3368
all 3369
imp 3370 933
imp 3371 89
imp 3372 89
imp 376 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
* 5 1084
s 3382
+ 3383 1
= 3384 386
imp 3385 89
all 3386
imp 3387 89
+ 391 3382
= 127 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3388 3394
imp 3395 89
imp 307 3396
imp 948 3397
all 3398
all 3399
imp 3400 967
imp 3401 89
imp 3402 89
imp 376 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
= 5 1813
imp 3412 89
imp 3411 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3381 3418
all 3419
spec 1537 127 1764
spec 3420 112 3421
spec 3367 5 3422
mp 3299 3423 1764
= 112 17
* 5 240
* 17 661
= 3427 1
mp 3270 1764 1764
intro 3429
intro 3430
mp 3272 1764 3431
intro 3432
dne 3433
subst 1867 17 3204 3434 2000
= 3427 1855
= 239 3178
imp 3437 89
all 3438
imp 3439 89
+ 3183 127
= 17 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3440 3446
imp 3447 89
imp 3448 89
imp 3176 3449
imp 3450 89
imp 3451 89
imp 376 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
= 1046 1224
imp 3461 89
all 3462
imp 3463 89
+ 1229 240
= 17 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3464 3470
imp 3471 89
imp 3472 89
imp 3337 3473
imp 3474 89
imp 3475 89
imp 376 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3361 2178
imp 3484 3485
imp 1183 3397
all 3487
all 3488
imp 3489 1361
imp 3490 89
imp 3491 89
imp 376 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
= 740 1189
imp 3501 89
all 3502
imp 3503 89
+ 1194 112
= 17 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3504 3510
imp 3511 89
imp 3512 89
imp 3489 3513
imp 3514 89
imp 3515 89
imp 376 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 104
imp 3500 3525
all 3526
spec 3527 5 1764
spec 3486 1 3528
= 112 3426
imp 3530 89
imp 3460 3531
mp 3460 1764 1764
intro 3533
intro 3534
mp 3532 1764 3535
intro 3536
dne 3537
mp 3460 3529 3538
mp 3203 1764 1764
intro 3540
intro 3541
mp 3272 1764 3542
intro 3543
dne 3544
mp 3203 3539 3545
refl 3426
law 3547
subst 3436 5 1 3546 3548
subst 3428 3204 17 3435 3549
mp 3530 1764 1764
intro 3551
intro 3552
mp 3532 1764 3553
intro 3554
dne 3555
subst 2701 3426 17 3550 3556
mp 3425 1764 3557
intro 3558
gen 3559
mp 3275 3424 3560
intro 3561
dne 3562
mp 37 1764 3563
intro 3564
gen 3565
mp 3118 3269 3566
intro 3567
dne 3568
intro 3569
intro 3570
gen 3571
gen 3572
intro 3573
gen 3574
mp 3011 3081 3575
gen 3576
mp 1555 2946 3577
intro 3578
imp 3118 89
= 112 3204
imp 3581 89
imp 3203 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
* 241 17
s 3588
= 7 3589
imp 3590 89
all 3591
imp 3592 89
* 1 3589
+ 3594 5
= 112 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3593 3600
imp 3601 89
imp 3602 89
all 3603
= 240 300
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 298 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
all 3614
spec 504 5 1764
spec 3615 1 3616
spec 502 112 3617
= 127 1855
imp 3619 89
imp 3361 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
spec 3623 1 1764
= 127 369
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 367 3631
imp 3632 89
= 661 300
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 298 3638
imp 3639 89
= 661 3089
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3088 3645
imp 3646 89
imp 3640 3647
imp 1116 3648
all 3649
all 3650
= 169 1121
imp 3652 89
all 3653
imp 3654 89
+ 1126 17
= 127 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
imp 3663 89
imp 3651 3664
imp 3665 89
imp 3666 89
imp 3633 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
spec 3201 17 1764
* 51 17
s 3674
= 361 3675
imp 3676 89
all 3677
imp 3678 89
* 1 3675
+ 3680 51
= 112 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
* 384 127
s 3689
= 1499 3690
imp 3691 89
all 3692
imp 3693 89
* 1 3690
+ 3695 1497
= 240 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3694 3701
imp 3702 89
imp 822 3703
imp 948 3704
all 3705
all 3706
imp 3707 3603
imp 3708 89
imp 3709 89
imp 3688 3710
imp 3711 89
spec 3670 5 1764
mp 3688 1764 1764
= 740 1222
imp 3715 89
all 3716
imp 3717 89
= 7 548
imp 3719 89
all 3720
imp 3721 89
* 1 548
+ 3723 5
= 661 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3722 3729
imp 3730 89
s 261
* 3732 240
s 3733
= 3084 3734
imp 3735 89
all 3736
imp 3737 89
* 1 3734
+ 3739 3082
= 661 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3738 3745
imp 3746 89
imp 3731 3747
imp 3718 3748
* 384 661
s 3750
= 3160 3751
imp 3752 89
all 3753
imp 3754 89
* 1 3751
+ 3756 3158
= 668 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
imp 677 3764
imp 3303 3765
all 3766
spec 3767 5 1764
spec 3749 1 3768
+ 668 1
= 3770 1022
imp 3771 89
all 3772
imp 3773 89
= 740 765
imp 3775 89
all 3776
imp 3777 89
+ 765 1
= 3779 5
imp 3780 89
all 3781
imp 3782 89
= 740 5
imp 3784 89
all 3785
imp 3786 89
imp 3783 3787
imp 3778 3788
= 239 17
imp 3790 89
all 3791
imp 3792 89
= 239 5
imp 3794 89
all 3795
imp 3796 89
imp 108 3797
imp 3793 3798
all 3799
spec 125 6 1764
spec 3800 661 3801
spec 3789 848 3802
mp 948 3803 1764
spec 102 661 1764
mp 3774 3804 3805
mp 2950 3769 3806
mp 822 3807 1764
intro 3808
intro 3809
gen 3810
gen 3811
mp 3707 1764 3812
mp 3602 3813 1764
intro 3814
mp 3709 3714 3815
intro 3816
mp 3712 3713 3817
intro 3818
mp 3672 3673 3819
intro 3820
mp 3203 1764 3821
* 2954 17
s 3823
= 1436 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 1434
= 112 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
= 239 3824
imp 3838 89
all 3839
imp 3840 89
+ 3829 127
= 112 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
* 3126 112
s 3850
= 1046 3851
imp 3852 89
all 3853
imp 3854 89
* 1 3851
+ 3856 240
= 127 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3855 3862
imp 3863 89
= 7 3851
imp 3865 89
all 3866
imp 3867 89
+ 3856 5
= 127 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3868 3874
imp 3875 89
imp 3876 2701
imp 3864 3877
* 3307 127
s 3879
= 169 3880
imp 3881 89
all 3882
imp 3883 89
* 1 3880
+ 3885 17
= 240 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3884 3891
imp 3892 89
= 7 3880
imp 3894 89
all 3895
imp 3896 89
+ 3885 5
= 240 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3897 3903
imp 3904 89
imp 3905 104
imp 3893 3906
all 3907
= 169 548
imp 3909 89
all 3910
imp 3911 89
+ 3723 17
= 661 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3912 3918
imp 3919 89
imp 3731 104
imp 3920 3921
all 3922
all 3923
= 668 329
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 327 3929
imp 3930 89
= 668 341
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 340 3936
imp 3937 89
imp 3938 104
imp 3931 3939
all 3940
all 3941
all 3942
spec 354 17 1764
spec 3943 5 3944
spec 3924 238 3945
spec 3908 112 3946
spec 3878 3204 3947
mp 3849 3948 1764
= 1046 241
imp 3950 89
all 3951
imp 3952 89
+ 848 1
= 3954 848
imp 3955 89
all 3956
imp 3957 89
* 848 112
s 3959
= 7 3960
imp 3961 89
all 3962
imp 3963 89
* 1 3960
+ 3965 5
= 127 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3964 3971
imp 3972 89
= 1469 3851
imp 3974 89
all 3975
imp 3976 89
+ 3856 1467
= 127 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3977 3983
imp 3984 89
imp 3973 3985
imp 3958 3986
imp 2950 3704
all 3988
spec 3989 127 1764
spec 3987 1 3990
spec 92 238 1764
mp 3953 3991 3992
mp 3602 3993 1764
mp 3837 3949 3994
mp 3581 3822 3995
intro 3996
mp 3584 3626 3997
intro 3998
mp 3625 1764 3999
intro 4000
gen 4001
mp 3604 3618 4002
intro 4003
dne 4004
intro 4005
mp 932 1764 1764
intro 4007
intro 4008
mp 1486 1764 4009
intro 4010
dne 4011
mp 932 4006 4012
intro 4013
mp 1485 1764 1764
intro 4015
intro 4016
mp 1486 1764 4017
intro 4018
dne 4019
mp 1485 4014 4020
intro 4021
mp 1487 1764 1764
intro 4023
intro 4024
mp 1489 1764 4025
intro 4026
dne 4027
mp 1487 4022 4028
intro 4029
mp 376 1764 1764
intro 4031
intro 4032
mp 1489 1764 4033
intro 4034
dne 4035
mp 376 4030 4036
intro 4037
mp 1490 4038 1764
mp 3587 1764 4039
intro 4040
gen 4041
mp 1492 1764 4042
intro 4043
dne 4044
mp 3580 1764 4045
intro 4046
gen 4047
mp 1495 1764 4048
intro 4049
dne 4050
intro 4051
gen 4052
gen 4053
gen 4054
mp 1538 3579 4055
intro 4056
= 5 51
= 17 51
= 239 3675
imp 4060 89
all 4061
imp 4062 89
+ 3680 127
= 112 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4063 4069
imp 4070 89
= 7 3675
imp 4072 89
all 4073
imp 4074 89
+ 3680 5
= 112 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 4083 1908
imp 4071 4084
* 51 112
s 4086
= 169 4087
imp 4088 89
all 4089
imp 4090 89
* 1 4087
+ 4092 17
= 127 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4091 4098
imp 4099 89
= 7 4087
imp 4101 89
all 4102
imp 4103 89
+ 4092 5
= 127 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
imp 4112 104
imp 4100 4113
all 4114
= 661 329
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 327 4120
imp 4121 89
= 661 341
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 340 4127
imp 4128 89
imp 4129 104
imp 4122 4130
all 4131
all 4132
all 4133
spec 354 5 1764
spec 4134 1 4135
spec 352 0 4136
spec 4115 17 4137
spec 4085 51 4138
mp 905 4139 1764
mp 376 4140 1764
intro 4141
mp 905 1764 1764
intro 4143
intro 4144
mp 1453 1764 4145
intro 4146
dne 4147
mp 905 4142 4148
intro 4149
mp 1452 1764 1764
intro 4151
intro 4152
mp 1453 1764 4153
intro 4154
dne 4155
mp 1452 4150 4156
intro 4157
mp 1454 1764 1764
intro 4159
intro 4160
mp 1456 1764 4161
intro 4162
dne 4163
mp 1454 4158 4164
intro 4165
mp 1456 1764 4033
intro 4167
dne 4168
mp 376 4166 4169
intro 4170
mp 1457 4171 1764
mp 4059 1764 4172
intro 4173
gen 4174
mp 1459 1764 4175
intro 4176
dne 4177
mp 4058 1764 4178
intro 4179
gen 4180
mp 1462 1764 4181
intro 4182
dne 4183
intro 4184
gen 4185
gen 4186
mp 1466 4057 4187
intro 4188
imp 1305 89
= 1046 5
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4195 2898
spec 358 112 1764
spec 4196 17 4197
mp 4190 4198 1764
imp 1221 3350
imp 4200 89
imp 4201 89
imp 376 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
spec 892 127 1764
= 127 112
imp 1146 89
all 4215
spec 892 17 1764
= 240 127
= 69 193
imp 4219 89
all 4220
= 59 0
imp 4222 89
spec 198 59 1764
= 0 59
= 0 1
imp 4226 89
imp 429 4227
spec 189 0 1764
spec 4228 59 4229
= 416 148
imp 4231 89
all 4232
imp 4233 89
imp 429 4234
imp 642 4235
spec 436 5 1764
spec 4236 1 4237
= 740 1323
imp 4239 89
all 4240
imp 4241 89
+ 1328 112
= 17 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4242 4248
imp 4249 89
imp 4250 89
imp 1320 4251
imp 4252 89
imp 4253 89
imp 376 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 429
spec 991 661 1764
spec 4263 5 4264
mp 1372 4265 1764
mp 425 4238 4266
imp 3157 400
all 4268
all 4269
imp 4270 3192
imp 4271 89
imp 4272 89
imp 376 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 429
spec 991 112 1764
spec 4282 1 4283
mp 1146 4284 1764
mp 429 4267 4285
mp 433 4230 4286
= 1 69
refl 59
law 4289
subst 4288 59 0 1764 4290
mp 4225 4287 4291
intro 4292
mp 4223 4224 4293
= 661 240
* 661 193
* 240 193
= 4296 4297
* 668 193
= 4299 4296
= 668 661
imp 4300 4301
* 765 193
= 4303 221
= 765 5
imp 4304 4305
all 4306
spec 229 661 1764
spec 4307 240 4308
spec 4302 1 4309
= 1798 1822
* 668 517
= 4312 1
* 69 661
* 240 69
* 517 668
= 4316 1
* 69 240
* 517 661
= 4319 1
* 17 240
* 5 4321
* 661 517
= 1 4323
= 4323 1
* 5 17
* 240 4326
* 17 112
* 661 4328
= 4329 1
* 240 17
* 5 4331
* 661 112
* 17 4333
= 4334 70
= 1822 1855
spec 66 240 1764
spec 4336 17 4337
refl 4332
law 4339
subst 4335 4331 4321 4338 4340
* 3426 17
* 3427 1
* 17 1822
= 4343 4344
* 148 1
* 112 59
= 4346 4347
all 4348
spec 86 5 1764
spec 4349 240 4350
spec 4345 17 4351
* 240 5
* 4353 17
* 661 17
* 4355 112
= 4356 1527
spec 4336 5 4337
refl 4354
law 4359
subst 4357 4353 3426 4358 4360
= 1 4356
* 4355 1
* 661 70
= 4363 4364
spec 1805 5 1806
spec 4365 17 4366
subst 4362 4354 4327 4367 4360
subst 4330 4354 4342 4361 4368
subst 4330 4342 4332 4352 4369
subst 4330 4332 4322 4341 4370
= 4323 1822
= 438 1527
spec 66 17 1764
spec 4373 5 4374
refl 4315
law 4376
subst 4372 69 4326 4375 4377
subst 4325 4327 4322 4371 4378
subst 4324 4315 4322 4379 4377
* 4326 240
* 4328 1
* 17 438
= 4382 4383
spec 4349 17 4350
spec 4384 240 4385
= 4319 1855
refl 4318
law 4388
subst 4387 69 4326 4375 4389
subst 4320 4381 4322 4386 4390
subst 4320 4322 4315 4380 4391
= 1 4319
imp 4270 3449
imp 4394 89
imp 4395 89
imp 376 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 2415 400
all 4405
all 4406
= 3954 2421
imp 4408 89
all 4409
imp 4410 89
+ 2426 661
= 17 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4411 4417
imp 4418 89
imp 4419 89
imp 4407 4420
imp 4421 89
imp 4422 89
imp 376 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
+ 668 127
= 4432 765
+ 1187 1
= 4434 765
imp 4435 89
all 4436
imp 4437 89
= 240 0
imp 4438 4439
= 3779 798
imp 4441 89
all 4442
imp 4443 89
+ 1179 112
= 4445 1084
= 169 1947
imp 4447 89
all 4448
imp 4449 89
imp 4450 400
all 4451
all 4452
* 2306 5
s 4454
= 1046 4455
imp 4456 89
all 4457
imp 4458 89
* 1 4455
+ 4460 240
= 17 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
imp 4468 89
imp 4453 4469
imp 4470 89
imp 4471 89
imp 376 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
= 169 1657
imp 4481 89
all 4482
imp 4483 89
imp 4484 400
all 4485
all 4486
* 2181 5
s 4488
= 239 4489
imp 4490 89
all 4491
imp 4492 89
* 1 4489
+ 4494 127
= 17 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4493 4500
imp 4501 89
imp 4502 89
imp 4487 4503
imp 4504 89
imp 4505 89
imp 376 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
* 59 798
= 4515 17
imp 4516 89
imp 1146 4517
imp 4518 89
imp 4519 89
imp 4514 4520
imp 4521 89
imp 4522 89
imp 4480 4523
imp 4524 89
imp 4525 89
imp 4446 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4444 4540
imp 4541 89
imp 4440 4542
imp 4543 89
+ 1321 1
= 4545 798
imp 4546 89
all 4547
imp 4548 89
= 661 0
imp 4549 4550
+ 798 1
= 4552 1036
imp 4553 89
all 4554
imp 4555 89
+ 1084 112
= 4557 1047
= 1046 1660
imp 4559 89
all 4560
imp 4561 89
+ 1665 240
= 17 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4562 4568
imp 4569 89
imp 4570 89
imp 1656 4571
imp 4572 89
imp 4573 89
imp 376 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
= 239 4455
imp 4583 89
all 4584
imp 4585 89
+ 4460 127
= 17 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4586 4592
imp 4593 89
imp 4594 89
imp 4453 4595
imp 4596 89
imp 4597 89
imp 376 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
* 59 1036
= 4607 17
imp 4608 89
imp 1146 4609
imp 4610 89
imp 4611 89
imp 4606 4612
imp 4613 89
imp 4614 89
imp 4582 4615
imp 4616 89
imp 4617 89
imp 4558 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4556 4632
imp 4633 89
imp 4551 4634
imp 4635 89
+ 765 240
= 4637 798
= 1023 1087
imp 4639 89
all 4640
imp 4641 89
+ 1092 668
= 17 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
imp 4650 89
imp 1083 4651
imp 4652 89
imp 4653 89
imp 376 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
* 438 661
= 4663 127
imp 4210 4664
imp 4431 4665
imp 4662 4666
imp 4638 4667
imp 4636 4668
+ 1880 1
= 4670 1036
imp 4671 89
all 4672
imp 4673 89
imp 4674 2005
= 1573 1179
imp 4676 89
all 4677
imp 4678 89
= 1611 1076
= 1046 2097
imp 4681 89
all 4682
imp 4683 89
+ 2102 240
= 17 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4684 4690
imp 4691 89
imp 4692 89
imp 2094 4693
imp 4694 89
imp 4695 89
imp 376 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 2015
imp 4705 89
imp 4706 89
imp 4680 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4679 4721
imp 4722 89
imp 4675 4723
imp 4724 89
+ 798 661
= 4726 1036
= 2419 1050
imp 4728 89
all 4729
imp 4730 89
+ 1055 765
= 17 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4731 4737
imp 4738 89
imp 4739 89
imp 1045 4740
imp 4741 89
imp 4742 89
imp 376 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 1186 3513
imp 4752 89
imp 4753 89
imp 376 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
* 59 668
= 4763 240
imp 4762 4764
imp 1112 4765
imp 4751 4766
imp 4727 4767
imp 4725 4768
all 4769
= 1605 1179
imp 4771 89
all 4772
imp 4773 89
imp 4774 2679
= 2044 1084
imp 4776 89
all 4777
imp 4778 89
= 2049 1038
* 59 1084
= 4781 17
imp 4782 89
imp 1146 4783
imp 4784 89
imp 4785 89
imp 2122 4786
imp 4787 89
imp 4788 89
imp 1649 4789
imp 4790 89
imp 4791 89
imp 4780 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4779 4806
imp 4807 89
imp 4775 4808
imp 4809 89
+ 1036 668
= 4811 1179
= 1046 4489
imp 4813 89
all 4814
imp 4815 89
+ 4494 240
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4816 4822
imp 4823 89
imp 4824 89
imp 4487 4825
imp 4826 89
imp 4827 89
imp 376 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 1045 2558
imp 4837 89
imp 4838 89
imp 376 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4262 1148
imp 4847 4848
imp 4836 4849
imp 4812 4850
imp 4810 4851
all 4852
all 4853
= 2037 1084
imp 4855 89
all 4856
imp 4857 89
= 798 0
imp 4858 4859
= 1580 1047
imp 4861 89
all 4862
imp 4863 89
= 2192 1657
* 59 1047
= 4866 17
imp 4867 89
imp 1146 4868
imp 4869 89
imp 4870 89
imp 2253 4871
imp 4872 89
imp 4873 89
imp 2087 4874
imp 4875 89
imp 4876 89
imp 4865 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4864 4891
imp 4892 89
imp 4860 4893
imp 4894 89
imp 1146 4516
imp 4514 4896
imp 4480 4897
imp 4446 4898
imp 4895 4899
all 4900
all 4901
all 4902
= 2182 1047
imp 4904 89
all 4905
imp 4906 89
imp 4907 1028
= 2687 1076
imp 4909 89
all 4910
imp 4911 89
+ 1657 112
= 4913 1947
= 239 2062
imp 4915 89
all 4916
imp 4917 89
+ 2067 127
= 17 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 4918 4924
imp 4925 89
imp 4926 89
imp 2058 4927
imp 4928 89
imp 4929 89
imp 376 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 1152
imp 4939 89
imp 4940 89
imp 2229 4941
imp 4942 89
imp 4943 89
imp 4914 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4912 4958
imp 4959 89
imp 4908 4960
imp 4961 89
imp 4606 1252
imp 4582 4963
imp 4558 4964
imp 4962 4965
all 4966
all 4967
all 4968
all 4969
= 2307 661
imp 4971 89
all 4972
imp 4973 89
imp 4974 1028
= 1030 1038
imp 4976 89
all 4977
imp 4978 89
= 1035 1621
imp 2353 1155
imp 4981 89
imp 4982 89
imp 4980 4983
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
imp 4994 89
all 4995
imp 4996 89
imp 4979 4997
imp 4998 89
imp 4975 4999
imp 5000 89
= 1177 1076
imp 4704 1253
imp 5002 5003
imp 5001 5004
all 5005
all 5006
all 5007
all 5008
all 5009
spec 1262 765 1764
spec 5010 668 5011
spec 4970 240 5012
spec 4903 127 5013
spec 4854 112 5014
spec 4770 17 5015
spec 4669 5 5016
mp 4544 5017 1764
mp 4433 5018 1764
mp 4431 5019 1764
mp 1348 5020 1764
mp 4404 5021 1764
subst 4393 4318 112 5022 4389
subst 2701 4318 4315 4392 5023
imp 4438 4550
imp 4514 4612
imp 5026 89
imp 5027 89
imp 4480 5028
imp 5029 89
imp 5030 89
imp 4446 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 4444 5045
imp 5046 89
imp 5025 5047
imp 5048 89
imp 4549 2005
imp 4606 2012
imp 5051 89
imp 5052 89
imp 4582 5053
imp 5054 89
imp 5055 89
imp 4558 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 4556 5070
imp 5071 89
imp 5050 5072
imp 5073 89
* 438 668
= 5075 127
imp 4210 5076
imp 4431 5077
imp 4662 5078
imp 4638 5079
imp 5074 5080
imp 4674 2679
imp 1685 4786
imp 5083 89
imp 5084 89
imp 4704 5085
imp 5086 89
imp 5087 89
imp 4680 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 4679 5102
imp 5103 89
imp 5082 5104
imp 5105 89
= 1147 240
imp 4762 5107
imp 1112 5108
imp 4751 5109
imp 4727 5110
imp 5106 5111
all 5112
imp 4774 4859
imp 2122 4871
imp 5115 89
imp 5116 89
imp 1649 5117
imp 5118 89
imp 5119 89
imp 4780 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 4779 5134
imp 5135 89
imp 5114 5136
imp 5137 89
imp 4262 4516
imp 4847 5139
imp 4836 5140
imp 4812 5141
imp 5138 5142
all 5143
all 5144
= 1036 0
imp 4858 5146
* 59 1076
= 5148 17
imp 5149 89
imp 1146 5150
imp 5151 89
imp 5152 89
imp 2253 5153
imp 5154 89
imp 5155 89
imp 2087 5156
imp 5157 89
imp 5158 89
imp 4865 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 4864 5173
imp 5174 89
imp 5147 5175
imp 5176 89
imp 1146 4608
imp 4514 5178
imp 4480 5179
imp 4446 5180
imp 5177 5181
all 5182
all 5183
all 5184
spec 4970 661 5012
spec 5185 127 5186
spec 5145 112 5187
spec 5113 17 5188
spec 5081 5 5189
mp 5049 5190 1764
mp 4433 5191 1764
mp 4431 5192 1764
mp 1348 5193 1764
mp 4404 5194 1764
subst 4317 112 4315 5024 5195
* 5 3427
= 1 4316
* 4326 661
spec 4384 661 4385
= 4316 1813
refl 4314
law 5202
subst 5201 69 4326 4375 5203
subst 4317 5199 5197 5200 5204
subst 5198 4314 5197 5205 5203
* 661 4326
* 668 4328
= 5208 1
* 5 4355
* 668 112
* 17 5211
= 5212 70
spec 1814 17 1815
refl 5210
law 5215
subst 5213 4355 3427 5214 5216
* 1434 17
* 17 668
* 5219 1
* 17 1798
= 5220 5221
spec 4349 661 4350
spec 5222 17 5223
* 661 5
* 5225 17
* 668 17
* 5227 112
= 5228 1527
spec 1814 5 1815
refl 5226
law 5231
subst 5229 5225 1434 5230 5232
= 1 5228
* 5227 1
* 668 70
= 5235 5236
spec 1829 5 1830
spec 5237 17 5238
subst 5234 5226 5207 5239 5232
subst 5209 5226 5218 5233 5240
subst 5209 5218 5210 5224 5241
subst 5209 5210 5197 5217 5242
= 4312 1798
* 661 69
refl 5245
law 5246
subst 5244 69 4326 4375 5247
subst 4313 5207 5197 5243 5248
subst 4313 5197 4314 5206 5249
subst 4313 4314 4315 5196 5250
subst 4311 69 193 1764 5251
mp 4298 4310 5252
mp 4295 1764 5253
intro 5254
gen 5255
mp 4221 4294 5256
intro 5257
dne 5258
mp 4218 1764 5259
intro 5260
gen 5261
mp 4216 4217 5262
intro 5263
dne 5264
mp 4214 1764 5265
intro 5266
gen 5267
mp 4212 4213 5268
intro 5269
dne 5270
mp 3425 1764 5271
intro 5272
gen 5273
mp 4212 4213 5274
intro 5275
dne 5276
mp 37 1764 5277
intro 5278
gen 5279
mp 1310 4199 5280
intro 5281
dne 5282
mp 104 1764 5283
intro 5284
= 1046 127
imp 5286 89
all 5287
imp 5288 89
imp 5289 191
= 128 240
imp 5291 89
all 5292
imp 5293 89
+ 668 112
= 5295 765
= 1046 2421
imp 5297 89
all 5298
imp 5299 89
+ 2426 240
= 17 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5300 5306
imp 5307 89
imp 5308 89
imp 4407 5309
imp 5310 89
imp 5311 89
imp 376 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
= 239 1323
imp 5321 89
all 5322
imp 5323 89
+ 1328 127
= 17 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 5324 5330
imp 5331 89
imp 5332 89
imp 1320 5333
imp 5334 89
imp 5335 89
imp 376 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 1272
imp 5345 89
imp 5346 89
imp 5320 5347
imp 5348 89
imp 5349 89
imp 5296 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5294 5364
imp 5365 89
imp 5290 5366
imp 5367 89
imp 5368 191
imp 5289 5369
= 3954 17
imp 5371 89
all 5372
imp 5373 89
imp 5374 191
= 25 661
imp 5376 89
all 5377
imp 5378 89
= 1177 798
= 1046 1087
imp 5381 89
all 5382
imp 5383 89
+ 1092 240
= 17 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5384 5390
imp 5391 89
imp 5392 89
imp 1083 5393
imp 5394 89
imp 5395 89
imp 376 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 1275
imp 5405 89
imp 5406 89
imp 5380 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5379 5421
imp 5422 89
imp 5375 5423
imp 5424 89
imp 5425 191
imp 5374 5426
all 5427
spec 1300 112 1764
spec 5428 17 5429
spec 5370 1 5430
mp 1305 5431 1764
mp 1427 5432 1764
subst 2411 1 0 5433 2755
spec 5370 5 5430
mp 1305 5435 1764
mp 1402 5436 1764
subst 2178 0 1 5434 5437
mp 104 1764 5438
intro 5439
mp 4190 5285 5440
intro 5441
dne 5442
intro 5443
intro 5444
gen 5445
gen 5446
gen 5447
gen 5448
mp 1433 4189 5449
intro 5450
mp 1268 1764 1764
intro 5452
intro 5453
mp 1295 1764 5454
intro 5455
dne 5456
mp 1267 5457 1764
intro 5458
intro 5459
gen 5460
gen 5461
gen 5462
mp 1301 5451 5463
intro 5464
mp 1173 1764 1764
intro 5466
intro 5467
mp 1175 1764 5468
intro 5469
dne 5470
spec 1032 112 1764
mp 1178 5472 1764
intro 5473
mp 1034 5471 5474
= 4318 112
= 4319 127
* 1765 668
= 5478 240
* 1768 765
= 5480 661
* 1771 798
= 5482 1
= 1 668
= 4434 1050
imp 5485 89
all 5486
imp 5487 89
+ 1055 798
= 17 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5488 5494
imp 5495 89
imp 5496 89
imp 1045 5497
imp 5498 89
imp 5499 89
imp 376 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
= 4545 4489
imp 5509 89
all 5510
imp 5511 89
+ 4494 1036
= 17 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5512 5518
imp 5519 89
imp 5520 89
imp 4487 5521
imp 5522 89
imp 5523 89
imp 376 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
= 740 4489
imp 5533 89
all 5534
imp 5535 89
+ 4494 112
= 17 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 5544 89
imp 4487 5545
imp 5546 89
imp 5547 89
imp 376 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
= 668 1
imp 5556 5557
imp 5532 5558
= 740 4455
imp 5560 89
all 5561
imp 5562 89
+ 4460 112
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5563 5569
imp 5570 89
imp 5571 89
imp 4453 5572
imp 5573 89
imp 5574 89
imp 376 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 104
imp 4606 5584
all 5585
spec 1020 1036 1764
spec 5586 661 5587
spec 5559 17 5588
mp 5508 5589 1764
mp 1075 5590 1764
refl 661
law 5592
subst 5484 661 17 5591 5593
* 3204 798
= 5595 112
= 1 661
= 2419 1087
imp 5598 89
all 5599
imp 5600 89
+ 1092 765
= 17 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5601 5607
imp 5608 89
imp 5609 89
imp 1083 5610
imp 5611 89
imp 5612 89
imp 376 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 1045 2582
imp 5622 89
imp 5623 89
imp 376 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
= 661 1
imp 5632 5633
imp 5508 5634
imp 5556 104
imp 4514 5636
all 5637
spec 1020 798 1764
spec 5638 240 5639
spec 5635 5 5640
mp 5621 5641 1764
mp 1112 5642 1764
refl 240
law 5644
subst 5597 240 5 5643 5645
* 70 798
= 5647 112
= 1 240
= 1023 1323
imp 5650 89
all 5651
imp 5652 89
+ 1328 668
= 17 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5653 5659
imp 5660 89
imp 5661 89
imp 1320 5662
imp 5663 89
imp 5664 89
imp 376 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 4407 2435
imp 5674 89
imp 5675 89
imp 376 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 4407 2459
imp 5685 89
imp 5686 89
imp 376 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 1777
imp 5684 5696
imp 1083 2513
imp 5698 89
imp 5699 89
imp 376 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 104
imp 1112 5709
all 5710
spec 1020 668 1764
spec 5711 127 5712
spec 5697 1 5713
mp 5673 5714 1764
imp 660 400
all 5716
all 5717
imp 5718 2664
imp 5719 89
imp 5720 89
imp 376 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
+ 798 668
= 1035 5730
+ 1 127
+ 1 765
= 5732 5733
= 127 765
imp 5734 5735
+ 1 240
= 5737 13
= 240 5
imp 5738 5739
all 5740
spec 46 112 1764
spec 5741 668 5742
spec 5736 798 5743
= 2684 1
+ 1036 765
= 1 5746
refl 5730
law 5748
subst 5747 5730 1036 1764 5749
subst 5745 1036 5730 5750 1764
mp 5731 5744 5751
subst 5729 112 668 5752 1764
mp 4262 5715 5753
refl 127
law 5755
subst 5649 127 1 5754 5756
subst 5648 1 127 5757 1764
subst 5596 5 240 5646 5758
subst 5483 17 661 5594 5759
intro 5760
mp 1148 1764 1764
intro 5762
intro 5763
mp 1150 1764 5764
intro 5765
dne 5766
mp 1148 5761 5767
intro 5768
mp 1146 1764 1764
intro 5770
intro 5771
mp 1150 1764 5772
intro 5773
dne 5774
mp 1146 5769 5775
intro 5776
mp 1151 1764 1764
intro 5778
intro 5779
mp 1153 1764 5780
intro 5781
dne 5782
mp 1151 5777 5783
intro 5784
mp 1112 1764 1764
intro 5786
intro 5787
mp 1153 1764 5788
intro 5789
dne 5790
mp 1112 5785 5791
intro 5792
mp 1154 1764 1764
intro 5794
intro 5795
mp 1156 1764 5796
intro 5797
dne 5798
mp 1154 5793 5799
intro 5800
mp 1075 1764 1764
intro 5802
intro 5803
mp 1156 1764 5804
intro 5805
dne 5806
mp 1075 5801 5807
intro 5808
mp 1157 1764 1764
intro 5810
intro 5811
mp 1159 1764 5812
intro 5813
dne 5814
mp 1157 5809 5815
intro 5816
mp 1037 1764 1764
intro 5818
intro 5819
mp 1159 1764 5820
intro 5821
dne 5822
mp 1037 5817 5823
intro 5824
mp 1160 5825 1764
mp 5481 1764 5826
intro 5827
gen 5828
mp 1162 1764 5829
intro 5830
dne 5831
mp 5479 1764 5832
intro 5833
gen 5834
mp 1165 1764 5835
intro 5836
dne 5837
mp 5477 1764 5838
intro 5839
gen 5840
mp 1168 1764 5841
intro 5842
dne 5843
mp 5476 1764 5844
intro 5845
gen 5846
mp 1171 5475 5847
intro 5848
dne 5849
intro 5850
intro 5851
intro 5852
intro 5853
intro 5854
gen 5855
gen 5856
gen 5857
gen 5858
gen 5859
gen 5860
gen 5861
mp 1263 5465 5862
intro 5863
imp 2950 400
all 5865
all 5866
imp 5867 2970
imp 5868 89
imp 5869 89
imp 376 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5867 2994
imp 5879 89
imp 5880 89
imp 376 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 104
imp 5878 5890
all 5891
all 5892
imp 1020 5893
all 5894
imp 403 3027
imp 5896 89
imp 5897 89
imp 376 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 917 104
imp 5906 5907
all 5908
all 5909
ind 1020
spec 919 1 1764
mp 917 5912 1764
subst 2411 1 51 5913 2755
spec 919 5 1764
mp 5906 5915 1764
subst 2178 51 1 5914 5916
intro 5917
intro 5918
gen 5919
gen 5920
mp 5910 5911 5921
= 17 266
imp 5923 89
imp 1146 5924
imp 5925 89
imp 5926 89
all 5927
imp 3122 400
all 5929
all 5930
imp 5931 3142
imp 5932 89
imp 5933 89
imp 376 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
= 5 249
imp 5943 89
imp 4281 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5942 5949
spec 988 17 1764
spec 5950 5 5951
mp 5878 5952 1764
= 17 249
imp 5954 89
imp 4281 5955
imp 5956 89
imp 5957 89
all 5958
imp 5931 3288
imp 5960 89
imp 5961 89
imp 376 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 3303 400
all 5971
all 5972
imp 5973 3323
imp 5974 89
imp 5975 89
imp 376 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
* 241 1
= 5 5985
imp 5986 89
imp 4210 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5984 5992
spec 988 112 1764
spec 5993 5 5994
mp 5970 5995 1764
= 3588 1
mp 5954 1764 1764
intro 5998
intro 5999
mp 5956 1764 6000
intro 6001
dne 6002
subst 1867 17 249 6003 2000
= 3588 5985
imp 1221 3473
imp 6006 89
imp 6007 89
imp 376 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 4210 2178
imp 6016 6017
imp 4762 104
imp 1372 6019
all 6020
spec 6021 5 1764
spec 6018 1 6022
= 112 246
imp 6024 89
imp 4404 6025
mp 4404 1764 1764
intro 6027
intro 6028
mp 6026 1764 6029
intro 6030
dne 6031
mp 4404 6023 6032
mp 4281 1764 1764
intro 6034
intro 6035
mp 5956 1764 6036
intro 6037
dne 6038
mp 4281 6033 6039
refl 246
law 6041
subst 6005 5 1 6040 6042
subst 5997 249 17 6004 6043
mp 6024 1764 1764
intro 6045
intro 6046
mp 6026 1764 6047
intro 6048
dne 6049
subst 2701 246 17 6044 6050
mp 3425 1764 6051
intro 6052
gen 6053
mp 5959 5996 6054
intro 6055
dne 6056
mp 37 1764 6057
intro 6058
gen 6059
mp 5928 5953 6060
intro 6061
dne 6062
intro 6063
intro 6064
gen 6065
gen 6066
intro 6067
gen 6068
mp 5895 5922 6069
mp 1021 5864 6070
intro 6071
imp 944 429
all 6073
imp 991 6074
all 6075
imp 917 429
all 6077
ind 991
spec 420 0 1764
subst 429 51 1 5914 6080
intro 6081
gen 6082
mp 6078 6079 6083
= 5 266
imp 6085 89
imp 1146 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 5889 6091
spec 988 5 1764
spec 6092 1 6093
mp 944 6094 1764
subst 2004 5 979 1764 2408
= 416 261
imp 6097 89
all 6098
imp 6099 89
= 416 238
imp 6101 89
all 6102
imp 6103 89
= 416 246
imp 6105 89
all 6106
imp 6107 89
imp 429 6108
imp 6104 6109
spec 436 168 1764
spec 6110 1 6111
spec 420 17 1764
mp 6100 6112 6113
imp 1146 429
spec 6115 1 1764
mp 978 6116 1764
mp 429 6114 6117
subst 429 979 5 6096 6118
intro 6119
mp 980 1764 1764
intro 6121
intro 6122
mp 982 1764 6123
intro 6124
dne 6125
mp 980 6120 6126
intro 6127
mp 978 1764 1764
intro 6129
intro 6130
mp 982 1764 6131
intro 6132
dne 6133
mp 978 6128 6134
intro 6135
mp 983 6136 1764
mp 425 1764 6137
intro 6138
gen 6139
mp 985 6095 6140
intro 6141
dne 6142
intro 6143
gen 6144
intro 6145
gen 6146
mp 6076 6084 6147
mp 992 6072 6148
intro 6149
imp 5928 89
= 112 249
imp 6152 89
imp 4281 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
= 127 5985
imp 6159 89
imp 4210 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
spec 6163 1 1764
= 661 392
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 390 6171
imp 6172 89
imp 3640 6173
imp 1116 6174
all 6175
all 6176
imp 6177 3664
imp 6178 89
imp 6179 89
imp 3633 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
spec 4279 17 1764
= 383 3690
imp 6187 89
all 6188
imp 6189 89
+ 3695 381
= 240 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6190 6196
imp 6197 89
imp 822 6198
imp 948 6199
all 6200
all 6201
imp 6202 3603
imp 6203 89
imp 6204 89
imp 3688 6205
imp 6206 89
spec 6183 5 1764
+ 2650 1
= 6209 3734
imp 6210 89
all 6211
imp 6212 89
+ 3739 2649
= 661 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6213 6219
imp 6220 89
imp 3731 6221
imp 3718 6222
= 383 3751
imp 6224 89
all 6225
imp 6226 89
+ 3756 381
= 668 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6227 6233
imp 6234 89
imp 677 6235
imp 3303 6236
all 6237
spec 6238 5 1764
spec 6223 1 6239
mp 2950 6240 3806
mp 822 6241 1764
intro 6242
intro 6243
gen 6244
gen 6245
mp 6202 1764 6246
mp 3602 6247 1764
intro 6248
mp 6204 3714 6249
intro 6250
mp 6207 6208 6251
intro 6252
mp 6185 6186 6253
intro 6254
mp 4281 1764 6255
+ 953 1
= 6257 3824
imp 6258 89
all 6259
imp 6260 89
+ 3829 952
= 112 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
spec 3878 249 3947
mp 3849 6270 1764
+ 1121 1
= 6272 3851
imp 6273 89
all 6274
imp 6275 89
+ 3856 1120
= 127 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6276 6282
imp 6283 89
imp 3973 6284
imp 3958 6285
imp 2950 6199
all 6287
spec 6288 127 1764
spec 6286 1 6289
mp 3953 6290 3992
mp 3602 6291 1764
mp 6269 6271 6292
mp 6152 6256 6293
intro 6294
mp 6155 6166 6295
intro 6296
mp 6165 1764 6297
intro 6298
gen 6299
mp 3604 3618 6300
intro 6301
dne 6302
intro 6303
mp 934 1764 4009
intro 6305
dne 6306
mp 932 6304 6307
intro 6308
mp 855 1764 1764
intro 6310
intro 6311
mp 934 1764 6312
intro 6313
dne 6314
mp 855 6309 6315
intro 6316
mp 935 1764 1764
intro 6318
intro 6319
mp 937 1764 6320
intro 6321
dne 6322
mp 935 6317 6323
intro 6324
mp 937 1764 4033
intro 6326
dne 6327
mp 376 6325 6328
intro 6329
mp 938 6330 1764
mp 6158 1764 6331
intro 6332
gen 6333
mp 940 1764 6334
intro 6335
dne 6336
mp 6151 1764 6337
intro 6338
gen 6339
mp 943 1764 6340
intro 6341
dne 6342
intro 6343
gen 6344
gen 6345
mp 989 6150 6346
intro 6347
mp 907 1764 4145
intro 6349
dne 6350
mp 905 4142 6351
intro 6352
mp 403 1764 1764
intro 6354
intro 6355
mp 907 1764 6356
intro 6357
dne 6358
mp 403 6353 6359
intro 6360
mp 908 1764 1764
intro 6362
intro 6363
mp 910 1764 6364
intro 6365
dne 6366
mp 908 6361 6367
intro 6368
mp 910 1764 4033
intro 6370
dne 6371
mp 376 6369 6372
intro 6373
mp 911 6374 1764
mp 4059 1764 6375
intro 6376
gen 6377
mp 913 1764 6378
intro 6379
dne 6380
mp 4058 1764 6381
intro 6382
gen 6383
mp 916 1764 6384
intro 6385
dne 6386
intro 6387
gen 6388
mp 920 6348 6389
intro 6390
imp 944 89
all 6392
imp 6393 89
imp 892 6394
all 6395
imp 917 89
all 6397
imp 6398 89
ind 892
spec 6397 51 1764
mp 415 6401 1764
intro 6402
mp 6399 6400 6403
imp 5889 89
all 6405
imp 6406 89
spec 6405 58 1764
* 241 112
s 6409
+ 6410 1
= 6411 2956
imp 6412 89
all 6413
imp 6414 89
+ 2961 6409
= 17 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6415 6421
imp 6422 89
imp 6423 89
imp 5867 6424
imp 6425 89
imp 6426 89
imp 376 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 978 6435
spec 888 5 1764
spec 6436 1 6437
mp 847 6438 1764
mp 886 6408 6439
intro 6440
mp 6407 1764 6441
intro 6442
gen 6443
mp 891 1764 6444
intro 6445
dne 6446
intro 6447
gen 6448
mp 6396 6404 6449
mp 893 6391 6450
intro 6451
* 241 127
s 6453
+ 6454 1
= 6455 2956
imp 6456 89
all 6457
imp 6458 89
+ 2961 6453
= 17 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6459 6465
imp 6466 89
imp 6467 89
imp 5867 6468
imp 6469 89
imp 6470 89
imp 376 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
* 848 240
s 6480
+ 6481 1
= 6482 3128
imp 6483 89
all 6484
imp 6485 89
+ 3133 6480
= 17 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6486 6492
imp 6493 89
imp 6494 89
imp 5931 6495
imp 6496 89
imp 6497 89
imp 376 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
= 7 545
imp 6507 89
all 6508
imp 6509 89
* 1 545
+ 6511 5
= 661 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6510 6517
imp 6518 89
imp 6519 307
imp 3122 6520
all 6521
all 6522
imp 6523 89
imp 6494 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 677 307
imp 3303 6532
all 6533
all 6534
imp 6535 89
imp 3322 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
* 261 17
= 798 767
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 764 6550
imp 6551 89
imp 6552 307
imp 758 6553
all 6554
all 6555
imp 6556 89
imp 754 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
all 6565
all 6566
spec 790 5 1764
spec 6567 1 6568
spec 788 261 6569
spec 6544 6545 6570
* 1022 661
s 6572
+ 6573 1
= 6574 3309
imp 6575 89
all 6576
imp 6577 89
+ 3314 6572
= 17 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6578 6584
imp 6585 89
imp 6586 89
imp 5973 6587
imp 6588 89
imp 6589 89
imp 376 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
= 169 1321
imp 6599 89
all 6600
imp 6601 89
imp 6602 400
all 6603
all 6604
* 1222 668
s 6606
+ 6607 1
s 1222
* 6609 5
s 6610
= 6608 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 6606
= 17 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
imp 6624 89
imp 6605 6625
imp 6626 89
imp 6627 89
imp 376 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
= 112 369
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 367 6641
imp 6642 89
= 240 392
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 390 6648
imp 6649 89
imp 3611 6650
imp 3303 6651
all 6652
all 6653
= 112 6579
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6578 6659
imp 6660 89
imp 6661 89
imp 6654 6662
imp 6663 89
imp 6664 89
imp 6643 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
spec 6634 5 1764
spec 6668 1 1764
= 361 4087
imp 6673 89
all 6674
imp 6675 89
+ 4092 51
= 127 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6676 6682
imp 6683 89
= 416 848
imp 6685 89
all 6686
imp 6687 89
= 416 1022
imp 6689 89
all 6690
imp 6691 89
* 51 127
s 6693
= 7 6694
imp 6695 89
all 6696
imp 6697 89
* 1 6694
+ 6699 5
= 240 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6698 6705
imp 6706 89
imp 6707 4083
imp 6692 6708
spec 6522 0 1764
spec 6709 51 6710
spec 420 240 1764
mp 6688 6711 6712
mp 6684 6713 1764
mp 376 1764 6714
= 5 668
imp 6716 89
* 384 240
s 6718
= 383 6719
imp 6720 89
all 6721
imp 6722 89
* 1 6719
+ 6724 381
= 661 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6723 6730
imp 6731 89
+ 384 1
= 6733 1222
imp 6734 89
all 6735
imp 6736 89
+ 3732 1
= 6738 1187
imp 6739 89
all 6740
imp 6741 89
* 3732 661
s 6743
= 7 6744
imp 6745 89
all 6746
imp 6747 89
* 1 6744
+ 6749 5
= 668 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6748 6755
imp 6756 89
* 3732 127
s 6758
= 7 6759
imp 6760 89
all 6761
imp 6762 89
* 1 6759
+ 6764 5
= 240 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6763 6770
imp 6771 89
imp 6757 6772
imp 6742 6773
imp 774 6519
imp 6602 6775
all 6776
spec 6777 6 1764
spec 6774 58 6778
= 6738 6
imp 6780 89
all 6781
imp 6782 89
imp 3787 6783
spec 175 6 1764
spec 6784 668 6785
mp 1116 6786 1764
mp 6737 6779 6787
= 740 798
imp 6789 89
all 6790
imp 6791 89
* 261 661
s 6793
= 7 6794
imp 6795 89
all 6796
imp 6797 89
* 1 6794
+ 6799 5
= 668 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6798 6805
imp 6806 89
= 6209 6744
imp 6808 89
all 6809
imp 6810 89
+ 6749 2649
= 668 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6811 6817
imp 6818 89
imp 6807 6819
imp 6792 6820
* 384 668
s 6822
= 383 6823
imp 6824 89
all 6825
imp 6826 89
* 1 6823
+ 6828 381
= 765 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6827 6834
imp 6835 89
imp 774 6836
imp 1218 6837
all 6838
spec 6839 5 1764
spec 6821 1 6840
mp 1116 6841 1764
all 6777
= 169 1880
imp 6844 89
all 6845
imp 6846 89
imp 6847 808
all 6848
all 6849
= 740 1187
imp 6851 89
all 6852
imp 6853 89
imp 348 6807
imp 6854 6855
imp 6850 6856
= 169 1085
imp 6858 89
all 6859
imp 6860 89
* 168 798
s 6862
= 7 6863
imp 6864 89
all 6865
imp 6866 89
* 1 6863
+ 6868 5
= 1036 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 6867 6874
imp 6875 89
imp 6876 774
imp 6861 6877
all 6878
all 6879
imp 6519 774
imp 6602 6881
imp 6880 6882
all 6883
* 168 1036
s 6885
= 7 6886
imp 6887 89
all 6888
imp 6889 89
* 1 6886
+ 6891 5
= 1179 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6890 6897
imp 6898 89
imp 6899 807
imp 660 6900
all 6901
all 6902
imp 677 807
imp 815 6904
imp 6903 6905
all 6906
all 6907
* 168 1179
s 6909
= 7 6910
imp 6911 89
all 6912
imp 6913 89
* 1 6910
+ 6915 5
= 1084 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6914 6921
imp 6922 89
= 1036 670
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 667 6928
imp 6929 89
imp 6923 6930
imp 660 6931
all 6932
all 6933
= 765 718
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 716 6939
imp 6940 89
imp 6941 6876
imp 815 6942
imp 6934 6943
all 6944
all 6945
all 6946
* 168 1084
s 6948
= 7 6949
imp 6950 89
all 6951
imp 6952 89
* 1 6949
+ 6954 5
= 1047 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6953 6960
imp 6961 89
imp 6962 677
imp 660 6963
all 6964
all 6965
imp 822 6899
imp 815 6967
imp 6966 6968
all 6969
all 6970
all 6971
all 6972
= 1076 800
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 797 6978
imp 6979 89
imp 6980 677
imp 660 6981
all 6982
all 6983
= 1084 670
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 667 6989
imp 6990 89
imp 822 6991
imp 815 6992
imp 6984 6993
all 6994
all 6995
all 6996
all 6997
all 6998
spec 831 240 1764
spec 6999 127 7000
spec 6973 112 7001
spec 6947 17 7002
spec 6908 1022 7003
spec 6884 5 7004
spec 6857 1 7005
mp 6843 7006 1764
mp 3122 7007 1764
mp 307 7008 1764
mp 6519 6842 7009
mp 6732 6788 7010
intro 7011
= 25 765
imp 7013 89
all 7014
imp 7015 89
imp 2178 89
imp 7017 3787
imp 121 7018
spec 210 5 1764
spec 7019 668 7020
= 740 6
imp 7022 89
all 7023
imp 7024 89
imp 7025 121
spec 452 5 1764
spec 7026 668 7027
mp 3122 7028 1764
mp 7016 7021 7029
mp 6717 7030 1764
mp 1116 7012 7031
mp 399 1764 7032
intro 7033
* 6 17
s 7035
+ 7036 1
s 6
* 7038 127
s 7039
= 7037 7040
imp 7041 89
all 7042
imp 7043 89
* 1 7040
+ 7045 7035
= 240 7046
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 7044 7051
imp 7052 89
subst 2004 5 668 1764 2408
+ 1189 1
s 1187
* 7056 127
s 7057
= 7055 7058
imp 7059 89
all 7060
imp 7061 89
* 1 7058
+ 7063 1188
= 240 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7062 7069
imp 7070 89
* 1222 112
s 7072
= 7 7073
imp 7074 89
all 7075
imp 7076 89
* 1 7073
+ 7078 5
= 127 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7077 7084
imp 7085 89
= 1023 7073
imp 7087 89
all 7088
imp 7089 89
+ 7078 668
= 127 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
* 1187 127
s 7099
= 2419 7100
imp 7101 89
all 7102
imp 7103 89
* 1 7100
+ 7105 765
= 240 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7104 7111
imp 7112 89
= 7 7100
imp 7114 89
all 7115
imp 7116 89
+ 7105 5
= 240 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7117 7123
imp 7124 89
imp 7125 5557
imp 7113 7126
* 1321 240
s 7128
= 169 7129
imp 7130 89
all 7131
imp 7132 89
* 1 7129
+ 7134 17
= 661 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7133 7140
imp 7141 89
= 7 7129
imp 7143 89
all 7144
imp 7145 89
+ 7134 5
= 661 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7146 7152
imp 7153 89
imp 7154 104
imp 7142 7155
all 7156
= 169 6794
imp 7158 89
all 7159
imp 7160 89
+ 6799 17
= 668 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
imp 6807 104
imp 7169 7170
all 7171
all 7172
= 765 329
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 327 7178
imp 7179 89
= 765 341
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 340 7185
imp 7186 89
imp 7187 104
imp 7180 7188
all 7189
all 7190
all 7191
spec 354 112 1764
spec 7192 17 7193
spec 7173 668 7194
spec 7157 661 7195
spec 7127 1 7196
* 1222 240
s 7198
= 1023 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 668
= 661 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
= 2419 1222
imp 7213 89
all 7214
imp 7215 89
= 4434 1187
imp 7217 89
all 7218
imp 7219 89
* 1187 661
s 7221
= 7 7222
imp 7223 89
all 7224
imp 7225 89
* 1 7222
+ 7227 5
= 668 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7226 7233
imp 7234 89
imp 7235 7125
imp 7220 7236
spec 6777 668 1764
spec 7237 661 7238
spec 92 1022 1764
mp 7216 7239 7240
mp 7212 7241 1764
mp 7098 7197 7242
= 169 589
imp 7244 89
all 7245
imp 7246 89
* 1 589
+ 7248 17
= 240 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7247 7254
imp 7255 89
subst 7256 5 668 1764 1764
mp 7086 7243 7257
subst 7071 661 1 7258 1764
subst 7053 668 5 7054 7259
mp 399 1764 7260
intro 7261
mp 6717 7034 7262
intro 7263
dne 7264
intro 7265
intro 7266
gen 7267
gen 7268
mp 5931 1764 7269
mp 6494 7270 1764
intro 7271
mp 6497 6715 7272
intro 7273
mp 6500 6672 7274
intro 7275
mp 6670 6671 7276
intro 7277
intro 7278
mp 6523 1764 1764
intro 7280
intro 7281
mp 6525 1764 7282
intro 7283
dne 7284
mp 6523 7279 7285
intro 7286
mp 6494 1764 1764
intro 7288
intro 7289
mp 6525 1764 7290
intro 7291
dne 7292
mp 6494 7287 7293
intro 7294
mp 6526 7295 1764
mp 6636 1764 7296
intro 7297
gen 7298
mp 6528 1764 7299
intro 7300
dne 7301
mp 6598 1764 7302
intro 7303
gen 7304
mp 6531 6571 7305
intro 7306
dne 7307
intro 7308
mp 754 1764 1764
intro 7310
intro 7311
mp 837 1764 7312
intro 7313
dne 7314
mp 754 7309 7315
intro 7316
mp 835 1764 1764
intro 7318
intro 7319
mp 837 1764 7320
intro 7321
dne 7322
mp 835 7317 7323
intro 7324
mp 838 1764 1764
intro 7326
intro 7327
mp 840 1764 7328
intro 7329
dne 7330
mp 838 7325 7331
intro 7332
mp 840 1764 4033
intro 7334
dne 7335
mp 376 7333 7336
intro 7337
mp 841 7338 1764
mp 6506 1764 7339
intro 7340
gen 7341
mp 843 1764 7342
intro 7343
dne 7344
mp 6479 1764 7345
intro 7346
gen 7347
mp 846 1764 7348
intro 7349
dne 7350
intro 7351
gen 7352
gen 7353
mp 889 6452 7354
intro 7355
* 261 668
s 7357
= 7 7358
imp 7359 89
all 7360
imp 7361 89
* 1 7358
+ 7363 5
= 765 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 7362 7369
imp 7370 89
imp 7371 89
all 7372
imp 807 89
all 7374
imp 7375 89
= 1036 300
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 298 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
all 7386
spec 504 661 1764
spec 7387 240 7388
spec 7376 5 7389
= 169 7358
imp 7391 89
all 7392
imp 7393 89
+ 7363 17
= 765 7395
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
imp 7394 7400
imp 7401 89
* 238 765
s 7403
= 7 7404
imp 7405 89
all 7406
imp 7407 89
* 1 7404
+ 7409 5
= 798 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7408 7415
imp 7416 89
* 238 661
s 7418
= 169 7419
imp 7420 89
all 7421
imp 7422 89
* 1 7419
+ 7424 17
= 668 7425
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 7423 7430
imp 7431 89
= 7 7419
imp 7433 89
all 7434
imp 7435 89
+ 7424 5
= 668 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 7436 7442
imp 7443 89
imp 7444 104
imp 7432 7445
* 241 668
s 7447
= 169 7448
imp 7449 89
all 7450
imp 7451 89
* 1 7448
+ 7453 17
= 765 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7452 7459
imp 7460 89
= 7 7448
imp 7462 89
all 7463
imp 7464 89
+ 7453 5
= 765 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7465 7471
imp 7472 89
imp 7473 104
imp 7461 7474
all 7475
* 261 765
s 7477
= 169 7478
imp 7479 89
all 7480
imp 7481 89
* 1 7478
+ 7483 17
= 798 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 7482 7489
imp 7490 89
= 7 7478
imp 7492 89
all 7493
imp 7494 89
+ 7483 5
= 798 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7495 7501
imp 7502 89
imp 7503 104
imp 7491 7504
all 7505
all 7506
= 1036 329
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 327 7512
imp 7513 89
= 1036 341
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 340 7519
imp 7520 89
imp 7521 104
imp 7514 7522
all 7523
all 7524
all 7525
spec 354 240 1764
spec 7526 127 7527
spec 7507 17 7528
spec 7476 1 7529
spec 7446 5 7530
= 740 127
imp 7532 89
all 7533
imp 7534 89
= 239 240
imp 7536 89
all 7537
imp 7538 89
imp 7417 7444
imp 7539 7540
imp 758 6877
all 7542
spec 7543 17 1764
spec 7541 1 7544
mp 7535 7545 1764
mp 7371 7546 1764
mp 3731 7531 7547
mp 3920 7548 1764
subst 7417 1 5 7549 1764
mp 7402 1764 7550
intro 7551
gen 7552
mp 7373 7390 7553
intro 7554
dne 7555
intro 7556
intro 7557
intro 7558
gen 7559
gen 7560
gen 7561
gen 7562
gen 7563
gen 7564
gen 7565
mp 832 7356 7566
intro 7567
imp 532 468
imp 429 7569
all 7570
+ 240 17
+ 7572 1
= 7573 5
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7571 7578
imp 7579 89
imp 7580 89
imp 429 7581
imp 7582 89
imp 7583 89
all 7584
+ 1312 1
= 7586 5
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 471 7591
imp 7592 89
imp 7593 89
imp 429 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
spec 481 113 1764
spec 7599 5 7600
imp 807 307
imp 948 7602
all 7603
all 7604
imp 7605 89
imp 1004 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 774 725
imp 758 7615
all 7616
all 7617
imp 7618 89
all 7619
imp 2898 468
imp 429 7621
all 7622
= 1030 5
imp 7624 89
all 7625
imp 7626 89
imp 807 725
imp 948 7628
all 7629
all 7630
imp 7631 89
all 7632
imp 7633 89
imp 7627 7634
imp 7623 7635
imp 429 7636
= 3770 5
imp 7638 89
all 7639
imp 7640 89
imp 6876 725
imp 660 7642
all 7643
all 7644
imp 7645 89
all 7646
imp 7647 89
imp 7641 7648
imp 471 7649
imp 429 7650
all 7651
= 1179 670
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 667 7657
imp 7658 89
imp 7659 725
imp 660 7660
all 7661
all 7662
imp 7663 89
all 7664
imp 7665 89
imp 3783 7666
imp 471 7667
imp 429 7668
all 7669
all 7670
spec 738 127 1764
spec 7671 112 7672
spec 7652 17 7673
spec 7637 1 7674
mp 429 7675 1764
mp 7571 7676 1764
= 2889 7572
imp 7678 89
all 7679
imp 7680 89
= 1030 1312
imp 7682 89
all 7683
imp 7684 89
imp 7590 7627
imp 7685 7686
= 3770 17
imp 7688 89
all 7689
imp 7690 89
imp 108 7641
imp 7691 7692
all 7693
+ 127 5
spec 125 127 1764
spec 7694 7695 7696
spec 7687 1 7697
= 7695 7695
spec 7679 5 1764
refl 7695
law 7701
mp 7699 7700 7702
intro 7703
mp 7681 7698 7704
mp 7577 7705 1764
mp 2893 7677 7706
= 1046 1121
imp 7708 89
all 7709
imp 7710 89
+ 1126 240
= 17 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7711 7717
imp 7718 89
imp 6876 307
imp 1116 7720
all 7721
all 7722
imp 7723 89
imp 7719 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
= 239 6410
imp 7733 89
all 7734
imp 7735 89
* 1 6410
+ 7737 127
= 5 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7736 7743
imp 7744 89
= 127 6512
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 6510 7750
imp 7751 89
= 112 6512
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 6510 7757
imp 7758 89
imp 7752 7759
imp 948 7760
all 7761
all 7762
imp 7763 89
imp 7745 7764
imp 7765 89
imp 7766 89
all 7767
imp 2898 580
imp 429 7769
all 7770
= 8 661
imp 7772 89
all 7773
imp 7774 89
imp 7775 646
imp 429 7776
all 7777
* 848 127
s 7779
= 169 7780
imp 7781 89
all 7782
imp 7783 89
* 1 7780
+ 7785 17
= 5 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7784 7791
imp 7792 89
= 240 670
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 667 7798
imp 7799 89
imp 7800 684
imp 1116 7801
all 7802
all 7803
imp 7804 89
imp 7793 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 464 7810
imp 7778 7811
imp 642 7812
imp 464 536
imp 429 7814
all 7815
= 5 3913
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 3912 7821
imp 7822 89
= 661 767
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 764 7828
imp 7829 89
= 112 767
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 764 7835
imp 7836 89
imp 7830 7837
imp 660 7838
all 7839
all 7840
imp 7841 89
imp 7823 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 532 7847
imp 7816 7848
imp 528 7849
all 7850
spec 700 1 1764
spec 699 5 7852
spec 7851 112 7853
spec 7813 17 7854
mp 425 7855 1764
mp 7771 7856 1764
= 7586 17
imp 7858 89
all 7859
imp 7860 89
= 113 1312
imp 7862 89
all 7863
imp 7864 89
= 128 4432
imp 7866 89
all 7867
imp 7868 89
+ 4432 1
= 7870 5
imp 7871 89
all 7872
imp 7873 89
imp 7874 710
imp 7869 7875
= 2889 17
imp 7877 89
all 7878
imp 7879 89
imp 108 2893
imp 7880 7881
all 7882
spec 125 17 1764
spec 7883 7572 7884
spec 7876 5 7885
+ 17 240
= 7887 7572
spec 7863 240 1764
= 113 2872
spec 15 17 1764
spec 7890 240 7891
mp 7888 7889 7892
intro 7893
mp 7865 7886 7894
mp 7861 7895 1764
mp 117 7857 7896
= 3954 3178
imp 7898 89
all 7899
imp 7900 89
+ 3183 661
= 17 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7901 7907
imp 7908 89
imp 6899 307
imp 3157 7910
all 7911
all 7912
imp 7913 89
imp 7909 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
spec 7920 1 1764
imp 807 7759
imp 948 7924
all 7925
all 7926
imp 7927 89
imp 7745 7928
imp 7929 89
spec 7727 17 1764
mp 7745 1764 1764
= 240 6800
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 6798 7937
imp 7938 89
= 127 6800
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 6798 7944
imp 7945 89
imp 7939 7946
imp 3778 7947
= 240 767
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 764 7953
imp 7954 89
imp 7830 7955
imp 3157 7956
all 7957
spec 7958 5 1764
spec 7948 1 7959
mp 948 7960 1764
* 261 798
s 7962
= 7 7963
imp 7964 89
all 7965
imp 7966 89
* 1 7963
+ 7968 5
= 1036 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7967 7974
imp 7975 89
imp 7976 7939
imp 3778 7977
imp 6899 7830
imp 3157 7979
all 7980
spec 7981 5 1764
spec 7978 1 7982
mp 948 7983 1764
mp 807 7984 1764
mp 7752 7961 7985
intro 7986
intro 7987
gen 7988
gen 7989
mp 7927 7932 7990
intro 7991
mp 7930 7931 7992
intro 7993
mp 7729 7923 7994
intro 7995
intro 7996
mp 7763 1764 1764
intro 7998
intro 7999
mp 7765 1764 8000
intro 8001
dne 8002
mp 7763 7997 8003
intro 8004
intro 7932
intro 8006
mp 7765 1764 8007
intro 8008
dne 8009
mp 7745 8005 8010
intro 8011
mp 7766 8012 1764
mp 7922 1764 8013
intro 8014
gen 8015
mp 7768 7897 8016
intro 8017
dne 8018
mp 7732 1764 8019
intro 8020
gen 8021
mp 7620 7707 8022
intro 8023
dne 8024
intro 8025
mp 7577 1764 1764
intro 8027
intro 8028
mp 7579 1764 8029
intro 8030
dne 8031
mp 7577 8026 8032
intro 8033
mp 7571 1764 1764
intro 8035
intro 8036
mp 7579 1764 8037
intro 8038
dne 8039
mp 7571 8034 8040
intro 8041
mp 7580 1764 1764
intro 8043
intro 8044
mp 7582 1764 8045
intro 8046
dne 8047
mp 7580 8042 8048
intro 8049
mp 429 1764 1764
intro 8051
intro 8052
mp 7582 1764 8053
intro 8054
dne 8055
mp 429 8050 8056
intro 8057
mp 7583 8058 1764
mp 7614 1764 8059
intro 8060
gen 8061
mp 7585 7601 8062
intro 8063
dne 8064
gen 8065
gen 8066
gen 8067
gen 8068
mp 791 7568 8069
intro 8070
= 169 127
imp 8072 89
all 8073
imp 8074 89
imp 774 7759
imp 8075 8076
all 8077
all 8078
imp 8079 89
all 8080
imp 8081 89
imp 464 8082
all 8083
= 25 17
imp 8085 89
all 8086
imp 8087 89
spec 8083 5 1764
spec 92 5 1764
mp 8088 8089 8090
intro 8091
= 169 238
imp 8093 89
all 8094
imp 8095 89
imp 8096 8076
all 8097
all 8098
imp 8099 89
all 8100
imp 8101 89
imp 587 8102
imp 8083 8103
all 8104
= 2 17
imp 8106 89
all 8107
imp 8108 89
imp 380 726
all 8110
all 8111
imp 8112 89
all 8113
imp 8114 89
imp 8109 8115
ind 8083
= 0 300
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 298 8122
imp 8123 89
imp 6519 8124
imp 380 8125
all 8126
all 8127
spec 8113 0 1764
= 169 17
imp 8130 89
all 8131
imp 8132 89
spec 181 5 1764
= 740 0
imp 8135 89
all 8136
imp 8137 89
imp 97 3787
imp 8138 8139
spec 3800 0 3801
spec 8140 5 8141
mp 380 8142 1764
spec 97 5 1764
mp 8109 8143 8144
mp 8133 8134 8145
intro 8146
dne 8147
intro 8148
intro 8149
gen 8150
gen 8151
mp 8128 8129 8152
intro 8153
intro 8154
mp 8116 8117 8155
mp 464 1764 1764
= 169 241
imp 8158 89
all 8159
imp 8160 89
imp 807 684
imp 8161 8162
all 8163
all 8164
imp 8165 89
all 8166
imp 8167 89
imp 6807 89
all 8169
imp 774 89
all 8171
imp 8172 89
= 798 300
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
imp 298 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
all 8183
spec 504 240 1764
spec 8184 127 8185
spec 8173 5 8186
imp 6876 7837
imp 852 8188
all 8189
all 8190
imp 8191 89
all 8192
imp 8193 89
* 238 240
s 8195
= 169 8196
imp 8197 89
all 8198
imp 8199 89
* 1 8196
+ 8201 17
= 5 8202
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8200 8207
imp 8208 89
imp 7955 7837
imp 758 8210
all 8211
all 8212
imp 8213 89
imp 8209 8214
imp 8215 89
imp 8216 89
all 8217
= 416 240
imp 8219 89
all 8220
imp 8221 89
= 59 661
imp 8223 89
all 8224
imp 8225 89
imp 2898 8226
imp 429 8227
all 8228
* 241 661
s 8230
= 169 8231
imp 8232 89
all 8233
imp 8234 89
* 1 8231
+ 8236 17
= 5 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8235 8242
imp 8243 89
= 661 800
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 797 8249
imp 8250 89
= 112 800
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
imp 797 8256
imp 8257 89
imp 8251 8258
imp 948 8259
all 8260
all 8261
imp 8262 89
imp 8244 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 2898 8268
imp 8229 8269
imp 8222 8270
= 416 661
imp 8272 89
all 8273
imp 8274 89
= 59 668
imp 8276 89
all 8277
imp 8278 89
imp 464 8279
imp 429 8280
all 8281
= 5 7395
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 7394 8287
imp 8288 89
= 668 6869
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 6867 8294
imp 8295 89
= 112 6869
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 6867 8301
imp 8302 89
imp 8296 8303
imp 660 8304
all 8305
all 8306
imp 8307 89
imp 8289 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 7775 8313
imp 8282 8314
imp 8275 8315
all 8316
= 765 670
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 667 8322
imp 8323 89
imp 8324 684
imp 660 8325
all 8326
all 8327
imp 8328 89
imp 656 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 464 8334
imp 649 8335
imp 642 8336
all 8337
all 8338
spec 700 5 1764
spec 8339 112 8340
spec 8317 17 8341
spec 8271 1 8342
mp 528 8343 1764
= 8 668
imp 8345 89
all 8346
imp 8347 89
imp 8348 8226
imp 429 8349
spec 8350 1 1764
mp 429 8351 1764
= 128 661
imp 8353 89
all 8354
imp 8355 89
= 25 240
imp 8357 89
all 8358
imp 8359 89
imp 2893 108
imp 8360 8361
spec 125 1 1764
spec 124 112 8363
spec 8362 240 8364
mp 532 8365 1764
mp 8356 8366 1764
mp 7775 8352 8367
intro 8368
intro 8369
gen 8370
mp 539 8344 8371
= 3770 127
imp 8373 89
all 8374
imp 8375 89
imp 3783 108
imp 7016 8377
spec 124 661 8363
spec 8378 112 8379
* 238 668
s 8381
= 7 8382
imp 8383 89
all 8384
imp 8385 89
* 1 8382
+ 8387 5
= 765 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8386 8393
imp 8394 89
= 8 765
imp 8396 89
all 8397
imp 8398 89
imp 8395 8399
= 8 798
imp 8401 89
all 8402
imp 8403 89
imp 807 8404
all 8405
= 8 1036
imp 8407 89
all 8408
imp 8409 89
imp 7383 8410
all 8411
all 8412
spec 705 661 1764
spec 8413 240 8414
spec 8406 17 8415
spec 8400 1 8416
mp 6807 8417 1764
mp 8348 8380 8418
mp 8376 8419 1764
mp 532 8372 8420
imp 6899 8258
imp 2950 8422
all 8423
all 8424
imp 8425 89
all 8426
imp 8427 89
spec 8426 1 1764
= 5 240
imp 8430 89
= 740 668
imp 8432 89
all 8433
imp 8434 89
= 661 7496
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 7495 8440
imp 8441 89
= 127 7496
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
imp 7495 8447
imp 8448 89
imp 8442 8449
imp 8435 8450
= 240 6869
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 6867 8456
imp 8457 89
imp 8296 8458
imp 1116 8459
all 8460
spec 8461 5 1764
spec 8451 1 8462
mp 758 8463 1764
* 261 1036
s 8465
= 7 8466
imp 8467 89
all 8468
imp 8469 89
* 1 8466
+ 8471 5
= 1179 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8470 8477
imp 8478 89
imp 8479 8442
imp 8435 8480
imp 6923 8296
imp 1116 8482
all 8483
spec 8484 5 1764
spec 8481 1 8485
mp 758 8486 1764
mp 6876 8487 1764
mp 7955 8464 8488
intro 8489
spec 7019 240 7020
spec 7026 240 7027
mp 852 8492 1764
mp 5379 8491 8493
mp 8431 8494 1764
mp 758 8490 8495
mp 7837 1764 8496
intro 8497
* 6 765
s 8499
= 169 8500
imp 8501 89
all 8502
imp 8503 89
* 1 8500
+ 8505 17
= 127 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8504 8511
imp 8512 89
subst 2004 5 240 1764 2408
* 848 798
s 8515
= 7 8516
imp 8517 89
all 8518
imp 8519 89
* 1 8516
+ 8521 5
= 1036 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8520 8527
imp 8528 89
* 1022 765
s 8530
= 7 8531
imp 8532 89
all 8533
imp 8534 89
* 1 8531
+ 8536 5
= 127 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8535 8542
imp 8543 89
= 239 8516
imp 8545 89
all 8546
imp 8547 89
+ 8521 127
= 1036 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
* 1022 1036
s 8557
= 1046 8558
imp 8559 89
all 8560
imp 8561 89
* 1 8558
+ 8563 240
= 1179 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8562 8569
imp 8570 89
= 7 8558
imp 8572 89
all 8573
imp 8574 89
+ 8563 5
= 1179 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8575 8581
imp 8582 89
imp 8583 2701
imp 8571 8584
* 1222 1179
s 8586
= 169 8587
imp 8588 89
all 8589
imp 8590 89
* 1 8587
+ 8592 17
= 1084 8593
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 8591 8598
imp 8599 89
= 7 8587
imp 8601 89
all 8602
imp 8603 89
+ 8592 5
= 1084 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8604 8610
imp 8611 89
imp 8612 104
imp 8600 8613
all 8614
* 261 1084
s 8616
= 169 8617
imp 8618 89
all 8619
imp 8620 89
* 1 8617
+ 8622 17
= 1047 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8621 8628
imp 8629 89
= 7 8617
imp 8631 89
all 8632
imp 8633 89
+ 8622 5
= 1047 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8634 8640
imp 8641 89
imp 8642 104
imp 8630 8643
all 8644
all 8645
= 1076 329
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 327 8651
imp 8652 89
= 1076 341
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
imp 340 8658
imp 8659 89
imp 8660 104
imp 8653 8661
all 8662
all 8663
all 8664
spec 354 798 1764
spec 8665 765 8666
spec 8646 240 8667
spec 8615 112 8668
spec 8585 1 8669
mp 8556 8670 1764
mp 8529 8671 1764
subst 8544 112 1 8672 1764
intro 8673
* 6 1036
s 8675
= 169 8676
imp 8677 89
all 8678
imp 8679 89
* 1 8676
+ 8681 17
= 1179 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 8680 8687
imp 8688 89
subst 5597 240 5 8514 5645
subst 8689 5 240 8690 1764
mp 8529 8674 8691
subst 8513 240 5 8514 8692
mp 7837 1764 8693
intro 8694
mp 8431 8498 8695
intro 8696
dne 8697
intro 8698
intro 8699
gen 8700
gen 8701
mp 8191 8429 8702
intro 8703
intro 8704
mp 8213 1764 1764
intro 8706
intro 8707
mp 8215 1764 8708
intro 8709
dne 8710
mp 8213 8705 8711
intro 8712
mp 8209 1764 1764
intro 8714
intro 8715
mp 8215 1764 8716
intro 8717
dne 8718
mp 8209 8713 8719
intro 8720
mp 8216 8721 1764
mp 8428 1764 8722
intro 8723
gen 8724
mp 8218 8421 8725
intro 8726
dne 8727
mp 8194 1764 8728
intro 8729
gen 8730
mp 8170 8187 8731
intro 8732
dne 8733
mp 8168 1764 8734
intro 8735
gen 8736
mp 8081 8157 8737
intro 8738
dne 8739
intro 8740
= 25 168
imp 8742 89
all 8743
imp 8744 89
imp 186 108
imp 8745 8746
spec 124 193 8363
spec 8747 17 8748
spec 102 1 1764
mp 102 8749 8750
mp 587 8751 1764
mp 464 8741 8752
intro 8753
intro 8754
gen 8755
mp 8105 8156 8756
mp 8084 8092 8757
intro 8758
intro 8759
intro 8760
gen 8761
gen 8762
gen 8763
gen 8764
mp 739 8071 8765
intro 8766
mp 304 1764 1764
intro 8768
intro 8769
mp 306 1764 8770
intro 8771
dne 8772
+ 5 299
= 8774 127
spec 8358 299 1764
* 5 323
+ 17 8777
= 8778 1
subst 5649 127 300 1764 5756
= 25 42
spec 15 5 1764
spec 8781 299 8782
subst 8779 300 127 8780 8783
mp 8775 8776 8784
intro 8785
mp 8360 1764 8786
intro 8787
gen 8788
mp 303 8773 8789
intro 8790
dne 8791
intro 8792
gen 8793
gen 8794
gen 8795
gen 8796
mp 706 8767 8797
intro 8798
= 7 127
imp 8800 89
all 8801
imp 8802 89
* 6 240
s 8804
* 8805 1
* 8196 17
s 8807
= 8806 8808
imp 8809 89
all 8810
imp 8811 89
imp 8803 8812
all 8813
imp 8814 89
all 8815
imp 204 536
imp 429 8817
all 8818
* 6 661
s 8820
* 8821 1
* 6794 17
s 8823
= 8822 8824
imp 8825 89
all 8826
imp 8827 89
imp 587 8828
all 8829
imp 8830 89
all 8831
imp 8832 89
imp 8819 8833
imp 528 8834
spec 604 17 1764
spec 8835 5 8836
mp 642 8837 1764
mp 649 8838 1764
= 740 8196
imp 8840 89
all 8841
imp 8842 89
+ 8201 112
= 5 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8843 8849
imp 8850 89
imp 774 7837
imp 758 8852
all 8853
all 8854
imp 8855 89
imp 8851 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
* 323 5
s 8862
* 322 240
+ 8864 17
* 8863 8865
+ 240 8866
= 8867 329
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 327 8872
imp 8873 89
* 8231 112
s 8875
* 8230 668
+ 8877 127
* 8876 8878
+ 668 8879
= 8880 670
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
imp 667 8885
imp 8886 89
imp 677 8887
imp 660 8888
all 8889
all 8890
imp 8891 89
imp 8874 8892
imp 8893 89
s 308
* 293 127
+ 8896 5
* 8895 8897
+ 127 8898
spec 8859 8899 1764
= 25 322
imp 8901 89
all 8902
imp 8903 89
imp 121 7025
spec 175 5 1764
spec 8905 293 8906
= 128 322
imp 8908 89
all 8909
imp 8910 89
= 25 127
imp 8912 89
all 8913
imp 8914 89
= 113 240
imp 8916 89
all 8917
imp 8918 89
imp 2893 121
imp 8919 8920
= 128 17
imp 8922 89
all 8923
imp 8924 89
imp 108 710
imp 8925 8926
all 8927
spec 125 5 1764
spec 8928 112 8929
spec 8921 293 8930
mp 8915 8931 1764
+ 6693 1
= 8933 322
imp 8934 89
all 8935
imp 8936 89
= 128 6693
imp 8938 89
all 8939
imp 8940 89
* 51 240
= 2889 8942
imp 8943 89
all 8944
imp 8945 89
+ 8942 1
= 8947 5
imp 8948 89
all 8949
imp 8950 89
imp 8951 2893
imp 8946 8952
= 1030 17
imp 8954 89
all 8955
imp 8956 89
imp 108 7627
imp 8957 8958
all 8959
spec 125 112 1764
spec 8960 4086 8961
spec 8953 293 8962
= 112 4086
imp 2701 2893
spec 110 112 1764
spec 8965 4086 8966
= 1 6693
spec 56 112 1764
refl 4086
law 8970
subst 8968 4086 112 8969 8971
mp 8964 8967 8972
mp 8941 8963 8973
= 128 127
imp 8975 89
all 8976
imp 8977 89
= 8947 246
imp 8979 89
all 8980
imp 8981 89
imp 2893 8982
imp 6104 8983
= 416 241
imp 8985 89
all 8986
imp 8987 89
+ 3674 1
= 8989 952
imp 8990 89
all 8991
imp 8992 89
imp 108 8993
imp 8988 8994
all 8995
= 8989 148
imp 8997 89
all 8998
imp 8999 89
imp 108 9000
imp 642 9001
all 9002
all 9003
spec 157 51 1764
spec 9004 168 9005
spec 8996 112 9006
spec 8984 112 9007
mp 6100 9008 6113
spec 92 112 1764
mp 8978 9009 9010
mp 8937 8974 9011
mp 8911 8932 9012
mp 8904 8907 9013
mp 327 1764 9014
* 1 8897
+ 9016 127
* 9017 294
+ 9018 5
= 8899 9019
spec 8869 9017 1764
s 619
* 9022 8865
+ 240 9023
* 1 8865
+ 9025 240
* 9026 323
+ 9027 17
= 9024 9028
* 8196 1
s 9030
* 8195 661
+ 9032 5
* 9031 9033
+ 661 9034
* 1 9033
+ 9036 661
* 9037 8196
+ 9038 5
= 9035 9039
all 9040
* 8231 1
s 9042
* 8230 17
+ 9044 5
* 9043 9045
+ 17 9046
* 1 9045
+ 9048 17
* 9049 8231
+ 9050 5
= 9047 9051
all 9052
all 9053
spec 617 293 1764
spec 9054 127 9055
spec 9041 5 9056
spec 9029 1 9057
mp 9020 9021 9058
intro 9059
mp 8871 9015 9060
intro 9061
mp 8874 1764 9062
* 663 1
= 9064 8879
imp 9065 89
all 9066
imp 9067 89
* 7358 1
= 9069 5
imp 9070 89
all 9071
imp 9072 89
+ 765 5
= 9074 7395
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 7394 9079
imp 9080 89
imp 9073 9081
imp 7402 9082
+ 9032 112
* 8808 9084
= 169 7404
imp 9086 89
all 9087
imp 9088 89
+ 7409 17
= 798 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 9089 9095
imp 9096 89
* 7404 1
= 9098 5
imp 9099 89
all 9100
imp 9101 89
+ 798 5
= 9103 9090
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 9089 9108
imp 9109 89
imp 9102 9110
imp 9097 9111
all 9112
= 169 7963
imp 9114 89
all 9115
imp 9116 89
+ 7968 17
= 1036 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9117 9123
imp 9124 89
* 7963 1
= 9126 5
imp 9127 89
all 9128
imp 9129 89
+ 1036 5
= 9131 9118
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9117 9136
imp 9137 89
imp 9130 9138
imp 9125 9139
all 9140
all 9141
= 1179 329
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 327 9147
imp 9148 89
= 2704 329
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
imp 327 9154
imp 9155 89
imp 623 9156
imp 9149 9157
all 9158
all 9159
all 9160
spec 637 661 1764
spec 9161 240 9162
spec 9142 5 9163
spec 9113 1 9164
spec 9083 9085 9165
mp 677 9166 1764
= 9064 8876
imp 9168 89
all 9169
imp 9170 89
* 848 668
s 9172
* 9173 127
s 9174
= 9069 9175
imp 9176 89
all 9177
imp 9178 89
* 9175 5
= 9069 9180
imp 9181 89
all 9182
imp 9183 89
imp 9179 9184
= 9098 17
imp 9186 89
all 9187
imp 9188 89
= 9098 69
imp 9190 89
all 9191
imp 9192 89
imp 9189 9193
all 9194
spec 449 8805 1764
spec 9195 8808 9196
spec 9185 9084 9197
= 7 661
imp 9199 89
all 9200
imp 9201 89
* 6 668
s 9203
* 9204 1
= 9205 9175
imp 9206 89
all 9207
imp 9208 89
imp 9202 9209
spec 9210 5 1764
mp 660 9211 1764
mp 9171 9198 9212
mp 9068 9167 9213
intro 9214
intro 9215
gen 9216
gen 9217
mp 8891 9063 9218
intro 9219
mp 8894 8900 9220
intro 9221
mp 8861 1764 9222
intro 9223
gen 9224
mp 8816 8839 9225
intro 9226
dne 9227
intro 9228
intro 9229
intro 9230
gen 9231
gen 9232
gen 9233
gen 9234
mp 701 8799 9235
intro 9236
mp 327 1764 1764
intro 9238
intro 9239
mp 335 1764 9240
intro 9241
dne 9242
mp 327 1764 9243
mp 333 1764 1764
intro 9245
intro 9246
mp 335 1764 9247
intro 9248
dne 9249
+ 661 17
= 9251 8844
imp 9252 89
all 9253
imp 9254 89
= 9030 17
imp 9256 89
all 9257
+ 8236 127
= 5295 9259
imp 9260 89
all 9261
imp 9262 89
* 8 8196
+ 9264 112
= 9251 9265
spec 9261 8 1764
* 18 8231
+ 9268 127
= 2872 9269
* 5 8196
+ 9271 112
subst 5484 661 9272 1764 5593
* 17 8231
+ 9274 127
+ 9275 1
= 9276 9269
* 8231 5
= 1 9278
refl 9030
law 9280
subst 9279 9030 17 1764 9281
subst 1867 17 9030 9282 2000
+ 9275 9278
= 9284 1
* 127 240
* 1 9286
* 5 9286
+ 3426 112
+ 9288 9289
+ 5 9290
+ 3204 9291
+ 9287 9292
+ 1 9293
= 1 9269
= 9269 1
+ 9288 3426
+ 5 9297
+ 3204 9298
+ 9287 9299
+ 1 9300
+ 9301 112
* 5 1795
* 17 1795
+ 9304 3427
+ 17 9305
+ 1434 9306
+ 9303 9307
+ 5 9308
+ 9309 127
= 9310 1
+ 9300 112
+ 1 9312
+ 9308 127
+ 5 9314
= 9315 8
= 9314 1
+ 9299 112
+ 9287 9318
+ 9307 127
+ 9303 9320
+ 9303 1
= 9321 9322
= 9320 1
+ 9298 112
+ 3204 9325
+ 9306 127
+ 1434 9327
+ 1434 1
= 9328 9329
= 9327 1
+ 9297 112
+ 5 9332
+ 9305 127
+ 17 9334
= 9335 25
+ 9305 1
+ 3427 1
+ 9304 9338
= 9337 9339
* 112 1780
+ 9341 5
+ 9342 1
+ 9341 8
= 9343 9344
all 9345
spec 23 9288 1764
spec 9346 3426 9347
spec 9340 112 9348
refl 9333
law 9350
subst 9336 9332 9290 9349 9351
+ 9306 1
+ 17 9337
= 9353 9354
+ 112 8
= 159 9356
all 9357
spec 23 5 1764
spec 9358 9297 9359
spec 9355 112 9360
subst 9331 9333 9291 9352 9361
refl 9326
law 9363
subst 9330 9325 9291 9362 9364
+ 9307 1
+ 1434 9353
= 9366 9367
+ 5219 5
+ 9369 1
+ 5219 8
= 9370 9371
all 9372
spec 23 3204 1764
spec 9373 9298 9374
spec 9368 112 9375
subst 9324 9326 9292 9365 9376
refl 9319
law 9378
subst 9323 9318 9292 9377 9379
+ 9308 1
+ 9303 9366
= 9381 9382
* 17 1780
+ 9384 5
+ 9385 1
+ 9384 8
= 9386 9387
all 9388
spec 23 9287 1764
spec 9389 9299 9390
spec 9383 112 9391
subst 9317 9319 9293 9380 9392
refl 9313
law 9394
subst 9316 9312 9293 9393 9395
+ 9309 1
+ 5 9381
= 9397 9398
spec 23 1 1764
spec 22 9300 9400
spec 9399 112 9401
subst 9311 9313 9294 9396 9402
= 9269 5732
= 9268 1
+ 9286 240
+ 51 9406
* 13 9407
+ 5 17
+ 1795 661
+ 51 9410
* 9409 9411
= 9412 1
+ 9287 3204
+ 1 9414
+ 9415 9298
+ 9303 1434
+ 5 9417
+ 9418 9306
= 9419 1
+ 9414 9298
+ 1 9421
+ 9417 9306
+ 5 9423
= 9424 8
+ 9417 1
+ 9303 9329
= 9426 9427
spec 9389 3204 9390
spec 9428 9298 9429
refl 9422
law 9431
subst 9425 9421 9300 9430 9432
+ 9418 1
+ 5 9426
= 9434 9435
spec 22 9414 9400
spec 9436 9298 9437
subst 9420 9422 9301 9433 9438
* 1 9407
* 5 9407
+ 9440 9441
* 5 9411
* 17 9411
+ 9443 9444
= 9445 1
+ 9415 9441
+ 9418 9444
= 9448 9434
= 9444 1
* 5 51
* 5 9406
+ 9451 9452
* 17 51
* 17 9410
+ 9454 9455
= 9456 1
+ 5 9452
+ 17 9455
= 9459 25
+ 1795 1
* 17 9461
+ 9304 70
= 9462 9463
* 112 8
+ 148 438
= 9465 9466
all 9467
spec 74 5 1764
spec 9468 9286 9469
spec 9464 240 9470
refl 9458
law 9472
subst 9460 9452 9297 9471 9473
+ 1 9455
= 9456 9475
spec 53 5 1764
refl 9453
law 9478
subst 9476 9451 5 9477 9479
subst 9457 9458 9298 9474 9480
* 17 416
+ 9454 70
= 9482 9483
spec 9468 51 9469
spec 9484 9406 9485
subst 9450 9453 9298 9481 9486
refl 9447
law 9488
subst 9449 9441 9298 9487 9489
+ 1 9444
= 9445 9491
= 9443 1
* 1 9406
+ 52 9494
* 5 9410
+ 9451 9496
= 9497 1
+ 1 9494
+ 5 9496
= 9500 8
* 5 9461
+ 9303 59
= 9502 9503
spec 74 1 1764
spec 73 9286 9505
spec 9504 240 9506
refl 9499
law 9508
subst 9501 9494 9414 9507 9509
+ 1 9496
= 9497 9511
spec 53 1 1764
refl 9495
law 9514
subst 9512 52 1 9513 9515
subst 9498 9499 9415 9510 9516
* 5 416
+ 9451 59
= 9518 9519
spec 73 51 9505
spec 9520 9406 9521
subst 9493 9495 9415 9517 9522
refl 9442
law 9524
subst 9492 9440 9415 9523 9525
subst 9446 9447 9416 9490 9526
* 9409 1
+ 59 70
= 9528 9529
spec 80 1 1764
spec 79 5 9531
spec 9530 9407 9532
subst 9413 9442 9416 9527 9533
subst 9413 9416 9301 9439 9534
* 13 8196
* 9409 8231
= 9537 9528
= 8231 1
+ 9406 51
+ 9410 51
= 9541 1
+ 51 240
+ 9286 9543
+ 1795 416
+ 51 9461
= 9545 9546
+ 1780 8
+ 1780 1
+ 5 9549
= 9548 9550
all 9551
spec 34 9286 1764
spec 9552 51 9553
spec 9547 240 9554
+ 240 51
+ 9286 9556
+ 661 51
+ 1795 9558
= 9559 9461
+ 1 661
= 1030 9561
spec 15 240 1764
spec 9562 51 9563
refl 9557
law 9565
subst 9560 9556 9543 9564 9566
+ 9410 1
+ 1795 1030
= 9568 9569
+ 1780 5
+ 9571 1
= 9572 9548
all 9573
spec 23 9286 1764
spec 9574 240 9575
spec 9570 51 9576
subst 9542 9557 9544 9567 9577
subst 9542 9544 9407 9555 9578
s 9406
= 1 9541
+ 9406 0
s 9582
+ 9410 0
s 9584
= 9585 193
add0 9406
law 9587
refl 9583
law 9589
subst 9586 9582 9406 9588 9590
addS 9406 0
law 9592
subst 9542 9583 9580 9591 9593
refl 9540
law 9595
subst 9581 9540 9580 9594 9596
= 8231 193
= 8230 1
+ 51 127
* 9600 240
* 9543 661
= 9602 1
+ 240 9286
spec 9562 9286 9563
+ 8942 9286
* 51 661
+ 9607 1795
+ 1 1795
= 9608 9609
spec 56 240 1764
refl 9606
law 9612
subst 9610 8942 240 9611 9613
* 9543 1
* 240 1
+ 55 9616
= 9615 9617
+ 51 5
* 9619 1
+ 55 59
= 9620 9621
all 9622
spec 80 51 1764
spec 9623 127 9624
spec 9618 240 9625
subst 9603 9606 9604 9614 9626
subst 9603 9604 9406 9605 9627
= 8230 1855
= 241 1
+ 127 51
= 2889 5737
spec 15 127 1764
spec 9632 51 9633
= 1 9556
= 9556 1
+ 127 0
s 9637
+ 240 0
s 9639
= 9640 193
add0 127
law 9642
refl 9638
law 9644
subst 9641 9637 127 9643 9645
addS 127 0
law 9647
subst 9636 9638 238 9646 9648
refl 9631
law 9650
subst 9635 9631 238 9649 9651
subst 9630 9631 9600 9634 9652
refl 8195
law 9654
subst 9629 238 9600 9653 9655
subst 9599 9601 9406 9628 9656
refl 8196
law 9658
subst 9598 8195 9406 9657 9659
subst 9539 9580 9540 9597 9660
subst 9539 9540 9407 9579 9661
refl 9536
law 9663
subst 9538 8196 9407 9662 9664
= 9268 8236
spec 8781 1 8782
refl 9264
law 9668
subst 9666 8 13 9667 9669
subst 9405 9536 9408 9665 9670
subst 9405 9408 9301 9535 9671
refl 9265
law 9673
subst 9404 9264 9301 9672 9674
subst 9296 9302 9294 9403 9675
subst 9295 9265 9294 9676 9674
+ 9291 9415
+ 3427 127
+ 9304 9679
+ 17 9680
+ 9681 9418
= 9682 1
+ 3204 9290
+ 9287 9684
+ 1 9685
+ 5 9686
+ 1434 9680
+ 9303 9688
+ 5 9689
+ 17 9690
= 9691 1
+ 5 9685
+ 1 9693
+ 17 9689
+ 5 9695
= 9696 8
= 9695 1
+ 5 9684
+ 9287 9699
+ 17 9688
+ 9303 9701
= 9702 9322
+ 17 9329
+ 1434 25
= 9704 9705
+ 5 113
= 9356 9707
all 9708
spec 34 5 1764
spec 9709 3204 9710
spec 9706 9290 9711
refl 9700
law 9713
subst 9703 9699 9292 9712 9714
+ 17 9322
+ 9303 25
= 9716 9717
spec 9709 9287 9710
spec 9718 9684 9719
subst 9698 9700 9293 9715 9720
refl 9694
law 9722
subst 9697 9693 9293 9721 9723
spec 9709 1 9710
spec 32 9685 9725
subst 9692 9694 9294 9724 9726
+ 9290 9415
+ 5 9728
+ 9680 9418
+ 17 9730
= 9731 25
= 9730 1
+ 3204 9289
+ 9287 9734
+ 1 9735
+ 9288 9736
+ 1434 9679
+ 9303 9738
+ 5 9739
+ 9304 9740
= 9741 1
+ 9288 9735
+ 1 9743
+ 9304 9739
+ 5 9745
= 9746 8
= 9745 1
+ 9288 9734
+ 9287 9749
+ 9304 9738
+ 9303 9751
= 9752 9322
+ 9304 9329
+ 9304 1
+ 1434 9755
= 9754 9756
+ 9341 1
+ 5 9758
= 9344 9759
all 9760
spec 34 9288 1764
spec 9761 3204 9762
spec 9757 9289 9763
refl 9750
law 9765
subst 9753 9749 9684 9764 9766
+ 9304 9322
+ 9303 9755
= 9768 9769
spec 9761 9287 9762
spec 9770 9734 9771
subst 9748 9750 9685 9767 9772
refl 9744
law 9774
subst 9747 9743 9685 9773 9775
+ 9304 8
+ 5 9755
= 9777 9778
spec 9761 1 9762
spec 9779 9735 9780
subst 9742 9744 9686 9776 9781
+ 9289 9415
+ 9288 9783
+ 9679 9418
+ 9304 9785
= 9786 9755
= 9785 1
+ 3204 112
+ 9287 9789
+ 1 9790
+ 3426 9791
+ 1434 127
+ 9303 9793
+ 5 9794
+ 3427 9795
= 9796 1
+ 3426 9790
+ 1 9798
+ 3427 9794
+ 5 9800
= 9801 8
= 9800 1
+ 3426 9789
+ 9287 9804
+ 3427 9793
+ 9303 9806
= 9807 9322
+ 3427 9329
+ 1434 9338
= 9809 9810
* 112 668
+ 9812 8
+ 9812 1
+ 5 9814
= 9813 9815
all 9816
spec 34 3426 1764
spec 9817 3204 9818
spec 9811 112 9819
refl 9805
law 9821
subst 9808 9804 9734 9820 9822
+ 3427 9322
+ 9303 9338
= 9824 9825
spec 9817 9287 9818
spec 9826 9789 9827
subst 9803 9805 9735 9823 9828
refl 9799
law 9830
subst 9802 9798 9735 9829 9831
+ 3427 8
+ 5 9338
= 9833 9834
spec 9817 1 9818
spec 9835 9790 9836
subst 9797 9799 9736 9832 9837
+ 112 9415
+ 3426 9839
+ 127 9418
+ 3427 9841
= 9842 9338
= 9841 1
+ 112 9414
+ 1 9845
+ 127 9417
+ 5 9847
= 9848 8
= 9847 1
+ 112 3204
+ 9287 9851
+ 127 1434
+ 9303 9853
= 9854 9322
= 128 5732
spec 15 112 1764
spec 9856 3204 9857
refl 9852
law 9859
subst 9855 9851 9789 9858 9860
+ 127 9322
+ 9303 128
= 9862 9863
+ 240 8
+ 5 2889
= 9865 9866
all 9867
spec 34 112 1764
spec 9868 9287 9869
spec 9864 3204 9870
subst 9850 9852 9790 9861 9871
refl 9846
law 9873
subst 9849 9845 9790 9872 9874
+ 127 8
+ 5 128
= 9876 9877
spec 9868 1 9869
spec 9878 9414 9879
subst 9844 9846 9791 9875 9880
refl 9840
law 9882
subst 9843 9839 9791 9881 9883
+ 9679 1
+ 3427 128
= 9885 9886
+ 9812 5
+ 9888 1
= 9889 9813
all 9890
spec 23 3426 1764
spec 9891 112 9892
spec 9887 9415 9893
subst 9788 9840 9792 9884 9894
subst 9788 9792 9736 9838 9895
refl 9784
law 9897
subst 9787 9783 9736 9896 9898
+ 9680 1
+ 9304 9885
= 9900 9901
spec 9346 9289 9347
spec 9902 9415 9903
subst 9733 9784 9737 9899 9904
subst 9733 9737 9686 9782 9905
refl 9729
law 9907
subst 9732 9728 9686 9906 9908
+ 9681 1
+ 17 9900
= 9910 9911
spec 9358 9290 9359
spec 9912 9415 9913
subst 9683 9729 9687 9909 9914
subst 9683 9687 9294 9727 9915
+ 9291 9030
+ 9681 9278
= 9918 9910
= 9278 1
* 9407 1
* 9411 5
= 9922 1
* 9406 1
+ 55 9924
* 9410 5
+ 362 9926
= 9927 1
+ 1 9924
+ 5 9926
= 9930 8
= 9926 1
* 9286 1
+ 9933 9616
* 1795 5
+ 9935 5225
= 9936 1
+ 9287 9616
+ 9303 5225
= 9939 9322
spec 4336 1 4337
refl 9938
law 9942
subst 9940 9616 3204 9941 9943
+ 1 5225
= 9936 9945
= 9935 1
* 127 3204
* 240 1434
= 9949 1
* 3112 240
* 3426 1
* 5 9616
= 9952 9953
spec 86 1 1764
spec 85 127 9955
spec 9954 240 9956
* 127 1
* 9958 240
* 4353 661
= 9960 1855
= 9616 3204
spec 66 127 1764
spec 9962 1 9963
refl 9959
law 9965
subst 9961 9958 3112 9964 9966
= 1 9960
* 4353 1
* 240 59
= 9969 9970
* 5225 1
* 661 59
= 9972 9973
all 9974
spec 86 127 1764
spec 9975 1 9976
spec 9971 240 9977
subst 9968 9959 9948 9978 9966
subst 9950 9959 9951 9967 9979
subst 9950 9951 9287 9957 9980
* 127 9616
* 240 5225
= 9983 9616
refl 9982
law 9985
subst 9984 9616 3204 9941 9986
* 1795 1
* 240 1822
= 9988 9989
spec 9975 240 9976
spec 9990 1 9991
subst 9947 9982 9948 9987 9992
subst 9947 9948 9287 9981 9993
refl 9934
law 9995
subst 9946 9933 9287 9994 9996
subst 9937 9938 9414 9944 9997
* 9410 1
+ 9988 1822
= 9999 10000
* 9571 1
+ 1797 59
= 10002 10003
all 10004
spec 80 9286 1764
spec 10005 240 10006
spec 10001 1 10007
subst 9932 9934 9414 9998 10008
refl 9929
law 10010
subst 9931 9924 9414 10009 10011
+ 1 9926
= 9927 10013
spec 56 1 1764
refl 9925
law 10016
subst 10014 55 1 10015 10017
subst 9928 9929 9415 10012 10018
* 9411 1
+ 55 9999
= 10020 10021
spec 9623 9406 9624
spec 10022 1 10023
subst 9923 9925 9415 10019 10024
= 9278 64
subst 10026 8196 9407 9662 9281
subst 9920 9921 9415 10025 10027
refl 9917
law 10029
subst 9919 9030 9415 10028 10030
+ 1 9278
= 9284 10032
= 9275 1
= 9275 5732
= 9274 1
= 9274 70
refl 9271
law 10038
subst 10037 8196 9407 9662 10039
subst 10036 9441 9298 9487 10040
refl 9272
law 10042
subst 10035 9271 9298 10041 10043
subst 10034 9325 9291 9362 10044
+ 9272 9030
refl 10046
law 10047
subst 10033 9272 9291 10045 10048
subst 9285 9917 9678 10031 10049
subst 9285 9678 9294 9916 10050
subst 9285 9294 9265 9677 10051
subst 9277 9030 17 9283 10052
subst 9270 9272 661 9273 10053
mp 9266 9267 10054
intro 10055
mp 9263 1764 10056
intro 10057
gen 10058
mp 9258 1764 10059
intro 10060
dne 10061
mp 9255 1764 10062
intro 10063
gen 10064
mp 332 9250 10065
intro 10066
dne 10067
mp 628 9244 10068
intro 10069
intro 10070
intro 10071
gen 10072
gen 10073
gen 10074
gen 10075
gen 10076
mp 638 9237 10077
intro 10078
+ 1765 17
* 741 10080
+ 112 10081
= 10082 1
* 5 112
* 1 10084
* 1 4328
* 112 112
* 17 10087
* 1 10088
+ 17 4328
+ 5 10090
+ 10089 10091
+ 10086 10092
+ 10085 10093
+ 64 10094
* 5 10080
+ 10096 112
* 10097 238
+ 10098 17
= 1 10099
= 10099 1
+ 10089 10090
+ 10086 10102
+ 10085 10103
+ 64 10104
+ 10105 5
* 17 127
* 5 10107
* 112 127
* 5 10109
* 127 127
* 112 10111
* 5 10112
+ 112 10109
+ 10113 10114
+ 10110 10115
+ 10108 10116
+ 4326 10117
+ 10118 17
= 10119 1
+ 10104 5
+ 64 10121
+ 10117 17
+ 4326 10123
+ 4326 1
= 10124 10125
= 10123 1
+ 10103 5
+ 10085 10128
+ 10116 17
+ 10108 10130
+ 10108 1
= 10131 10132
= 10130 1
+ 10102 5
+ 10086 10135
+ 10115 17
+ 10110 10137
+ 10110 1
= 10138 10139
= 10137 1
+ 10090 5
+ 10089 10142
+ 10114 17
+ 10113 10144
+ 10113 1
= 10145 10146
= 10144 1
+ 5 4328
+ 17 10149
+ 112 25
+ 17 113
= 10151 10152
all 9878
spec 34 17 1764
spec 10154 5 10155
spec 10153 4328 10156
+ 4328 5
+ 17 10158
+ 10109 17
+ 112 10160
= 10161 113
+ 10109 1
+ 1 10109
= 10163 10164
spec 15 4328 1764
spec 10165 5 10166
refl 10159
law 10168
subst 10162 10158 10149 10167 10169
+ 10114 1
+ 112 10163
= 10171 10172
+ 7695 1
= 10174 9876
all 10175
spec 23 17 1764
spec 10176 4328 10177
spec 10173 5 10178
subst 10148 10159 10150 10170 10179
subst 10148 10150 10091 10157 10180
refl 10143
law 10182
subst 10147 10142 10091 10181 10183
+ 10115 1
+ 10113 10171
= 10185 10186
* 240 240
* 127 10188
* 17 10189
+ 10190 5
+ 10191 1
+ 10190 8
= 10192 10193
all 10194
spec 23 10089 1764
spec 10195 10090 10196
spec 10187 5 10197
subst 10141 10143 10092 10184 10198
refl 10136
law 10200
subst 10140 10135 10092 10199 10201
+ 10116 1
+ 10110 10185
= 10203 10204
* 17 9286
+ 10206 5
+ 10207 1
+ 10206 8
= 10208 10209
all 10210
spec 23 10086 1764
spec 10211 10102 10212
spec 10205 5 10213
subst 10134 10136 10093 10202 10214
refl 10129
law 10216
subst 10133 10128 10093 10215 10217
+ 10117 1
+ 10108 10203
= 10219 10220
* 112 240
* 17 10222
+ 10223 5
+ 10224 1
+ 10223 8
= 10225 10226
all 10227
spec 23 10085 1764
spec 10228 10103 10229
spec 10221 5 10230
subst 10127 10129 10094 10218 10231
refl 10122
law 10233
subst 10126 10121 10094 10232 10234
+ 10118 1
+ 4326 10219
= 10236 10237
+ 10158 1
+ 4328 8
= 10239 10240
all 10241
spec 23 64 1764
spec 10242 10104 10243
spec 10238 5 10244
subst 10120 10122 10095 10235 10245
= 10099 42
= 10098 1
+ 10086 17
+ 64 10249
+ 51 112
* 10250 10251
+ 10110 112
+ 4326 10253
* 10254 9600
= 10255 1
+ 64 10085
+ 10257 10103
+ 4326 10108
+ 10259 1
+ 4326 10132
= 10260 10261
spec 10242 10085 10243
spec 10262 10103 10263
* 64 10251
* 10249 10251
+ 10265 10266
* 4326 9600
* 10253 9600
+ 10268 10269
= 10270 1
+ 10257 10266
+ 10259 10269
= 10273 10260
= 10269 1
+ 10086 10089
+ 10276 10090
+ 10110 10113
+ 10278 1
+ 10110 10146
= 10279 10280
spec 10211 10089 10212
spec 10281 10090 10282
* 10086 10251
* 17 10251
+ 10284 10285
* 10110 9600
* 112 9600
+ 10287 10288
= 10289 1
+ 10276 10285
+ 10278 10288
= 10292 10279
= 10288 1
+ 9454 4328
* 112 51
+ 10296 10109
= 10297 10164
spec 53 17 1764
refl 10295
law 10300
subst 10298 9454 17 10299 10301
* 112 416
+ 10296 438
= 10303 10304
* 127 8
* 127 5
+ 10307 9958
= 10306 10308
all 10309
spec 74 17 1764
spec 10310 51 10311
spec 10305 112 10312
subst 10294 10295 10090 10302 10313
refl 10291
law 10315
subst 10293 10285 10090 10314 10316
+ 1 10288
= 10289 10318
= 10287 1
* 10086 51
* 10086 112
+ 10321 10322
* 10110 51
* 10110 127
+ 10324 10325
= 10326 1
+ 10086 10322
+ 10110 10325
= 10329 10139
= 10325 1
* 4328 112
* 1 10332
* 10109 127
* 5 10334
= 10335 59
* 10109 1
* 112 9958
= 10337 10338
* 10307 1
* 127 59
= 10340 10341
all 10342
spec 86 17 1764
spec 10343 112 10344
spec 10339 112 10345
refl 10333
law 10347
subst 10336 10332 10088 10346 10348
* 10110 1
* 5 10337
= 10350 10351
spec 85 4328 9955
spec 10352 112 10353
subst 10331 10333 10089 10349 10354
refl 10328
law 10356
subst 10330 10322 10089 10355 10357
+ 1 10325
= 10326 10359
spec 53 10086 1764
refl 10323
law 10362
subst 10360 10321 10086 10361 10363
subst 10327 10328 10276 10358 10364
* 10110 416
+ 10324 10350
= 10366 10367
* 10206 8
* 10206 5
* 10206 1
+ 10370 10371
= 10369 10372
all 10373
spec 74 10086 1764
spec 10374 51 10375
spec 10368 112 10376
subst 10320 10323 10276 10365 10377
refl 10286
law 10379
subst 10319 10284 10276 10378 10380
subst 10290 10291 10277 10317 10381
* 10253 1
+ 10350 438
= 10383 10384
* 10207 1
+ 10371 59
= 10386 10387
all 10388
spec 80 10086 1764
spec 10389 17 10390
spec 10385 10251 10391
subst 10275 10286 10277 10382 10392
subst 10275 10277 10103 10283 10393
refl 10272
law 10395
subst 10274 10266 10103 10394 10396
+ 1 10269
= 10270 10398
= 10268 1
* 64 51
* 64 112
+ 10401 10402
* 4326 51
* 4326 127
+ 10404 10405
= 10406 1
+ 64 10402
+ 4326 10405
= 10409 10125
* 4326 1
* 5 70
= 10411 10412
spec 85 5 9955
spec 10413 112 10414
refl 10408
law 10416
subst 10410 10402 10085 10415 10417
+ 1 10405
= 10406 10419
spec 53 64 1764
refl 10403
law 10422
subst 10420 10401 64 10421 10423
subst 10407 10408 10257 10418 10424
* 4326 416
+ 10404 10411
= 10426 10427
* 4328 8
* 4328 5
+ 10430 4382
= 10429 10431
all 10432
spec 74 64 1764
spec 10433 51 10434
spec 10428 112 10435
subst 10400 10403 10257 10425 10436
refl 10267
law 10438
subst 10399 10265 10257 10437 10439
subst 10271 10272 10258 10397 10440
* 10254 1
+ 10411 10383
= 10442 10443
* 10158 1
+ 4382 59
= 10445 10446
all 10447
spec 80 64 1764
spec 10448 10249 10449
spec 10444 10251 10450
subst 10256 10267 10258 10441 10451
subst 10256 10258 10105 10264 10452
* 10250 261
* 10254 238
= 10455 10442
= 238 1
+ 112 51
spec 9856 51 9857
= 1 9631
= 9631 1
+ 112 0
s 10462
= 9638 193
add0 112
law 10465
refl 10463
law 10467
subst 10464 10462 112 10466 10468
addS 112 0
law 10470
subst 10461 10463 261 10469 10471
refl 10458
law 10473
subst 10460 10458 261 10472 10474
subst 10457 10458 10251 10459 10475
refl 10454
law 10477
subst 10456 261 10251 10476 10478
* 1 238
= 10098 10480
= 10097 1
+ 64 10086
+ 10483 17
+ 4326 10110
+ 10485 1
+ 4326 10139
= 10486 10487
spec 10242 10086 10243
spec 10488 17 10489
= 10097 2872
= 10096 1
* 1 10149
* 5 25
+ 4326 59
= 10494 10495
spec 73 5 9505
spec 10496 4328 10497
= 10096 59
= 10080 1
= 10080 42
= 9958 3112
spec 66 112 1764
spec 10502 17 10503
refl 607
law 10505
subst 10501 517 4328 10504 10506
subst 10500 10158 10149 10167 10507
refl 610
law 10509
subst 10499 607 10149 10508 10510
subst 10492 10493 10483 10498 10511
refl 611
law 10513
subst 10491 610 10483 10512 10514
subst 10482 10484 10250 10490 10515
refl 612
law 10517
subst 10481 611 10250 10516 10518
subst 10248 10454 10252 10479 10519
subst 10248 10252 10105 10453 10520
refl 613
law 10522
subst 10247 612 10105 10521 10523
subst 10101 10106 10095 10246 10524
subst 10100 613 10095 10525 10523
+ 10089 10149
+ 10086 10527
+ 10085 10528
+ 64 10529
+ 17 10530
+ 17 10109
+ 10113 10532
+ 10110 10533
+ 10108 10534
+ 4326 10535
+ 112 10536
= 10537 1
+ 17 10529
+ 64 10539
+ 112 10535
+ 4326 10541
= 10542 10125
= 10541 1
+ 17 10528
+ 10085 10545
+ 112 10534
+ 10108 10547
= 10548 10132
= 10547 1
+ 17 10527
+ 10086 10551
+ 112 10533
+ 10110 10553
= 10554 10139
= 10553 1
+ 10089 10150
+ 112 10532
+ 10113 10558
= 10559 10146
refl 10557
law 10561
subst 10560 10150 10091 10157 10562
+ 112 10146
+ 10113 113
= 10564 10565
spec 10154 10089 10155
spec 10566 10149 10567
subst 10556 10557 10092 10563 10568
refl 10552
law 10570
subst 10555 10551 10092 10569 10571
+ 112 10139
+ 10110 113
= 10573 10574
spec 10154 10086 10155
spec 10575 10527 10576
subst 10550 10552 10093 10572 10577
refl 10546
law 10579
subst 10549 10545 10093 10578 10580
+ 112 10132
+ 10108 113
= 10582 10583
spec 10154 10085 10155
spec 10584 10528 10585
subst 10544 10546 10094 10581 10586
refl 10540
law 10588
subst 10543 10539 10094 10587 10589
+ 112 10125
+ 4326 113
= 10591 10592
spec 10154 64 10155
spec 10593 10529 10594
subst 10538 10540 10095 10590 10595
= 10082 113
= 10081 1
+ 1 1527
+ 51 10599
* 10600 10149
* 5 127
+ 5 10602
+ 51 10603
* 10604 10532
= 10605 1
+ 10085 10276
+ 64 10607
+ 10149 10608
+ 10108 10278
+ 4326 10610
+ 10532 10611
= 10612 1
+ 10089 4328
+ 10086 10614
+ 10085 10615
+ 64 10616
+ 5 10617
+ 10113 10109
+ 10110 10619
+ 10108 10620
+ 4326 10621
+ 17 10622
= 10623 1
+ 5 10616
+ 64 10625
+ 17 10621
+ 4326 10627
= 10628 10125
= 10627 1
+ 5 10615
+ 10085 10631
+ 17 10620
+ 10108 10633
= 10634 10132
= 10633 1
+ 5 10614
+ 10086 10637
+ 17 10619
+ 10110 10639
= 10640 10139
+ 17 10146
+ 10113 25
= 10642 10643
spec 9709 10089 9710
spec 10644 4328 10645
refl 10638
law 10647
subst 10641 10637 10527 10646 10648
+ 17 10139
+ 10110 25
= 10650 10651
spec 9709 10086 9710
spec 10652 10614 10653
subst 10636 10638 10528 10649 10654
refl 10632
law 10656
subst 10635 10631 10528 10655 10657
+ 17 10132
+ 10108 25
= 10659 10660
spec 9709 10085 9710
spec 10661 10615 10662
subst 10630 10632 10529 10658 10663
refl 10626
law 10665
subst 10629 10625 10529 10664 10666
+ 17 10125
+ 4326 25
= 10668 10669
spec 9709 64 9710
spec 10670 10616 10671
subst 10624 10626 10530 10667 10672
+ 4328 10608
+ 5 10674
+ 10109 10611
+ 17 10676
= 10677 25
= 10676 1
+ 4328 10607
+ 64 10680
+ 10109 10610
+ 4326 10682
= 10683 10125
= 10682 1
+ 4328 10276
+ 10085 10686
+ 10109 10278
+ 10108 10688
= 10689 10132
= 10688 1
+ 4328 10089
+ 10086 10692
+ 10109 10113
+ 10110 10694
= 10695 10139
spec 10165 10089 10166
refl 10693
law 10698
subst 10696 10692 10614 10697 10699
+ 10109 10139
+ 10110 10163
= 10701 10702
+ 9286 8
+ 9286 1
+ 5 10705
= 10704 10706
all 10707
spec 34 4328 1764
spec 10708 10086 10709
spec 10703 10089 10710
subst 10691 10693 10615 10700 10711
refl 10687
law 10713
subst 10690 10686 10615 10712 10714
+ 10109 10132
+ 10108 10163
= 10716 10717
spec 10708 10085 10709
spec 10718 10276 10719
subst 10685 10687 10616 10715 10720
refl 10681
law 10722
subst 10684 10680 10616 10721 10723
+ 10109 10125
+ 4326 10163
= 10725 10726
spec 10708 64 10709
spec 10727 10607 10728
subst 10679 10681 10617 10724 10729
refl 10675
law 10731
subst 10678 10674 10617 10730 10732
+ 10532 1
+ 17 10163
= 10734 10735
spec 9358 4328 9359
spec 10736 10608 10737
subst 10613 10675 10618 10733 10738
subst 10613 10618 10530 10673 10739
* 51 10149
* 10599 10149
+ 10741 10742
* 51 10532
* 10603 10532
+ 10744 10745
= 10746 1
+ 10149 10742
+ 10532 10745
= 10749 10734
= 10745 1
+ 10085 10089
+ 10483 10752
+ 10108 10113
+ 10485 10754
= 10755 1
+ 10086 10752
+ 64 10757
+ 10110 10754
+ 4326 10759
= 10760 10125
+ 10110 10132
+ 10108 10139
= 10762 10763
+ 10206 1
+ 5 10765
= 10209 10766
all 10767
spec 34 10086 1764
spec 10768 10085 10769
spec 10764 10089 10770
refl 10758
law 10772
subst 10761 10757 10607 10771 10773
spec 10488 10752 10489
subst 10756 10758 10608 10774 10775
* 1527 10149
+ 10493 10777
* 5 10532
* 10602 10532
+ 10779 10780
= 10781 1
+ 10483 10777
+ 10485 10780
= 10784 10486
= 10780 1
* 1527 5
* 1527 4328
+ 10787 10788
* 10602 17
* 10602 10109
+ 10790 10791
= 10792 1
+ 10085 10788
+ 10108 10791
= 10795 10132
= 10791 1
* 112 4328
* 1 10798
* 127 10109
* 5 10800
= 10801 59
= 10800 1
* 517 112
* 1765 127
= 10805 3112
refl 10804
law 10807
subst 10806 517 4328 10504 10808
= 1 10805
* 1765 1
* 127 438
= 10811 10812
all 9971
spec 86 112 1764
spec 10814 17 10815
spec 10813 112 10816
subst 10810 10804 10798 10817 10808
subst 10803 10804 10332 10809 10818
subst 10803 10332 10088 10346 10819
refl 10799
law 10821
subst 10802 10798 10088 10820 10822
* 10602 1
* 5 9958
= 10824 10825
spec 85 112 9955
spec 10826 4328 10827
subst 10797 10799 10089 10823 10828
refl 10794
law 10830
subst 10796 10788 10089 10829 10831
+ 1 10791
= 10792 10833
= 10790 1
* 1 148
* 5 146
= 10837 59
spec 10502 5 10503
refl 10836
law 10840
subst 10838 148 10084 10839 10841
spec 10826 5 10827
subst 10835 10836 10085 10842 10843
refl 10789
law 10845
subst 10834 10787 10085 10844 10846
subst 10793 10794 10752 10832 10847
* 10602 25
+ 10790 10824
= 10849 10850
* 4321 8
* 4321 5
* 4321 1
+ 10853 10854
= 10852 10855
all 10856
spec 74 1527 1764
spec 10857 5 10858
spec 10851 4328 10859
subst 10786 10789 10752 10848 10860
refl 10783
law 10862
subst 10785 10777 10752 10861 10863
+ 1 10780
= 10781 10865
refl 10778
law 10867
subst 10866 10493 10483 10498 10868
subst 10782 10783 10753 10864 10869
* 10603 1
+ 59 10824
= 10871 10872
spec 79 1527 9531
spec 10873 10149 10874
subst 10751 10778 10753 10870 10875
subst 10751 10753 10608 10776 10876
refl 10748
law 10878
subst 10750 10742 10608 10877 10879
+ 1 10745
= 10746 10881
= 10744 1
* 51 4328
+ 362 10884
* 51 10109
+ 3674 10886
= 10887 1
+ 5 10884
+ 17 10886
= 10890 25
spec 56 4328 1764
refl 10889
law 10893
subst 10891 10884 4328 10892 10894
+ 1 10886
= 10887 10896
spec 56 5 1764
refl 10885
law 10899
subst 10897 362 5 10898 10900
subst 10888 10889 10149 10895 10901
* 51 25
+ 3674 55
= 10903 10904
* 51 8
+ 362 55
= 10906 10907
all 10908
spec 74 51 1764
spec 10909 5 10910
spec 10905 4328 10911
subst 10883 10885 10149 10902 10912
refl 10743
law 10914
subst 10882 10741 10149 10913 10915
subst 10747 10748 10609 10880 10916
* 10604 1
+ 55 10871
= 10918 10919
spec 9623 10599 9624
spec 10920 10149 10921
subst 10606 10743 10609 10917 10922
subst 10606 10609 10530 10740 10923
* 10600 607
* 10604 10080
= 10926 10918
refl 10925
law 10928
subst 10927 607 10149 10508 10929
* 1 10080
= 10081 10931
= 741 1
+ 10599 51
+ 10603 51
= 10935 1
+ 51 1527
+ 1 10937
+ 5 416
+ 51 8
= 10939 10940
spec 34 1 1764
spec 33 51 10942
spec 10941 1527 10943
+ 1527 51
+ 1 10945
+ 10602 51
+ 5 10947
= 10948 8
+ 10602 1
+ 1 10602
= 10950 10951
spec 15 1527 1764
spec 10952 51 10953
refl 10946
law 10955
subst 10949 10945 10937 10954 10956
+ 10603 1
+ 5 10950
= 10958 10959
spec 22 1527 9400
spec 10960 51 10961
subst 10936 10946 10938 10957 10962
subst 10936 10938 10600 10944 10963
s 10599
= 1 10935
+ 10599 0
s 10967
+ 10603 0
s 10969
= 10970 193
add0 10599
law 10972
refl 10968
law 10974
subst 10971 10967 10599 10973 10975
addS 10599 0
law 10977
subst 10936 10968 10965 10976 10978
refl 10934
law 10980
subst 10966 10934 10965 10979 10981
= 741 193
= 246 1
* 10251 1
* 9600 5
= 10986 1
+ 55 438
+ 362 10307
= 10989 1
+ 1 438
+ 5 10307
= 10992 8
spec 10502 1 10503
refl 10991
law 10995
subst 10993 438 1527 10994 10996
+ 1 10307
= 10989 10998
refl 10988
law 11000
subst 10999 55 1 10015 11001
subst 10990 10991 10599 10997 11002
* 9600 1
+ 55 9958
= 11004 11005
spec 9623 112 9624
spec 11006 1 11007
subst 10987 10988 10599 11003 11008
= 246 64
refl 266
law 11011
subst 11010 261 10251 10476 11012
subst 10984 10985 10599 11009 11013
refl 606
law 11015
subst 10983 266 10599 11014 11016
subst 10933 10965 10934 10982 11017
subst 10933 10934 10600 10964 11018
refl 608
law 11020
subst 10932 606 10600 11019 11021
subst 10598 10925 10601 10930 11022
subst 10598 10601 10530 10924 11023
refl 609
law 11025
subst 10597 608 10530 11024 11026
subst 10083 10531 10095 10596 11027
subst 10083 10095 613 10526 11028
gen 11029
gen 11030
gen 11031
gen 11032
mp 618 10079 11033
intro 11034
imp 587 8812
all 11036
imp 11037 89
all 11038
imp 11039 89
imp 204 11040
all 11041
spec 11041 1 1764
spec 92 1 1764
mp 92 11043 11044
intro 11045
imp 278 8812
all 11047
imp 11048 89
all 11049
imp 11050 89
imp 234 11051
imp 11041 11052
all 11053
= 7 0
imp 11055 89
all 11056
imp 11057 89
imp 11058 596
all 11059
imp 11060 89
all 11061
imp 11062 89
imp 97 11063
ind 11041
* 6 112
s 11066
* 11067 1
* 294 0
s 11069
= 11068 11070
imp 11071 89
all 11072
imp 11073 89
imp 11058 11074
all 11075
spec 11061 0 1764
spec 181 1 1764
imp 97 186
imp 380 11079
imp 108 3787
imp 1267 11081
all 11082
spec 125 193 1764
spec 11083 0 11084
spec 11080 1 11085
mp 11058 11086 1764
spec 97 1 1764
mp 97 11087 11088
mp 180 11078 11089
intro 11090
dne 11091
intro 11092
gen 11093
mp 11076 11077 11094
intro 11095
intro 11096
mp 11064 11065 11097
spec 8747 5 8748
mp 102 11099 8750
mp 234 11100 1764
mp 204 1764 11101
= 7 238
imp 11103 89
all 11104
imp 11105 89
* 8231 17
s 11107
= 8822 11108
imp 11109 89
all 11110
imp 11111 89
imp 11106 11112
all 11113
imp 11114 89
all 11115
imp 11116 89
* 548 5
= 11118 9031
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
= 113 112
imp 11125 89
all 11126
imp 11127 89
* 663 5
= 11129 9043
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 8803 11136
imp 8978 11137
imp 8229 11138
imp 8222 11139
imp 7775 8279
imp 429 11141
all 11142
* 760 5
s 9069
= 11144 11145
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 234 11152
imp 8360 11153
imp 11143 11154
imp 8275 11155
all 11156
= 416 668
imp 11158 89
all 11159
imp 11160 89
= 59 765
imp 11162 89
all 11163
imp 11164 89
imp 532 11165
imp 429 11166
all 11167
* 793 5
* 7478 1
s 11170
= 11169 11171
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 234 11178
imp 543 11179
imp 11168 11180
imp 11161 11181
all 11182
all 11183
spec 564 112 1764
spec 11184 17 11185
spec 11157 17 11186
spec 11140 5 11187
mp 528 11188 1764
mp 539 11189 1764
spec 92 17 1764
mp 11128 11190 11191
mp 815 11192 1764
= 7 241
imp 11194 89
all 11195
imp 11196 89
* 9173 17
s 11198
= 9205 11199
imp 11200 89
all 11201
imp 11202 89
imp 11197 11203
all 11204
imp 11205 89
all 11206
imp 11207 89
= 7 848
imp 11209 89
all 11210
imp 11211 89
* 8500 1
* 8531 17
s 11214
= 11213 11215
imp 11216 89
all 11217
imp 11218 89
imp 11212 11219
all 11220
imp 11221 89
all 11222
imp 11223 89
* 127 11199
+ 11225 17
* 9173 11226
s 11227
= 9205 11228
imp 11229 89
all 11230
imp 11231 89
imp 11197 11232
all 11233
* 17 9031
+ 11235 1
spec 11222 11236 1764
* 793 1
= 11238 5
imp 11239 89
all 11240
imp 11241 89
s 9278
* 8876 11243
* 112 11243
+ 11245 5
* 8231 11246
s 11247
= 1 11228
* 9173 1
s 11250
* 127 11251
+ 11252 1
* 9173 11253
s 11254
* 9175 11251
= 11255 11256
* 8531 1
s 11258
* 5 11259
+ 11260 1
* 8531 11261
s 11262
* 8531 5
s 11264
* 11265 11259
= 11263 11266
all 11267
spec 575 8231 1764
spec 11268 112 11269
spec 11257 5 11270
refl 11248
law 11272
subst 11249 11248 11244 11271 11273
= 1 127
imp 11275 89
* 9175 11199
= 9205 11277
imp 11278 89
all 11279
imp 11280 89
* 8531 240
s 11282
= 11238 11283
imp 11284 89
all 11285
imp 11286 89
* 11283 5
= 11238 11288
imp 11289 89
all 11290
imp 11291 89
imp 11287 11292
= 9126 17
imp 11294 89
all 11295
imp 11296 89
= 9126 69
imp 11298 89
all 11299
imp 11300 89
imp 11297 11301
all 11302
* 193 661
s 11304
spec 449 11305 1764
spec 11303 8876 11306
spec 11293 11243 11307
= 7 240
imp 11309 89
all 11310
imp 11311 89
= 11213 11283
imp 11313 89
all 11314
imp 11315 89
imp 9202 11316
spec 11317 1 1764
spec 210 1 1764
spec 209 127 11319
spec 452 1 1764
spec 451 127 11321
mp 11197 11322 1764
mp 2898 11320 11323
mp 11276 11324 1764
mp 11312 11318 11325
mp 9209 11308 11326
mp 11281 1764 11327
intro 11328
* 8531 112
s 11330
* 11283 11331
= 11213 11332
imp 11333 89
all 11334
imp 11335 89
subst 2411 1 127 1764 2755
* 848 765
s 11338
* 11339 1
= 11340 5
imp 11341 89
all 11342
imp 11343 89
* 11243 8876
= 1 11277
* 9175 1
* 1 9175
= 11347 11348
spec 66 8876 1764
spec 11349 11243 11350
refl 11244
law 11352
subst 11346 11244 11345 11351 11353
* 7448 1
= 11355 11199
imp 11356 89
all 11357
imp 11358 89
= 11340 11331
imp 11360 89
all 11361
imp 11362 89
* 11331 5
= 11340 11364
imp 11365 89
all 11366
imp 11367 89
imp 11363 11368
* 1022 798
s 11370
* 11371 1
= 11372 17
imp 11373 89
all 11374
imp 11375 89
= 11372 69
imp 11377 89
all 11378
imp 11379 89
imp 11376 11380
all 11381
spec 449 7419 1764
spec 11382 11243 11383
spec 11369 8876 11384
* 7419 17
= 11386 11243
spec 11357 17 1764
mp 11387 11388 1764
intro 11389
mp 11359 11385 11390
subst 11344 11345 11244 11354 11391
subst 11336 127 1 11337 11392
mp 11281 1764 11393
intro 11394
mp 11276 11329 11395
intro 11396
dne 11397
subst 11242 11244 11248 11274 11398
intro 11399
gen 11400
mp 11234 11237 11401
intro 11402
mp 11224 1764 11403
intro 11404
gen 11405
mp 11121 1764 11406
intro 11407
dne 11408
mp 11208 1764 11409
intro 11410
gen 11411
mp 11124 11193 11412
intro 11413
dne 11414
mp 11117 1764 11415
intro 11416
gen 11417
mp 11039 11102 11418
intro 11419
dne 11420
intro 11421
intro 11422
gen 11423
mp 11054 11098 11424
mp 11042 11046 11425
intro 11426
intro 11427
gen 11428
gen 11429
mp 605 11035 11430
intro 11431
s 148
* 17 11433
+ 11434 5
* 112 11435
s 11436
= 11437 1
* 17 17
* 5 11439
* 1 11440
+ 1864 4326
+ 11441 11442
+ 51 11443
s 517
* 11445 11433
= 1 11446
= 11446 1
+ 51 4326
+ 51 1864
* 11449 11450
+ 51 4328
+ 51 10084
* 11452 11453
= 11454 1
+ 11441 4326
+ 11450 11456
* 5 10088
+ 11458 4328
+ 11453 11459
= 11460 1
+ 1864 11456
+ 51 11462
+ 10084 11459
+ 51 11464
= 11465 416
+ 11458 1
+ 10084 11467
+ 10084 1
+ 11458 11469
= 11468 11470
+ 10107 8
+ 10107 1
+ 5 11473
= 11472 11474
all 11475
spec 34 1864 1764
spec 11476 11441 11477
spec 11471 4326 11478
refl 11463
law 11480
subst 11466 11462 11443 11479 11481
+ 11453 1
+ 51 11469
= 11483 11484
+ 9619 1
= 11486 10940
all 11487
spec 23 51 1764
spec 11488 1864 11489
spec 11485 11456 11490
subst 11461 11463 11444 11482 11491
* 51 11450
* 4326 11450
+ 11493 11494
* 51 11453
* 4328 11453
+ 11496 11497
= 11498 1
+ 11450 11494
+ 11453 11497
= 11501 11483
= 11497 1
+ 4326 11441
+ 4328 1
+ 1 4328
= 11505 11506
spec 15 4326 1764
spec 11507 11441 11508
* 4326 1864
+ 10404 11510
* 4328 51
* 4328 10084
+ 11512 11513
= 11514 1
+ 4326 11510
+ 4328 11513
= 11517 11505
= 11513 1
* 1 11439
* 5 11520
* 5 10087
* 17 11522
= 11523 1
* 64 11439
spec 10413 11439 10414
* 59 11439
* 69 10087
* 1 10087
= 11528 11529
= 70 1864
spec 66 5 1764
spec 11531 1 11532
refl 11527
law 11534
subst 11530 59 64 11533 11535
= 1 11528
spec 4349 1 4350
spec 84 11439 11538
subst 11537 11527 11521 11539 11535
subst 11524 11527 11525 11536 11540
subst 11524 11525 11441 11526 11541
* 17 1864
* 5 11543
* 112 10084
* 17 11545
= 11546 70
= 11545 1
* 1864 17
* 10084 1
* 5 438
= 11550 11551
spec 85 17 9955
spec 11552 17 11553
* 70 17
* 148 112
= 11556 1527
spec 4373 1 4374
refl 11555
law 11559
subst 11557 70 1864 11558 11560
= 1 11556
spec 10343 1 10344
spec 4348 17 11563
subst 11562 11555 11543 11564 11560
subst 11548 11555 11549 11561 11565
subst 11548 11549 11520 11554 11566
refl 11544
law 11568
subst 11547 11543 11520 11567 11569
spec 4384 1864 4385
subst 11519 11544 11521 11570 11571
subst 11519 11521 11441 11542 11572
refl 11516
law 11574
subst 11518 11510 11441 11573 11575
+ 1 11513
= 11514 11577
spec 53 4326 1764
refl 11511
law 11580
subst 11578 10404 4326 11579 11581
subst 11515 11516 11504 11576 11582
* 4328 416
+ 11512 4382
= 11584 11585
* 10109 8
* 10109 5
+ 11588 10337
= 11587 11589
all 11590
spec 74 4326 1764
spec 11591 51 11592
spec 11586 1864 11593
subst 11503 11511 11504 11583 11594
subst 11503 11504 11456 11509 11595
refl 11500
law 11597
subst 11502 11494 11456 11596 11598
+ 1 11497
= 11498 11600
= 11496 1
* 51 51
* 51 1864
+ 11603 11604
* 51 10084
+ 11603 11606
= 11607 1
+ 51 11604
+ 51 11606
= 11610 416
spec 56 1864 1764
refl 11609
law 11613
subst 11611 11604 1864 11612 11614
+ 1 11606
= 11607 11616
spec 56 51 1764
refl 11605
law 11619
subst 11617 11603 51 11618 11620
subst 11608 11609 11450 11615 11621
* 51 416
+ 11603 55
= 11623 11624
spec 10909 51 10910
spec 11625 1864 11626
subst 11602 11605 11450 11622 11627
refl 11495
law 11629
subst 11601 11493 11450 11628 11630
subst 11499 11500 11457 11599 11631
* 11452 1
+ 55 4382
= 11633 11634
spec 9623 4326 9624
spec 11635 11450 11636
subst 11455 11495 11457 11632 11637
subst 11455 11457 11444 11492 11638
* 11449 566
* 11452 11433
= 11641 11633
= 11433 1
+ 1864 51
+ 1 10084
= 11469 11645
spec 15 1864 1764
spec 11646 51 11647
s 1864
+ 10084 51
= 1 11650
= 11650 1
+ 1864 0
s 11653
+ 10084 0
s 11655
= 11656 193
add0 1864
law 11658
refl 11654
law 11660
subst 11657 11653 1864 11659 11661
addS 1864 0
law 11663
subst 11652 11654 11649 11662 11664
refl 11644
law 11666
subst 11651 11644 11649 11665 11667
= 11433 193
refl 566
law 11670
subst 11669 70 1864 11558 11671
subst 11643 11649 11644 11668 11672
subst 11643 11644 11450 11648 11673
refl 11640
law 11675
subst 11642 566 11450 11674 11676
* 1 11433
= 11446 11678
= 11445 1
+ 4326 51
spec 11507 51 11508
s 4326
+ 4328 51
= 1 11684
= 11684 1
+ 4326 0
s 11687
+ 4328 0
s 11689
= 11690 193
add0 4326
law 11692
refl 11688
law 11694
subst 11691 11687 4326 11693 11695
addS 4326 0
law 11697
subst 11686 11688 11683 11696 11698
refl 11681
law 11700
subst 11685 11681 11683 11699 11701
= 11445 193
refl 571
law 11704
subst 11703 69 4326 4375 11705
subst 11680 11683 11681 11702 11706
subst 11680 11681 11449 11682 11707
refl 572
law 11709
subst 11679 571 11449 11708 11710
subst 11448 11640 11451 11677 11711
subst 11448 11451 11444 11639 11712
subst 11447 572 11444 11713 11710
+ 11443 51
+ 10084 4328
+ 11458 11716
+ 11717 51
= 11718 1
+ 51 11442
+ 11441 11720
+ 11458 416
+ 51 11467
= 11722 11723
* 17 10112
+ 11725 8
+ 11725 1
+ 5 11727
= 11726 11728
all 11729
spec 34 11441 1764
spec 11730 51 11731
spec 11724 11442 11732
+ 11442 51
+ 11441 11734
+ 11716 51
+ 11458 11736
= 11737 11467
= 11736 1
+ 1864 11449
+ 10084 416
= 11741 11484
spec 11476 51 11477
spec 11742 4326 11743
+ 1864 11681
+ 10084 11684
= 11746 11469
refl 11745
law 11748
subst 11747 11681 11449 11682 11749
+ 11716 1
+ 10084 11505
= 11751 11752
+ 10107 5
+ 11754 1
= 11755 11472
all 11756
spec 23 1864 1764
spec 11757 4326 11758
spec 11753 51 11759
subst 11739 11745 11740 11750 11760
subst 11739 11740 11720 11744 11761
refl 11735
law 11763
subst 11738 11734 11720 11762 11764
+ 11717 1
+ 11458 11751
= 11766 11767
+ 11725 5
+ 11769 1
= 11770 11726
all 11771
spec 23 11441 1764
spec 11772 11442 11773
spec 11768 51 11774
subst 11719 11735 11721 11765 11775
subst 11719 11721 11444 11733 11776
s 11443
= 1 11718
+ 11443 0
s 11780
+ 11717 0
s 11782
= 11783 193
add0 11443
law 11785
refl 11781
law 11787
subst 11784 11780 11443 11786 11788
addS 11443 0
law 11790
subst 11719 11781 11778 11789 11791
refl 11715
law 11793
subst 11779 11715 11778 11792 11794
= 11437 193
= 11436 1
* 1 4326
+ 11798 5
+ 1 11799
* 17 11800
* 5 4328
+ 11802 17
+ 5 11803
* 112 11804
= 11805 1
* 17 11799
+ 70 11807
* 112 11803
+ 148 11809
= 11810 1
+ 1864 11807
+ 10084 11809
= 11813 11469
= 11809 1
* 17 11798
+ 11816 69
* 112 11802
+ 11818 517
= 11819 1
+ 11441 69
+ 11458 517
= 11822 11467
refl 11821
law 11824
subst 11823 69 4326 4375 11825
+ 1 517
= 11819 11827
= 11818 1
* 17 4326
* 1 11830
* 5 10798
= 11832 59
= 10798 1
* 4326 17
spec 4384 17 4385
* 69 17
= 10804 1527
refl 11837
law 11839
subst 11838 69 4326 4375 11840
= 1 10804
* 517 1
* 112 70
= 11843 11844
spec 10343 5 10344
spec 11845 17 11846
subst 11842 11837 11830 11847 11840
subst 11834 11837 11835 11841 11848
subst 11834 11835 11440 11836 11849
refl 11831
law 11851
subst 11833 11830 11440 11850 11852
* 1864 4326
spec 11552 4326 11553
* 70 4326
* 148 4328
= 11857 10086
refl 11856
law 11859
subst 11858 70 1864 11558 11860
= 1 11857
spec 4348 4326 11563
subst 11862 11856 11816 11863 11860
subst 11829 11856 11854 11861 11864
subst 11829 11854 11831 11855 11865
subst 11829 11831 11441 11853 11866
refl 11817
law 11868
subst 11828 11816 11441 11867 11869
subst 11820 11821 11456 11826 11870
+ 11802 1
* 112 11872
+ 11818 438
= 11873 11874
spec 10310 11798 10311
spec 11875 5 11876
subst 11815 11817 11456 11871 11877
refl 11812
law 11879
subst 11814 11807 11456 11878 11880
+ 1 11809
= 11810 11882
refl 11808
law 11884
subst 11883 70 1864 11558 11885
subst 11811 11812 11462 11881 11886
spec 10310 1 10311
spec 9467 11799 11888
subst 11806 11808 11462 11887 11889
subst 11806 11462 11443 11479 11890
= 11436 438
= 11435 1
+ 11799 1
+ 11803 5
= 11895 1
+ 11798 13
+ 11802 8
+ 5 11872
= 11898 11899
* 17 10109
+ 11901 8
+ 11901 1
+ 5 11903
= 11902 11904
all 11905
spec 34 11798 1764
spec 11906 1 11907
spec 11900 5 11908
+ 11798 8
+ 11802 18
= 11911 11872
refl 11910
law 11913
subst 11912 8 13 9667 11914
+ 11803 1
+ 11802 25
= 11916 11917
+ 11901 5
+ 11919 1
= 11920 11902
all 11921
spec 23 11798 1764
spec 11922 5 11923
spec 11918 1 11924
subst 11896 11910 11897 11915 11925
subst 11896 11897 11800 11909 11926
= 11435 13
= 11434 1
* 5 11450
* 17 11453
= 11931 1
+ 5 11798
spec 8781 11798 8782
* 5 1864
+ 9451 11935
* 17 10084
+ 9454 11937
= 11938 1
+ 5 11935
+ 17 11937
= 11941 25
= 11937 1
* 64 17
spec 10413 17 10414
* 59 17
* 69 112
= 11947 1527
refl 11946
law 11949
subst 11948 59 64 11533 11950
= 1 11947
spec 84 17 11538
subst 11952 11946 11935 11953 11950
subst 11943 11946 11944 11951 11954
subst 11943 11944 11798 11945 11955
refl 11940
law 11957
subst 11942 11935 11798 11956 11958
+ 1 11937
= 11938 11960
refl 11936
law 11962
subst 11961 9451 5 9477 11963
subst 11939 11940 11933 11959 11964
spec 9484 1864 9485
subst 11932 11936 11933 11965 11966
subst 11932 11933 11799 11934 11967
= 11434 70
refl 567
law 11970
subst 11969 566 11450 11674 11971
subst 11929 11930 11799 11968 11972
refl 568
law 11974
subst 11928 567 11799 11973 11975
subst 11893 11894 11800 11927 11976
refl 569
law 11978
subst 11892 568 11800 11977 11979
subst 11797 11801 11443 11891 11980
refl 570
law 11982
subst 11796 569 11443 11981 11983
subst 11438 11778 11715 11795 11984
subst 11438 11715 11444 11777 11985
subst 11438 11444 572 11714 11986
gen 11987
gen 11988
gen 11989
mp 576 11432 11990
intro 11991
* 6794 5
* 7419 1
s 11994
= 11993 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
= 58 240
imp 12003 89
all 12004
spec 8228 193 1764
spec 420 1 1764
mp 420 12006 12007
imp 710 186
imp 8075 12009
spec 11083 17 11084
spec 12010 112 12011
+ 193 5
= 12013 17
spec 585 5 1764
+ 6 17
= 12016 1
+ 51 13
+ 168 5
= 1 12019
= 12019 1
+ 51 17
+ 12022 5
= 12023 1
+ 51 18
= 12025 416
refl 10940
law 12027
subst 12026 8 13 9667 12028
+ 12022 1
+ 51 25
= 12030 12031
spec 11488 5 11489
spec 12032 1 12033
subst 12024 10940 12018 12029 12034
= 12019 13
= 168 1
+ 5 51
spec 8781 51 8782
+ 17 51
= 1 12040
= 12040 1
+ 5 0
s 12043
+ 17 0
s 12045
= 12046 193
add0 5
law 12048
refl 12044
law 12050
subst 12047 12043 5 12049 12051
addS 5 0
law 12053
subst 12042 12044 6 12052 12054
refl 12038
law 12056
subst 12041 12038 6 12055 12057
subst 12037 12038 9619 12039 12058
refl 7
law 12060
subst 12036 6 9619 12059 12061
subst 12021 11486 12018 12035 12062
subst 12020 7 12018 12063 12061
+ 416 5
spec 11488 1 11489
spec 11487 5 12066
= 12016 42
= 6 1
+ 1 51
spec 15 1 1764
spec 14 51 12071
= 1 12038
= 12038 1
+ 1 0
s 12075
= 12044 193
add0 1
law 12078
refl 12076
law 12080
subst 12077 12075 1 12079 12081
addS 1 0
law 12083
subst 12074 12076 193 12082 12084
refl 12070
law 12086
subst 12073 12070 193 12085 12087
subst 12069 12070 416 12072 12088
refl 12013
law 12090
subst 12068 193 416 12089 12091
subst 12017 12065 12018 12067 12092
subst 12017 12018 7 12064 12093
subst 12017 7 17 1764 12094
mp 12014 12015 12095
intro 12096
mp 587 12012 12097
mp 1311 12098 1764
mp 8803 12008 12099
* 8382 5
s 11355
= 12101 12102
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
* 6794 1
* 6793 6793
* 6793 12111
s 12112
= 12110 12113
imp 12114 89
all 12115
= 416 6793
imp 12117 89
all 12118
imp 12119 89
spec 515 544 1764
spec 6110 240 6111
mp 6100 12122 6113
mp 8275 12123 1764
mp 12120 12121 12124
* 241 765
s 12126
* 12127 5
s 11340
= 12128 12129
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
* 238 17
* 238 8381
* 12137 12138
+ 12139 5
* 8382 12140
= 12141 12102
imp 12142 89
all 12143
imp 12144 89
* 261 6793
* 2649 12146
+ 12147 1
spec 12134 12148 1764
* 6794 12148
* 7419 12147
s 12151
= 12150 12152
spec 12143 12147 1764
= 12141 1
* 6794 12147
+ 12156 12110
* 8382 12139
+ 12158 12101
= 12159 1
+ 12156 12113
* 8381 8381
* 8381 12162
s 12163
+ 12158 12164
= 12165 1
* 662 12147
s 12167
+ 12156 12168
* 7357 12139
s 12170
+ 12158 12171
= 12172 1
+ 6794 662
* 12174 12147
s 12175
+ 8382 7357
* 12177 12139
s 12178
* 1 12139
s 12180
= 12179 12181
= 1 7448
= 7448 1
+ 261 168
* 12185 661
s 12186
+ 238 261
* 12188 668
s 12189
= 12190 1
+ 6793 662
s 12192
= 1 12177
+ 8382 1
+ 8381 1
s 12196
= 12195 12197
spec 11 6793 1764
spec 12198 662 12199
refl 12174
law 12201
subst 12194 12174 12193 12200 12202
= 12190 193
* 12188 1
+ 249 266
= 12205 12206
+ 241 5
* 12208 1
+ 5985 59
= 12209 12210
all 12211
spec 80 261 1764
spec 12212 168 12213
spec 12207 661 12214
refl 12187
law 12216
subst 12204 12186 12192 12215 12217
subst 12191 12193 12174 12203 12218
s 1813
= 7448 12220
+ 261 17
s 12222
= 1 12188
addS 261 17
law 12225
refl 12185
law 12227
subst 12224 12185 12223 12226 12228
= 241 193
+ 238 112
= 1 12231
refl 12222
law 12233
subst 12232 12222 127 1764 12234
refl 238
law 12236
subst 12230 127 12222 12235 12237
subst 9630 12223 12185 12229 12238
refl 7419
law 12240
subst 12221 238 12185 12239 12241
subst 12184 12187 12174 12219 12242
subst 12183 7419 12174 12243 12241
refl 12176
law 12245
subst 12182 12174 7419 12244 12246
+ 12156 12167
s 12248
+ 12158 12170
s 12250
= 12251 193
= 1 12178
* 12177 1
* 8382 1
* 7357 1
+ 12255 12256
= 12254 12257
+ 12127 5
* 12259 1
* 12127 1
+ 12261 59
= 12260 12262
all 12263
spec 80 6794 1764
spec 12264 662 12265
spec 12258 12147 12266
refl 12175
law 12268
subst 12253 12175 12248 12267 12269
refl 12249
law 12271
subst 12252 12248 12175 12270 12272
addS 12156 12167
law 12274
subst 12173 12249 12176 12273 12275
subst 12173 12176 12152 12247 12276
+ 12158 193
= 12165 12278
= 1 12170
= 12170 1
* 168 2649
* 661 12146
* 12282 12283
* 668 12138
* 1 12285
= 12286 12163
* 261 12137
= 1 12288
= 12288 1
* 261 381
* 238 6545
= 12292 249
refl 12291
law 12294
subst 12293 381 661 1764 12295
+ 11802 10084
+ 4326 12297
+ 5 12298
= 1 12292
= 12292 1
+ 5 4326
* 10251 12302
* 9600 10090
= 12304 1
+ 12302 12297
+ 10090 1
+ 17 11505
= 12307 12308
spec 9358 4326 9359
spec 12309 12297 12310
* 51 12302
* 112 12302
+ 12312 12313
* 51 10090
* 127 10090
+ 12315 12316
= 12317 1
+ 12302 12313
+ 10090 12316
= 12320 12307
= 12316 1
+ 10084 11802
+ 1 10107
= 11473 12324
spec 15 10084 1764
spec 12325 11802 12326
* 112 4326
+ 148 12328
* 127 4328
+ 146 12330
= 12331 1
+ 10084 12328
+ 10107 12330
= 12334 11473
= 12330 1
* 5 517
* 17 1765
= 12338 70
refl 12337
law 12340
subst 12339 517 4328 10504 12341
* 10084 17
* 10107 1
* 17 9958
= 12344 12345
spec 4349 112 4350
spec 12346 17 12347
* 148 17
* 146 112
= 12350 1527
refl 12349
law 12352
subst 12351 148 10084 10839 12353
= 1 12350
* 146 1
* 127 70
= 12356 12357
spec 10814 5 10815
spec 12358 17 12359
subst 12355 12349 12328 12360 12353
subst 12336 12349 12343 12354 12361
subst 12336 12343 12337 12348 12362
subst 12336 12337 11802 12342 12363
refl 12333
law 12365
subst 12335 12328 11802 12364 12366
+ 1 12330
= 12331 12368
refl 12329
law 12370
subst 12369 148 10084 10839 12371
subst 12332 12333 12323 12367 12372
* 127 25
+ 146 9958
= 12374 12375
* 240 8
+ 4353 9616
= 12377 12378
all 12379
spec 74 112 1764
spec 12380 5 12381
spec 12376 4326 12382
subst 12322 12329 12323 12373 12383
subst 12322 12323 12297 12327 12384
refl 12319
law 12386
subst 12321 12313 12297 12385 12387
+ 1 12316
= 12317 12389
= 12315 1
* 51 4326
+ 362 12392
+ 3674 10884
= 12394 1
+ 5 12392
+ 17 10884
= 12397 25
spec 56 4326 1764
refl 12396
law 12400
subst 12398 12392 4326 12399 12401
+ 1 10884
= 12394 12403
refl 12393
law 12405
subst 12404 362 5 10898 12406
subst 12395 12396 12302 12402 12407
spec 10905 4326 10911
subst 12391 12393 12302 12408 12409
refl 12314
law 12411
subst 12390 12312 12302 12410 12412
subst 12318 12319 12306 12388 12413
spec 11006 12302 11007
subst 12305 12314 12306 12414 12415
subst 12305 12306 12299 12311 12416
* 10251 381
* 9600 6545
= 12419 11004
= 6545 1
* 12022 5
* 10251 17
= 12423 1
+ 362 69
+ 3674 517
= 12426 1
+ 5 69
+ 17 517
= 12429 25
refl 12428
law 12431
subst 12430 69 4326 4375 12432
= 12426 11827
refl 12425
law 12435
subst 12434 362 5 10898 12436
subst 12427 12428 12302 12433 12437
= 10985 10988
spec 9623 17 9624
spec 12439 5 12440
subst 12424 12425 12302 12438 12441
= 6545 1864
= 261 1
spec 7890 51 7891
= 1 10458
= 10458 1
= 10463 193
add0 17
law 12449
refl 12046
law 12451
subst 12448 12045 17 12450 12452
addS 17 0
law 12454
subst 12447 12046 168 12453 12455
refl 12040
law 12457
subst 12446 12040 168 12456 12458
subst 12444 12040 12022 12445 12459
refl 381
law 12461
subst 12443 168 12022 12460 12462
subst 12421 12422 12302 12442 12463
refl 12418
law 12465
subst 12420 381 12302 12464 12466
* 1 6545
= 12292 12468
subst 12469 261 10251 10476 12295
subst 12301 12418 12303 12467 12470
subst 12301 12303 12299 12417 12471
subst 12300 12291 12299 12472 12295
+ 5 10084
* 12022 12474
+ 17 10107
* 10251 12476
= 12477 1
+ 4326 11802
+ 12474 12479
+ 4328 11901
+ 12476 12481
= 12482 1
+ 10084 12479
+ 5 12484
+ 10107 12481
+ 17 12486
= 12487 25
= 12486 1
+ 4326 12323
+ 10107 11901
+ 4328 12491
= 12492 11505
refl 12490
law 12494
subst 12493 12323 12297 12327 12495
+ 10107 11505
+ 4328 11473
= 12497 12498
+ 10222 8
+ 10222 1
+ 5 12501
= 12500 12502
all 12503
spec 34 10084 1764
spec 12504 4326 12505
spec 12499 11802 12506
subst 12489 12490 12298 12496 12507
refl 12485
law 12509
subst 12488 12484 12298 12508 12510
+ 12476 1
+ 17 11473
= 12512 12513
spec 9358 10084 9359
spec 12514 12479 12515
subst 12483 12485 12299 12511 12516
* 51 12474
* 17 12474
+ 12518 12519
* 51 12476
* 112 12476
+ 12521 12522
= 12523 1
+ 12474 12519
+ 12476 12522
= 12526 12512
= 12522 1
+ 69 11937
* 112 10107
+ 517 12530
= 12531 1
+ 4326 11937
+ 4328 12530
= 12534 11505
= 12530 1
* 4326 112
spec 4384 112 4385
* 517 127
= 12539 3112
refl 11947
law 12541
subst 12540 69 4326 4375 12542
= 1 12539
spec 11845 112 11846
subst 12544 11947 11937 12545 12542
subst 12536 11947 12537 12543 12546
subst 12536 12537 11802 12538 12547
refl 12533
law 12549
subst 12535 11937 11802 12548 12550
+ 1 12530
= 12531 12552
refl 12529
law 12554
subst 12553 69 4326 4375 12555
subst 12532 12533 12479 12551 12556
* 112 25
+ 517 438
= 12558 12559
spec 10310 5 10311
spec 12560 10084 12561
subst 12528 12529 12479 12557 12562
refl 12525
law 12564
subst 12527 12519 12479 12563 12565
+ 1 12522
= 12523 12567
= 12521 1
+ 362 11606
* 51 10107
+ 3674 12571
= 12572 1
+ 5 11606
+ 17 12571
= 12575 25
spec 56 10084 1764
refl 12574
law 12578
subst 12576 11606 10084 12577 12579
+ 1 12571
= 12572 12581
refl 12570
law 12583
subst 12582 362 5 10898 12584
subst 12573 12574 12474 12580 12585
spec 10905 10084 10911
subst 12569 12570 12474 12586 12587
refl 12520
law 12589
subst 12568 12518 12474 12588 12590
subst 12524 12525 12480 12566 12591
spec 12439 12474 12440
subst 12478 12520 12480 12592 12593
subst 12478 12480 12299 12517 12594
* 12022 2649
* 10251 12137
= 12597 10985
= 12137 1
* 10251 5
* 9600 17
= 12601 1
+ 362 148
+ 3674 146
= 12604 1
+ 5 148
+ 17 146
= 12607 25
refl 12606
law 12609
subst 12608 148 10084 10839 12610
+ 1 146
= 12604 12612
refl 12603
law 12614
subst 12613 362 5 10898 12615
subst 12605 12606 12474 12611 12616
spec 11006 5 11007
subst 12602 12603 12474 12617 12618
= 12137 1864
refl 2649
law 12621
subst 12620 261 10251 10476 12622
subst 12599 12600 12474 12619 12623
refl 12596
law 12625
subst 12598 2649 12474 12624 12626
* 1 12137
= 12288 12628
refl 12282
law 12630
subst 12629 168 12022 12460 12631
subst 12290 12596 12475 12627 12632
subst 12290 12475 12299 12595 12633
subst 12290 12299 12291 12473 12634
subst 12290 12291 6793 12296 12635
subst 12289 12282 6793 12636 12631
* 8381 1
= 12638 12163
= 1 12285
= 12285 1
* 661 261
* 12642 6793
* 668 238
* 12644 8381
* 1 8381
= 12645 12646
spec 1814 261 1815
refl 12643
law 12649
subst 12647 12642 6793 12648 12650
= 1 12645
* 12644 1
* 668 249
= 12653 12654
spec 1829 261 1830
spec 12655 6793 12656
subst 12652 12643 12283 12657 12650
subst 12641 12643 12111 12651 12658
refl 12283
law 12660
subst 12640 12283 12111 12659 12661
refl 12112
law 12663
subst 12639 12111 12283 12662 12664
subst 12287 6793 12282 12637 12665
* 12137 1
* 7357 12667
* 12288 1798
= 12668 12669
* 7403 59
* 246 1841
= 12671 12672
all 12673
* 3588 59
* 952 70
= 12675 12676
all 12677
all 12678
spec 523 168 1764
spec 12679 661 12680
spec 12674 2649 12681
spec 12670 12146 12682
subst 12281 12284 12112 12666 12683
refl 12167
law 12685
subst 12280 12167 12112 12684 12686
refl 12161
law 12688
subst 12279 12112 12167 12687 12689
subst 12166 12169 12152 12277 12690
+ 12158 1
= 12159 12692
refl 12157
law 12694
subst 12693 12110 12113 1764 12695
subst 12160 12161 12152 12691 12696
+ 12139 1
* 8382 12698
+ 12158 12255
= 12699 12700
* 12127 8
+ 12128 12261
= 12702 12703
all 12704
spec 74 6794 1764
spec 12705 12147 12706
spec 12701 1 12707
subst 12155 12157 12152 12697 12708
mp 12153 12154 12709
intro 12710
mp 12145 12149 12711
intro 12712
mp 12136 1764 12713
intro 12714
gen 12715
mp 12116 12125 12716
intro 12717
dne 12718
mp 12109 1764 12719
intro 12720
gen 12721
mp 12005 12100 12722
intro 12723
dne 12724
mp 12002 1764 12725
intro 12726
gen 12727
mp 233 1764 12728
intro 12729
dne 12730
intro 12731
intro 12732
intro 12733
intro 12734
gen 12735
gen 12736
gen 12737
gen 12738
mp 565 11992 12739
intro 12740
* 1765 69
= 12742 1
* 112 83
* 112 69
* 127 12745
= 12746 1
* 112 10412
* 146 148
= 1 12749
spec 12358 70 12359
refl 519
law 12752
subst 12750 519 12748 12751 12753
= 12746 9958
= 12745 1
* 17 148
= 1 12757
= 12757 1
= 12757 70
refl 10412
law 12761
subst 12760 70 1864 11558 12762
subst 12759 11935 11798 11956 12763
subst 12758 10412 11798 12764 12762
* 17 64
= 12328 1
* 1 69
= 12337 59
refl 12768
law 12770
subst 12769 69 4326 4375 12771
spec 11552 5 11553
* 70 5
= 12349 1864
refl 12774
law 12776
subst 12775 70 1864 11558 12777
= 1 12349
spec 4348 5 11563
subst 12779 12774 12766 12780 12777
subst 12767 12774 1865 12778 12781
subst 12767 1865 12768 12773 12782
subst 12767 12768 11798 12772 12783
= 12745 438
refl 83
law 12786
subst 12785 59 64 11533 12787
subst 12756 12766 11798 12784 12788
subst 12756 11798 10412 12765 12789
refl 12744
law 12791
subst 12755 83 10412 12790 12792
subst 12747 12748 519 12754 12793
spec 10813 59 10816
subst 12743 12744 519 12794 12795
gen 12796
gen 12797
gen 12798
gen 12799
mp 524 12741 12800
intro 12801
spec 506 1 1764
mp 429 12803 1764
* 17 11439
s 12805
= 979 12806
imp 12807 89
all 12808
imp 12809 89
s 59
* 6 12811
= 12812 510
spec 12808 12811 1764
s 64
* 193 12815
* 1 1
* 1 12817
s 12818
= 12816 12819
subst 2004 5 193 1764 2408
* 6 5
s 12822
* 7038 12823
= 12824 1
+ 12817 12818
+ 12817 12826
+ 12817 12827
+ 1 12828
+ 1 12829
+ 1 12830
+ 51 12831
+ 51 12832
* 193 193
* 193 12834
s 12835
* 6 6
* 6 12837
s 12838
= 1 12839
= 12839 1
+ 12832 51
+ 508 509
+ 508 12843
+ 508 12844
+ 5 12845
+ 5 12846
+ 5 12847
+ 51 12848
+ 12849 51
= 12850 1
+ 12831 51
+ 51 12852
+ 12848 51
+ 51 12854
= 12855 416
= 12854 1
+ 51 12830
+ 1 12858
spec 10941 12830 10943
+ 12830 51
+ 1 12861
+ 12847 51
+ 5 12863
= 12864 8
= 12863 1
+ 51 12829
+ 1 12867
spec 10941 12829 10943
+ 12829 51
+ 1 12870
+ 12846 51
+ 5 12872
= 12873 8
= 12872 1
+ 51 12828
+ 1 12876
spec 10941 12828 10943
+ 12828 51
+ 1 12879
+ 12845 51
+ 5 12881
= 12882 8
= 12881 1
+ 51 12827
+ 12817 12885
+ 508 416
+ 508 1
+ 51 12888
= 12887 12889
+ 11439 8
+ 11439 1
+ 5 12892
= 12891 12893
all 12894
spec 34 12817 1764
spec 12895 51 12896
spec 12890 12827 12897
+ 12827 51
+ 12817 12899
+ 12844 51
+ 508 12901
= 12902 12888
= 12901 1
+ 51 12826
+ 12817 12905
spec 12890 12826 12897
+ 12826 51
+ 12817 12908
+ 12843 51
+ 508 12910
= 12911 12888
= 12910 1
+ 51 12818
+ 12817 12914
spec 12890 12818 12897
+ 12818 51
+ 12817 12917
+ 509 51
+ 508 12919
= 12920 12888
+ 509 1
+ 1 509
= 12922 12923
spec 15 12818 1764
spec 12924 51 12925
refl 12918
law 12927
subst 12921 12917 12914 12926 12928
+ 12843 1
+ 508 12922
= 12930 12931
+ 11439 5
+ 12933 1
= 12934 12891
all 12935
spec 23 12817 1764
spec 12936 12818 12937
spec 12932 51 12938
subst 12913 12918 12915 12929 12939
subst 12913 12915 12905 12916 12940
refl 12909
law 12942
subst 12912 12908 12905 12941 12943
+ 12844 1
+ 508 12930
= 12945 12946
spec 12936 12826 12937
spec 12947 51 12948
subst 12904 12909 12906 12944 12949
subst 12904 12906 12885 12907 12950
refl 12900
law 12952
subst 12903 12899 12885 12951 12953
+ 12845 1
+ 508 12945
= 12955 12956
spec 12936 12827 12937
spec 12957 51 12958
subst 12884 12900 12886 12954 12959
subst 12884 12886 12876 12898 12960
refl 12880
law 12962
subst 12883 12879 12876 12961 12963
+ 12846 1
+ 5 12955
= 12965 12966
spec 22 12828 9400
spec 12967 51 12968
subst 12875 12880 12877 12964 12969
subst 12875 12877 12867 12878 12970
refl 12871
law 12972
subst 12874 12870 12867 12971 12973
+ 12847 1
+ 5 12965
= 12975 12976
spec 22 12829 9400
spec 12977 51 12978
subst 12866 12871 12868 12974 12979
subst 12866 12868 12858 12869 12980
refl 12862
law 12982
subst 12865 12861 12858 12981 12983
+ 12848 1
+ 5 12975
= 12985 12986
spec 22 12830 9400
spec 12987 51 12988
subst 12857 12862 12859 12984 12989
subst 12857 12859 12832 12860 12990
refl 12853
law 12992
subst 12856 12852 12832 12991 12993
+ 12849 1
+ 51 12985
= 12995 12996
spec 11488 12831 11489
spec 12997 51 12998
subst 12851 12853 12833 12994 12999
s 12832
= 1 12850
+ 12832 0
s 13003
+ 12849 0
s 13005
= 13006 193
add0 12832
law 13008
refl 13004
law 13010
subst 13007 13003 12832 13009 13011
addS 12832 0
law 13013
subst 12851 13004 13001 13012 13014
refl 12842
law 13016
subst 13002 12842 13001 13015 13017
= 12839 193
= 12838 1
+ 1 12817
+ 1 13021
+ 51 13022
* 416 13023
+ 5 508
+ 5 13025
+ 51 13026
* 9619 13027
= 13028 1
+ 1 12827
+ 13023 13030
+ 5 12844
+ 13027 13032
= 13033 1
+ 13022 13030
+ 51 13035
+ 13026 13032
+ 51 13037
= 13038 416
= 13037 1
+ 13021 13030
+ 1 13041
+ 13025 13032
+ 5 13043
= 13044 8
= 13043 1
+ 12817 13030
+ 1 13047
+ 508 13032
+ 5 13049
= 13050 8
+ 508 8
+ 5 12888
= 13052 13053
spec 12895 1 12896
spec 13054 12827 13055
refl 13048
law 13057
subst 13051 13047 12829 13056 13058
+ 13025 1
= 13060 13053
spec 22 12817 9400
spec 13061 13030 13062
subst 13046 13048 12830 13059 13063
refl 13042
law 13065
subst 13045 13041 12830 13064 13066
+ 13026 1
+ 5 13060
= 13068 13069
spec 22 13021 9400
spec 13070 13030 13071
subst 13040 13042 12831 13067 13072
refl 13036
law 13074
subst 13039 13035 12831 13073 13075
+ 13027 1
+ 51 13068
= 13077 13078
spec 11488 13022 11489
spec 13079 13030 13080
subst 13034 13036 12832 13076 13081
* 51 13023
* 1 13023
+ 13083 13084
* 51 13027
* 5 13027
+ 13086 13087
= 13088 1
+ 13023 13084
+ 13027 13087
= 13091 13077
= 13087 1
* 1 13022
+ 52 13094
* 5 13026
+ 9451 13096
= 13097 1
+ 1 13094
+ 5 13096
= 13100 8
= 13096 1
* 1 13021
+ 12817 13103
* 5 13025
+ 508 13105
= 13106 12888
* 5 8
+ 508 59
= 13108 13109
spec 73 1 9505
spec 13110 12817 13111
refl 13104
law 13113
subst 13107 13103 12826 13112 13114
spec 13110 13021 13111
subst 13102 13104 12827 13115 13116
refl 13099
law 13118
subst 13101 13094 12827 13117 13119
+ 1 13096
= 13097 13121
refl 13095
law 13123
subst 13122 52 1 9513 13124
subst 13098 13099 13030 13120 13125
spec 9520 13022 9521
subst 13093 13095 13030 13126 13127
refl 13090
law 13129
subst 13092 13084 13030 13128 13130
+ 1 13087
= 13088 13132
= 13086 1
* 51 13022
+ 11603 13135
* 51 13026
+ 11603 13137
= 13138 1
+ 51 13135
+ 51 13137
= 13141 416
= 13137 1
* 51 13021
+ 55 13144
* 51 13025
+ 362 13146
= 13147 1
+ 1 13144
+ 5 13146
= 13150 8
= 13146 1
* 51 12817
+ 55 13153
* 51 508
+ 362 13155
= 13156 1
+ 1 13153
+ 5 13155
= 13159 8
spec 56 12817 1764
refl 13158
law 13162
subst 13160 13153 12817 13161 13163
+ 1 13155
= 13156 13165
refl 13154
law 13167
subst 13166 55 1 10015 13168
subst 13157 13158 13021 13164 13169
spec 10909 1 10910
spec 10908 12817 13171
subst 13152 13154 13021 13170 13172
refl 13149
law 13174
subst 13151 13144 13021 13173 13175
+ 1 13146
= 13147 13177
refl 13145
law 13179
subst 13178 55 1 10015 13180
subst 13148 13149 13022 13176 13181
spec 10908 13021 13171
subst 13143 13145 13022 13182 13183
refl 13140
law 13185
subst 13142 13135 13022 13184 13186
+ 1 13137
= 13138 13188
refl 13136
law 13190
subst 13189 11603 51 11618 13191
subst 13139 13140 13023 13187 13192
spec 11625 13022 11626
subst 13134 13136 13023 13193 13194
refl 13085
law 13196
subst 13133 13083 13023 13195 13197
subst 13089 13090 13031 13131 13198
spec 9623 1 9624
spec 9622 13023 13200
subst 13029 13085 13031 13199 13201
subst 13029 13031 12832 13082 13202
* 416 12834
* 9619 12837
= 13205 9620
= 12837 1
* 416 416
* 9619 9619
= 13209 1
+ 416 13021
spec 11487 13021 12066
* 1 416
+ 11623 13213
* 51 9619
* 5 9619
+ 13215 13216
= 13217 1
+ 416 13213
+ 9619 13216
= 13220 11486
= 13216 1
+ 52 12817
+ 9451 508
+ 1 508
= 13224 13225
refl 13223
law 13227
subst 13226 52 1 9513 13228
spec 9520 1 9521
subst 13222 13223 13021 13229 13230
refl 13219
law 13232
subst 13221 13213 13021 13231 13233
+ 1 13216
= 13217 13235
= 13215 1
+ 11603 362
= 13238 1
+ 51 55
+ 51 362
= 13241 416
refl 13240
law 13243
subst 13242 55 1 10015 13244
+ 1 362
= 13238 13246
refl 11624
law 13248
subst 13247 11603 51 11618 13249
subst 13239 13240 416 13245 13250
spec 11625 1 11626
subst 13237 11624 416 13251 13252
refl 13214
law 13254
subst 13236 11623 416 13253 13255
subst 13218 13219 13211 13234 13256
spec 9622 416 13200
subst 13210 13214 13211 13257 13258
subst 13210 13211 13023 13212 13259
* 416 193
* 9619 6
= 13262 9620
refl 13261
law 13264
subst 13263 193 416 12089 13265
* 1 6
= 12837 13267
refl 12834
law 13269
subst 13268 193 416 12089 13270
subst 13207 13261 13208 13266 13271
subst 13207 13208 13023 13260 13272
refl 13204
law 13274
subst 13206 12834 13023 13273 13275
* 1 12837
= 12838 13277
refl 12835
law 13279
subst 13278 193 416 12089 13280
subst 13020 13204 13024 13276 13281
subst 13020 13024 12832 13203 13282
refl 12836
law 13284
subst 13019 12835 12832 13283 13285
subst 12841 13001 12842 13018 13286
subst 12841 12842 12833 13000 13287
subst 12840 12836 12833 13288 13285
+ 51 416
+ 51 13021
* 13290 13291
+ 51 9619
+ 51 13025
* 13293 13294
= 13295 1
+ 1 13030
+ 51 13297
+ 13291 13298
+ 5 13032
+ 51 13300
+ 13294 13301
= 13302 1
+ 13021 13298
+ 51 13304
+ 13025 13301
+ 51 13306
= 13307 416
= 13306 1
+ 12817 13298
+ 1 13310
+ 508 13301
+ 5 13312
= 13313 8
= 13312 1
+ 12817 13297
+ 51 13316
+ 508 13300
+ 51 13318
= 13319 416
= 13318 1
spec 13054 13030 13055
subst 13321 13048 12830 13059 13322
refl 13317
law 13324
subst 13320 13316 12830 13323 13325
spec 12890 13297 12897
subst 13315 13317 12858 13326 13327
refl 13311
law 13329
subst 13314 13310 12858 13328 13330
spec 13061 13298 13062
subst 13309 13311 12859 13331 13332
subst 13309 12859 12832 12860 13333
refl 13305
law 13335
subst 13308 13304 12832 13334 13336
+ 13294 1
+ 51 13060
= 13338 13339
spec 11488 13021 11489
spec 13340 13298 13341
subst 13303 13305 12833 13337 13342
* 51 13291
* 416 13291
+ 13344 13345
* 51 13294
* 9619 13294
+ 13347 13348
= 13349 1
+ 13291 13345
+ 13294 13348
= 13352 13338
= 13348 1
+ 1 12826
+ 13291 13355
+ 5 12843
+ 13294 13357
= 13358 1
+ 13021 13355
+ 51 13360
+ 13025 13357
+ 51 13362
= 13363 416
= 13362 1
+ 12817 13355
+ 1 13366
+ 508 13357
+ 5 13368
= 13369 8
spec 13054 12826 13055
refl 13367
law 13372
subst 13370 13366 13030 13371 13373
spec 13061 13355 13062
subst 13365 13367 13297 13374 13375
refl 13361
law 13377
subst 13364 13360 13297 13376 13378
spec 13340 13355 13341
subst 13359 13361 13298 13379 13380
* 1 13291
+ 13344 13382
* 5 13294
+ 13347 13384
= 13385 1
+ 13291 13382
+ 13294 13384
= 13388 13338
= 13384 1
+ 52 13103
+ 9451 13105
= 13392 1
+ 1 13103
+ 5 13105
= 13395 8
refl 13394
law 13397
subst 13396 13103 12826 13112 13398
+ 1 13105
= 13392 13400
refl 13391
law 13402
subst 13401 52 1 9513 13403
subst 13393 13394 13355 13399 13404
spec 9520 13021 9521
subst 13390 13391 13355 13405 13406
refl 13387
law 13408
subst 13389 13382 13355 13407 13409
+ 1 13384
= 13385 13411
= 13347 1
+ 11603 13144
+ 11603 13146
= 13415 1
+ 51 13144
+ 51 13146
= 13418 416
refl 13417
law 13420
subst 13419 13144 13021 13173 13421
= 13415 13177
refl 13414
law 13424
subst 13423 11603 51 11618 13425
subst 13416 13417 13291 13422 13426
spec 11625 13021 11626
subst 13413 13414 13291 13427 13428
refl 13383
law 13430
subst 13412 13344 13291 13429 13431
subst 13386 13387 13356 13410 13432
spec 9622 13291 13200
subst 13354 13383 13356 13433 13434
subst 13354 13356 13298 13381 13435
refl 13351
law 13437
subst 13353 13345 13298 13436 13438
+ 1 13348
= 13349 13440
refl 13346
law 13442
subst 13441 13344 13291 13429 13443
subst 13350 13351 13299 13439 13444
* 13293 1
+ 55 9620
= 13446 13447
spec 9623 416 9624
spec 13448 13291 13449
subst 13296 13346 13299 13445 13450
subst 13296 13299 12833 13343 13451
* 193 1
s 13453
* 13290 13454
* 13293 12823
= 13456 13446
= 12823 1
+ 13021 51
+ 13025 51
= 13460 1
+ 51 12817
+ 1 13462
spec 10941 12817 10943
+ 12817 51
+ 1 13465
+ 508 51
+ 5 13467
= 13468 8
= 12888 13225
spec 15 12817 1764
spec 13470 51 13471
refl 13466
law 13473
subst 13469 13465 13462 13472 13474
spec 13061 51 13062
subst 13461 13466 13463 13475 13476
subst 13461 13463 13291 13464 13477
s 13021
= 1 13460
+ 13021 0
s 13481
+ 13025 0
s 13483
= 13484 193
add0 13021
law 13486
refl 13482
law 13488
subst 13485 13481 13021 13487 13489
addS 13021 0
law 13491
subst 13461 13482 13479 13490 13492
refl 13459
law 13494
subst 13480 13459 13479 13493 13495
= 12823 193
= 12822 1
* 416 1
* 9619 5
= 13500 1
+ 55 12817
+ 362 508
= 13503 13225
refl 13502
law 13505
subst 13504 55 1 10015 13506
spec 9622 1 13200
subst 13501 13502 13021 13507 13508
= 12822 64
refl 13453
law 13511
subst 13510 193 416 12089 13512
subst 13498 13499 13021 13509 13513
refl 13454
law 13515
subst 13497 13453 13021 13514 13516
subst 13458 13479 13459 13496 13517
subst 13458 13459 13291 13478 13518
refl 13455
law 13520
subst 13457 13454 13291 13519 13521
* 1 12823
= 12824 13523
s 193
= 7038 1
+ 416 51
+ 9619 51
= 13528 1
+ 51 12070
+ 51 12038
= 13531 416
refl 13530
law 13533
subst 13532 12070 416 12072 13534
spec 11487 51 12066
subst 13529 13530 13290 13535 13536
s 416
= 1 13528
+ 416 0
s 13540
+ 9619 0
s 13542
= 13543 193
add0 416
law 13545
refl 13541
law 13547
subst 13544 13540 416 13546 13548
addS 416 0
law 13550
subst 13529 13541 13538 13549 13551
refl 13527
law 13553
subst 13539 13527 13538 13552 13554
= 7038 193
refl 13525
law 13557
subst 13556 193 416 12089 13558
subst 13526 13538 13527 13555 13559
subst 13526 13527 13290 13537 13560
* 13525 13454
refl 13562
law 13563
subst 13524 13525 13290 13561 13564
subst 12825 13455 13292 13522 13565
subst 12825 13292 12833 13452 13566
subst 12825 12833 12836 13289 13567
subst 12820 193 5 12821 13568
mp 12813 12814 13569
intro 13570
mp 12810 1764 13571
intro 13572
gen 13573
mp 196 12804 13574
intro 13575
dne 13576
intro 13577
gen 13578
mp 516 12802 13579
intro 13580
spec 198 1 1764
spec 4228 1 4229
mp 429 13583 1764
subst 2411 1 0 1764 2755
mp 4226 13584 13585
intro 13586
mp 192 13582 13587
intro 13588
gen 13589
mp 507 13581 13590
intro 13591
imp 316 89
all 13593
+ 619 5
= 13595 17
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 340 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
* 193 5
spec 493 13606 1764
spec 13605 17 13607
imp 348 89
all 13609
imp 13610 89
spec 13609 1 1764
= 13595 240
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 340 13617
imp 13618 89
imp 13619 348
* 545 1
+ 13621 5
= 13622 661
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 6510 13627
imp 13628 89
imp 13629 6519
all 13630
= 309 668
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 298 13636
imp 13637 89
= 668 300
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 298 13643
imp 13644 89
imp 13638 13645
all 13646
all 13647
spec 498 112 1764
spec 13648 17 13649
spec 13631 5 13650
spec 13620 1 13651
mp 316 13652 1764
mp 307 13612 13653
intro 13654
mp 13611 1764 13655
intro 13656
gen 13657
mp 13594 13608 13658
intro 13659
dne 13660
gen 13661
gen 13662
gen 13663
mp 505 13592 13664
intro 13665
mp 298 1764 1764
intro 13667
intro 13668
mp 315 1764 13669
intro 13670
dne 13671
mp 298 1764 13672
mp 313 1764 1764
intro 13674
intro 13675
mp 315 1764 13676
intro 13677
dne 13678
spec 331 1 1764
+ 8862 17
= 13681 42
= 619 328
spec 66 294 1764
spec 13683 1 13684
refl 309
law 13686
subst 13682 308 299 13685 13687
= 1 13681
subst 13689 309 127 1764 13687
subst 1777 309 300 13688 13690
mp 301 13680 13691
intro 13692
mp 333 1764 13693
intro 13694
gen 13695
mp 312 13679 13696
intro 13697
dne 13698
mp 304 13673 13699
intro 13700
intro 13701
gen 13702
gen 13703
gen 13704
gen 13705
mp 499 13666 13706
intro 13707
= 279 168
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 278 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 492 13718
all 13719
= 7 168
imp 13721 89
all 13722
imp 13723 89
+ 979 5
= 13725 0
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
imp 13724 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
ind 492
+ 58 0
= 13737 0
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
imp 420 13742
imp 13743 89
spec 13733 0 1764
mp 420 1764 12007
* 193 0
+ 13747 0
= 13748 0
spec 13739 0 1764
* 6 0
+ 13751 0
= 13752 1
mul0 193
law 13754
add0 13747
law 13756
subst 13753 13747 0 13755 13757
mp 13749 13750 13758
intro 13759
mp 13741 13746 13760
intro 13761
mp 13744 13745 13762
intro 13763
mp 13735 13736 13764
+ 249 5
= 13766 261
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 11106 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
mp 486 1764 1764
intro 13777
intro 13778
mp 488 1764 13779
intro 13780
dne 13781
+ 5985 5
= 13783 238
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 11197 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
= 6 261
imp 13794 89
= 6733 238
imp 13796 89
all 13797
imp 13798 89
+ 249 168
= 13800 261
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 13799 13805
imp 13806 89
spec 13791 6 1764
imp 12037 89
= 6738 5
imp 13810 89
all 13811
imp 13812 89
imp 13809 13813
imp 3787 13814
spec 210 6 1764
spec 13815 261 13816
mp 8096 13817 1764
mp 13795 13818 1764
mp 13799 1764 13819
+ 266 6
= 13821 168
spec 13802 1 1764
+ 246 168
= 13824 1
s 279
+ 246 17
s 13827
= 13828 193
refl 13826
law 13830
subst 13829 279 17 1764 13831
addS 266 5
law 13833
subst 13825 13826 168 13832 13834
mp 13822 13823 13835
intro 13836
mp 13804 13820 13837
intro 13838
mp 13807 13808 13839
intro 13840
mp 13793 1764 13841
intro 13842
+ 249 0
= 13844 261
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
imp 6104 13849
imp 13850 89
spec 13791 0 1764
spec 420 112 1764
mp 6104 1764 13853
* 261 193
+ 13855 0
= 13856 168
spec 13846 193 1764
* 238 6
+ 13859 0
= 13860 1
+ 266 261
+ 246 238
= 13863 1
+ 64 1
+ 64 168
= 13865 13866
= 1 238
= 1 168
refl 6
law 13870
subst 13869 6 261 1764 13871
refl 261
law 13873
subst 13868 261 6 13872 13874
+ 58 6
refl 13876
law 13877
subst 13867 6 261 13875 13878
subst 13864 13821 168 13835 13879
mulS 261 1
law 13881
add0 13855
law 13883
subst 13861 13855 13862 13882 13884
subst 13861 13862 168 13880 13885
mp 13857 13858 13886
intro 13887
mp 13848 13854 13888
intro 13889
mp 13851 13852 13890
intro 13891
mp 13793 1764 13892
intro 13893
mp 13795 13843 13894
intro 13895
dne 13896
mp 13793 1764 13897
intro 13898
gen 13899
mp 485 13782 13900
intro 13901
dne 13902
intro 13903
mp 278 1764 1764
intro 13905
intro 13906
mp 488 1764 13907
intro 13908
dne 13909
mp 278 13904 13910
mp 13776 1764 13911
intro 13912
gen 13913
mp 491 1764 13914
intro 13915
dne 13916
intro 13917
gen 13918
mp 13720 13765 13919
gen 13920
mp 494 13708 13921
intro 13922
= 8 261
imp 13924 89
all 13925
imp 13926 89
imp 13927 468
imp 429 13928
all 13929
imp 13930 472
imp 13931 89
imp 13932 89
imp 429 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 480 13938
all 13939
imp 216 89
all 13941
imp 13942 89
imp 13943 468
imp 429 13944
all 13945
imp 13946 200
imp 13947 89
imp 13948 89
imp 429 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
ind 480
= 59 168
imp 13956 89
all 13957
imp 13958 89
imp 13943 13959
imp 429 13960
all 13961
imp 102 89
imp 13962 13963
imp 13964 89
imp 13965 89
imp 420 13966
imp 13967 89
spec 13952 193 1764
= 416 0
imp 13970 89
all 13971
imp 13972 89
spec 181 0 1764
imp 108 429
imp 425 13975
all 13976
spec 125 51 1764
spec 13977 1 13978
spec 13976 0 13979
mp 429 13980 1764
mp 13943 13981 1764
mp 13973 13974 13982
intro 13983
dne 13984
intro 13985
intro 13986
gen 13987
mp 13962 1764 13988
mp 102 13989 8750
intro 13990
mp 13965 13746 13991
intro 13992
mp 13968 13969 13993
intro 13994
mp 13954 13955 13995
= 8 238
imp 13997 89
all 13998
imp 13999 89
imp 14000 468
imp 429 14001
all 14002
imp 710 89
imp 14003 14004
imp 14005 89
imp 14006 89
imp 429 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
* 5 168
= 416 14013
imp 14014 89
all 14015
imp 14016 89
* 17 261
= 59 14018
imp 14019 89
all 14020
imp 14021 89
imp 13927 14022
imp 429 14023
all 14024
= 113 14013
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
imp 14025 14030
imp 14031 89
imp 14032 89
imp 14017 14033
imp 14034 89
spec 14010 13267 1764
= 416 168
imp 14037 89
all 14038
imp 14039 89
spec 436 1 1764
spec 435 6 14041
mp 429 14042 1764
spec 420 5 1764
mp 14040 14043 14044
mp 14017 1764 14045
imp 13869 89
= 70 112
imp 14048 89
all 14049
imp 14050 89
= 70 148
imp 14052 89
all 14053
imp 14054 89
imp 14051 14055
spec 449 1 1764
spec 448 5 14057
spec 14056 168 14058
imp 532 580
imp 429 14060
spec 14061 1 1764
mp 429 14062 1764
spec 451 17 11321
spec 209 168 11319
mp 13927 14065 1764
mp 14047 14066 1764
mp 278 14064 14067
mp 464 14063 14068
mp 468 14059 14069
mp 14022 1764 14070
intro 14071
= 64 14013
spec 14020 5 1764
= 1864 14018
subst 2411 1 168 1764 2755
* 1 261
= 266 14077
spec 66 168 1764
spec 14078 5 14079
subst 14075 168 1 14076 14080
mp 14073 14074 14081
intro 14082
mp 14022 1764 14083
intro 14084
mp 14047 14072 14085
intro 14086
dne 14087
intro 14088
intro 14089
gen 14090
mp 14025 1764 14091
= 8 14013
imp 14093 89
all 14094
imp 14095 89
spec 7883 1 7884
spec 8927 13267 14097
mp 121 14098 1764
spec 459 1 1764
spec 458 6 14100
mp 14040 14101 14044
mp 14096 14099 14102
mp 14029 14092 14103
intro 14104
mp 14032 14046 14105
intro 14106
mp 14035 14036 14107
intro 14108
intro 14109
mp 121 1764 1764
intro 14111
intro 14112
mp 473 1764 14113
intro 14114
dne 14115
mp 121 14110 14116
intro 14117
mp 471 1764 1764
intro 14119
intro 14120
mp 473 1764 14121
intro 14122
dne 14123
mp 471 14118 14124
intro 14125
mp 474 1764 1764
intro 14127
intro 14128
mp 476 1764 14129
intro 14130
dne 14131
mp 474 14126 14132
intro 14133
mp 476 1764 8053
intro 14135
dne 14136
mp 429 14134 14137
intro 14138
mp 477 14139 1764
mp 14012 1764 14140
intro 14141
gen 14142
mp 479 1764 14143
intro 14144
dne 14145
intro 14146
gen 14147
mp 13940 13996 14148
gen 14149
mp 482 13923 14150
intro 14151
+ 9454 1
= 14153 69
imp 14154 89
all 14155
imp 14156 89
= 25 9454
imp 14158 89
all 14159
imp 14160 89
= 113 10296
imp 14162 89
all 14163
imp 14164 89
+ 10296 1
= 14166 5
imp 14167 89
all 14168
imp 14169 89
imp 14170 121
imp 14165 14171
spec 8928 9451 8929
spec 14172 59 14173
= 5 9451
imp 2178 121
spec 110 5 1764
spec 14176 9451 14177
= 1 9454
refl 9451
law 14180
subst 14179 9451 5 9477 14181
mp 14175 14178 14182
mp 14161 14174 14183
= 14166 148
imp 14185 89
all 14186
imp 14187 89
imp 429 14188
imp 11128 14189
= 147 10307
imp 14191 89
all 14192
imp 14193 89
imp 108 14194
imp 8978 14195
all 14196
= 2889 112
imp 14198 89
all 14199
imp 14200 89
+ 4331 1
= 14202 148
imp 14203 89
all 14204
imp 14205 89
imp 108 14206
imp 14201 14207
all 14208
all 14209
spec 157 5 1764
spec 14210 5 14211
spec 14197 51 14212
spec 14190 1 14213
mp 8088 14214 8090
mp 429 14215 1764
mp 14157 14184 14216
intro 14217
gen 14218
gen 14219
mp 460 14152 14220
intro 14221
+ 12040 1
= 14223 12038
imp 14224 89
all 14225
imp 14226 89
= 10174 18
imp 14228 89
all 14229
imp 14230 89
imp 14231 8925
all 14232
spec 166 5 1764
spec 14233 1 14234
spec 164 51 14235
= 169 12038
imp 14237 89
all 14238
imp 14239 89
= 14223 168
imp 14241 89
all 14242
imp 14243 89
+ 10458 1
= 14245 261
imp 14246 89
all 14247
imp 14248 89
= 14245 5
imp 14250 89
all 14251
imp 14252 89
imp 3787 14253
imp 14249 14254
+ 9631 1
= 14256 17
imp 14257 89
all 14258
imp 14259 89
= 14256 5
imp 14261 89
all 14262
imp 14263 89
imp 108 14264
imp 14260 14265
all 14266
spec 125 12038 1764
spec 14267 6 14268
spec 14255 12070 14269
= 12038 6
imp 12042 14253
spec 110 12038 1764
spec 14272 6 14273
subst 13869 6 9619 12059 13871
subst 12042 9619 6 14275 12039
mp 14271 14274 14276
mp 14244 14270 14277
= 7 12038
imp 14279 89
all 14280
imp 14281 89
= 740 168
imp 14283 89
all 14284
imp 14285 89
imp 186 3787
imp 14286 14287
spec 3800 193 3801
spec 14288 12070 14289
mp 173 14290 1764
= 193 12070
imp 12069 186
spec 110 193 1764
spec 14293 12070 14294
subst 12073 12070 416 12072 12087
subst 12069 416 12070 14296 12089
mp 14292 14295 14297
mp 14282 14291 14298
mp 14240 14278 14299
mp 14227 14236 14300
intro 14301
gen 14302
gen 14303
mp 453 14222 14304
intro 14305
= 9958 517
imp 14307 89
all 14308
imp 14309 89
* 112 64
= 14311 69
spec 14308 64 1764
* 127 4326
= 14314 1
* 438 5
* 10307 17
= 14317 1864
refl 14316
law 14319
subst 14318 438 17 1764 14320
= 1 14317
spec 10814 1 10815
spec 10342 5 14323
subst 14322 14316 14311 14324 14320
subst 14315 14316 69 14321 14325
mp 14312 14313 14326
intro 14327
mp 14310 1764 14328
intro 14329
gen 14330
mp 441 1764 14331
intro 14332
dne 14333
intro 14334
gen 14335
gen 14336
gen 14337
mp 450 14306 14338
intro 14339
+ 11603 1
= 14341 69
imp 14342 89
all 14343
imp 14344 89
= 416 11603
imp 14346 89
all 14347
imp 14348 89
= 14341 5
imp 14350 89
all 14351
imp 14352 89
imp 14353 429
imp 14349 14354
spec 13977 11603 13978
spec 14355 59 14356
= 51 11603
= 51 1
imp 14359 429
spec 110 51 1764
spec 14360 11603 14361
= 1 11603
refl 11603
law 14364
subst 14363 11603 51 11618 14365
mp 14358 14362 14366
mp 14349 14357 14367
= 14341 148
imp 14369 89
all 14370
imp 14371 89
imp 429 14372
imp 642 14373
= 8989 10307
imp 14375 89
all 14376
imp 14377 89
imp 108 14378
imp 528 14379
all 14380
spec 9004 5 9005
spec 14381 51 14382
spec 14374 1 14383
mp 425 14384 1764
mp 429 14385 1764
mp 14345 14368 14386
intro 14387
intro 14388
gen 14389
gen 14390
mp 437 14340 14391
intro 14392
imp 97 420
spec 175 0 1764
spec 14394 1 14395
mp 97 14396 11088
gen 14397
mp 421 14393 14398
intro 14399
= 51 369
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 367 14405
imp 14406 89
= 51 300
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
imp 298 14412
imp 14413 89
= 51 392
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 390 14419
imp 14420 89
imp 14414 14421
imp 380 14422
all 14423
all 14424
imp 14407 89
imp 14425 14426
imp 14427 89
imp 14428 89
imp 14407 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
spec 413 51 1764
s 11603
= 361 14436
imp 14437 89
all 14438
imp 14439 89
* 1 14436
+ 14441 51
= 51 14442
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
imp 14440 14447
imp 14448 89
* 168 51
s 14450
= 7 14451
imp 14452 89
all 14453
imp 14454 89
* 1 14451
+ 14456 5
= 51 14457
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 14455 14462
imp 14463 89
* 384 51
s 14465
= 383 14466
imp 14467 89
all 14468
imp 14469 89
* 1 14466
+ 14471 381
= 51 14472
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 14470 14477
imp 14478 89
imp 14464 14479
imp 380 14480
all 14481
all 14482
imp 14449 89
imp 14483 14484
imp 14485 89
imp 14486 89
imp 14449 14487
imp 14488 89
spec 14432 51 1764
+ 360 0
= 14491 14436
spec 14438 0 1764
= 14491 1
+ 51 51
= 1 14436
= 14436 1
= 1 14495
= 14495 1
+ 51 0
s 14500
= 14501 193
add0 51
law 14503
refl 14501
law 14505
subst 14502 14500 51 14504 14506
addS 51 0
law 14508
subst 14499 14501 360 14507 14509
refl 14495
law 14511
subst 14498 14495 360 14510 14512
= 14436 193
refl 14436
law 14515
subst 14514 11603 51 11618 14516
subst 14497 360 14495 14513 14517
subst 14496 14436 14495 14518 14516
+ 14495 0
add0 14495
law 14521
= 14491 12075
refl 14491
law 14524
subst 14523 360 14495 14513 14525
subst 14494 14520 14495 14522 14526
subst 14494 14495 14436 14519 14527
mp 14492 14493 14528
intro 14529
mp 14440 1764 14530
* 0 14436
+ 14532 51
= 51 14533
spec 14444 0 1764
= 1 14533
= 14533 1
+ 0 51
spec 3 51 1764
= 14533 12070
= 14532 1
* 0 14495
spec 49 14495 1764
= 14532 48
refl 14532
law 14545
subst 14544 14436 14495 14518 14546
subst 14541 14542 0 14543 14547
refl 14533
law 14549
subst 14540 14532 0 14548 14550
subst 14537 14538 51 14539 14551
subst 14536 14533 51 14552 14550
mp 14534 14535 14553
intro 14554
mp 14446 14531 14555
intro 14556
mp 14449 1764 14557
mp 14483 1764 8152
mp 14449 14559 14557
intro 14560
mp 14486 14558 14561
intro 14562
mp 14489 14490 14563
intro 14564
mp 14434 14435 14565
intro 14566
mp 415 14400 14567
intro 14568
imp 204 89
spec 236 1 1764
spec 235 5 14571
mp 14570 14572 1764
mp 186 1764 14573
intro 14574
dne 14575
intro 14576
gen 14577
gen 14578
mp 359 14569 14579
intro 14580
+ 619 17
= 14582 240
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
imp 327 14587
imp 14588 89
+ 9030 112
= 14590 661
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
imp 8843 14595
imp 14596 89
= 7 8196
imp 14598 89
all 14599
imp 14600 89
+ 9030 5
= 14602 661
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 14601 14607
imp 14608 89
imp 14609 2178
imp 14597 14610
+ 9042 17
= 14612 668
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
imp 8235 14617
imp 14618 89
= 7 8231
imp 14620 89
all 14621
imp 14622 89
+ 9042 5
= 14624 668
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 14623 14629
imp 14630 89
imp 14631 104
imp 14619 14632
all 14633
= 267 765
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 265 14639
imp 14640 89
= 279 765
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 278 14646
imp 14647 89
imp 14648 104
imp 14641 14649
all 14650
all 14651
spec 291 127 1764
spec 14652 293 14653
spec 14634 5 14654
spec 14611 1 14655
+ 8201 5
= 661 14657
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
imp 14601 14662
imp 14663 89
imp 14664 14609
+ 9064 5
= 14666 668
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 667 14671
imp 14672 89
imp 677 14673
all 14674
= 765 300
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
imp 298 14680
imp 14681 89
= 309 765
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
imp 298 14687
imp 14688 89
imp 14682 14689
all 14690
all 14691
spec 320 127 1764
spec 14692 112 14693
spec 14675 17 14694
spec 14665 5 14695
mp 336 14696 1764
mp 14589 14656 14697
spec 14665 1 14695
mp 348 14699 1764
mp 13619 14698 14700
intro 14701
intro 14702
gen 14703
gen 14704
gen 14705
gen 14706
gen 14707
mp 355 14581 14708
intro 14709
mp 306 1764 13669
intro 14711
dne 14712
mp 298 1764 14713
spec 14584 1 1764
= 13681 1
subst 14716 300 127 8780 13688
mp 310 14715 14717
intro 14718
mp 14586 1764 14719
intro 14720
gen 14721
mp 303 8773 14722
intro 14723
dne 14724
mp 313 14714 14725
intro 14726
intro 14727
gen 14728
gen 14729
gen 14730
gen 14731
mp 321 14710 14732
intro 14733
imp 251 89
all 14735
= 247 13827
= 5732 2872
imp 14738 4214
spec 5741 17 5742
spec 14739 246 14740
+ 3588 127
= 14742 1
+ 5985 112
+ 3588 112
= 14744 14745
imp 464 2178
imp 121 14747
spec 214 5 1764
spec 14748 1 14749
= 740 241
imp 14751 89
all 14752
imp 14753 89
= 239 848
imp 14755 89
all 14756
imp 14757 89
+ 952 112
= 14759 661
+ 5985 127
= 14761 661
imp 14762 204
imp 14760 14763
imp 14758 14764
= 1046 1022
imp 14766 89
all 14767
imp 14768 89
+ 1120 127
= 14770 668
* 848 1
+ 14772 240
= 14773 668
imp 14774 204
imp 14771 14775
imp 14769 14776
all 14777
= 3954 1222
imp 14779 89
all 14780
imp 14781 89
+ 3177 240
= 14783 765
* 1022 1
+ 14785 17
= 14786 765
imp 14787 204
imp 14784 14788
imp 14782 14789
all 14790
all 14791
= 239 1187
imp 14793 89
all 14794
imp 14795 89
+ 1223 112
= 14797 798
* 1222 1
+ 14799 17
= 14800 798
imp 14801 204
imp 14798 14802
imp 14796 14803
all 14804
all 14805
all 14806
= 247 1036
= 250 1036
imp 14809 204
imp 14808 14810
imp 245 14811
all 14812
all 14813
all 14814
all 14815
spec 259 240 1764
spec 14816 127 14817
spec 14807 17 14818
spec 14792 112 14819
spec 14778 1 14820
spec 14765 5 14821
mp 14754 14822 1764
mp 251 14823 1764
mp 248 14824 1764
mp 108 14750 14825
= 1046 848
imp 14827 89
all 14828
imp 14829 89
= 14742 661
= 14744 661
imp 14832 464
imp 14831 14833
imp 14830 14834
= 3954 1022
imp 14836 89
all 14837
imp 14838 89
+ 1120 240
= 14840 668
+ 14772 127
= 14842 668
imp 14843 204
imp 14841 14844
imp 14839 14845
all 14846
= 1023 1222
imp 14848 89
all 14849
imp 14850 89
+ 3177 661
= 14852 765
imp 14853 14788
imp 14851 14854
all 14855
all 14856
spec 14807 112 14818
spec 14857 17 14858
spec 14847 5 14859
spec 14835 1 14860
mp 245 14861 1764
mp 248 14862 1764
mp 251 14863 1764
mp 204 14826 14864
subst 2004 5 1 14865 2408
subst 2411 1 5 14866 2755
refl 13827
law 14868
subst 14746 5 1 14867 14869
= 1 14759
refl 250
law 14872
subst 14871 250 240 1764 14873
subst 5633 250 13827 14870 14874
subst 14743 240 13827 14875 1764
mp 14737 14741 14876
mp 3425 1764 14877
intro 14878
gen 14879
mp 14736 1764 14880
intro 14881
dne 14882
mp 37 1764 14883
intro 14884
gen 14885
mp 270 1764 14886
intro 14887
dne 14888
intro 14889
mp 283 1764 1764
intro 14891
intro 14892
mp 285 1764 14893
intro 14894
dne 14895
mp 283 14890 14896
intro 14897
mp 285 1764 13907
intro 14899
dne 14900
mp 278 14898 14901
intro 14902
mp 286 14903 1764
intro 14904
mp 271 1764 1764
intro 14906
intro 14907
mp 273 1764 14908
intro 14909
dne 14910
mp 271 14905 14911
intro 14912
mp 265 1764 1764
intro 14914
intro 14915
mp 273 1764 14916
intro 14917
dne 14918
mp 265 14913 14919
intro 14920
mp 274 14921 1764
intro 14922
intro 14923
gen 14924
gen 14925
gen 14926
gen 14927
mp 292 14734 14928
intro 14929
s 14742
+ 14931 1
= 14932 14742
imp 14933 89
all 14934
imp 14935 89
spec 181 247 1764
+ 14759 1
= 14938 14742
imp 14939 89
all 14940
imp 14941 89
= 14932 14759
imp 14943 89
all 14944
imp 14945 89
+ 3959 240
s 14947
+ 14948 1
* 848 17
+ 14950 127
= 14949 14951
imp 14952 89
all 14953
imp 14954 89
+ 14951 1
= 14956 5
imp 14957 89
all 14958
imp 14959 89
= 14949 5
imp 14961 89
all 14962
imp 14963 89
imp 14960 14964
imp 14955 14965
* 1022 127
+ 14967 661
s 14968
+ 14969 1
= 14970 17
imp 14971 89
all 14972
imp 14973 89
= 14970 5
imp 14975 89
all 14976
imp 14977 89
imp 108 14978
imp 14974 14979
all 14980
s 247
spec 125 14982 1764
spec 14981 250 14983
spec 14966 247 14984
+ 3588 241
+ 14986 1
= 14987 14759
imp 14988 89
all 14989
imp 14990 89
= 14932 14986
imp 14992 89
all 14993
imp 14994 89
+ 3959 848
= 14949 14996
imp 14997 89
all 14998
imp 14999 89
+ 14996 1
= 15001 5
imp 15002 89
all 15003
imp 15004 89
imp 15005 14964
imp 15000 15006
spec 14981 13863 14983
spec 15007 250 15008
+ 3588 238
+ 15010 1
= 15011 14986
imp 15012 89
all 15013
imp 15014 89
= 14932 15010
imp 15016 89
all 15017
imp 15018 89
+ 3959 241
= 14949 15020
imp 15021 89
all 15022
imp 15023 89
+ 15020 1
= 15025 5
imp 15026 89
all 15027
imp 15028 89
imp 15029 14964
imp 15024 15030
+ 246 261
spec 14981 15032 14983
spec 15031 13863 15033
= 14982 15032
= 14931 1
imp 15036 14964
spec 110 14982 1764
spec 15037 15032 15038
= 1 15010
addS 246 112
law 15041
refl 15032
law 15043
subst 15040 15032 14982 15042 15044
mp 15035 15039 15045
mp 15019 15034 15046
+ 3588 1
= 15048 3588
imp 15049 89
all 15050
imp 15051 89
+ 3959 1
= 15053 3959
imp 15054 89
all 15055
imp 15056 89
+ 3959 5
= 15025 15058
imp 15059 89
all 15060
imp 15061 89
imp 4194 15062
imp 15057 15063
+ 14967 1
= 15065 14967
imp 15066 89
all 15067
imp 15068 89
+ 14967 17
+ 15070 1
+ 14967 5
= 15071 15072
imp 15073 89
all 15074
imp 15075 89
imp 108 15076
imp 15069 15077
all 15078
+ 7198 1
= 15080 112
imp 15081 89
all 15082
imp 15083 89
+ 7198 17
+ 15085 1
= 15086 135
imp 15087 89
all 15088
imp 15089 89
imp 108 15090
imp 15084 15091
all 15092
all 15093
spec 144 246 1764
spec 15094 246 15095
spec 15079 261 15096
spec 15064 238 15097
spec 92 246 1764
mp 15052 15098 15099
mp 245 15100 1764
mp 15015 15047 15101
mp 14995 15009 15102
+ 952 1
= 15104 14759
imp 15105 89
all 15106
imp 15107 89
= 14987 952
imp 15109 89
all 15110
imp 15111 89
= 15001 14950
imp 15113 89
all 15114
imp 15115 89
+ 14950 1
= 15117 5
imp 15118 89
all 15119
imp 15120 89
imp 15121 15005
imp 15116 15122
+ 14967 1022
+ 15124 1
= 15125 17
imp 15126 89
all 15127
imp 15128 89
= 15125 5
imp 15130 89
all 15131
imp 15132 89
imp 108 15133
imp 15129 15134
all 15135
spec 125 13863 1764
spec 15136 249 15137
spec 15123 250 15138
* 241 168
+ 15140 1
= 15141 952
imp 15142 89
all 15143
imp 15144 89
= 14987 15140
imp 15146 89
all 15147
imp 15148 89
* 848 261
= 15001 15150
imp 15151 89
all 15152
imp 15153 89
+ 15150 1
= 15155 5
imp 15156 89
all 15157
imp 15158 89
imp 15159 15005
imp 15154 15160
spec 15136 13859 15137
spec 15161 249 15162
= 13863 13859
= 14986 1
imp 15165 15005
spec 110 13863 1764
spec 15166 13859 15167
= 1 15140
mulS 238 5
law 15170
refl 13859
law 15172
subst 15169 13859 13863 15171 15173
mp 15164 15168 15174
mp 15149 15163 15175
= 15155 1120
imp 15177 89
all 15178
imp 15179 89
imp 3787 15180
imp 3958 15181
= 1023 1022
imp 15183 89
all 15184
imp 15185 89
* 1022 17
+ 15187 1
= 15188 3177
imp 15189 89
all 15190
imp 15191 89
imp 108 15192
imp 15186 15193
all 15194
= 2419 112
imp 15196 89
all 15197
imp 15198 89
* 1222 17
+ 15200 1
= 15201 148
imp 15202 89
all 15203
imp 15204 89
imp 108 15205
imp 15199 15206
all 15207
all 15208
spec 157 238 1764
spec 15209 238 15210
spec 15195 6 15211
spec 15182 1 15212
mp 3953 15213 3992
mp 186 15214 1764
mp 15145 15176 15215
mp 15112 15139 15216
= 250 250
spec 15106 17 1764
mp 15218 15219 14873
intro 15220
mp 15108 15217 15221
mp 14991 15103 15222
mp 14946 14985 15223
= 250 247
= 14759 1
imp 15226 14960
spec 110 250 1764
spec 15227 247 15228
= 1 14742
refl 247
law 15231
subst 15230 247 240 1764 15232
subst 15226 240 247 15233 1764
mp 15225 15229 15234
mp 14942 15224 15235
mp 14936 14937 15236
intro 15237
mp 186 15238 14573
intro 15239
dne 15240
intro 15241
intro 15242
intro 15243
gen 15244
gen 15245
gen 15246
gen 15247
gen 15248
gen 15249
mp 260 14930 15250
intro 15251
imp 2411 89
spec 209 5 11319
imp 472 464
spec 206 5 1764
spec 15255 1 15256
mp 200 15257 1764
mp 204 15254 15258
spec 14176 1 14177
subst 2411 1 5 1764 2755
mp 104 15260 15261
mp 108 1764 15262
intro 15263
mp 15253 15259 15264
intro 15265
gen 15266
gen 15267
mp 237 15252 15268
intro 15269
imp 117 89
= 221 220
* 112 193
= 220 15273
= 17 112
imp 15274 15275
imp 1311 15276
= 15273 221
imp 15278 2874
imp 8925 15279
all 15280
spec 226 5 1764
spec 15281 17 15282
spec 15277 1 15283
imp 14004 532
spec 206 17 1764
spec 15285 5 15286
mp 15271 15287 1764
mp 543 15284 15288
* 112 6
= 1 15290
refl 220
law 15292
subst 15291 220 221 1764 15293
mp 15272 15289 15294
subst 2004 5 17 15295 2408
mp 37 1764 15296
intro 15297
= 15273 220
imp 15299 3425
imp 132 15300
* 127 193
= 15302 221
= 127 5
imp 15303 15304
imp 7880 15305
all 15306
spec 226 17 1764
spec 15307 5 15308
spec 15301 1 15309
mp 117 15310 1764
mp 222 15311 1764
mp 37 1764 15312
intro 15313
mp 15271 15298 15314
intro 15315
dne 15316
intro 15317
gen 15318
gen 15319
gen 15320
mp 230 15270 15321
intro 15322
= 13267 0
= 127 128
= 1 9637
refl 10462
law 15327
subst 15326 10462 112 10466 15328
subst 15325 0 1 13585 15329
subst 2701 113 17 1764 15330
intro 15331
= 13865 0
= 10125 0
imp 15334 191
spec 218 64 1764
spec 15335 1 15336
+ 4326 5
= 15338 1
= 1 14013
mulS 1 5
law 15341
refl 13267
law 15343
subst 15340 13267 13865 15342 15344
subst 15339 13267 0 1764 15345
mp 15333 15337 15346
mp 191 15332 15347
intro 15348
+ 15290 13267
+ 15290 0
= 15350 15351
+ 1 14013
= 15353 12075
= 14013 0
imp 15354 15355
+ 1 14018
= 15357 13
= 14018 5
imp 15358 15359
all 15360
spec 46 13267 1764
spec 15361 0 15362
spec 15356 15290 15363
* 127 168
+ 15365 14013
= 15366 1
* 113 6
* 7695 168
= 15369 1
* 17 6
* 112 168
= 15372 1
+ 15365 0
= 1 15374
add0 15290
law 15376
refl 15351
law 15378
subst 15375 15351 15290 15377 15379
= 1 15365
refl 15290
law 15382
subst 15381 15290 15371 1764 15383
subst 15373 15290 15351 15380 15384
* 1 168
= 15369 15386
refl 15368
law 15388
subst 15387 113 17 1764 15389
subst 15370 15371 15351 15385 15390
+ 10084 112
+ 64 15392
+ 1 15393
= 1 15369
* 2872 9619
+ 5 127
* 15397 12022
= 15398 1
+ 1 64
+ 15400 15392
+ 12302 1
+ 5 10125
= 15402 15403
spec 22 64 9400
spec 15404 15392 15405
* 1 9619
* 112 9619
+ 15407 15408
* 5 12022
* 127 12022
+ 15410 15411
= 15412 1
+ 15400 15408
+ 12302 15411
= 15415 15402
= 15411 1
+ 112 10084
spec 9856 10084 9857
+ 10296 148
* 127 51
+ 15421 146
= 15422 1
+ 112 148
+ 127 146
= 15425 128
refl 15424
law 15427
subst 15426 148 10084 10839 15428
= 15422 12612
spec 53 112 1764
refl 15420
law 15432
subst 15430 10296 112 15431 15433
subst 15423 15424 15418 15429 15434
* 127 416
+ 15421 9958
= 15436 15437
spec 12380 51 12381
spec 15438 5 15439
subst 15417 15420 15418 15435 15440
subst 15417 15418 15392 15419 15441
refl 15414
law 15443
subst 15416 15408 15392 15442 15444
+ 1 15411
= 15412 15446
= 15410 1
+ 52 64
+ 9451 4326
+ 1 4326
= 15450 15451
refl 15449
law 15453
subst 15452 52 1 9513 15454
spec 9520 5 9521
subst 15448 15449 15400 15455 15456
refl 15409
law 15458
subst 15447 15407 15400 15457 15459
subst 15413 15414 15401 15445 15460
* 15397 1
+ 59 9958
= 15462 15463
spec 79 112 9531
spec 15464 9619 15465
subst 15399 15409 15401 15461 15466
subst 15399 15401 15394 15406 15467
* 2872 6
* 15397 168
= 15470 15462
refl 15469
law 15472
subst 15471 6 9619 12059 15473
spec 9856 1 9857
subst 15387 113 2872 15475 15389
subst 15370 15469 15396 15474 15476
subst 15370 15396 15394 15468 15477
subst 15395 15368 15394 15478 15389
+ 15392 15400
+ 10107 127
+ 15481 12302
= 15482 1
+ 64 112
+ 1 15484
+ 10084 15485
+ 4326 127
+ 5 15487
+ 10107 15488
= 15489 1
+ 10084 15484
+ 1 15491
+ 10107 15487
+ 5 15493
= 15494 8
+ 10107 10125
+ 4326 11473
= 15496 15497
spec 12504 64 12505
spec 15498 112 15499
refl 15492
law 15501
subst 15495 15491 15393 15500 15502
spec 12504 1 12505
spec 11475 15484 15504
subst 15490 15492 15394 15503 15505
+ 112 15400
+ 10084 15507
+ 127 12302
+ 10107 15509
= 15510 11473
= 15509 1
+ 112 64
+ 1 15513
+ 127 4326
+ 5 15515
= 15516 8
spec 9856 64 9857
refl 15514
law 15519
subst 15517 15513 15484 15518 15520
spec 9878 64 9879
subst 15512 15514 15485 15521 15522
refl 15508
law 15524
subst 15511 15507 15485 15523 15525
+ 15481 1
+ 10107 128
= 15527 15528
+ 10222 5
+ 15530 1
= 15531 12500
all 15532
spec 23 10084 1764
spec 15533 112 15534
spec 15529 15400 15535
subst 15483 15508 15486 15526 15536
subst 15483 15486 15394 15506 15537
+ 15392 13267
+ 15481 14013
= 15540 15527
= 14013 1
= 14013 59
subst 15543 6 9619 12059 15344
subst 15542 15407 15400 15457 15544
refl 15539
law 15546
subst 15541 13267 15400 15545 15547
= 15366 15353
= 15365 1
= 15365 9958
subst 15551 6 9619 12059 15383
subst 15550 15408 15392 15442 15552
refl 15350
law 15554
subst 15549 15290 15392 15553 15555
subst 15367 15539 15480 15548 15556
subst 15367 15480 15394 15538 15557
subst 15367 15394 15368 15479 15558
subst 15367 15368 15351 15391 15559
mp 15352 15364 15560
mp 15324 15349 15561
mp 3425 1764 15562
intro 15563
gen 15564
mp 116 1764 15565
intro 15566
dne 15567
intro 15568
intro 15569
gen 15570
gen 15571
gen 15572
mp 227 15323 15573
intro 15574
+ 5 193
= 15576 0
= 193 0
imp 15577 15578
imp 217 15579
all 15580
= 12075 0
= 0 0
imp 15582 15583
ind 217
refl 0
law 15586
intro 15587
mp 15584 15585 15588
= 9 0
nz 8
law 15591
s 18
= 15593 1
+ 17 6
= 1 15595
addS 5 1
law 15597
refl 15576
law 15599
subst 15596 15576 9 15598 15600
subst 15594 15576 0 1764 15601
mp 15590 15592 15602
intro 15603
dne 15604
intro 15605
intro 15606
gen 15607
mp 15581 15589 15608
gen 15609
mp 219 15575 15610
intro 15611
spec 3800 1 3801
spec 11082 5 15613
spec 7019 1 7020
mp 108 15615 1764
mp 187 15616 1764
mp 186 15614 15617
mp 204 15618 1764
mp 8133 8134 15619
intro 15620
dne 15621
intro 15622
intro 15623
gen 15624
gen 15625
mp 215 15612 15626
intro 15627
mp 192 13582 1764
spec 1303 1 1764
+ 238 5
= 15631 1
= 1 133
refl 135
law 15634
subst 15633 135 17 1764 15635
subst 1867 17 135 15636 2000
= 15631 128
+ 51 2872
+ 112 193
+ 127 6
= 1 15641
= 15641 1
+ 112 416
+ 127 9619
= 15645 1
+ 51 113
+ 51 7695
= 15648 416
refl 15647
law 15650
subst 15649 113 2872 15475 15651
+ 127 416
+ 51 128
= 15653 15654
spec 9868 51 9869
spec 15655 1 15656
subst 15646 15647 15639 15652 15657
= 15641 128
refl 15640
law 15660
subst 15659 193 416 12089 15661
subst 15643 15644 15639 15658 15662
subst 15642 15640 15639 15663 15661
+ 10251 1
+ 9600 5
= 15666 1
+ 9600 1
= 15668 15654
spec 11488 112 11489
spec 15669 1 15670
subst 15667 15647 15639 15652 15671
= 15631 13
refl 740
law 15674
subst 15673 261 10251 10476 15675
subst 15632 15665 15639 15672 15676
subst 15632 15639 15640 15664 15677
subst 15638 193 5 12821 15678
subst 15632 135 17 15637 15679
mp 1264 15630 15680
intro 15681
mp 1305 1764 15682
intro 15683
gen 15684
mp 196 15629 15685
intro 15686
dne 15687
mp 1267 1764 15688
intro 15689
= 112 113
= 1 10462
refl 12045
law 15693
subst 15692 12045 17 12450 15694
subst 15691 0 1 13585 15695
subst 1908 25 5 1764 15696
mp 37 1764 15697
intro 15698
dne 15699
mp 1267 1764 15700
intro 15701
mp 192 15690 15702
intro 15703
dne 15704
mp 1267 1764 15705
intro 15706
gen 15707
mp 107 1764 15708
intro 15709
dne 15710
intro 15711
intro 15712
gen 15713
gen 15714
mp 211 15628 15715
intro 15716
= 8 168
imp 15718 89
all 15719
imp 15720 89
imp 356 15721
all 15722
imp 206 15723
all 15724
imp 97 89
imp 15726 13943
all 15727
ind 206
mp 97 1764 11088
intro 15730
dne 15731
intro 15732
gen 15733
mp 15728 15729 15734
= 25 261
imp 15736 89
all 15737
imp 15738 89
spec 175 1 1764
spec 174 17 15740
spec 15285 1 1764
= 239 6
imp 15743 89
all 15744
imp 15745 89
imp 710 15746
spec 175 17 1764
spec 15747 1 15748
mp 121 15749 1764
subst 3797 193 5 12821 15750
mp 1267 1764 15751
intro 15752
mp 472 15742 15753
mp 464 15741 15754
subst 14000 193 5 12821 15755
mp 15739 1764 15756
intro 15757
gen 15758
mp 196 15629 15759
intro 15760
dne 15761
mp 15721 1764 15762
intro 15763
spec 97 6 1764
subst 13927 0 1 13585 15765
mp 15721 1764 15766
intro 15767
mp 192 15764 15768
intro 15769
dne 15770
intro 15771
gen 15772
intro 15773
gen 15774
mp 15725 15735 15775
mp 207 15717 15776
intro 15777
imp 15578 89
= 6 193
imp 15780 89
all 15781
imp 15782 89
imp 15779 15783
imp 198 15784
all 15785
imp 15583 89
= 0 193
imp 15788 89
all 15789
imp 15790 89
imp 15787 15791
ind 198
mp 15583 1764 15587
intro 15794
dne 15795
intro 15796
mp 15792 15793 15797
= 193 193
spec 15781 1 1764
refl 193
law 15801
mp 15799 15800 15802
intro 15803
intro 15804
intro 15805
gen 15806
mp 15786 15798 15807
mp 199 15778 15808
intro 15809
mp 186 15614 1764
spec 110 1 1764
spec 109 5 15812
subst 2004 5 1 1764 2408
mp 2411 15813 15814
mp 204 15811 15815
mp 8133 8134 15816
intro 15817
intro 15818
gen 15819
gen 15820
mp 190 15810 15821
intro 15822
nz 1
law 15824
= 15576 12043
+ 1 6
= 15827 12075
= 6 0
imp 15828 15829
+ 1 168
= 15831 13
= 168 5
imp 15832 15833
all 15834
spec 46 193 1764
spec 15835 0 15836
spec 15830 5 15837
= 15595 1
= 1 12045
refl 12043
law 15841
subst 15840 12043 5 12049 15842
subst 12021 5 12043 15843 1764
+ 17 9619
= 15845 1
+ 17 416
= 15847 12031
spec 9709 51 9710
spec 15848 1 15849
subst 15846 10940 12018 12029 15850
= 15595 25
subst 15852 193 416 12089 15600
subst 15839 10939 12018 15851 15853
subst 15839 12018 7 12064 15854
subst 15839 7 12043 15844 15855
mp 15826 15838 15856
mp 15578 15825 15857
mp 89 1764 15858
intro 15859
gen 15860
mp 179 1764 15861
intro 15862
dne 15863
intro 15864
gen 15865
mp 182 15823 15866
intro 15867
spec 14284 1 1764
+ 261 5
= 15870 193
subst 2882 25 5 1764 2905
subst 2004 5 25 15872 2408
= 15870 1
+ 51 42
s 25
s 135
= 1 15877
= 15877 1
+ 42 51
+ 5 112
+ 15881 51
= 15882 1
+ 1 12022
spec 10941 17 10943
+ 1 12040
+ 5 10458
= 15887 8
refl 15886
law 15889
subst 15888 12040 12022 12445 15890
+ 15881 1
= 15892 9707
spec 22 17 9400
spec 15893 51 15894
subst 15883 15886 15884 15891 15895
subst 15883 15884 15875 15885 15896
s 42
= 1 15882
+ 42 0
s 15900
+ 15881 0
s 15902
= 15903 193
add0 42
law 15905
refl 15901
law 15907
subst 15904 15900 42 15906 15908
addS 42 0
law 15910
subst 15883 15901 15898 15909 15911
refl 15880
law 15913
subst 15899 15880 15898 15912 15914
= 15877 193
spec 7890 1 7891
refl 15876
law 15918
subst 15916 25 42 15917 15919
subst 15879 15898 15880 15915 15920
subst 15879 15880 15875 15897 15921
subst 15878 15876 15875 15922 15919
+ 10251 5
= 15924 1
+ 51 135
= 15926 416
refl 12031
law 15928
subst 15927 25 42 15917 15929
= 15665 15647
spec 11488 17 11489
spec 15931 1 15932
subst 15925 12031 15875 15930 15933
= 15870 13
refl 169
law 15936
subst 15935 168 12022 12460 15937
subst 15874 12030 15875 15934 15938
subst 15874 15875 15876 15923 15939
subst 15871 25 5 15873 15940
mp 170 15869 15941
intro 15942
mp 14286 1764 15943
intro 15944
gen 15945
mp 107 1764 15946
intro 15947
dne 15948
intro 15949
gen 15950
gen 15951
mp 176 15868 15952
intro 15953
spec 130 1 1764
+ 113 5
= 15956 18
= 10174 113
= 7695 112
imp 15958 15959
= 7573 8
= 7572 5
imp 15961 15962
all 15963
spec 40 113 1764
spec 15964 17 15965
spec 15960 5 15966
+ 7695 17
= 15968 1
+ 1 15881
+ 133 5
= 1 15971
= 15971 1
+ 17 127
+ 15974 5
= 15975 1
+ 5 2872
spec 32 112 9725
+ 17 7695
= 15979 25
refl 9707
law 15981
subst 15980 113 2872 15475 15982
+ 15974 1
+ 17 128
= 15984 15985
spec 9358 112 9359
spec 15986 1 15987
subst 15976 9707 15977 15983 15988
subst 15976 15977 15970 15978 15989
= 15971 13
spec 9856 5 9857
refl 159
law 15993
subst 15991 135 15881 15992 15994
subst 15973 15892 15970 15990 15995
subst 15972 159 15970 15996 15994
+ 2872 5
+ 15397 17
= 15999 1
+ 1 135
+ 5 133
= 16002 8
refl 16001
law 16004
subst 16003 135 15881 15992 16005
+ 15397 1
= 16007 9877
spec 22 112 9400
spec 16008 5 16009
subst 16000 16001 15970 16006 16010
= 15968 42
refl 15956
law 16013
subst 16012 113 2872 15475 16014
subst 15969 15998 15970 16011 16015
subst 15969 15970 159 15997 16016
subst 15969 159 18 1764 16017
mp 15957 15967 16018
mp 114 15955 16019
intro 16020
mp 132 1764 16021
intro 16022
gen 16023
mp 162 1764 16024
intro 16025
dne 16026
intro 16027
gen 16028
gen 16029
gen 16030
mp 167 15954 16031
intro 16032
* 240 112
+ 16034 1
= 16035 146
imp 16036 89
all 16037
imp 16038 89
* 661 127
+ 16040 1
= 16041 16034
imp 16042 89
all 16043
imp 16044 89
+ 10084 9958
+ 16034 16046
= 16047 146
spec 16043 16046 1764
+ 10107 64
+ 16040 16050
= 16051 1527
= 1 9251
refl 624
law 16054
subst 16053 624 127 1764 16055
subst 5649 127 624 16056 5756
* 9251 5
+ 10107 16058
+ 16040 16059
* 9251 1
= 16060 16061
= 1 7695
refl 113
law 16064
subst 16063 113 17 1764 16065
subst 1867 17 113 16066 2000
= 16060 1
+ 10084 10222
+ 3204 16069
+ 64 16070
* 624 113
* 9251 7695
= 1 16073
= 16073 1
+ 5 240
* 16076 2872
+ 17 661
* 16078 15397
= 16079 1
+ 64 10084
+ 3204 10222
+ 16081 16082
+ 4326 10107
* 127 661
+ 1434 16085
+ 16084 16086
= 16087 1
+ 10084 16082
+ 64 16089
+ 10107 16086
+ 4326 16091
= 16092 10125
+ 10107 9329
+ 1434 11473
= 16094 16095
spec 12504 3204 12505
spec 16096 10222 16097
refl 16090
law 16099
subst 16093 16089 16070 16098 16100
+ 16084 1
= 16102 15497
spec 10242 10084 10243
spec 16103 16082 16104
subst 16088 16090 16071 16101 16105
* 5 2872
* 240 2872
+ 16107 16108
* 17 15397
* 661 15397
+ 16110 16111
= 16112 1
+ 16081 16108
+ 16084 16111
= 16115 16102
= 16111 1
+ 9616 16034
+ 5225 16040
= 16119 1
+ 3204 16034
+ 1434 16040
= 16122 9329
spec 4336 112 4337
refl 16121
law 16125
subst 16123 16034 10222 16124 16126
+ 1 16040
= 16119 16128
refl 16118
law 16130
subst 16129 9616 3204 9941 16131
subst 16120 16121 16082 16127 16132
* 661 8
+ 5225 1822
= 16134 16135
* 668 8
+ 1801 1798
= 16137 16138
all 16139
spec 74 240 1764
spec 16140 1 16141
spec 16136 112 16142
subst 16117 16118 16082 16133 16143
refl 16114
law 16145
subst 16116 16108 16082 16144 16146
+ 1 16111
= 16112 16148
= 16110 1
+ 59 10084
+ 69 10107
= 16152 12324
refl 16151
law 16154
subst 16153 59 64 11533 16155
spec 9468 1 9469
spec 72 112 16157
subst 16150 16151 16081 16156 16158
refl 16109
law 16160
subst 16149 16107 16081 16159 16161
subst 16113 16114 16083 16147 16162
* 16078 1
+ 70 1822
= 16164 16165
* 135 1
+ 438 59
= 16167 16168
all 16169
spec 80 5 1764
spec 16170 240 16171
spec 16166 2872 16172
subst 16080 16109 16083 16163 16173
subst 16080 16083 16071 16106 16174
* 16076 113
* 16078 7695
= 16177 16164
refl 16176
law 16179
subst 16178 113 2872 15475 16180
* 1 7695
= 16073 16182
spec 9562 5 9563
refl 16072
law 16185
subst 16183 624 16076 16184 16186
subst 16075 16176 16077 16181 16187
subst 16075 16077 16071 16175 16188
subst 16074 16072 16071 16189 16186
+ 3204 10084
+ 64 16191
+ 10222 16192
+ 1434 10107
+ 4326 16194
+ 16085 16195
= 16196 1
+ 10222 16191
+ 64 16198
+ 16085 16194
+ 4326 16200
= 16201 10125
= 16200 1
+ 10222 10084
+ 3204 16204
+ 16085 10107
+ 1434 16206
= 16207 9329
+ 16085 1
+ 1 16085
= 16209 16210
spec 15 10222 1764
spec 16211 10084 16212
refl 16205
law 16214
subst 16208 16204 16069 16213 16215
+ 16085 9329
+ 1434 16209
= 16217 16218
+ 1790 8
+ 1790 1
+ 5 16221
= 16220 16222
all 16223
spec 34 10222 1764
spec 16224 3204 16225
spec 16219 10084 16226
subst 16203 16205 16070 16216 16227
refl 16199
law 16229
subst 16202 16198 16070 16228 16230
+ 16085 10125
+ 4326 16209
= 16232 16233
spec 16224 64 16225
spec 16234 16191 16235
subst 16197 16199 16071 16231 16236
* 624 1
+ 10084 16238
+ 10222 16239
+ 16085 16059
= 16241 16209
= 16059 1
+ 64 3204
+ 10084 16244
+ 4326 1434
+ 10107 16246
= 16247 1
+ 10084 3204
+ 64 16249
+ 10107 1434
+ 4326 16251
= 16252 10125
spec 12325 3204 12326
refl 16250
law 16255
subst 16253 16249 16191 16254 16256
spec 15498 3204 15499
subst 16248 16250 16192 16257 16258
= 16059 11473
= 16058 1
* 16076 1
* 16078 5
= 16263 1
+ 59 9616
+ 69 5225
= 16266 1
+ 64 9616
+ 4326 5225
= 16269 10125
refl 16268
law 16271
subst 16270 9616 3204 9941 16272
= 16266 9945
refl 16265
law 16275
subst 16274 59 64 11533 16276
subst 16267 16268 16244 16273 16277
spec 16166 1 16172
subst 16264 16265 16244 16278 16279
= 16058 64
refl 16238
law 16282
subst 16281 624 16076 16184 16283
subst 16261 16262 16244 16280 16284
refl 16239
law 16286
subst 16260 16238 16244 16285 16287
subst 16243 16245 16192 16259 16288
refl 16240
law 16290
subst 16242 16239 16192 16289 16291
+ 1 16059
= 16060 16293
+ 16034 16239
refl 16295
law 16296
subst 16294 16034 10222 16124 16297
subst 16068 16240 16193 16292 16298
subst 16068 16193 16071 16237 16299
subst 16068 16071 16072 16190 16300
subst 16062 113 17 16067 16301
subst 16052 624 127 16057 16302
mp 16048 16049 16303
intro 16304
mp 16045 1764 16305
intro 16306
gen 16307
mp 116 1764 16308
intro 16309
dne 16310
mp 16039 1764 16311
intro 16312
gen 16313
mp 131 1764 16314
intro 16315
dne 16316
intro 16317
intro 16318
gen 16319
gen 16320
gen 16321
gen 16322
mp 158 16033 16323
intro 16324
+ 1177 1
= 16326 133
imp 16327 89
all 16328
imp 16329 89
+ 661 127
+ 16331 1
= 16332 1177
imp 16333 89
all 16334
imp 16335 89
+ 1177 8
= 16337 133
spec 16334 8 1764
+ 16331 18
= 16340 2872
+ 9251 1
= 16340 16342
= 16340 1
+ 112 240
+ 5 16345
+ 1 16346
+ 624 113
+ 9251 7695
= 1 16349
= 16349 1
+ 16076 2872
+ 16078 15397
= 16353 1
+ 1 16345
+ 5 16355
spec 32 16345 9725
+ 240 2872
+ 5 16358
+ 661 15397
+ 17 16360
= 16361 25
= 16360 1
+ 1 1177
+ 5 16331
= 16365 8
spec 9562 112 9563
refl 16364
law 16368
subst 16366 1177 16345 16367 16369
+ 661 8
+ 5 1030
= 16371 16372
+ 668 8
+ 5 3770
= 16374 16375
all 16376
spec 34 240 1764
spec 16377 1 16378
spec 16373 112 16379
subst 16363 16364 16355 16370 16380
refl 16359
law 16382
subst 16362 16358 16355 16381 16383
+ 16078 1
+ 17 1030
= 16385 16386
spec 9358 240 9359
spec 16387 2872 16388
subst 16354 16359 16356 16384 16389
subst 16354 16356 16347 16357 16390
+ 16076 113
+ 16078 7695
= 16393 16385
refl 16392
law 16395
subst 16394 113 2872 15475 16396
+ 1 7695
= 16349 16398
refl 16348
law 16400
subst 16399 624 16076 16184 16401
subst 16351 16392 16352 16397 16402
subst 16351 16352 16347 16391 16403
subst 16350 16348 16347 16404 16401
+ 16345 13
+ 127 661
+ 16407 9409
= 16408 1
+ 1 16076
+ 112 16410
+ 5 16078
+ 127 16412
= 16413 1
+ 112 16076
+ 1 16415
+ 127 16078
+ 5 16417
= 16418 8
+ 127 25
= 16420 15985
spec 9868 5 9869
spec 16421 240 16422
refl 16416
law 16424
subst 16419 16415 16346 16423 16425
spec 9878 16076 9879
subst 16414 16416 16347 16426 16427
+ 240 13
+ 112 16429
+ 661 9409
+ 127 16431
= 16432 128
= 16431 1
+ 1 624
+ 5 9251
= 16436 8
refl 16435
law 16438
subst 16437 624 16076 16184 16439
spec 16373 5 16379
subst 16434 16435 16410 16440 16441
refl 16430
law 16443
subst 16433 16429 16410 16442 16444
+ 16407 1
+ 127 1030
= 16446 16447
+ 624 1
= 16449 9865
all 16450
spec 23 112 1764
spec 16451 240 16452
spec 16448 13 16453
subst 16409 16430 16411 16445 16454
subst 16409 16411 16347 16428 16455
+ 16345 8
+ 16407 18
= 16458 16446
refl 16457
law 16460
subst 16459 8 13 9667 16461
+ 1 18
= 16340 16463
refl 16337
law 16465
subst 16464 1177 16345 16367 16466
subst 16344 16457 16406 16462 16467
subst 16344 16406 16347 16456 16468
subst 16344 16347 16348 16405 16469
subst 16343 113 17 16067 16470
subst 16341 624 127 16057 16471
mp 16338 16339 16472
intro 16473
mp 16336 1764 16474
intro 16475
gen 16476
mp 116 1764 16477
intro 16478
dne 16479
mp 16330 1764 16480
intro 16481
gen 16482
mp 131 1764 16483
intro 16484
dne 16485
intro 16486
intro 16487
gen 16488
gen 16489
gen 16490
gen 16491
mp 145 16325 16492
intro 16493
= 9876 17
spec 14199 8 1764
+ 240 18
= 16497 1
= 16497 13
= 1 7572
subst 16500 7695 112 1764 7702
refl 112
law 16502
subst 11275 112 7695 16501 16503
+ 1 15397
+ 7572 5
= 1 16506
= 16506 1
+ 7887 5
= 16509 1
+ 5 5732
spec 32 127 9725
+ 17 624
= 16513 25
spec 9632 1 9633
refl 9877
law 16516
subst 16514 128 5732 16515 16517
+ 7887 1
+ 17 2889
= 16519 16520
spec 9358 127 9359
spec 16521 1 16522
subst 16510 9877 16511 16518 16523
subst 16510 16511 16505 16512 16524
= 16506 13
spec 9632 5 9633
refl 10174
law 16528
subst 16526 7695 15397 16527 16529
subst 16508 16007 16505 16525 16530
subst 16507 10174 16505 16531 16529
+ 127 13
+ 240 9409
= 16534 1
+ 5 7572
= 16536 8
refl 16398
law 16538
subst 16537 7695 15397 16527 16539
all 16373
spec 34 127 1764
spec 16541 1 16542
spec 9867 5 16543
subst 16535 16398 16505 16540 16544
= 16497 2889
refl 9876
law 16547
subst 16546 8 13 9667 16548
subst 16498 16533 16505 16545 16549
subst 16498 16505 10174 16532 16550
subst 16499 7695 112 16504 16551
subst 16498 113 17 16067 16552
mp 16495 16496 16553
intro 16554
mp 14201 1764 16555
intro 16556
gen 16557
mp 116 1764 16558
intro 16559
dne 16560
mp 8925 1764 16561
intro 16562
gen 16563
mp 116 1764 16564
intro 16565
dne 16566
intro 16567
intro 16568
gen 16569
gen 16570
gen 16571
mp 126 16494 16572
intro 16573
= 12043 1
spec 106 0 1764
= 12045 1
subst 16577 5 1 1764 12049
mp 16575 16576 16578
intro 16579
intro 16580
gen 16581
gen 16582
mp 111 16574 16583
intro 16584
= 12070 193
spec 100 51 1764
= 1 6
subst 16588 193 416 12089 15802
subst 12074 416 193 16589 12072
mp 16586 16587 16590
intro 16591
gen 16592
mp 103 16585 16593
intro 16594
spec 95 1 1764
spec 3 1 1764
mp 3 16596 16597
intro 16598
gen 16599
mp 98 16595 16600
intro 16601
= 12075 1
spec 90 0 1764
mp 16603 16604 12079
intro 16605
gen 16606
mp 93 16602 16607
intro 16608
* 69 193
* 17 221
= 16610 16611
imp 84 16612
all 16613
* 59 0
* 1 0
* 5 16616
= 16615 16617
ind 84
* 69 0
= 16620 1
* 5 0
* 17 0
= 16623 70
= 1 16622
mul0 1
law 16626
refl 16616
law 16628
subst 16625 16616 0 16627 16629
refl 16622
law 16631
subst 16624 0 16616 16630 16632
= 1 16623
mul0 5
law 16635
subst 16634 16622 0 16636 16632
subst 4226 16622 16617 16633 16637
mul0 59
law 16639
subst 16621 0 16617 16638 16640
mp 16618 16619 16641
* 517 6
= 16643 1
+ 82 69
+ 1778 517
= 16646 1
+ 83 69
+ 12745 517
= 16649 1
+ 59 5
* 17 16651
+ 69 17
* 112 16653
= 16654 438
= 1 15371
mulS 5 1
law 16657
refl 221
law 16659
subst 16656 221 16651 16658 16660
refl 16652
law 16662
subst 16655 16651 221 16661 16663
= 1 16654
+ 69 1
* 112 16666
+ 12745 438
= 16667 16668
spec 10310 59 10311
spec 16669 5 16670
subst 16665 16652 16648 16671 16663
subst 16650 16652 16611 16664 16672
= 16646 11827
refl 16645
law 16675
subst 16674 82 83 1764 16676
subst 16647 16648 16611 16673 16677
mulS 69 1
law 16679
subst 16644 16645 16611 16678 16680
intro 16681
gen 16682
mp 16614 16642 16683
gen 16684
gen 16685
mp 87 16609 16686
intro 16687
* 2880 5
= 16689 1
* 1 18
* 5 2880
= 16692 1
+ 1864 64
+ 10084 4326
= 16695 1
+ 70 64
+ 148 4326
+ 148 1
= 16698 16699
spec 66 1 1764
spec 65 5 16701
refl 16697
law 16703
subst 16700 64 59 16702 16704
= 16695 15451
spec 65 17 16701
refl 16694
law 16708
subst 16706 1864 70 16707 16709
subst 16696 16697 77 16705 16710
* 5 113
+ 10084 59
= 16712 16713
spec 73 17 9505
spec 16714 5 16715
subst 16693 16694 77 16711 16716
* 2880 1
* 1 2880
= 16718 16719
spec 66 18 1764
spec 16720 1 16721
subst 16690 16691 77 16717 16722
gen 16723
gen 16724
gen 16725
mp 81 16688 16726
intro 16727
* 17 15576
+ 69 220
= 16729 16730
imp 72 16731
all 16732
* 5 12075
+ 59 16622
= 16734 16735
ind 72
* 17 12043
= 16738 1
= 69 1
+ 59 0
+ 69 0
= 16742 16666
refl 16741
law 16744
subst 16743 0 16622 16637 16745
= 1 16742
add0 59
law 16748
subst 16747 16741 59 16749 16745
subst 16740 16741 16735 16746 16750
= 16738 70
refl 16734
law 16753
subst 16752 12075 1 12079 16754
subst 16739 59 16735 16751 16755
mp 16736 16737 16756
* 112 15595
= 16758 1
* 17 9
* 112 15593
= 16761 1
+ 68 17
* 112 18
+ 16764 112
= 16765 1
+ 71 17
+ 517 148
+ 16768 112
= 16769 1
+ 70 17
+ 69 16771
+ 148 112
+ 517 16773
+ 517 1
= 16774 16775
mulS 17 1
law 16777
subst 15291 220 16771 16778 15293
refl 16772
law 16780
subst 16776 16771 220 16779 16781
+ 16768 1
+ 517 16699
= 16783 16784
+ 1765 5
+ 16786 1
+ 1765 8
= 16787 16788
all 16789
spec 23 69 1764
spec 16790 70 16791
spec 16785 17 16792
subst 16770 16772 16730 16782 16793
= 16765 2872
refl 16763
law 16796
subst 16795 68 71 1764 16797
subst 16766 16767 16730 16794 16798
mulS 17 8
law 16800
subst 16762 16763 16730 16799 16801
= 16758 438
refl 16729
law 16804
subst 16803 15576 9 15598 16805
subst 16759 16760 16730 16802 16806
intro 16807
gen 16808
mp 16733 16757 16809
gen 16810
gen 16811
mp 75 16728 16812
intro 16813
= 221 13606
imp 65 16815
all 16816
= 16616 48
ind 65
= 16622 1
* 0 5
= 1 16821
spec 49 1 1764
refl 48
law 16824
subst 16822 48 0 16823 16825
subst 16820 0 48 16826 16627
mp 16818 16819 16827
= 15371 1
= 16653 1
+ 64 5
= 1 7035
spec 62 1 1764
spec 61 5 16833
refl 13606
law 16835
subst 16832 13606 16831 16834 16836
= 16653 42
refl 16651
law 16839
subst 16838 59 64 1764 16840
subst 16830 16831 13606 16837 16841
subst 16829 16651 13606 16842 16658
intro 16843
gen 16844
mp 16817 16828 16845
gen 16846
mp 67 16814 16847
intro 16848
* 6 193
+ 221 193
= 16850 16851
imp 61 16852
all 16853
+ 16616 0
= 13747 16855
ind 61
= 13751 1
+ 16622 0
= 1 16859
add0 16616
law 16861
refl 16855
law 16863
subst 16860 16855 16616 16862 16864
subst 4226 16616 16855 16865 16630
subst 16858 0 16855 16866 13755
mp 16856 16857 16867
* 168 6
= 16869 1
+ 381 168
= 16871 1
+ 60 6
+ 69 5
+ 16874 168
= 16875 1
+ 60 5
s 16877
+ 16874 17
s 16879
= 16880 1
+ 16651 1
s 16882
+ 16653 5
s 16884
= 16885 1
+ 16651 193
+ 16653 6
= 16888 15827
refl 16887
law 16890
subst 16889 16651 221 16661 16891
= 1 16888
addS 16651 1
law 16894
subst 16893 16887 16883 16895 16891
subst 16886 16887 16851 16892 16896
= 16880 193
+ 16874 1
+ 16666 5
= 16899 16900
+ 607 1
+ 16775 5
= 16902 16903
all 16904
spec 29 59 1764
spec 16905 1 16906
spec 16901 5 16907
refl 16878
law 16909
subst 16898 16877 16882 16908 16910
subst 16881 16883 16851 16897 16911
addS 60 5
law 16913
subst 16876 16878 16851 16912 16914
= 16871 15831
subst 16916 58 60 1764 13878
subst 16872 16873 16851 16915 16917
mulS 6 1
law 16919
subst 16870 13876 16851 16918 16920
intro 16921
gen 16922
mp 16854 16868 16923
gen 16924
mp 63 16849 16925
intro 16926
* 51 193
= 16928 193
imp 56 16929
all 16930
* 51 0
= 16932 0
ind 56
mul0 51
law 16935
mp 16933 16934 16936
* 51 6
= 16938 1
+ 55 51
+ 362 51
= 16941 1
+ 55 0
s 16943
+ 362 0
s 16945
= 16946 1
s 55
= 363 193
refl 16948
law 16950
subst 16949 55 1 1764 16951
= 16946 193
add0 55
law 16954
refl 16944
law 16956
subst 16953 16943 55 16955 16957
subst 16947 16948 193 16952 16958
addS 55 0
law 16960
subst 16942 16944 193 16959 16961
mulS 51 1
law 16963
subst 16939 16940 193 16962 16964
intro 16965
gen 16966
mp 16931 16937 16967
mp 57 16927 16968
intro 16969
= 9451 1
+ 16616 1
+ 16622 5
= 16973 1
= 16973 13
refl 16972
law 16976
subst 16975 16616 0 16627 16977
subst 16974 2 1 16597 16978
mulS 1 0
law 16980
subst 16971 16972 1 16979 16981
gen 16982
mp 54 16970 16983
intro 16984
* 0 193
= 16986 0
imp 49 16987
all 16988
* 0 0
= 16990 0
ind 49
mul0 0
law 16993
mp 16991 16992 16994
* 0 6
= 16996 1
+ 48 0
+ 16821 0
= 16999 1
add0 48
law 17001
subst 17000 48 0 1764 17002
mulS 0 1
law 17004
subst 16997 16998 0 17003 17005
intro 17006
gen 17007
mp 16989 16995 17008
mp 50 16985 17009
intro 17010
= 113 25
imp 17012 3425
= 128 8
imp 17014 15304
all 17015
spec 40 17 1764
spec 17016 5 17017
spec 17013 1 17018
= 135 1
= 15881 1
spec 14 5 12071
subst 17021 13 8 17022 1764
subst 17020 42 8 17023 15917
mp 36 17019 17024
intro 17025
gen 17026
gen 17027
gen 17028
mp 47 17011 17029
intro 17030
+ 17 193
= 17032 15576
imp 17033 37
imp 38 17034
all 17035
= 12043 12075
imp 17037 104
ind 38
subst 16577 12075 1 12079 1764
subst 2178 12043 1 17040 15843
intro 17041
mp 17038 17039 17042
= 15876 9
inj 25 8
law 17045
+ 112 6
= 17047 1
subst 17048 15576 9 15598 1764
= 1 17047
addS 17 1
law 17051
refl 17032
law 17053
subst 17050 17032 15876 17052 17054
subst 15879 17032 9 17049 17055
mp 17044 17046 17056
mp 36 1764 17057
intro 17058
intro 17059
gen 17060
mp 17036 17043 17061
gen 17062
gen 17063
mp 41 17031 17064
intro 17065
+ 112 18
= 17067 1
+ 2880 5
= 17069 1
+ 9409 1
+ 17 112
+ 17072 1
= 17073 10152
spec 9358 17 9359
spec 17074 1 17075
= 17069 13
spec 7890 5 7891
refl 19
law 17079
subst 17077 18 9409 17078 17080
subst 17070 17071 31 17076 17081
= 1 17069
+ 2880 1
= 17084 10151
spec 10176 5 10177
spec 17085 1 17086
subst 17083 19 20 17087 17080
subst 17068 19 31 17082 17088
gen 17089
gen 17090
gen 17091
mp 35 17066 17092
intro 17093
+ 17 13
+ 135 17
= 1 17096
spec 10176 1 10177
spec 9357 5 17098
refl 26
law 17100
subst 17097 26 17095 17099 17101
= 17067 113
refl 20
law 17104
subst 17103 8 13 9667 17105
subst 17068 17095 26 17102 17106
subst 17070 20 26 17107 17087
gen 17108
gen 17109
gen 17110
mp 30 17094 17111
intro 17112
+ 18 193
+ 17 15576
= 17114 17115
imp 21 17116
all 17117
+ 8 0
+ 5 12075
= 17119 17120
ind 21
+ 18 0
= 17123 1
= 1 12043
refl 12075
law 17126
subst 17125 12075 1 12079 17127
refl 8
law 17129
subst 2871 1 12075 17128 17130
add0 8
law 17132
subst 17124 8 17120 17131 17133
mp 17121 17122 17134
+ 2880 6
= 17136 1
s 19
s 17069
= 17139 1
s 20
s 17067
= 17142 1
+ 17 9
+ 112 15593
= 17145 113
refl 17144
law 17147
subst 17146 9 15576 15601 17148
= 1 17145
addS 17 8
law 17151
subst 17150 17144 17141 17152 17148
subst 17143 17144 17115 17149 17153
= 17139 193
refl 17138
law 17156
subst 17155 19 20 1764 17157
subst 17140 17141 17115 17154 17158
addS 18 1
law 17160
subst 17137 17138 17115 17159 17161
intro 17162
gen 17163
mp 17118 17135 17164
gen 17165
gen 17166
mp 24 17113 17167
intro 17168
= 15576 12013
imp 14 17170
all 17171
= 12075 2
ind 14
+ 0 5
= 1 17175
refl 2
law 17177
subst 17176 2 1 16597 17178
subst 16575 1 2 17179 12079
mp 17173 17174 17180
s 13
= 1 12016
spec 11 1 1764
spec 10 5 17184
subst 17183 12013 17182 17185 12091
= 15593 193
refl 9
law 17188
subst 17187 8 13 1764 17189
subst 15594 17182 12013 17186 17190
subst 15839 9 12013 17191 15598
intro 17192
gen 17193
mp 17172 17181 17194
gen 17195
mp 16 17169 17196
intro 17197
+ 6 193
s 15576
= 17199 17200
imp 10 17201
all 17202
+ 193 0
= 17204 12076
ind 10
+ 6 0
= 17207 1
subst 15780 1 12075 17128 15802
add0 193
law 17210
subst 17208 193 12076 17209 17211
mp 17205 17206 17212
+ 168 6
= 17214 1
s 7
s 12019
= 17217 1
s 9
s 15593
= 17220 193
refl 17219
law 17222
subst 17221 9 15576 15601 17223
= 17217 193
refl 17216
law 17226
subst 17225 7 9 1764 17227
subst 17218 17219 17200 17224 17228
addS 6 1
law 17230
subst 17215 17216 17200 17229 17231
intro 17232
gen 17233
mp 17203 17213 17234
gen 17235
mp 12 17198 17236
intro 17237
+ 0 193
= 17239 193
imp 3 17240
all 17241
+ 0 0
= 17243 0
ind 3
add0 0
law 17246
mp 17244 17245 17247
+ 0 6
= 17249 1
s 2
s 17175
= 17252 193
refl 17251
law 17254
subst 17253 2 1 1764 17255
addS 0 1
law 17257
subst 17250 17251 193 17256 17258
intro 17259
gen 17260
mp 17242 17248 17261
mp 4 17238 17262"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((((((∀ n10 : Nat, (((n4 + n10) = n2) → False)) → False) → ((n4 + n5) = n2)) → ((((∀ n10 : Nat, (((n2 + n10) = n4) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = n4) → False)) → False) → (n6 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n2) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n6) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((((∀ n14 : Nat, (((n4 + n14) = n2) → False)) → False) → ((n4 + n10) = n2)) → ((((∀ n14 : Nat, (((n2 + n14) = n4) → False)) → False) → (n10 = 0)) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n4) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n4) → False)) → False) → (n12 = 0)) → ((((∀ n14 : Nat, (((n4 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n4 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n4) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n4) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n12) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n9 = ((n11 * n12) * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n9 = ((n6 * n7) * n8))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((((∃ n10 : Nat, ((n4 + n10) = n2)) → ((n4 + n5) = n2)) ∧ ((∃ n10 : Nat, ((n2 + n10) = n4)) → (n5 = 0))) → ((((∃ n10 : Nat, (((Nat.succ n2) + n10) = n4)) → (n6 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n2)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n2) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n6) = n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((∃ n14 : Nat, ((n4 + n14) = n2)) → ((n4 + n10) = n2)) ∧ ((∃ n14 : Nat, ((n2 + n14) = n4)) → (n10 = 0))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n4) * n1))) + n11)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n4)) → (n12 = 0)) ∧ ((∃ n14 : Nat, ((n4 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n4 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n4)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n4) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n12) = n15))))))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n3)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n3))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (n9 = ((n11 * n12) * n13)))))))))) → (n9 = ((n6 * n7) * n8))))))))))))))))) :=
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
