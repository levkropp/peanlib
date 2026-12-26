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
v n4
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
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
v n11
s 66
+ 67 2
= 68 44
imp 69 8
all 70
imp 71 8
= 4 0
imp 72 73
+ 44 2
= 75 66
imp 76 8
all 77
imp 78 8
v n8
+ 80 22
v n14
= 81 82
s 1
+ 84 2
= 85 6
imp 86 8
all 87
imp 88 8
+ 13 1
= 12 90
imp 91 8
all 92
imp 93 8
imp 94 8
imp 89 95
imp 96 8
v n19
= 50 98
imp 99 8
all 100
imp 101 8
* 49 22
s 103
= 43 104
imp 105 8
all 106
imp 107 8
* 2 104
+ 109 4
= 25 110
imp 111 8
all 112
imp 113 8
imp 114 8
imp 108 115
imp 116 8
* 49 4
s 118
+ 119 2
s 49
* 121 22
s 122
= 120 123
imp 124 8
all 125
imp 126 8
* 2 123
+ 128 118
= 25 129
imp 130 8
all 131
imp 132 8
imp 133 8
imp 127 134
imp 135 8
imp 117 136
imp 102 137
all 138
all 139
s 44
+ 141 2
v n17
s 143
* 144 4
s 145
= 142 146
imp 147 8
all 148
imp 149 8
* 2 146
+ 151 44
= 12 152
imp 153 8
all 154
imp 155 8
imp 156 8
imp 150 157
imp 158 8
imp 159 8
imp 140 160
imp 161 8
imp 162 8
imp 97 163
imp 164 8
imp 165 8
all 166
imp 167 8
imp 168 8
all 169
imp 170 8
v n13
= 50 172
imp 173 8
all 174
imp 175 8
imp 176 137
all 177
all 178
+ 26 2
* 67 4
s 181
= 180 182
imp 183 8
all 184
imp 185 8
* 2 182
+ 187 25
= 12 188
imp 189 8
all 190
imp 191 8
imp 192 8
imp 186 193
imp 194 8
imp 195 8
imp 179 196
imp 197 8
imp 198 8
imp 97 199
imp 200 8
imp 201 8
all 202
imp 203 8
imp 204 8
all 205
imp 206 8
= 50 80
imp 208 8
all 209
imp 210 8
imp 211 137
all 212
all 213
v n6
s 215
* 216 4
s 217
= 24 218
imp 219 8
all 220
imp 221 8
* 2 218
+ 223 22
= 12 224
imp 225 8
all 226
imp 227 8
imp 228 8
imp 222 229
imp 230 8
imp 231 8
imp 214 232
imp 233 8
imp 234 8
imp 97 235
imp 236 8
imp 237 8
all 238
imp 239 8
imp 240 8
all 241
imp 242 8
* 4 2
* 244 44
= 245 12
imp 246 8
imp 243 247
imp 248 8
imp 249 8
imp 207 250
imp 251 8
imp 252 8
imp 171 253
imp 254 8
imp 255 8
imp 83 256
imp 257 8
imp 258 8
all 259
imp 260 8
imp 261 8
all 262
imp 263 8
imp 264 8
all 265
imp 266 8
imp 267 8
all 268
imp 269 8
imp 79 270
imp 271 8
imp 74 272
imp 273 8
v n9
= 50 275
imp 276 8
all 277
imp 278 8
* 4 82
s 280
+ 281 2
= 282 123
imp 283 8
all 284
imp 285 8
+ 128 280
= 25 287
imp 288 8
all 289
imp 290 8
imp 291 8
imp 286 292
imp 293 8
imp 117 294
imp 279 295
all 296
all 297
v n7
s 299
* 300 4
s 301
= 24 302
imp 303 8
all 304
imp 305 8
* 2 302
+ 307 22
= 12 308
imp 309 8
all 310
imp 311 8
imp 312 8
imp 306 313
imp 314 8
imp 315 8
imp 298 316
imp 317 8
imp 318 8
imp 97 319
imp 320 8
imp 321 8
all 322
imp 323 8
imp 324 8
all 325
imp 326 8
= 12 244
imp 328 8
imp 327 329
imp 330 8
imp 331 8
imp 274 332
imp 333 8
imp 334 8
all 335
imp 336 8
imp 337 8
all 338
imp 339 8
+ 12 4
s 341
+ 342 2
s 23
* 344 25
s 345
= 343 346
imp 347 8
all 348
imp 349 8
* 2 346
+ 351 341
= 44 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 350 357
imp 358 8
imp 359 8
imp 340 360
imp 361 8
imp 362 8
imp 65 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
imp 48 371
all 372
imp 373 8
imp 41 374
imp 375 8
imp 376 8
imp 21 377
imp 378 8
imp 379 8
all 380
imp 381 8
imp 382 8
all 383
imp 384 8
imp 385 8
all 386
imp 387 8
all 388
all 389
all 390
= 180 44
imp 392 8
all 393
imp 394 8
v n10
s 396
s 397
* 398 4
s 399
= 142 400
imp 401 8
all 402
imp 403 8
* 2 400
+ 405 44
= 12 406
imp 407 8
all 408
imp 409 8
imp 410 8
imp 404 411
imp 412 8
= 43 67
imp 414 8
all 415
imp 416 8
+ 22 275
s 418
+ 419 2
s 172
= 420 421
imp 422 8
all 423
imp 424 8
+ 80 2
v n18
s 427
= 426 428
imp 429 8
all 430
imp 431 8
+ 299 25
= 433 144
imp 432 434
+ 428 2
= 436 80
imp 437 8
all 438
imp 439 8
= 25 0
imp 440 441
imp 442 8
imp 435 443
imp 444 8
s 428
+ 446 2
= 447 80
imp 448 8
all 449
imp 450 8
= 22 0
imp 451 452
+ 66 22
v n21
s 455
= 454 456
v n26
s 458
= 50 459
imp 460 8
all 461
imp 462 8
imp 463 137
all 464
all 465
v n24
s 467
s 468
* 469 4
s 470
= 142 471
imp 472 8
all 473
imp 474 8
* 2 471
+ 476 44
= 12 477
imp 478 8
all 479
imp 480 8
imp 481 8
imp 475 482
imp 483 8
imp 484 8
imp 466 485
imp 486 8
imp 487 8
imp 97 488
imp 489 8
imp 490 8
all 491
imp 492 8
imp 493 8
all 494
imp 495 8
v n16
= 50 497
imp 498 8
all 499
imp 500 8
imp 501 137
all 502
all 503
s 82
* 505 4
s 506
= 180 507
imp 508 8
all 509
imp 510 8
* 2 507
+ 512 25
= 12 513
imp 514 8
all 515
imp 516 8
imp 517 8
imp 511 518
imp 519 8
imp 520 8
imp 504 521
imp 522 8
imp 523 8
imp 97 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 529 8
all 530
imp 531 8
* 244 299
= 533 12
imp 534 8
imp 243 535
imp 536 8
imp 537 8
imp 532 538
imp 539 8
imp 540 8
imp 496 541
imp 542 8
imp 543 8
imp 457 544
imp 545 8
imp 546 8
all 547
imp 548 8
imp 549 8
all 550
imp 551 8
imp 552 8
all 553
imp 554 8
imp 555 8
all 556
imp 557 8
imp 432 558
imp 559 8
imp 453 560
imp 561 8
= 142 82
imp 563 8
all 564
imp 565 8
= 12 0
imp 566 567
+ 82 2
= 569 44
imp 570 8
all 571
imp 572 8
+ 143 22
= 574 80
= 142 182
imp 576 8
all 577
imp 578 8
+ 187 44
= 12 580
imp 581 8
all 582
imp 583 8
imp 584 8
imp 579 585
imp 586 8
imp 587 8
imp 179 588
imp 589 8
imp 590 8
imp 97 591
imp 592 8
imp 593 8
all 594
imp 595 8
imp 596 8
all 597
imp 598 8
v n22
= 50 600
imp 601 8
all 602
imp 603 8
imp 604 137
all 605
all 606
v n20
s 608
* 609 4
s 610
= 180 611
imp 612 8
all 613
imp 614 8
* 2 611
+ 616 25
= 12 617
imp 618 8
all 619
imp 620 8
imp 621 8
imp 615 622
imp 623 8
imp 624 8
imp 607 625
imp 626 8
imp 627 8
imp 97 628
imp 629 8
imp 630 8
all 631
imp 632 8
imp 633 8
all 634
imp 635 8
* 244 215
= 637 12
imp 638 8
imp 243 639
imp 640 8
imp 641 8
imp 636 642
imp 643 8
imp 644 8
imp 599 645
imp 646 8
imp 647 8
imp 575 648
imp 649 8
imp 650 8
all 651
imp 652 8
imp 653 8
all 654
imp 655 8
imp 656 8
all 657
imp 658 8
imp 659 8
all 660
imp 661 8
imp 573 662
imp 663 8
imp 568 664
imp 665 8
= 50 427
imp 667 8
all 668
imp 669 8
* 4 455
s 671
+ 672 2
= 673 123
imp 674 8
all 675
imp 676 8
+ 128 671
= 25 678
imp 679 8
all 680
imp 681 8
imp 682 8
imp 677 683
imp 684 8
imp 117 685
imp 670 686
all 687
all 688
s 497
* 690 4
s 691
= 180 692
imp 693 8
all 694
imp 695 8
* 2 692
+ 697 25
= 12 698
imp 699 8
all 700
imp 701 8
imp 702 8
imp 696 703
imp 704 8
imp 705 8
imp 689 706
imp 707 8
imp 708 8
imp 97 709
imp 710 8
imp 711 8
all 712
imp 713 8
imp 714 8
all 715
imp 716 8
s 80
* 718 455
s 719
= 43 720
imp 721 8
all 722
imp 723 8
* 2 720
+ 725 4
= 600 726
imp 727 8
all 728
imp 729 8
imp 730 8
imp 724 731
imp 732 8
* 22 12
* 734 4
* 735 2
= 44 736
imp 737 8
imp 733 738
imp 739 8
imp 740 8
imp 717 741
imp 742 8
imp 743 8
imp 666 744
imp 745 8
imp 746 8
imp 562 747
imp 748 8
imp 749 8
imp 445 750
imp 751 8
imp 752 8
all 753
imp 754 8
imp 755 8
all 756
imp 757 8
imp 758 8
all 759
imp 760 8
imp 761 8
all 762
imp 763 8
imp 764 8
all 765
imp 766 8
imp 425 767
imp 425 8
= 2 0
imp 769 770
imp 771 8
imp 768 772
imp 773 8
imp 774 360
imp 775 8
imp 776 8
imp 65 777
imp 778 8
imp 779 8
all 780
imp 781 8
imp 782 8
all 783
imp 784 8
imp 417 785
all 786
imp 787 8
imp 413 788
imp 789 8
imp 790 8
imp 21 791
imp 792 8
imp 793 8
all 794
imp 795 8
imp 796 8
all 797
imp 798 8
= 180 400
imp 800 8
all 801
imp 802 8
+ 405 25
= 12 804
imp 805 8
all 806
imp 807 8
imp 808 8
imp 803 809
imp 810 8
* 718 98
s 812
= 43 813
imp 814 8
all 815
imp 816 8
* 2 813
+ 818 4
= 608 819
imp 820 8
all 821
imp 822 8
imp 823 8
imp 817 824
imp 825 8
imp 826 738
imp 827 8
imp 828 8
imp 717 829
imp 830 8
imp 831 8
imp 666 832
imp 833 8
imp 834 8
imp 562 835
imp 836 8
imp 837 8
imp 445 838
imp 839 8
imp 840 8
all 841
imp 842 8
imp 843 8
all 844
imp 845 8
imp 846 8
all 847
imp 848 8
imp 849 8
all 850
imp 851 8
imp 852 8
all 853
imp 854 8
imp 425 855
imp 856 772
imp 857 8
imp 858 360
imp 859 8
imp 860 8
imp 65 861
imp 862 8
imp 863 8
all 864
imp 865 8
imp 866 8
all 867
imp 868 8
imp 417 869
all 870
imp 871 8
imp 811 872
imp 873 8
imp 874 8
imp 21 875
imp 876 8
imp 877 8
all 878
imp 879 8
imp 880 8
all 881
imp 882 8
+ 397 2
= 884 215
imp 885 8
all 886
imp 887 8
imp 888 73
+ 215 2
= 890 396
imp 891 8
all 892
imp 893 8
+ 275 22
= 895 172
imp 670 137
all 897
all 898
= 142 692
imp 900 8
all 901
imp 902 8
+ 697 44
= 12 904
imp 905 8
all 906
imp 907 8
imp 908 8
imp 903 909
imp 910 8
imp 911 8
imp 899 912
imp 913 8
imp 914 8
imp 97 915
imp 916 8
imp 917 8
all 918
imp 919 8
imp 920 8
all 921
imp 922 8
= 50 82
imp 924 8
all 925
imp 926 8
imp 927 137
all 928
all 929
v n12
s 931
* 932 4
s 933
= 180 934
imp 935 8
all 936
imp 937 8
* 2 934
+ 939 25
= 12 940
imp 941 8
all 942
imp 943 8
imp 944 8
imp 938 945
imp 946 8
imp 947 8
imp 930 948
imp 949 8
imp 950 8
imp 97 951
imp 952 8
imp 953 8
all 954
imp 955 8
imp 956 8
all 957
imp 958 8
imp 959 250
imp 960 8
imp 961 8
imp 923 962
imp 963 8
imp 964 8
imp 896 965
imp 966 8
imp 967 8
all 968
imp 969 8
imp 970 8
all 971
imp 972 8
imp 973 8
all 974
imp 975 8
imp 976 8
all 977
imp 978 8
imp 894 979
imp 980 8
imp 889 981
imp 982 8
= 50 396
imp 984 8
all 985
imp 986 8
* 4 172
s 988
+ 989 2
= 990 123
imp 991 8
all 992
imp 993 8
+ 128 988
= 25 995
imp 996 8
all 997
imp 998 8
imp 999 8
imp 994 1000
imp 1001 8
imp 117 1002
imp 987 1003
all 1004
all 1005
* 718 4
s 1007
= 24 1008
imp 1009 8
all 1010
imp 1011 8
* 2 1008
+ 1013 22
= 12 1014
imp 1015 8
all 1016
imp 1017 8
imp 1018 8
imp 1012 1019
imp 1020 8
imp 1021 8
imp 1006 1022
imp 1023 8
imp 1024 8
imp 97 1025
imp 1026 8
imp 1027 8
all 1028
imp 1029 8
imp 1030 8
all 1031
imp 1032 8
imp 1033 329
imp 1034 8
imp 1035 8
imp 983 1036
imp 1037 8
imp 1038 8
all 1039
imp 1040 8
imp 1041 8
all 1042
imp 1043 8
* 300 44
* 1045 2
+ 4 1046
= 12 1047
imp 1044 1048
imp 883 1049
imp 799 1050
imp 395 1051
all 1052
all 1053
all 1054
all 1055
= 142 218
imp 1057 8
all 1058
imp 1059 8
+ 223 44
= 12 1061
imp 1062 8
all 1063
imp 1064 8
imp 1065 8
imp 1060 1066
imp 1067 8
= 43 299
imp 1069 8
all 1070
imp 1071 8
s 505
* 1073 4
s 1074
= 24 1075
imp 1076 8
all 1077
imp 1078 8
* 2 1075
+ 1080 22
= 12 1081
imp 1082 8
all 1083
imp 1084 8
imp 1085 8
imp 1079 1086
imp 1087 8
v n15
s 1089
= 43 1090
imp 1091 8
all 1092
imp 1093 8
+ 22 80
s 1095
+ 1096 2
= 1097 144
imp 1098 8
all 1099
imp 1100 8
s 600
= 426 1102
imp 1103 8
all 1104
imp 1105 8
= 433 456
imp 1106 1107
+ 1102 2
= 1109 80
imp 1110 8
all 1111
imp 1112 8
imp 1113 441
imp 1114 8
imp 1108 1115
imp 1116 8
s 1102
+ 1118 2
= 1119 80
imp 1120 8
all 1121
imp 1122 8
imp 1123 452
v n25
s 1125
= 454 1126
v n30
s 1128
= 50 1129
imp 1130 8
all 1131
imp 1132 8
imp 1133 137
all 1134
all 1135
v n28
s 1137
s 1138
* 1139 4
s 1140
= 142 1141
imp 1142 8
all 1143
imp 1144 8
* 2 1141
+ 1146 44
= 12 1147
imp 1148 8
all 1149
imp 1150 8
imp 1151 8
imp 1145 1152
imp 1153 8
imp 1154 8
imp 1136 1155
imp 1156 8
imp 1157 8
imp 97 1158
imp 1159 8
imp 1160 8
all 1161
imp 1162 8
imp 1163 8
all 1164
imp 1165 8
imp 1166 541
imp 1167 8
imp 1168 8
imp 1127 1169
imp 1170 8
imp 1171 8
all 1172
imp 1173 8
imp 1174 8
all 1175
imp 1176 8
imp 1177 8
all 1178
imp 1179 8
imp 1180 8
all 1181
imp 1182 8
imp 1106 1183
imp 1184 8
imp 1124 1185
imp 1186 8
= 142 172
imp 1188 8
all 1189
imp 1190 8
imp 1191 567
+ 172 2
= 1193 44
imp 1194 8
all 1195
imp 1196 8
+ 497 22
= 1198 80
= 50 455
imp 1200 8
all 1201
imp 1202 8
imp 1203 137
all 1204
all 1205
s 98
* 1207 4
s 1208
= 180 1209
imp 1210 8
all 1211
imp 1212 8
* 2 1209
+ 1214 25
= 12 1215
imp 1216 8
all 1217
imp 1218 8
imp 1219 8
imp 1213 1220
imp 1221 8
imp 1222 8
imp 1206 1223
imp 1224 8
imp 1225 8
imp 97 1226
imp 1227 8
imp 1228 8
all 1229
imp 1230 8
imp 1231 8
all 1232
imp 1233 8
imp 1234 642
imp 1235 8
imp 1236 8
imp 599 1237
imp 1238 8
imp 1239 8
imp 1199 1240
imp 1241 8
imp 1242 8
all 1243
imp 1244 8
imp 1245 8
all 1246
imp 1247 8
imp 1248 8
all 1249
imp 1250 8
imp 1251 8
all 1252
imp 1253 8
imp 1197 1254
imp 1255 8
imp 1192 1256
imp 1257 8
= 50 143
imp 1259 8
all 1260
imp 1261 8
* 4 1125
s 1263
+ 1264 2
= 1265 123
imp 1266 8
all 1267
imp 1268 8
+ 128 1263
= 25 1270
imp 1271 8
all 1272
imp 1273 8
imp 1274 8
imp 1269 1275
imp 1276 8
imp 117 1277
imp 1262 1278
all 1279
all 1280
* 1090 4
s 1282
= 180 1283
imp 1284 8
all 1285
imp 1286 8
* 2 1283
+ 1288 25
= 12 1289
imp 1290 8
all 1291
imp 1292 8
imp 1293 8
imp 1287 1294
imp 1295 8
imp 1296 8
imp 1281 1297
imp 1298 8
imp 1299 8
imp 97 1300
imp 1301 8
imp 1302 8
all 1303
imp 1304 8
imp 1305 8
all 1306
imp 1307 8
* 718 1125
s 1309
= 43 1310
imp 1311 8
all 1312
imp 1313 8
* 2 1310
+ 1315 4
= 458 1316
imp 1317 8
all 1318
imp 1319 8
imp 1320 8
imp 1314 1321
imp 1322 8
imp 1323 738
imp 1324 8
imp 1325 8
imp 1308 1326
imp 1327 8
imp 1328 8
imp 1258 1329
imp 1330 8
imp 1331 8
imp 1187 1332
imp 1333 8
imp 1334 8
imp 1117 1335
imp 1336 8
imp 1337 8
all 1338
imp 1339 8
imp 1340 8
all 1341
imp 1342 8
imp 1343 8
all 1344
imp 1345 8
imp 1346 8
all 1347
imp 1348 8
imp 1349 8
all 1350
imp 1351 8
imp 1101 1352
imp 1101 8
imp 1354 770
imp 1355 8
imp 1353 1356
imp 1357 8
imp 1358 360
imp 1359 8
imp 1360 8
imp 65 1361
imp 1362 8
imp 1363 8
all 1364
imp 1365 8
imp 1366 8
all 1367
imp 1368 8
imp 1094 1369
all 1370
imp 1371 8
imp 1088 1372
imp 1373 8
imp 1374 8
imp 21 1375
imp 1376 8
imp 1377 8
all 1378
imp 1379 8
imp 1380 8
all 1381
imp 1382 8
imp 1383 360
imp 1384 8
imp 1385 8
imp 65 1386
imp 1387 8
imp 1388 8
all 1389
imp 1390 8
imp 1391 8
all 1392
imp 1393 8
imp 1072 1394
all 1395
imp 1396 8
imp 1068 1397
imp 1398 8
imp 1399 8
imp 21 1400
imp 1401 8
imp 1402 8
all 1403
imp 1404 8
imp 1405 8
all 1406
imp 1407 8
= 180 218
imp 1409 8
all 1410
imp 1411 8
+ 223 25
= 12 1413
imp 1414 8
all 1415
imp 1416 8
imp 1417 8
imp 1412 1418
imp 1419 8
v n23
* 718 1421
s 1422
= 43 1423
imp 1424 8
all 1425
imp 1426 8
* 2 1423
+ 1428 4
= 467 1429
imp 1430 8
all 1431
imp 1432 8
imp 1433 8
imp 1427 1434
imp 1435 8
imp 1436 738
imp 1437 8
imp 1438 8
imp 1308 1439
imp 1440 8
imp 1441 8
imp 1258 1442
imp 1443 8
imp 1444 8
imp 1187 1445
imp 1446 8
imp 1447 8
imp 1117 1448
imp 1449 8
imp 1450 8
all 1451
imp 1452 8
imp 1453 8
all 1454
imp 1455 8
imp 1456 8
all 1457
imp 1458 8
imp 1459 8
all 1460
imp 1461 8
imp 1462 8
all 1463
imp 1464 8
imp 1101 1465
imp 1466 1356
imp 1467 8
imp 1468 360
imp 1469 8
imp 1470 8
imp 65 1471
imp 1472 8
imp 1473 8
all 1474
imp 1475 8
imp 1476 8
all 1477
imp 1478 8
imp 1094 1479
all 1480
imp 1481 8
imp 1088 1482
imp 1483 8
imp 1484 8
imp 21 1485
imp 1486 8
imp 1487 8
all 1488
imp 1489 8
imp 1490 8
all 1491
imp 1492 8
imp 1493 360
imp 1494 8
imp 1495 8
imp 65 1496
imp 1497 8
imp 1498 8
all 1499
imp 1500 8
imp 1501 8
all 1502
imp 1503 8
imp 1072 1504
all 1505
imp 1506 8
imp 1420 1507
imp 1508 8
imp 1509 8
imp 21 1510
imp 1511 8
imp 1512 8
all 1513
imp 1514 8
imp 1515 8
all 1516
imp 1517 8
+ 505 2
= 1519 44
imp 1520 8
all 1521
imp 1522 8
imp 1523 73
= 75 82
imp 1525 8
all 1526
imp 1527 8
= 81 143
= 142 611
imp 1530 8
all 1531
imp 1532 8
+ 616 44
= 12 1534
imp 1535 8
all 1536
imp 1537 8
imp 1538 8
imp 1533 1539
imp 1540 8
imp 1541 8
imp 607 1542
imp 1543 8
imp 1544 8
imp 97 1545
imp 1546 8
imp 1547 8
all 1548
imp 1549 8
imp 1550 8
all 1551
imp 1552 8
imp 1553 253
imp 1554 8
imp 1555 8
imp 1529 1556
imp 1557 8
imp 1558 8
all 1559
imp 1560 8
imp 1561 8
all 1562
imp 1563 8
imp 1564 8
all 1565
imp 1566 8
imp 1567 8
all 1568
imp 1569 8
imp 1528 1570
imp 1571 8
imp 1524 1572
imp 1573 8
* 4 143
s 1575
+ 1576 2
= 1577 123
imp 1578 8
all 1579
imp 1580 8
+ 128 1575
= 25 1582
imp 1583 8
all 1584
imp 1585 8
imp 1586 8
imp 1581 1587
imp 1588 8
imp 117 1589
imp 279 1590
all 1591
all 1592
imp 1593 316
imp 1594 8
imp 1595 8
imp 97 1596
imp 1597 8
imp 1598 8
all 1599
imp 1600 8
imp 1601 8
all 1602
imp 1603 8
imp 1604 329
imp 1605 8
imp 1606 8
imp 1574 1607
imp 1608 8
imp 1609 8
all 1610
imp 1611 8
imp 1612 8
all 1613
imp 1614 8
imp 1615 360
imp 1616 8
imp 1617 8
imp 65 1618
imp 1619 8
imp 1620 8
all 1621
imp 1622 8
imp 1623 8
all 1624
imp 1625 8
imp 1072 1626
all 1627
imp 1628 8
imp 231 1629
imp 1630 8
imp 1631 8
imp 21 1632
imp 1633 8
imp 1634 8
all 1635
imp 1636 8
imp 1637 8
all 1638
imp 1639 8
* 216 25
* 1641 2
+ 4 1642
= 12 1643
imp 1640 1644
imp 1518 1645
imp 1408 1646
all 1647
all 1648
all 1649
imp 1056 1650
all 1651
all 1652
all 1653
all 1654
all 1655
all 1656
all 1657
all 1658
= 142 300
imp 1660 8
all 1661
imp 1662 8
+ 22 2
= 1664 397
imp 1665 8
all 1666
imp 1667 8
* 141 4
s 1669
= 180 1670
imp 1671 8
all 1672
imp 1673 8
* 2 1670
+ 1675 25
= 12 1676
imp 1677 8
all 1678
imp 1679 8
imp 1680 8
imp 1674 1681
imp 1682 8
= 43 215
imp 1684 8
all 1685
imp 1686 8
* 141 608
s 1688
= 50 1689
imp 1690 8
all 1691
imp 1692 8
* 2 1689
+ 1694 12
= 455 1695
imp 1696 8
all 1697
imp 1698 8
imp 1699 8
imp 1693 1700
imp 1701 8
= 884 44
imp 1703 8
all 1704
imp 1705 8
imp 1706 770
= 75 396
imp 1708 8
all 1709
imp 1710 8
= 81 172
* 244 25
= 1713 12
imp 1714 8
imp 243 1715
imp 1716 8
imp 1717 8
imp 207 1718
imp 1719 8
imp 1720 8
imp 923 1721
imp 1722 8
imp 1723 8
imp 1712 1724
imp 1725 8
imp 1726 8
all 1727
imp 1728 8
imp 1729 8
all 1730
imp 1731 8
imp 1732 8
all 1733
imp 1734 8
imp 1735 8
all 1736
imp 1737 8
imp 1711 1738
imp 1739 8
imp 1707 1740
imp 1741 8
imp 1742 329
imp 1743 8
imp 1744 8
imp 1702 1745
imp 1746 8
imp 1747 8
all 1748
imp 1749 8
imp 1750 8
all 1751
imp 1752 8
imp 1753 360
imp 1754 8
imp 1755 8
imp 65 1756
imp 1757 8
imp 1758 8
all 1759
imp 1760 8
imp 1761 8
all 1762
imp 1763 8
imp 1687 1764
all 1765
imp 1766 8
imp 1683 1767
imp 1768 8
imp 1769 8
imp 21 1770
imp 1771 8
imp 1772 8
all 1773
imp 1774 8
imp 1775 8
all 1776
imp 1777 8
= 24 1670
imp 1779 8
all 1780
imp 1781 8
+ 1675 22
= 12 1783
imp 1784 8
all 1785
imp 1786 8
imp 1787 8
imp 1782 1788
imp 1789 8
* 141 427
s 1791
= 50 1792
imp 1793 8
all 1794
imp 1795 8
* 2 1792
+ 1797 12
= 98 1798
imp 1799 8
all 1800
imp 1801 8
imp 1802 8
imp 1796 1803
imp 1804 8
imp 1805 1745
imp 1806 8
imp 1807 8
all 1808
imp 1809 8
imp 1810 8
all 1811
imp 1812 8
imp 1813 360
imp 1814 8
imp 1815 8
imp 65 1816
imp 1817 8
imp 1818 8
all 1819
imp 1820 8
imp 1821 8
all 1822
imp 1823 8
imp 1687 1824
all 1825
imp 1826 8
imp 1790 1827
imp 1828 8
imp 1829 8
imp 21 1830
imp 1831 8
imp 1832 8
all 1833
imp 1834 8
imp 1835 8
all 1836
imp 1837 8
* 12 215
+ 2 1839
= 4 1840
imp 1838 1841
imp 1778 1842
imp 1668 1843
all 1844
all 1845
all 1846
s 275
+ 1848 2
= 1849 299
imp 1850 8
all 1851
imp 1852 8
imp 1853 73
+ 299 2
= 1855 275
imp 1856 8
all 1857
imp 1858 8
+ 396 22
= 1860 931
imp 1262 137
all 1862
all 1863
= 142 1283
imp 1865 8
all 1866
imp 1867 8
+ 1288 44
= 12 1869
imp 1870 8
all 1871
imp 1872 8
imp 1873 8
imp 1868 1874
imp 1875 8
imp 1876 8
imp 1864 1877
imp 1878 8
imp 1879 8
imp 97 1880
imp 1881 8
imp 1882 8
all 1883
imp 1884 8
imp 1885 8
all 1886
imp 1887 8
= 50 1089
imp 1889 8
all 1890
imp 1891 8
imp 1892 137
all 1893
all 1894
* 421 4
s 1896
= 180 1897
imp 1898 8
all 1899
imp 1900 8
* 2 1897
+ 1902 25
= 12 1903
imp 1904 8
all 1905
imp 1906 8
imp 1907 8
imp 1901 1908
imp 1909 8
imp 1910 8
imp 1895 1911
imp 1912 8
imp 1913 8
imp 97 1914
imp 1915 8
imp 1916 8
all 1917
imp 1918 8
imp 1919 8
all 1920
imp 1921 8
imp 1922 250
imp 1923 8
imp 1924 8
imp 1888 1925
imp 1926 8
imp 1927 8
imp 1861 1928
imp 1929 8
imp 1930 8
all 1931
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
imp 1859 1942
imp 1943 8
imp 1854 1944
imp 1945 8
= 50 66
imp 1947 8
all 1948
imp 1949 8
* 4 931
s 1951
+ 1952 2
= 1953 123
imp 1954 8
all 1955
imp 1956 8
+ 128 1951
= 25 1958
imp 1959 8
all 1960
imp 1961 8
imp 1962 8
imp 1957 1963
imp 1964 8
imp 117 1965
imp 1950 1966
all 1967
all 1968
* 1848 4
s 1970
= 24 1971
imp 1972 8
all 1973
imp 1974 8
* 2 1971
+ 1976 22
= 12 1977
imp 1978 8
all 1979
imp 1980 8
imp 1981 8
imp 1975 1982
imp 1983 8
imp 1984 8
imp 1969 1985
imp 1986 8
imp 1987 8
imp 97 1988
imp 1989 8
imp 1990 8
all 1991
imp 1992 8
imp 1993 8
all 1994
imp 1995 8
imp 1996 329
imp 1997 8
imp 1998 8
imp 1946 1999
imp 2000 8
imp 2001 8
all 2002
imp 2003 8
imp 2004 8
all 2005
imp 2006 8
s 1848
* 2008 4
s 2009
= 142 2010
imp 2011 8
all 2012
imp 2013 8
* 2 2010
+ 2015 44
= 12 2016
imp 2017 8
all 2018
imp 2019 8
imp 2020 8
imp 2014 2021
imp 2022 8
= 43 397
imp 2024 8
all 2025
imp 2026 8
+ 22 396
s 2028
+ 2029 2
= 2030 932
imp 2031 8
all 2032
imp 2033 8
= 426 144
imp 2035 8
all 2036
imp 2037 8
= 433 690
imp 2038 2039
+ 144 2
= 2041 80
imp 2042 8
all 2043
imp 2044 8
imp 2045 441
imp 2046 8
imp 2040 2047
imp 2048 8
s 144
+ 2050 2
= 2051 80
imp 2052 8
all 2053
imp 2054 8
imp 2055 452
= 454 609
= 50 1126
imp 2058 8
all 2059
imp 2060 8
imp 2061 137
all 2062
all 2063
s 1421
s 2065
* 2066 4
s 2067
= 142 2068
imp 2069 8
all 2070
imp 2071 8
* 2 2068
+ 2073 44
= 12 2074
imp 2075 8
all 2076
imp 2077 8
imp 2078 8
imp 2072 2079
imp 2080 8
imp 2081 8
imp 2064 2082
imp 2083 8
imp 2084 8
imp 97 2085
imp 2086 8
imp 2087 8
all 2088
imp 2089 8
imp 2090 8
all 2091
imp 2092 8
imp 2093 541
imp 2094 8
imp 2095 8
imp 2057 2096
imp 2097 8
imp 2098 8
all 2099
imp 2100 8
imp 2101 8
all 2102
imp 2103 8
imp 2104 8
all 2105
imp 2106 8
imp 2107 8
all 2108
imp 2109 8
imp 2038 2110
imp 2111 8
imp 2056 2112
imp 2113 8
= 142 1089
imp 2115 8
all 2116
imp 2117 8
imp 2118 567
+ 1089 2
= 2120 44
imp 2121 8
all 2122
imp 2123 8
+ 427 22
= 2125 80
= 50 1421
imp 2127 8
all 2128
imp 2129 8
imp 2130 137
all 2131
all 2132
* 456 4
s 2134
= 180 2135
imp 2136 8
all 2137
imp 2138 8
* 2 2135
+ 2140 25
= 12 2141
imp 2142 8
all 2143
imp 2144 8
imp 2145 8
imp 2139 2146
imp 2147 8
imp 2148 8
imp 2133 2149
imp 2150 8
imp 2151 8
imp 97 2152
imp 2153 8
imp 2154 8
all 2155
imp 2156 8
imp 2157 8
all 2158
imp 2159 8
imp 2160 642
imp 2161 8
imp 2162 8
imp 599 2163
imp 2164 8
imp 2165 8
imp 2126 2166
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
imp 2124 2180
imp 2181 8
imp 2119 2182
imp 2183 8
* 4 608
s 2185
+ 2186 2
= 2187 123
imp 2188 8
all 2189
imp 2190 8
+ 128 2185
= 25 2192
imp 2193 8
all 2194
imp 2195 8
imp 2196 8
imp 2191 2197
imp 2198 8
imp 117 2199
imp 102 2200
all 2201
all 2202
= 180 146
imp 2204 8
all 2205
imp 2206 8
+ 151 25
= 12 2208
imp 2209 8
all 2210
imp 2211 8
imp 2212 8
imp 2207 2213
imp 2214 8
imp 2215 8
imp 2203 2216
imp 2217 8
imp 2218 8
imp 97 2219
imp 2220 8
imp 2221 8
all 2222
imp 2223 8
imp 2224 8
all 2225
imp 2226 8
* 718 608
s 2228
= 43 2229
imp 2230 8
all 2231
imp 2232 8
* 2 2229
+ 2234 4
= 455 2235
imp 2236 8
all 2237
imp 2238 8
imp 2239 8
imp 2233 2240
imp 2241 8
imp 2242 738
imp 2243 8
imp 2244 8
imp 2227 2245
imp 2246 8
imp 2247 8
imp 2184 2248
imp 2249 8
imp 2250 8
imp 2114 2251
imp 2252 8
imp 2253 8
imp 2049 2254
imp 2255 8
imp 2256 8
all 2257
imp 2258 8
imp 2259 8
all 2260
imp 2261 8
imp 2262 8
all 2263
imp 2264 8
imp 2265 8
all 2266
imp 2267 8
imp 2268 8
all 2269
imp 2270 8
imp 2034 2271
imp 2034 8
imp 2273 770
imp 2274 8
imp 2272 2275
imp 2276 8
imp 2277 360
imp 2278 8
imp 2279 8
imp 65 2280
imp 2281 8
imp 2282 8
all 2283
imp 2284 8
imp 2285 8
all 2286
imp 2287 8
imp 2027 2288
all 2289
imp 2290 8
imp 2023 2291
imp 2292 8
imp 2293 8
imp 21 2294
imp 2295 8
imp 2296 8
all 2297
imp 2298 8
imp 2299 8
all 2300
imp 2301 8
= 180 2010
imp 2303 8
all 2304
imp 2305 8
+ 2015 25
= 12 2307
imp 2308 8
all 2309
imp 2310 8
imp 2311 8
imp 2306 2312
imp 2313 8
* 718 427
s 2315
= 43 2316
imp 2317 8
all 2318
imp 2319 8
* 2 2316
+ 2321 4
= 98 2322
imp 2323 8
all 2324
imp 2325 8
imp 2326 8
imp 2320 2327
imp 2328 8
imp 2329 738
imp 2330 8
imp 2331 8
imp 2227 2332
imp 2333 8
imp 2334 8
imp 2184 2335
imp 2336 8
imp 2337 8
imp 2114 2338
imp 2339 8
imp 2340 8
imp 2049 2341
imp 2342 8
imp 2343 8
all 2344
imp 2345 8
imp 2346 8
all 2347
imp 2348 8
imp 2349 8
all 2350
imp 2351 8
imp 2352 8
all 2353
imp 2354 8
imp 2355 8
all 2356
imp 2357 8
imp 2034 2358
imp 2359 2275
imp 2360 8
imp 2361 360
imp 2362 8
imp 2363 8
imp 65 2364
imp 2365 8
imp 2366 8
all 2367
imp 2368 8
imp 2369 8
all 2370
imp 2371 8
imp 2027 2372
all 2373
imp 2374 8
imp 2314 2375
imp 2376 8
imp 2377 8
imp 21 2378
imp 2379 8
imp 2380 8
all 2381
imp 2382 8
imp 2383 8
all 2384
imp 2385 8
* 216 22
* 2387 2
+ 4 2388
= 12 2389
imp 2386 2390
imp 2302 2391
imp 2007 2392
imp 1847 2393
imp 1663 2394
all 2395
all 2396
all 2397
all 2398
all 2399
all 2400
all 2401
all 2402
all 2403
all 2404
all 2405
s 26
* 2407 4
s 2408
= 24 2409
imp 2410 8
all 2411
imp 2412 8
* 2 2409
+ 2414 22
= 12 2415
imp 2416 8
all 2417
imp 2418 8
imp 2419 8
imp 2413 2420
imp 2421 8
= 43 141
imp 2423 8
all 2424
imp 2425 8
= 1849 44
imp 2427 8
all 2428
imp 2429 8
imp 2430 73
= 75 275
imp 2432 8
all 2433
imp 2434 8
= 81 931
imp 1888 253
imp 2437 8
imp 2438 8
imp 2436 2439
imp 2440 8
imp 2441 8
all 2442
imp 2443 8
imp 2444 8
all 2445
imp 2446 8
imp 2447 8
all 2448
imp 2449 8
imp 2450 8
all 2451
imp 2452 8
imp 2435 2453
imp 2454 8
imp 2431 2455
imp 2456 8
imp 2457 332
imp 2458 8
imp 2459 8
all 2460
imp 2461 8
imp 2462 8
all 2463
imp 2464 8
imp 2465 360
imp 2466 8
imp 2467 8
imp 65 2468
imp 2469 8
imp 2470 8
all 2471
imp 2472 8
imp 2473 8
all 2474
imp 2475 8
imp 2426 2476
all 2477
imp 2478 8
imp 2422 2479
imp 2480 8
imp 2481 8
imp 21 2482
imp 2483 8
imp 2484 8
all 2485
imp 2486 8
imp 2487 8
all 2488
imp 2489 8
= 50 215
imp 2491 8
all 2492
imp 2493 8
* 4 300
s 2495
+ 2496 2
= 2497 123
imp 2498 8
all 2499
imp 2500 8
+ 128 2495
= 25 2502
imp 2503 8
all 2504
imp 2505 8
imp 2506 8
imp 2501 2507
imp 2508 8
imp 117 2509
imp 2494 2510
all 2511
all 2512
imp 41 8
imp 2513 2514
imp 2515 8
imp 2516 8
imp 97 2517
imp 2518 8
imp 2519 8
all 2520
imp 2521 8
imp 2522 8
all 2523
imp 2524 8
imp 2490 2525
all 2526
all 2527
all 2528
= 1664 1848
imp 2530 8
all 2531
imp 2532 8
* 141 98
s 2534
= 50 2535
imp 2536 8
all 2537
imp 2538 8
* 2 2535
+ 2540 12
= 608 2541
imp 2542 8
all 2543
imp 2544 8
imp 2545 8
imp 2539 2546
imp 2547 8
imp 2548 1745
imp 2549 8
imp 2550 8
all 2551
imp 2552 8
imp 2553 8
all 2554
imp 2555 8
imp 2556 360
imp 2557 8
imp 2558 8
imp 65 2559
imp 2560 8
imp 2561 8
all 2562
imp 2563 8
imp 2564 8
all 2565
imp 2566 8
imp 1687 2567
all 2568
imp 2569 8
imp 1683 2570
imp 2571 8
imp 2572 8
imp 21 2573
imp 2574 8
imp 2575 8
all 2576
imp 2577 8
imp 2578 8
all 2579
imp 2580 8
* 141 143
s 2582
= 50 2583
imp 2584 8
all 2585
imp 2586 8
* 2 2583
+ 2588 12
= 427 2589
imp 2590 8
all 2591
imp 2592 8
imp 2593 8
imp 2587 2594
imp 2595 8
imp 2596 1745
imp 2597 8
imp 2598 8
all 2599
imp 2600 8
imp 2601 8
all 2602
imp 2603 8
imp 2604 360
imp 2605 8
imp 2606 8
imp 65 2607
imp 2608 8
imp 2609 8
all 2610
imp 2611 8
imp 2612 8
all 2613
imp 2614 8
imp 1687 2615
all 2616
imp 2617 8
imp 1790 2618
imp 2619 8
imp 2620 8
imp 21 2621
imp 2622 8
imp 2623 8
all 2624
imp 2625 8
imp 2626 8
all 2627
imp 2628 8
imp 2629 1841
imp 2581 2630
imp 2533 2631
all 2632
all 2633
all 2634
* 4 1848
s 2636
+ 2637 2
= 2638 123
imp 2639 8
all 2640
imp 2641 8
+ 128 2636
= 25 2643
imp 2644 8
all 2645
imp 2646 8
imp 2647 8
imp 2642 2648
imp 2649 8
imp 117 2650
imp 987 2651
all 2652
all 2653
= 142 1008
imp 2655 8
all 2656
imp 2657 8
+ 1013 44
= 12 2659
imp 2660 8
all 2661
imp 2662 8
imp 2663 8
imp 2658 2664
imp 2665 8
imp 2666 8
imp 2654 2667
imp 2668 8
imp 2669 8
imp 97 2670
imp 2671 8
imp 2672 8
all 2673
imp 2674 8
imp 2675 8
all 2676
imp 2677 8
s 718
* 2679 4
s 2680
= 180 2681
imp 2682 8
all 2683
imp 2684 8
* 2 2681
+ 2686 25
= 12 2687
imp 2688 8
all 2689
imp 2690 8
imp 2691 8
imp 2685 2692
imp 2693 8
= 43 1848
imp 2695 8
all 2696
imp 2697 8
s 421
* 2699 4
s 2700
= 24 2701
imp 2702 8
all 2703
imp 2704 8
* 2 2701
+ 2706 22
= 12 2707
imp 2708 8
all 2709
imp 2710 8
imp 2711 8
imp 2705 2712
imp 2713 8
= 43 505
imp 2715 8
all 2716
imp 2717 8
= 1097 690
imp 2719 8
all 2720
imp 2721 8
= 426 456
imp 2723 8
all 2724
imp 2725 8
= 433 609
imp 2726 2727
+ 456 2
= 2729 80
imp 2730 8
all 2731
imp 2732 8
imp 2733 441
imp 2734 8
imp 2728 2735
imp 2736 8
s 456
+ 2738 2
= 2739 80
imp 2740 8
all 2741
imp 2742 8
imp 2743 452
= 454 468
v n29
s 2746
= 50 2747
imp 2748 8
all 2749
imp 2750 8
imp 2751 137
all 2752
all 2753
v n27
s 2755
s 2756
* 2757 4
s 2758
= 142 2759
imp 2760 8
all 2761
imp 2762 8
* 2 2759
+ 2764 44
= 12 2765
imp 2766 8
all 2767
imp 2768 8
imp 2769 8
imp 2763 2770
imp 2771 8
imp 2772 8
imp 2754 2773
imp 2774 8
imp 2775 8
imp 97 2776
imp 2777 8
imp 2778 8
all 2779
imp 2780 8
imp 2781 8
all 2782
imp 2783 8
imp 2784 541
imp 2785 8
imp 2786 8
imp 2745 2787
imp 2788 8
imp 2789 8
all 2790
imp 2791 8
imp 2792 8
all 2793
imp 2794 8
imp 2795 8
all 2796
imp 2797 8
imp 2798 8
all 2799
imp 2800 8
imp 2726 2801
imp 2802 8
imp 2744 2803
imp 2804 8
* 4 467
s 2806
+ 2807 2
= 2808 123
imp 2809 8
all 2810
imp 2811 8
+ 128 2806
= 25 2813
imp 2814 8
all 2815
imp 2816 8
imp 2817 8
imp 2812 2818
imp 2819 8
imp 117 2820
imp 1262 2821
all 2822
all 2823
imp 2824 1297
imp 2825 8
imp 2826 8
imp 97 2827
imp 2828 8
imp 2829 8
all 2830
imp 2831 8
imp 2832 8
all 2833
imp 2834 8
* 718 467
s 2836
= 43 2837
imp 2838 8
all 2839
imp 2840 8
* 2 2837
+ 2842 4
= 1125 2843
imp 2844 8
all 2845
imp 2846 8
imp 2847 8
imp 2841 2848
imp 2849 8
imp 2850 738
imp 2851 8
imp 2852 8
imp 2835 2853
imp 2854 8
imp 2855 8
imp 1258 2856
imp 2857 8
imp 2858 8
imp 2805 2859
imp 2860 8
imp 2861 8
imp 2737 2862
imp 2863 8
imp 2864 8
all 2865
imp 2866 8
imp 2867 8
all 2868
imp 2869 8
imp 2870 8
all 2871
imp 2872 8
imp 2873 8
all 2874
imp 2875 8
imp 2876 8
all 2877
imp 2878 8
imp 2722 2879
imp 2722 8
imp 2881 770
imp 2882 8
imp 2880 2883
imp 2884 8
imp 2885 360
imp 2886 8
imp 2887 8
imp 65 2888
imp 2889 8
imp 2890 8
all 2891
imp 2892 8
imp 2893 8
all 2894
imp 2895 8
imp 2718 2896
all 2897
imp 2898 8
imp 2714 2899
imp 2900 8
imp 2901 8
imp 21 2902
imp 2903 8
imp 2904 8
all 2905
imp 2906 8
imp 2907 8
all 2908
imp 2909 8
imp 2910 360
imp 2911 8
imp 2912 8
imp 65 2913
imp 2914 8
imp 2915 8
all 2916
imp 2917 8
imp 2918 8
all 2919
imp 2920 8
imp 2698 2921
all 2922
imp 2923 8
imp 2694 2924
imp 2925 8
imp 2926 8
imp 21 2927
imp 2928 8
imp 2929 8
all 2930
imp 2931 8
imp 2932 8
all 2933
imp 2934 8
= 24 2681
imp 2936 8
all 2937
imp 2938 8
+ 2686 22
= 12 2940
imp 2941 8
all 2942
imp 2943 8
imp 2944 8
imp 2939 2945
imp 2946 8
* 718 600
s 2948
= 43 2949
imp 2950 8
all 2951
imp 2952 8
* 2 2949
+ 2954 4
= 1421 2955
imp 2956 8
all 2957
imp 2958 8
imp 2959 8
imp 2953 2960
imp 2961 8
imp 2962 738
imp 2963 8
imp 2964 8
imp 2835 2965
imp 2966 8
imp 2967 8
imp 1258 2968
imp 2969 8
imp 2970 8
imp 2805 2971
imp 2972 8
imp 2973 8
imp 2737 2974
imp 2975 8
imp 2976 8
all 2977
imp 2978 8
imp 2979 8
all 2980
imp 2981 8
imp 2982 8
all 2983
imp 2984 8
imp 2985 8
all 2986
imp 2987 8
imp 2988 8
all 2989
imp 2990 8
imp 2722 2991
imp 2992 2883
imp 2993 8
imp 2994 360
imp 2995 8
imp 2996 8
imp 65 2997
imp 2998 8
imp 2999 8
all 3000
imp 3001 8
imp 3002 8
all 3003
imp 3004 8
imp 2718 3005
all 3006
imp 3007 8
imp 2714 3008
imp 3009 8
imp 3010 8
imp 21 3011
imp 3012 8
imp 3013 8
all 3014
imp 3015 8
imp 3016 8
all 3017
imp 3018 8
imp 3019 360
imp 3020 8
imp 3021 8
imp 65 3022
imp 3023 8
imp 3024 8
all 3025
imp 3026 8
imp 3027 8
all 3028
imp 3029 8
imp 2698 3030
all 3031
imp 3032 8
imp 2947 3033
imp 3034 8
imp 3035 8
imp 21 3036
imp 3037 8
imp 3038 8
all 3039
imp 3040 8
imp 3041 8
all 3042
imp 3043 8
* 141 22
* 3045 12
+ 2 3046
= 4 3047
imp 3044 3048
imp 2935 3049
imp 2678 3050
imp 2635 3051
all 3052
all 3053
all 3054
all 3055
all 3056
all 3057
all 3058
all 3059
all 3060
all 3061
imp 2529 3062
imp 2406 3063
imp 1659 3064
imp 391 3065"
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
s 0
+ 191 1
* 191 5
s 193
= 192 194
imp 195 76
all 196
imp 197 76
* 1 194
+ 199 0
= 17 200
imp 201 76
all 202
imp 203 76
imp 204 76
imp 198 205
imp 206 76
s 99
+ 208 1
s 114
* 210 5
s 211
= 209 212
imp 213 76
all 214
imp 215 76
* 1 212
+ 217 99
= 17 218
imp 219 76
all 220
imp 221 76
imp 222 76
imp 216 223
imp 224 76
v n5
= 7 226
imp 227 76
all 228
imp 229 76
* 208 114
s 231
= 147 232
imp 233 76
all 234
imp 235 76
* 1 232
+ 237 17
= 226 238
imp 239 76
all 240
imp 241 76
imp 242 76
imp 236 243
imp 244 76
v n11
s 246
+ 247 1
= 248 226
imp 249 76
all 250
imp 251 76
= 5 0
imp 252 253
+ 226 1
= 255 246
imp 256 76
all 257
imp 258 76
v n8
+ 260 99
v n14
= 261 262
s 191
+ 264 1
= 265 194
imp 266 76
all 267
imp 268 76
+ 199 191
= 17 270
imp 271 76
all 272
imp 273 76
imp 274 76
imp 269 275
imp 276 76
v n19
= 147 278
imp 279 76
all 280
imp 281 76
* 146 99
s 283
= 7 284
imp 285 76
all 286
imp 287 76
* 1 284
+ 289 5
= 114 290
imp 291 76
all 292
imp 293 76
imp 294 76
imp 288 295
imp 296 76
* 146 5
s 298
+ 299 1
s 146
* 301 99
s 302
= 300 303
imp 304 76
all 305
imp 306 76
* 1 303
+ 308 298
= 114 309
imp 310 76
all 311
imp 312 76
imp 313 76
imp 307 314
imp 315 76
imp 297 316
imp 282 317
all 318
all 319
s 226
+ 321 1
v n17
s 323
* 324 5
s 325
= 322 326
imp 327 76
all 328
imp 329 76
* 1 326
+ 331 226
= 17 332
imp 333 76
all 334
imp 335 76
imp 336 76
imp 330 337
imp 338 76
imp 339 76
imp 320 340
imp 341 76
imp 342 76
imp 277 343
imp 344 76
imp 345 76
all 346
imp 347 76
imp 348 76
all 349
imp 350 76
v n13
= 147 352
imp 353 76
all 354
imp 355 76
imp 356 317
all 357
all 358
+ 210 1
* 247 5
s 361
= 360 362
imp 363 76
all 364
imp 365 76
* 1 362
+ 367 114
= 17 368
imp 369 76
all 370
imp 371 76
imp 372 76
imp 366 373
imp 374 76
imp 375 76
imp 359 376
imp 377 76
imp 378 76
imp 277 379
imp 380 76
imp 381 76
all 382
imp 383 76
imp 384 76
all 385
imp 386 76
= 147 260
imp 388 76
all 389
imp 390 76
imp 391 317
all 392
all 393
v n6
s 395
* 396 5
s 397
= 209 398
imp 399 76
all 400
imp 401 76
* 1 398
+ 403 99
= 17 404
imp 405 76
all 406
imp 407 76
imp 408 76
imp 402 409
imp 410 76
imp 411 76
imp 394 412
imp 413 76
imp 414 76
imp 277 415
imp 416 76
imp 417 76
all 418
imp 419 76
imp 420 76
all 421
imp 422 76
* 52 226
= 424 17
imp 425 76
imp 423 426
imp 427 76
imp 428 76
imp 387 429
imp 430 76
imp 431 76
imp 351 432
imp 433 76
imp 434 76
imp 263 435
imp 436 76
imp 437 76
all 438
imp 439 76
imp 440 76
all 441
imp 442 76
imp 443 76
all 444
imp 445 76
imp 446 76
all 447
imp 448 76
imp 259 449
imp 450 76
imp 254 451
imp 452 76
v n9
= 147 454
imp 455 76
all 456
imp 457 76
* 5 262
s 459
+ 460 1
= 461 303
imp 462 76
all 463
imp 464 76
+ 308 459
= 114 466
imp 467 76
all 468
imp 469 76
imp 470 76
imp 465 471
imp 472 76
imp 297 473
imp 458 474
all 475
all 476
v n7
s 478
* 479 5
s 480
= 209 481
imp 482 76
all 483
imp 484 76
* 1 481
+ 486 99
= 17 487
imp 488 76
all 489
imp 490 76
imp 491 76
imp 485 492
imp 493 76
imp 494 76
imp 477 495
imp 496 76
imp 497 76
imp 277 498
imp 499 76
imp 500 76
all 501
imp 502 76
imp 503 76
all 504
imp 505 76
= 17 52
imp 507 76
imp 506 508
imp 509 76
imp 510 76
imp 453 511
imp 512 76
imp 513 76
all 514
imp 515 76
imp 516 76
all 517
imp 518 76
s 18
+ 520 1
s 208
* 522 114
s 523
= 521 524
imp 525 76
all 526
imp 527 76
* 1 524
+ 529 18
= 226 530
imp 531 76
all 532
imp 533 76
imp 534 76
imp 528 535
imp 536 76
imp 537 76
imp 519 538
imp 539 76
imp 540 76
imp 245 541
imp 542 76
imp 543 76
all 544
imp 545 76
imp 546 76
all 547
imp 548 76
imp 230 549
all 550
imp 551 76
imp 225 552
imp 553 76
imp 554 76
imp 207 555
imp 556 76
imp 557 76
all 558
imp 559 76
imp 560 76
all 561
imp 562 76
imp 563 76
all 564
imp 565 76
all 566
all 567
all 568
imp 569 569
= 360 226
imp 571 76
all 572
imp 573 76
v n10
s 575
s 576
* 577 5
s 578
= 322 579
imp 580 76
all 581
imp 582 76
* 1 579
+ 584 226
= 17 585
imp 586 76
all 587
imp 588 76
imp 589 76
imp 583 590
imp 591 76
= 7 247
imp 593 76
all 594
imp 595 76
+ 99 454
s 597
+ 598 1
s 352
= 599 600
imp 601 76
all 602
imp 603 76
+ 260 1
v n18
s 606
= 605 607
imp 608 76
all 609
imp 610 76
+ 478 114
= 612 324
imp 611 613
+ 607 1
= 615 260
imp 616 76
all 617
imp 618 76
= 114 0
imp 619 620
imp 621 76
imp 614 622
imp 623 76
s 607
+ 625 1
= 626 260
imp 627 76
all 628
imp 629 76
= 99 0
imp 630 631
+ 246 99
v n21
s 634
= 633 635
v n26
s 637
= 147 638
imp 639 76
all 640
imp 641 76
imp 642 317
all 643
all 644
v n24
s 646
s 647
* 648 5
s 649
= 322 650
imp 651 76
all 652
imp 653 76
* 1 650
+ 655 226
= 17 656
imp 657 76
all 658
imp 659 76
imp 660 76
imp 654 661
imp 662 76
imp 663 76
imp 645 664
imp 665 76
imp 666 76
imp 277 667
imp 668 76
imp 669 76
all 670
imp 671 76
imp 672 76
all 673
imp 674 76
v n16
= 147 676
imp 677 76
all 678
imp 679 76
imp 680 317
all 681
all 682
s 262
* 684 5
s 685
= 360 686
imp 687 76
all 688
imp 689 76
* 1 686
+ 691 114
= 17 692
imp 693 76
all 694
imp 695 76
imp 696 76
imp 690 697
imp 698 76
imp 699 76
imp 683 700
imp 701 76
imp 702 76
imp 277 703
imp 704 76
imp 705 76
all 706
imp 707 76
imp 708 76
all 709
imp 710 76
* 52 478
= 712 17
imp 713 76
imp 423 714
imp 715 76
imp 716 76
imp 711 717
imp 718 76
imp 719 76
imp 675 720
imp 721 76
imp 722 76
imp 636 723
imp 724 76
imp 725 76
all 726
imp 727 76
imp 728 76
all 729
imp 730 76
imp 731 76
all 732
imp 733 76
imp 734 76
all 735
imp 736 76
imp 611 737
imp 738 76
imp 632 739
imp 740 76
= 322 262
imp 742 76
all 743
imp 744 76
= 17 0
imp 745 746
+ 262 1
= 748 226
imp 749 76
all 750
imp 751 76
+ 323 99
= 753 260
= 322 362
imp 755 76
all 756
imp 757 76
+ 367 226
= 17 759
imp 760 76
all 761
imp 762 76
imp 763 76
imp 758 764
imp 765 76
imp 766 76
imp 359 767
imp 768 76
imp 769 76
imp 277 770
imp 771 76
imp 772 76
all 773
imp 774 76
imp 775 76
all 776
imp 777 76
v n22
= 147 779
imp 780 76
all 781
imp 782 76
imp 783 317
all 784
all 785
v n20
s 787
* 788 5
s 789
= 360 790
imp 791 76
all 792
imp 793 76
* 1 790
+ 795 114
= 17 796
imp 797 76
all 798
imp 799 76
imp 800 76
imp 794 801
imp 802 76
imp 803 76
imp 786 804
imp 805 76
imp 806 76
imp 277 807
imp 808 76
imp 809 76
all 810
imp 811 76
imp 812 76
all 813
imp 814 76
* 52 395
= 816 17
imp 817 76
imp 423 818
imp 819 76
imp 820 76
imp 815 821
imp 822 76
imp 823 76
imp 778 824
imp 825 76
imp 826 76
imp 754 827
imp 828 76
imp 829 76
all 830
imp 831 76
imp 832 76
all 833
imp 834 76
imp 835 76
all 836
imp 837 76
imp 838 76
all 839
imp 840 76
imp 752 841
imp 842 76
imp 747 843
imp 844 76
= 147 606
imp 846 76
all 847
imp 848 76
* 5 634
s 850
+ 851 1
= 852 303
imp 853 76
all 854
imp 855 76
+ 308 850
= 114 857
imp 858 76
all 859
imp 860 76
imp 861 76
imp 856 862
imp 863 76
imp 297 864
imp 849 865
all 866
all 867
s 676
* 869 5
s 870
= 360 871
imp 872 76
all 873
imp 874 76
* 1 871
+ 876 114
= 17 877
imp 878 76
all 879
imp 880 76
imp 881 76
imp 875 882
imp 883 76
imp 884 76
imp 868 885
imp 886 76
imp 887 76
imp 277 888
imp 889 76
imp 890 76
all 891
imp 892 76
imp 893 76
all 894
imp 895 76
s 260
* 897 634
s 898
= 7 899
imp 900 76
all 901
imp 902 76
* 1 899
+ 904 5
= 779 905
imp 906 76
all 907
imp 908 76
imp 909 76
imp 903 910
imp 911 76
* 99 17
* 913 5
* 914 1
= 226 915
imp 916 76
imp 912 917
imp 918 76
imp 919 76
imp 896 920
imp 921 76
imp 922 76
imp 845 923
imp 924 76
imp 925 76
imp 741 926
imp 927 76
imp 928 76
imp 624 929
imp 930 76
imp 931 76
all 932
imp 933 76
imp 934 76
all 935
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
imp 604 946
imp 604 76
imp 948 161
imp 949 76
imp 947 950
imp 951 76
imp 952 538
imp 953 76
imp 954 76
imp 245 955
imp 956 76
imp 957 76
all 958
imp 959 76
imp 960 76
all 961
imp 962 76
imp 596 963
all 964
imp 965 76
imp 592 966
imp 967 76
imp 968 76
imp 207 969
imp 970 76
imp 971 76
all 972
imp 973 76
imp 974 76
all 975
imp 976 76
= 360 579
imp 978 76
all 979
imp 980 76
+ 584 114
= 17 982
imp 983 76
all 984
imp 985 76
imp 986 76
imp 981 987
imp 988 76
* 897 278
s 990
= 7 991
imp 992 76
all 993
imp 994 76
* 1 991
+ 996 5
= 787 997
imp 998 76
all 999
imp 1000 76
imp 1001 76
imp 995 1002
imp 1003 76
imp 1004 917
imp 1005 76
imp 1006 76
imp 896 1007
imp 1008 76
imp 1009 76
imp 845 1010
imp 1011 76
imp 1012 76
imp 741 1013
imp 1014 76
imp 1015 76
imp 624 1016
imp 1017 76
imp 1018 76
all 1019
imp 1020 76
imp 1021 76
all 1022
imp 1023 76
imp 1024 76
all 1025
imp 1026 76
imp 1027 76
all 1028
imp 1029 76
imp 1030 76
all 1031
imp 1032 76
imp 604 1033
imp 1034 950
imp 1035 76
imp 1036 538
imp 1037 76
imp 1038 76
imp 245 1039
imp 1040 76
imp 1041 76
all 1042
imp 1043 76
imp 1044 76
all 1045
imp 1046 76
imp 596 1047
all 1048
imp 1049 76
imp 989 1050
imp 1051 76
imp 1052 76
imp 207 1053
imp 1054 76
imp 1055 76
all 1056
imp 1057 76
imp 1058 76
all 1059
imp 1060 76
+ 576 1
= 1062 395
imp 1063 76
all 1064
imp 1065 76
imp 1066 253
+ 395 1
= 1068 575
imp 1069 76
all 1070
imp 1071 76
+ 454 99
= 1073 352
imp 849 317
all 1075
all 1076
= 322 871
imp 1078 76
all 1079
imp 1080 76
+ 876 226
= 17 1082
imp 1083 76
all 1084
imp 1085 76
imp 1086 76
imp 1081 1087
imp 1088 76
imp 1089 76
imp 1077 1090
imp 1091 76
imp 1092 76
imp 277 1093
imp 1094 76
imp 1095 76
all 1096
imp 1097 76
imp 1098 76
all 1099
imp 1100 76
= 147 262
imp 1102 76
all 1103
imp 1104 76
imp 1105 317
all 1106
all 1107
v n12
s 1109
* 1110 5
s 1111
= 360 1112
imp 1113 76
all 1114
imp 1115 76
* 1 1112
+ 1117 114
= 17 1118
imp 1119 76
all 1120
imp 1121 76
imp 1122 76
imp 1116 1123
imp 1124 76
imp 1125 76
imp 1108 1126
imp 1127 76
imp 1128 76
imp 277 1129
imp 1130 76
imp 1131 76
all 1132
imp 1133 76
imp 1134 76
all 1135
imp 1136 76
imp 1137 429
imp 1138 76
imp 1139 76
imp 1101 1140
imp 1141 76
imp 1142 76
imp 1074 1143
imp 1144 76
imp 1145 76
all 1146
imp 1147 76
imp 1148 76
all 1149
imp 1150 76
imp 1151 76
all 1152
imp 1153 76
imp 1154 76
all 1155
imp 1156 76
imp 1072 1157
imp 1158 76
imp 1067 1159
imp 1160 76
= 147 575
imp 1162 76
all 1163
imp 1164 76
* 5 352
s 1166
+ 1167 1
= 1168 303
imp 1169 76
all 1170
imp 1171 76
+ 308 1166
= 114 1173
imp 1174 76
all 1175
imp 1176 76
imp 1177 76
imp 1172 1178
imp 1179 76
imp 297 1180
imp 1165 1181
all 1182
all 1183
* 897 5
s 1185
= 209 1186
imp 1187 76
all 1188
imp 1189 76
* 1 1186
+ 1191 99
= 17 1192
imp 1193 76
all 1194
imp 1195 76
imp 1196 76
imp 1190 1197
imp 1198 76
imp 1199 76
imp 1184 1200
imp 1201 76
imp 1202 76
imp 277 1203
imp 1204 76
imp 1205 76
all 1206
imp 1207 76
imp 1208 76
all 1209
imp 1210 76
imp 1211 508
imp 1212 76
imp 1213 76
imp 1161 1214
imp 1215 76
imp 1216 76
all 1217
imp 1218 76
imp 1219 76
all 1220
imp 1221 76
* 479 226
* 1223 1
+ 5 1224
= 17 1225
imp 1222 1226
imp 1061 1227
imp 977 1228
imp 574 1229
all 1230
all 1231
all 1232
all 1233
= 322 398
imp 1235 76
all 1236
imp 1237 76
+ 403 226
= 17 1239
imp 1240 76
all 1241
imp 1242 76
imp 1243 76
imp 1238 1244
imp 1245 76
= 7 478
imp 1247 76
all 1248
imp 1249 76
s 684
* 1251 5
s 1252
= 209 1253
imp 1254 76
all 1255
imp 1256 76
* 1 1253
+ 1258 99
= 17 1259
imp 1260 76
all 1261
imp 1262 76
imp 1263 76
imp 1257 1264
imp 1265 76
v n15
s 1267
= 7 1268
imp 1269 76
all 1270
imp 1271 76
+ 99 260
s 1273
+ 1274 1
= 1275 324
imp 1276 76
all 1277
imp 1278 76
s 779
= 605 1280
imp 1281 76
all 1282
imp 1283 76
= 612 635
imp 1284 1285
+ 1280 1
= 1287 260
imp 1288 76
all 1289
imp 1290 76
imp 1291 620
imp 1292 76
imp 1286 1293
imp 1294 76
s 1280
+ 1296 1
= 1297 260
imp 1298 76
all 1299
imp 1300 76
imp 1301 631
v n25
s 1303
= 633 1304
v n30
s 1306
= 147 1307
imp 1308 76
all 1309
imp 1310 76
imp 1311 317
all 1312
all 1313
v n28
s 1315
s 1316
* 1317 5
s 1318
= 322 1319
imp 1320 76
all 1321
imp 1322 76
* 1 1319
+ 1324 226
= 17 1325
imp 1326 76
all 1327
imp 1328 76
imp 1329 76
imp 1323 1330
imp 1331 76
imp 1332 76
imp 1314 1333
imp 1334 76
imp 1335 76
imp 277 1336
imp 1337 76
imp 1338 76
all 1339
imp 1340 76
imp 1341 76
all 1342
imp 1343 76
imp 1344 720
imp 1345 76
imp 1346 76
imp 1305 1347
imp 1348 76
imp 1349 76
all 1350
imp 1351 76
imp 1352 76
all 1353
imp 1354 76
imp 1355 76
all 1356
imp 1357 76
imp 1358 76
all 1359
imp 1360 76
imp 1284 1361
imp 1362 76
imp 1302 1363
imp 1364 76
= 322 352
imp 1366 76
all 1367
imp 1368 76
imp 1369 746
+ 352 1
= 1371 226
imp 1372 76
all 1373
imp 1374 76
+ 676 99
= 1376 260
= 147 634
imp 1378 76
all 1379
imp 1380 76
imp 1381 317
all 1382
all 1383
s 278
* 1385 5
s 1386
= 360 1387
imp 1388 76
all 1389
imp 1390 76
* 1 1387
+ 1392 114
= 17 1393
imp 1394 76
all 1395
imp 1396 76
imp 1397 76
imp 1391 1398
imp 1399 76
imp 1400 76
imp 1384 1401
imp 1402 76
imp 1403 76
imp 277 1404
imp 1405 76
imp 1406 76
all 1407
imp 1408 76
imp 1409 76
all 1410
imp 1411 76
imp 1412 821
imp 1413 76
imp 1414 76
imp 778 1415
imp 1416 76
imp 1417 76
imp 1377 1418
imp 1419 76
imp 1420 76
all 1421
imp 1422 76
imp 1423 76
all 1424
imp 1425 76
imp 1426 76
all 1427
imp 1428 76
imp 1429 76
all 1430
imp 1431 76
imp 1375 1432
imp 1433 76
imp 1370 1434
imp 1435 76
= 147 323
imp 1437 76
all 1438
imp 1439 76
* 5 1303
s 1441
+ 1442 1
= 1443 303
imp 1444 76
all 1445
imp 1446 76
+ 308 1441
= 114 1448
imp 1449 76
all 1450
imp 1451 76
imp 1452 76
imp 1447 1453
imp 1454 76
imp 297 1455
imp 1440 1456
all 1457
all 1458
* 1268 5
s 1460
= 360 1461
imp 1462 76
all 1463
imp 1464 76
* 1 1461
+ 1466 114
= 17 1467
imp 1468 76
all 1469
imp 1470 76
imp 1471 76
imp 1465 1472
imp 1473 76
imp 1474 76
imp 1459 1475
imp 1476 76
imp 1477 76
imp 277 1478
imp 1479 76
imp 1480 76
all 1481
imp 1482 76
imp 1483 76
all 1484
imp 1485 76
* 897 1303
s 1487
= 7 1488
imp 1489 76
all 1490
imp 1491 76
* 1 1488
+ 1493 5
= 637 1494
imp 1495 76
all 1496
imp 1497 76
imp 1498 76
imp 1492 1499
imp 1500 76
imp 1501 917
imp 1502 76
imp 1503 76
imp 1486 1504
imp 1505 76
imp 1506 76
imp 1436 1507
imp 1508 76
imp 1509 76
imp 1365 1510
imp 1511 76
imp 1512 76
imp 1295 1513
imp 1514 76
imp 1515 76
all 1516
imp 1517 76
imp 1518 76
all 1519
imp 1520 76
imp 1521 76
all 1522
imp 1523 76
imp 1524 76
all 1525
imp 1526 76
imp 1527 76
all 1528
imp 1529 76
imp 1279 1530
imp 1279 76
imp 1532 161
imp 1533 76
imp 1531 1534
imp 1535 76
imp 1536 538
imp 1537 76
imp 1538 76
imp 245 1539
imp 1540 76
imp 1541 76
all 1542
imp 1543 76
imp 1544 76
all 1545
imp 1546 76
imp 1272 1547
all 1548
imp 1549 76
imp 1266 1550
imp 1551 76
imp 1552 76
imp 207 1553
imp 1554 76
imp 1555 76
all 1556
imp 1557 76
imp 1558 76
all 1559
imp 1560 76
imp 1561 538
imp 1562 76
imp 1563 76
imp 245 1564
imp 1565 76
imp 1566 76
all 1567
imp 1568 76
imp 1569 76
all 1570
imp 1571 76
imp 1250 1572
all 1573
imp 1574 76
imp 1246 1575
imp 1576 76
imp 1577 76
imp 207 1578
imp 1579 76
imp 1580 76
all 1581
imp 1582 76
imp 1583 76
all 1584
imp 1585 76
= 360 398
imp 1587 76
all 1588
imp 1589 76
+ 403 114
= 17 1591
imp 1592 76
all 1593
imp 1594 76
imp 1595 76
imp 1590 1596
imp 1597 76
v n23
* 897 1599
s 1600
= 7 1601
imp 1602 76
all 1603
imp 1604 76
* 1 1601
+ 1606 5
= 646 1607
imp 1608 76
all 1609
imp 1610 76
imp 1611 76
imp 1605 1612
imp 1613 76
imp 1614 917
imp 1615 76
imp 1616 76
imp 1486 1617
imp 1618 76
imp 1619 76
imp 1436 1620
imp 1621 76
imp 1622 76
imp 1365 1623
imp 1624 76
imp 1625 76
imp 1295 1626
imp 1627 76
imp 1628 76
all 1629
imp 1630 76
imp 1631 76
all 1632
imp 1633 76
imp 1634 76
all 1635
imp 1636 76
imp 1637 76
all 1638
imp 1639 76
imp 1640 76
all 1641
imp 1642 76
imp 1279 1643
imp 1644 1534
imp 1645 76
imp 1646 538
imp 1647 76
imp 1648 76
imp 245 1649
imp 1650 76
imp 1651 76
all 1652
imp 1653 76
imp 1654 76
all 1655
imp 1656 76
imp 1272 1657
all 1658
imp 1659 76
imp 1266 1660
imp 1661 76
imp 1662 76
imp 207 1663
imp 1664 76
imp 1665 76
all 1666
imp 1667 76
imp 1668 76
all 1669
imp 1670 76
imp 1671 538
imp 1672 76
imp 1673 76
imp 245 1674
imp 1675 76
imp 1676 76
all 1677
imp 1678 76
imp 1679 76
all 1680
imp 1681 76
imp 1250 1682
all 1683
imp 1684 76
imp 1598 1685
imp 1686 76
imp 1687 76
imp 207 1688
imp 1689 76
imp 1690 76
all 1691
imp 1692 76
imp 1693 76
all 1694
imp 1695 76
+ 684 1
= 1697 226
imp 1698 76
all 1699
imp 1700 76
imp 1701 253
= 255 262
imp 1703 76
all 1704
imp 1705 76
= 261 323
= 322 790
imp 1708 76
all 1709
imp 1710 76
+ 795 226
= 17 1712
imp 1713 76
all 1714
imp 1715 76
imp 1716 76
imp 1711 1717
imp 1718 76
imp 1719 76
imp 786 1720
imp 1721 76
imp 1722 76
imp 277 1723
imp 1724 76
imp 1725 76
all 1726
imp 1727 76
imp 1728 76
all 1729
imp 1730 76
imp 1731 432
imp 1732 76
imp 1733 76
imp 1707 1734
imp 1735 76
imp 1736 76
all 1737
imp 1738 76
imp 1739 76
all 1740
imp 1741 76
imp 1742 76
all 1743
imp 1744 76
imp 1745 76
all 1746
imp 1747 76
imp 1706 1748
imp 1749 76
imp 1702 1750
imp 1751 76
* 5 323
s 1753
+ 1754 1
= 1755 303
imp 1756 76
all 1757
imp 1758 76
+ 308 1753
= 114 1760
imp 1761 76
all 1762
imp 1763 76
imp 1764 76
imp 1759 1765
imp 1766 76
imp 297 1767
imp 458 1768
all 1769
all 1770
imp 1771 495
imp 1772 76
imp 1773 76
imp 277 1774
imp 1775 76
imp 1776 76
all 1777
imp 1778 76
imp 1779 76
all 1780
imp 1781 76
imp 1782 508
imp 1783 76
imp 1784 76
imp 1752 1785
imp 1786 76
imp 1787 76
all 1788
imp 1789 76
imp 1790 76
all 1791
imp 1792 76
imp 1793 538
imp 1794 76
imp 1795 76
imp 245 1796
imp 1797 76
imp 1798 76
all 1799
imp 1800 76
imp 1801 76
all 1802
imp 1803 76
imp 1250 1804
all 1805
imp 1806 76
imp 411 1807
imp 1808 76
imp 1809 76
imp 207 1810
imp 1811 76
imp 1812 76
all 1813
imp 1814 76
imp 1815 76
all 1816
imp 1817 76
* 396 114
* 1819 1
+ 5 1820
= 17 1821
imp 1818 1822
imp 1696 1823
imp 1586 1824
all 1825
all 1826
all 1827
imp 1234 1828
all 1829
all 1830
all 1831
all 1832
all 1833
all 1834
all 1835
all 1836
imp 1837 1837
= 322 479
imp 1839 76
all 1840
imp 1841 76
= 100 576
imp 1843 76
all 1844
imp 1845 76
* 321 5
s 1847
= 360 1848
imp 1849 76
all 1850
imp 1851 76
* 1 1848
+ 1853 114
= 17 1854
imp 1855 76
all 1856
imp 1857 76
imp 1858 76
imp 1852 1859
imp 1860 76
= 7 395
imp 1862 76
all 1863
imp 1864 76
* 321 787
s 1866
= 147 1867
imp 1868 76
all 1869
imp 1870 76
* 1 1867
+ 1872 17
= 634 1873
imp 1874 76
all 1875
imp 1876 76
imp 1877 76
imp 1871 1878
imp 1879 76
= 1062 226
imp 1881 76
all 1882
imp 1883 76
imp 1884 161
= 255 575
imp 1886 76
all 1887
imp 1888 76
= 261 352
* 52 114
= 1891 17
imp 1892 76
imp 423 1893
imp 1894 76
imp 1895 76
imp 387 1896
imp 1897 76
imp 1898 76
imp 1101 1899
imp 1900 76
imp 1901 76
imp 1890 1902
imp 1903 76
imp 1904 76
all 1905
imp 1906 76
imp 1907 76
all 1908
imp 1909 76
imp 1910 76
all 1911
imp 1912 76
imp 1913 76
all 1914
imp 1915 76
imp 1889 1916
imp 1917 76
imp 1885 1918
imp 1919 76
imp 1920 508
imp 1921 76
imp 1922 76
imp 1880 1923
imp 1924 76
imp 1925 76
all 1926
imp 1927 76
imp 1928 76
all 1929
imp 1930 76
imp 1931 538
imp 1932 76
imp 1933 76
imp 245 1934
imp 1935 76
imp 1936 76
all 1937
imp 1938 76
imp 1939 76
all 1940
imp 1941 76
imp 1865 1942
all 1943
imp 1944 76
imp 1861 1945
imp 1946 76
imp 1947 76
imp 207 1948
imp 1949 76
imp 1950 76
all 1951
imp 1952 76
imp 1953 76
all 1954
imp 1955 76
= 209 1848
imp 1957 76
all 1958
imp 1959 76
+ 1853 99
= 17 1961
imp 1962 76
all 1963
imp 1964 76
imp 1965 76
imp 1960 1966
imp 1967 76
* 321 606
s 1969
= 147 1970
imp 1971 76
all 1972
imp 1973 76
* 1 1970
+ 1975 17
= 278 1976
imp 1977 76
all 1978
imp 1979 76
imp 1980 76
imp 1974 1981
imp 1982 76
imp 1983 1923
imp 1984 76
imp 1985 76
all 1986
imp 1987 76
imp 1988 76
all 1989
imp 1990 76
imp 1991 538
imp 1992 76
imp 1993 76
imp 245 1994
imp 1995 76
imp 1996 76
all 1997
imp 1998 76
imp 1999 76
all 2000
imp 2001 76
imp 1865 2002
all 2003
imp 2004 76
imp 1968 2005
imp 2006 76
imp 2007 76
imp 207 2008
imp 2009 76
imp 2010 76
all 2011
imp 2012 76
imp 2013 76
all 2014
imp 2015 76
* 17 395
+ 1 2017
= 5 2018
imp 2016 2019
imp 1956 2020
imp 1846 2021
all 2022
all 2023
all 2024
s 454
+ 2026 1
= 2027 478
imp 2028 76
all 2029
imp 2030 76
imp 2031 253
+ 478 1
= 2033 454
imp 2034 76
all 2035
imp 2036 76
+ 575 99
= 2038 1109
imp 1440 317
all 2040
all 2041
= 322 1461
imp 2043 76
all 2044
imp 2045 76
+ 1466 226
= 17 2047
imp 2048 76
all 2049
imp 2050 76
imp 2051 76
imp 2046 2052
imp 2053 76
imp 2054 76
imp 2042 2055
imp 2056 76
imp 2057 76
imp 277 2058
imp 2059 76
imp 2060 76
all 2061
imp 2062 76
imp 2063 76
all 2064
imp 2065 76
= 147 1267
imp 2067 76
all 2068
imp 2069 76
imp 2070 317
all 2071
all 2072
* 600 5
s 2074
= 360 2075
imp 2076 76
all 2077
imp 2078 76
* 1 2075
+ 2080 114
= 17 2081
imp 2082 76
all 2083
imp 2084 76
imp 2085 76
imp 2079 2086
imp 2087 76
imp 2088 76
imp 2073 2089
imp 2090 76
imp 2091 76
imp 277 2092
imp 2093 76
imp 2094 76
all 2095
imp 2096 76
imp 2097 76
all 2098
imp 2099 76
imp 2100 429
imp 2101 76
imp 2102 76
imp 2066 2103
imp 2104 76
imp 2105 76
imp 2039 2106
imp 2107 76
imp 2108 76
all 2109
imp 2110 76
imp 2111 76
all 2112
imp 2113 76
imp 2114 76
all 2115
imp 2116 76
imp 2117 76
all 2118
imp 2119 76
imp 2037 2120
imp 2121 76
imp 2032 2122
imp 2123 76
= 147 246
imp 2125 76
all 2126
imp 2127 76
* 5 1109
s 2129
+ 2130 1
= 2131 303
imp 2132 76
all 2133
imp 2134 76
+ 308 2129
= 114 2136
imp 2137 76
all 2138
imp 2139 76
imp 2140 76
imp 2135 2141
imp 2142 76
imp 297 2143
imp 2128 2144
all 2145
all 2146
* 2026 5
s 2148
= 209 2149
imp 2150 76
all 2151
imp 2152 76
* 1 2149
+ 2154 99
= 17 2155
imp 2156 76
all 2157
imp 2158 76
imp 2159 76
imp 2153 2160
imp 2161 76
imp 2162 76
imp 2147 2163
imp 2164 76
imp 2165 76
imp 277 2166
imp 2167 76
imp 2168 76
all 2169
imp 2170 76
imp 2171 76
all 2172
imp 2173 76
imp 2174 508
imp 2175 76
imp 2176 76
imp 2124 2177
imp 2178 76
imp 2179 76
all 2180
imp 2181 76
imp 2182 76
all 2183
imp 2184 76
s 2026
* 2186 5
s 2187
= 322 2188
imp 2189 76
all 2190
imp 2191 76
* 1 2188
+ 2193 226
= 17 2194
imp 2195 76
all 2196
imp 2197 76
imp 2198 76
imp 2192 2199
imp 2200 76
= 7 576
imp 2202 76
all 2203
imp 2204 76
+ 99 575
s 2206
+ 2207 1
= 2208 1110
imp 2209 76
all 2210
imp 2211 76
= 605 324
imp 2213 76
all 2214
imp 2215 76
= 612 869
imp 2216 2217
+ 324 1
= 2219 260
imp 2220 76
all 2221
imp 2222 76
imp 2223 620
imp 2224 76
imp 2218 2225
imp 2226 76
s 324
+ 2228 1
= 2229 260
imp 2230 76
all 2231
imp 2232 76
imp 2233 631
= 633 788
= 147 1304
imp 2236 76
all 2237
imp 2238 76
imp 2239 317
all 2240
all 2241
s 1599
s 2243
* 2244 5
s 2245
= 322 2246
imp 2247 76
all 2248
imp 2249 76
* 1 2246
+ 2251 226
= 17 2252
imp 2253 76
all 2254
imp 2255 76
imp 2256 76
imp 2250 2257
imp 2258 76
imp 2259 76
imp 2242 2260
imp 2261 76
imp 2262 76
imp 277 2263
imp 2264 76
imp 2265 76
all 2266
imp 2267 76
imp 2268 76
all 2269
imp 2270 76
imp 2271 720
imp 2272 76
imp 2273 76
imp 2235 2274
imp 2275 76
imp 2276 76
all 2277
imp 2278 76
imp 2279 76
all 2280
imp 2281 76
imp 2282 76
all 2283
imp 2284 76
imp 2285 76
all 2286
imp 2287 76
imp 2216 2288
imp 2289 76
imp 2234 2290
imp 2291 76
= 322 1267
imp 2293 76
all 2294
imp 2295 76
imp 2296 746
+ 1267 1
= 2298 226
imp 2299 76
all 2300
imp 2301 76
+ 606 99
= 2303 260
= 147 1599
imp 2305 76
all 2306
imp 2307 76
imp 2308 317
all 2309
all 2310
* 635 5
s 2312
= 360 2313
imp 2314 76
all 2315
imp 2316 76
* 1 2313
+ 2318 114
= 17 2319
imp 2320 76
all 2321
imp 2322 76
imp 2323 76
imp 2317 2324
imp 2325 76
imp 2326 76
imp 2311 2327
imp 2328 76
imp 2329 76
imp 277 2330
imp 2331 76
imp 2332 76
all 2333
imp 2334 76
imp 2335 76
all 2336
imp 2337 76
imp 2338 821
imp 2339 76
imp 2340 76
imp 778 2341
imp 2342 76
imp 2343 76
imp 2304 2344
imp 2345 76
imp 2346 76
all 2347
imp 2348 76
imp 2349 76
all 2350
imp 2351 76
imp 2352 76
all 2353
imp 2354 76
imp 2355 76
all 2356
imp 2357 76
imp 2302 2358
imp 2359 76
imp 2297 2360
imp 2361 76
* 5 787
s 2363
+ 2364 1
= 2365 303
imp 2366 76
all 2367
imp 2368 76
+ 308 2363
= 114 2370
imp 2371 76
all 2372
imp 2373 76
imp 2374 76
imp 2369 2375
imp 2376 76
imp 297 2377
imp 282 2378
all 2379
all 2380
= 360 326
imp 2382 76
all 2383
imp 2384 76
+ 331 114
= 17 2386
imp 2387 76
all 2388
imp 2389 76
imp 2390 76
imp 2385 2391
imp 2392 76
imp 2393 76
imp 2381 2394
imp 2395 76
imp 2396 76
imp 277 2397
imp 2398 76
imp 2399 76
all 2400
imp 2401 76
imp 2402 76
all 2403
imp 2404 76
* 897 787
s 2406
= 7 2407
imp 2408 76
all 2409
imp 2410 76
* 1 2407
+ 2412 5
= 634 2413
imp 2414 76
all 2415
imp 2416 76
imp 2417 76
imp 2411 2418
imp 2419 76
imp 2420 917
imp 2421 76
imp 2422 76
imp 2405 2423
imp 2424 76
imp 2425 76
imp 2362 2426
imp 2427 76
imp 2428 76
imp 2292 2429
imp 2430 76
imp 2431 76
imp 2227 2432
imp 2433 76
imp 2434 76
all 2435
imp 2436 76
imp 2437 76
all 2438
imp 2439 76
imp 2440 76
all 2441
imp 2442 76
imp 2443 76
all 2444
imp 2445 76
imp 2446 76
all 2447
imp 2448 76
imp 2212 2449
imp 2212 76
imp 2451 161
imp 2452 76
imp 2450 2453
imp 2454 76
imp 2455 538
imp 2456 76
imp 2457 76
imp 245 2458
imp 2459 76
imp 2460 76
all 2461
imp 2462 76
imp 2463 76
all 2464
imp 2465 76
imp 2205 2466
all 2467
imp 2468 76
imp 2201 2469
imp 2470 76
imp 2471 76
imp 207 2472
imp 2473 76
imp 2474 76
all 2475
imp 2476 76
imp 2477 76
all 2478
imp 2479 76
= 360 2188
imp 2481 76
all 2482
imp 2483 76
+ 2193 114
= 17 2485
imp 2486 76
all 2487
imp 2488 76
imp 2489 76
imp 2484 2490
imp 2491 76
* 897 606
s 2493
= 7 2494
imp 2495 76
all 2496
imp 2497 76
* 1 2494
+ 2499 5
= 278 2500
imp 2501 76
all 2502
imp 2503 76
imp 2504 76
imp 2498 2505
imp 2506 76
imp 2507 917
imp 2508 76
imp 2509 76
imp 2405 2510
imp 2511 76
imp 2512 76
imp 2362 2513
imp 2514 76
imp 2515 76
imp 2292 2516
imp 2517 76
imp 2518 76
imp 2227 2519
imp 2520 76
imp 2521 76
all 2522
imp 2523 76
imp 2524 76
all 2525
imp 2526 76
imp 2527 76
all 2528
imp 2529 76
imp 2530 76
all 2531
imp 2532 76
imp 2533 76
all 2534
imp 2535 76
imp 2212 2536
imp 2537 2453
imp 2538 76
imp 2539 538
imp 2540 76
imp 2541 76
imp 245 2542
imp 2543 76
imp 2544 76
all 2545
imp 2546 76
imp 2547 76
all 2548
imp 2549 76
imp 2205 2550
all 2551
imp 2552 76
imp 2492 2553
imp 2554 76
imp 2555 76
imp 207 2556
imp 2557 76
imp 2558 76
all 2559
imp 2560 76
imp 2561 76
all 2562
imp 2563 76
* 396 99
* 2565 1
+ 5 2566
= 17 2567
imp 2564 2568
imp 2480 2569
imp 2185 2570
imp 2025 2571
imp 1842 2572
all 2573
all 2574
all 2575
all 2576
all 2577
all 2578
all 2579
all 2580
all 2581
all 2582
all 2583
imp 2584 2584
= 7 17
imp 2586 76
all 2587
imp 2588 76
imp 170 2589
all 2590
all 2591
= 360 321
imp 2593 76
all 2594
imp 2595 76
+ 211 99
= 2597 226
* 210 1
+ 2599 17
= 2600 226
imp 2601 174
imp 2598 2602
imp 2596 2603
all 2604
all 2605
all 2606
all 2607
all 2608
all 2609
= 147 208
imp 2611 76
all 2612
imp 2613 76
* 208 1
+ 2615 17
= 2616 114
imp 2617 76
all 2618
imp 2619 76
imp 2620 76
imp 2614 2621
imp 2622 76
= 7 208
imp 2624 76
all 2625
imp 2626 76
+ 2615 5
= 2628 114
imp 2629 76
all 2630
imp 2631 76
imp 2632 76
imp 2627 2633
imp 2634 76
imp 2635 91
imp 2623 2636
all 2637
all 2638
all 2639
all 2640
* 284 1
+ 2642 5
= 2643 114
imp 2644 76
all 2645
imp 2646 76
imp 2647 76
imp 288 2648
imp 2649 76
imp 297 2650
all 2651
all 2652
all 2653
all 2654
= 7 232
imp 2656 76
all 2657
imp 2658 76
+ 237 5
= 226 2660
imp 2661 76
all 2662
imp 2663 76
imp 2664 76
imp 2659 2665
imp 2666 76
imp 2667 91
imp 245 2668
all 2669
all 2670
all 2671
all 2672
all 2673
= 147 0
imp 2675 76
all 2676
imp 2677 76
* 5 395
s 2679
+ 2680 1
= 2681 303
imp 2682 76
all 2683
imp 2684 76
+ 308 2679
= 114 2686
imp 2687 76
all 2688
imp 2689 76
imp 2690 76
imp 2685 2691
imp 2692 76
imp 297 2693
imp 2678 2694
all 2695
all 2696
= 209 194
imp 2698 76
all 2699
imp 2700 76
+ 199 99
= 17 2702
imp 2703 76
all 2704
imp 2705 76
imp 2706 76
imp 2701 2707
imp 2708 76
imp 2709 76
imp 2697 2710
imp 2711 76
imp 2712 76
imp 277 2713
imp 2714 76
imp 2715 76
all 2716
imp 2717 76
imp 2718 76
all 2719
imp 2720 76
= 1 191
imp 2721 2722
all 2723
all 2724
= 192 6
imp 2726 76
all 2727
imp 2728 76
all 2729
= 2628 17
imp 2731 76
all 2732
imp 2733 76
imp 2734 76
imp 2627 2735
imp 2736 76
imp 2737 76
all 2738
imp 2739 76
all 2740
all 2741
imp 2650 297
all 2743
all 2744
all 2745
all 2746
imp 297 76
all 2748
imp 2749 76
all 2750
all 2751
all 2752
= 147 396
imp 2754 76
all 2755
imp 2756 76
* 5 478
s 2758
+ 2759 1
= 2760 303
imp 2761 76
all 2762
imp 2763 76
+ 308 2758
= 114 2765
imp 2766 76
all 2767
imp 2768 76
imp 2769 76
imp 2764 2770
imp 2771 76
imp 297 2772
imp 2757 2773
all 2774
all 2775
s 210
* 2777 5
s 2778
= 209 2779
imp 2780 76
all 2781
imp 2782 76
* 1 2779
+ 2784 99
= 17 2785
imp 2786 76
all 2787
imp 2788 76
imp 2789 76
imp 2783 2790
imp 2791 76
imp 2792 76
imp 2776 2793
imp 2794 76
imp 2795 76
imp 277 2796
imp 2797 76
imp 2798 76
all 2799
imp 2800 76
imp 2801 76
all 2802
imp 2803 76
= 147 478
imp 2805 76
all 2806
imp 2807 76
* 5 260
s 2809
+ 2810 1
= 2811 303
imp 2812 76
all 2813
imp 2814 76
+ 308 2809
= 114 2816
imp 2817 76
all 2818
imp 2819 76
imp 2820 76
imp 2815 2821
imp 2822 76
imp 297 2823
imp 2808 2824
all 2825
all 2826
imp 1968 76
imp 2827 2828
imp 2829 76
imp 2830 76
imp 277 2831
imp 2832 76
imp 2833 76
all 2834
imp 2835 76
imp 2836 76
all 2837
imp 2838 76
* 1 99
= 5 2840
imp 2841 76
imp 2839 2842
imp 2843 76
imp 2844 76
all 2845
imp 2846 76
imp 2804 2847
all 2848
all 2849
all 2850
imp 1861 76
imp 2827 2852
imp 2853 76
imp 2854 76
imp 277 2855
imp 2856 76
imp 2857 76
all 2858
imp 2859 76
imp 2860 76
all 2861
imp 2862 76
imp 2839 91
imp 2863 2864
all 2865
all 2866
all 2867
all 2868
= 7 321
imp 2870 76
all 2871
imp 2872 76
= 2027 226
imp 2874 76
all 2875
imp 2876 76
imp 2877 253
= 255 454
imp 2879 76
all 2880
imp 2881 76
= 261 1109
imp 2066 432
imp 2884 76
imp 2885 76
imp 2883 2886
imp 2887 76
imp 2888 76
all 2889
imp 2890 76
imp 2891 76
all 2892
imp 2893 76
imp 2894 76
all 2895
imp 2896 76
imp 2897 76
all 2898
imp 2899 76
imp 2882 2900
imp 2901 76
imp 2878 2902
imp 2903 76
imp 2904 511
imp 2905 76
imp 2906 76
all 2907
imp 2908 76
imp 2909 76
all 2910
imp 2911 76
imp 2912 538
imp 2913 76
imp 2914 76
imp 245 2915
imp 2916 76
imp 2917 76
all 2918
imp 2919 76
imp 2920 76
all 2921
imp 2922 76
imp 2873 2923
all 2924
imp 2925 76
imp 2792 2926
imp 2927 76
imp 2928 76
imp 207 2929
imp 2930 76
imp 2931 76
all 2932
imp 2933 76
imp 2934 76
all 2935
imp 2936 76
= 147 395
imp 2938 76
all 2939
imp 2940 76
* 5 479
s 2942
+ 2943 1
= 2944 303
imp 2945 76
all 2946
imp 2947 76
+ 308 2942
= 114 2949
imp 2950 76
all 2951
imp 2952 76
imp 2953 76
imp 2948 2954
imp 2955 76
imp 297 2956
imp 2941 2957
all 2958
all 2959
imp 225 76
imp 2960 2961
imp 2962 76
imp 2963 76
imp 277 2964
imp 2965 76
imp 2966 76
all 2967
imp 2968 76
imp 2969 76
all 2970
imp 2971 76
imp 2937 2972
all 2973
all 2974
all 2975
imp 2976 2976
= 209 2188
imp 2978 76
all 2979
imp 2980 76
+ 2193 99
= 17 2982
imp 2983 76
all 2984
imp 2985 76
imp 2986 76
imp 2981 2987
imp 2988 76
imp 2205 1804
all 2990
imp 2991 76
imp 2989 2992
imp 2993 76
imp 2994 76
imp 207 2995
imp 2996 76
imp 2997 76
all 2998
imp 2999 76
imp 3000 76
all 3001
imp 3002 76
imp 3003 76
all 3004
+ 1268 1
= 3006 226
imp 3007 76
all 3008
imp 3009 76
imp 3010 253
= 255 1267
imp 3012 76
all 3013
imp 3014 76
= 261 606
= 322 2313
imp 3017 76
all 3018
imp 3019 76
+ 2318 226
= 17 3021
imp 3022 76
all 3023
imp 3024 76
imp 3025 76
imp 3020 3026
imp 3027 76
imp 3028 76
imp 2311 3029
imp 3030 76
imp 3031 76
imp 277 3032
imp 3033 76
imp 3034 76
all 3035
imp 3036 76
imp 3037 76
all 3038
imp 3039 76
imp 3040 432
imp 3041 76
imp 3042 76
imp 3016 3043
imp 3044 76
imp 3045 76
all 3046
imp 3047 76
imp 3048 76
all 3049
imp 3050 76
imp 3051 76
all 3052
imp 3053 76
imp 3054 76
all 3055
imp 3056 76
imp 3015 3057
imp 3058 76
imp 3011 3059
imp 3060 76
* 5 606
s 3062
+ 3063 1
= 3064 303
imp 3065 76
all 3066
imp 3067 76
+ 308 3062
= 114 3069
imp 3070 76
all 3071
imp 3072 76
imp 3073 76
imp 3068 3074
imp 3075 76
imp 297 3076
imp 458 3077
all 3078
all 3079
imp 3080 495
imp 3081 76
imp 3082 76
imp 277 3083
imp 3084 76
imp 3085 76
all 3086
imp 3087 76
imp 3088 76
all 3089
imp 3090 76
imp 3091 508
imp 3092 76
imp 3093 76
imp 3061 3094
imp 3095 76
imp 3096 76
all 3097
imp 3098 76
imp 3099 76
all 3100
imp 3101 76
imp 3102 538
imp 3103 76
imp 3104 76
imp 245 3105
imp 3106 76
imp 3107 76
all 3108
imp 3109 76
imp 3110 76
all 3111
imp 3112 76
imp 230 3113
all 3114
imp 3115 76
imp 225 3116
imp 3117 76
imp 3118 76
imp 207 3119
imp 3120 76
imp 3121 76
all 3122
imp 3123 76
imp 3124 76
all 3125
imp 3126 76
imp 3127 76
all 3128
imp 3129 76
+ 869 1
= 3131 226
imp 3132 76
all 3133
imp 3134 76
imp 3135 253
= 255 676
imp 3137 76
all 3138
imp 3139 76
= 261 278
= 147 646
imp 3142 76
all 3143
imp 3144 76
imp 3145 317
all 3146
all 3147
* 1280 5
s 3149
= 322 3150
imp 3151 76
all 3152
imp 3153 76
* 1 3150
+ 3155 226
= 17 3156
imp 3157 76
all 3158
imp 3159 76
imp 3160 76
imp 3154 3161
imp 3162 76
imp 3163 76
imp 3148 3164
imp 3165 76
imp 3166 76
imp 277 3167
imp 3168 76
imp 3169 76
all 3170
imp 3171 76
imp 3172 76
all 3173
imp 3174 76
imp 3175 432
imp 3176 76
imp 3177 76
imp 3141 3178
imp 3179 76
imp 3180 76
all 3181
imp 3182 76
imp 3183 76
all 3184
imp 3185 76
imp 3186 76
all 3187
imp 3188 76
imp 3189 76
all 3190
imp 3191 76
imp 3140 3192
imp 3193 76
imp 3136 3194
imp 3195 76
imp 3196 511
imp 3197 76
imp 3198 76
all 3199
imp 3200 76
imp 3201 76
all 3202
imp 3203 76
imp 3204 538
imp 3205 76
imp 3206 76
imp 245 3207
imp 3208 76
imp 3209 76
all 3210
imp 3211 76
imp 3212 76
all 3213
imp 3214 76
imp 230 3215
all 3216
imp 3217 76
imp 225 3218
imp 3219 76
imp 3220 76
imp 207 3221
imp 3222 76
imp 3223 76
all 3224
imp 3225 76
imp 3226 76
all 3227
imp 3228 76
imp 3229 76
all 3230
imp 3231 76
all 3232
hyp
mp 569 3234 3234
spec 568 226 3235
spec 3233 114 3236
spec 3130 321 3237
* 1819 99
+ 5 3239
= 17 3240
= 99 1
+ 17 1224
* 1223 114
+ 17 3244
= 3243 3245
= 1 5
* 5 576
s 3248
+ 3249 1
= 3250 303
imp 3251 76
all 3252
imp 3253 76
+ 308 3248
= 114 3255
imp 3256 76
all 3257
imp 3258 76
imp 3259 76
imp 3254 3260
imp 3261 76
imp 297 3262
imp 2128 3263
all 3264
all 3265
+ 396 1
= 3267 2149
imp 3268 76
all 3269
imp 3270 76
+ 2154 395
= 17 3272
imp 3273 76
all 3274
imp 3275 76
imp 3276 76
imp 3271 3277
imp 3278 76
imp 3279 76
imp 3266 3280
imp 3281 76
imp 3282 76
imp 277 3283
imp 3284 76
imp 3285 76
all 3286
imp 3287 76
imp 3288 76
all 3289
imp 3290 76
imp 3266 2163
imp 3292 76
imp 3293 76
imp 277 3294
imp 3295 76
imp 3296 76
all 3297
imp 3298 76
imp 3299 76
all 3300
imp 3301 76
= 147 1109
imp 3303 76
all 3304
imp 3305 76
* 5 247
s 3307
+ 3308 1
= 3309 303
imp 3310 76
all 3311
imp 3312 76
+ 308 3307
= 114 3314
imp 3315 76
all 3316
imp 3317 76
imp 3318 76
imp 3313 3319
imp 3320 76
imp 297 3321
imp 3306 3322
all 3323
all 3324
* 576 5
s 3326
= 360 3327
imp 3328 76
all 3329
imp 3330 76
* 1 3327
+ 3332 114
= 17 3333
imp 3334 76
all 3335
imp 3336 76
imp 3337 76
imp 3331 3338
imp 3339 76
imp 3340 76
imp 3325 3341
imp 3342 76
imp 3343 76
imp 277 3344
imp 3345 76
imp 3346 76
all 3347
imp 3348 76
imp 3349 76
all 3350
imp 3351 76
= 209 3327
imp 3353 76
all 3354
imp 3355 76
+ 3332 99
= 17 3357
imp 3358 76
all 3359
imp 3360 76
imp 3361 76
imp 3356 3362
imp 3363 76
imp 3364 76
imp 3325 3365
imp 3366 76
imp 3367 76
imp 277 3368
imp 3369 76
imp 3370 76
all 3371
imp 3372 76
imp 3373 76
all 3374
imp 3375 76
imp 3376 91
imp 3352 3377
* 5 1110
s 3379
+ 3380 1
= 3381 303
imp 3382 76
all 3383
imp 3384 76
+ 308 3379
= 114 3386
imp 3387 76
all 3388
imp 3389 76
imp 3390 76
imp 3385 3391
imp 3392 76
imp 297 3393
imp 356 3394
all 3395
all 3396
imp 3397 376
imp 3398 76
imp 3399 76
imp 277 3400
imp 3401 76
imp 3402 76
all 3403
imp 3404 76
imp 3405 76
all 3406
imp 3407 76
= 209 362
imp 3409 76
all 3410
imp 3411 76
+ 367 99
= 17 3413
imp 3414 76
all 3415
imp 3416 76
imp 3417 76
imp 3412 3418
imp 3419 76
imp 3420 76
imp 3397 3421
imp 3422 76
imp 3423 76
imp 277 3424
imp 3425 76
imp 3426 76
all 3427
imp 3428 76
imp 3429 76
all 3430
imp 3431 76
imp 3432 91
imp 3408 3433
all 3434
* 5 600
s 3436
+ 3437 1
= 3438 303
imp 3439 76
all 3440
imp 3441 76
+ 308 3436
= 114 3443
imp 3444 76
all 3445
imp 3446 76
imp 3447 76
imp 3442 3448
imp 3449 76
imp 297 3450
imp 2808 3451
all 3452
all 3453
imp 3454 2852
imp 3455 76
imp 3456 76
imp 277 3457
imp 3458 76
imp 3459 76
all 3460
imp 3461 76
imp 3462 76
all 3463
imp 3464 76
imp 3454 2828
imp 3466 76
imp 3467 76
imp 277 3468
imp 3469 76
imp 3470 76
all 3471
imp 3472 76
imp 3473 76
all 3474
imp 3475 76
imp 3476 91
imp 3465 3477
all 3478
all 3479
spec 2868 321 3234
spec 3480 395 3481
spec 3435 1 3482
spec 3378 99 3483
= 209 579
imp 3485 76
all 3486
imp 3487 76
+ 584 99
= 17 3489
imp 3490 76
all 3491
imp 3492 76
imp 3493 76
imp 3488 3494
imp 3495 76
imp 596 3113
all 3497
imp 3498 76
imp 3496 3499
imp 3500 76
imp 3501 76
imp 207 3502
imp 3503 76
imp 3504 76
all 3505
imp 3506 76
imp 3507 76
all 3508
imp 3509 76
imp 3510 3376
* 5 278
s 3512
+ 3513 1
= 3514 303
imp 3515 76
all 3516
imp 3517 76
+ 308 3512
= 114 3519
imp 3520 76
all 3521
imp 3522 76
imp 3523 76
imp 3518 3524
imp 3525 76
imp 297 3526
imp 458 3527
all 3528
all 3529
imp 3530 495
imp 3531 76
imp 3532 76
imp 277 3533
imp 3534 76
imp 3535 76
all 3536
imp 3537 76
imp 3538 76
all 3539
imp 3540 76
imp 3541 508
imp 3542 76
imp 3543 76
imp 2904 3544
imp 3545 76
imp 3546 76
all 3547
imp 3548 76
imp 3549 76
all 3550
imp 3551 76
imp 3552 538
imp 3553 76
imp 3554 76
imp 245 3555
imp 3556 76
imp 3557 76
all 3558
imp 3559 76
imp 3560 76
all 3561
imp 3562 76
imp 2873 3563
all 3564
imp 3565 76
imp 2792 3566
imp 3567 76
imp 3568 76
imp 207 3569
imp 3570 76
imp 3571 76
all 3572
imp 3573 76
imp 3574 76
all 3575
imp 3576 76
imp 2941 3394
all 3578
all 3579
imp 3580 2961
imp 3581 76
imp 3582 76
imp 277 3583
imp 3584 76
imp 3585 76
all 3586
imp 3587 76
imp 3588 76
all 3589
imp 3590 76
imp 3577 3591
all 3592
mp 2976 3234 3234
spec 2975 226 3594
spec 3593 395 3595
spec 3511 1 3596
mp 3003 3597 3234
mp 3302 3484 3598
mp 3291 3599 3234
refl 1
law 3601
subst 3247 1 99 3600 3602
refl 3240
law 3604
subst 3246 99 1 3603 3605
imp 2205 1682
all 3607
imp 3608 76
imp 2492 3609
imp 3610 76
imp 3611 76
imp 207 3612
imp 3613 76
imp 3614 76
all 3615
imp 3616 76
imp 3617 76
all 3618
imp 3619 76
imp 2205 1572
all 3621
imp 3622 76
imp 2201 3623
imp 3624 76
imp 3625 76
imp 207 3626
imp 3627 76
imp 3628 76
all 3629
imp 3630 76
imp 3631 76
all 3632
imp 3633 76
= 3267 579
imp 3635 76
all 3636
imp 3637 76
+ 584 395
= 17 3639
imp 3640 76
all 3641
imp 3642 76
imp 3643 76
imp 3638 3644
imp 3645 76
s 1268
* 3647 5
s 3648
= 209 3649
imp 3650 76
all 3651
imp 3652 76
* 1 3649
+ 3654 99
= 17 3655
imp 3656 76
all 3657
imp 3658 76
imp 3659 76
imp 3653 3660
imp 3661 76
= 7 869
imp 3663 76
all 3664
imp 3665 76
= 1275 607
imp 3667 76
all 3668
imp 3669 76
= 605 2243
imp 3671 76
all 3672
imp 3673 76
= 612 1280
imp 3674 3675
+ 2243 1
= 3677 260
imp 3678 76
all 3679
imp 3680 76
imp 3681 620
imp 3682 76
imp 3676 3683
imp 3684 76
+ 2244 1
= 3686 260
imp 3687 76
all 3688
imp 3689 76
imp 3690 631
= 633 638
v n31
s 3693
= 147 3694
imp 3695 76
all 3696
imp 3697 76
imp 3698 317
all 3699
all 3700
v n29
s 3702
s 3703
* 3704 5
s 3705
= 322 3706
imp 3707 76
all 3708
imp 3709 76
* 1 3706
+ 3711 226
= 17 3712
imp 3713 76
all 3714
imp 3715 76
imp 3716 76
imp 3710 3717
imp 3718 76
imp 3719 76
imp 3701 3720
imp 3721 76
imp 3722 76
imp 277 3723
imp 3724 76
imp 3725 76
all 3726
imp 3727 76
imp 3728 76
all 3729
imp 3730 76
imp 3731 720
imp 3732 76
imp 3733 76
imp 3692 3734
imp 3735 76
imp 3736 76
all 3737
imp 3738 76
imp 3739 76
all 3740
imp 3741 76
imp 3742 76
all 3743
imp 3744 76
imp 3745 76
all 3746
imp 3747 76
imp 3674 3748
imp 3749 76
imp 3691 3750
imp 3751 76
* 5 637
s 3753
+ 3754 1
= 3755 303
imp 3756 76
all 3757
imp 3758 76
+ 308 3753
= 114 3760
imp 3761 76
all 3762
imp 3763 76
imp 3764 76
imp 3759 3765
imp 3766 76
imp 297 3767
imp 1440 3768
all 3769
all 3770
imp 3771 1475
imp 3772 76
imp 3773 76
imp 277 3774
imp 3775 76
imp 3776 76
all 3777
imp 3778 76
imp 3779 76
all 3780
imp 3781 76
* 897 637
s 3783
= 7 3784
imp 3785 76
all 3786
imp 3787 76
v n27
* 1 3784
+ 3790 5
= 3789 3791
imp 3792 76
all 3793
imp 3794 76
imp 3795 76
imp 3788 3796
imp 3797 76
imp 3798 917
imp 3799 76
imp 3800 76
imp 3782 3801
imp 3802 76
imp 3803 76
imp 1436 3804
imp 3805 76
imp 3806 76
imp 3752 3807
imp 3808 76
imp 3809 76
imp 3685 3810
imp 3811 76
imp 3812 76
all 3813
imp 3814 76
imp 3815 76
all 3816
imp 3817 76
imp 3818 76
all 3819
imp 3820 76
imp 3821 76
all 3822
imp 3823 76
imp 3824 76
all 3825
imp 3826 76
imp 3670 3827
imp 3670 76
imp 3829 161
imp 3830 76
imp 3828 3831
imp 3832 76
imp 3833 538
imp 3834 76
imp 3835 76
imp 245 3836
imp 3837 76
imp 3838 76
all 3839
imp 3840 76
imp 3841 76
all 3842
imp 3843 76
imp 3666 3844
all 3845
imp 3846 76
imp 3662 3847
imp 3848 76
imp 3849 76
imp 207 3850
imp 3851 76
imp 3852 76
all 3853
imp 3854 76
imp 3855 76
all 3856
imp 3857 76
imp 3858 538
imp 3859 76
imp 3860 76
imp 245 3861
imp 3862 76
imp 3863 76
all 3864
imp 3865 76
imp 3866 76
all 3867
imp 3868 76
imp 596 3869
all 3870
imp 3871 76
imp 3646 3872
imp 3873 76
imp 3874 76
imp 207 3875
imp 3876 76
imp 3877 76
all 3878
imp 3879 76
imp 3880 76
all 3881
imp 3882 76
* 897 646
s 3884
= 7 3885
imp 3886 76
all 3887
imp 3888 76
* 1 3885
+ 3890 5
= 1303 3891
imp 3892 76
all 3893
imp 3894 76
imp 3895 76
imp 3889 3896
imp 3897 76
imp 3898 917
imp 3899 76
imp 3900 76
imp 3782 3901
imp 3902 76
imp 3903 76
imp 1436 3904
imp 3905 76
imp 3906 76
imp 3752 3907
imp 3908 76
imp 3909 76
imp 3685 3910
imp 3911 76
imp 3912 76
all 3913
imp 3914 76
imp 3915 76
all 3916
imp 3917 76
imp 3918 76
all 3919
imp 3920 76
imp 3921 76
all 3922
imp 3923 76
imp 3924 76
all 3925
imp 3926 76
imp 3670 3927
imp 3928 3831
imp 3929 76
imp 3930 538
imp 3931 76
imp 3932 76
imp 245 3933
imp 3934 76
imp 3935 76
all 3936
imp 3937 76
imp 3938 76
all 3939
imp 3940 76
imp 3666 3941
all 3942
imp 3943 76
imp 3662 3944
imp 3945 76
imp 3946 76
imp 207 3947
imp 3948 76
imp 3949 76
all 3950
imp 3951 76
imp 3952 76
all 3953
imp 3954 76
imp 3955 538
imp 3956 76
imp 3957 76
imp 245 3958
imp 3959 76
imp 3960 76
all 3961
imp 3962 76
imp 3963 76
all 3964
imp 3965 76
imp 596 3966
all 3967
imp 3968 76
imp 592 3969
imp 3970 76
imp 3971 76
imp 207 3972
imp 3973 76
imp 3974 76
all 3975
imp 3976 76
imp 3977 76
all 3978
imp 3979 76
= 99 3243
imp 3510 3981
imp 3980 3982
imp 3883 3983
+ 479 1
s 247
* 3986 5
s 3987
= 3985 3988
imp 3989 76
all 3990
imp 3991 76
* 1 3988
+ 3993 478
= 17 3994
imp 3995 76
all 3996
imp 3997 76
imp 3998 76
imp 3992 3999
imp 4000 76
= 7 1110
imp 4002 76
all 4003
imp 4004 76
s 869
* 4006 5
s 4007
= 209 4008
imp 4009 76
all 4010
imp 4011 76
* 1 4008
+ 4013 99
= 17 4014
imp 4015 76
all 4016
imp 4017 76
imp 4018 76
imp 4012 4019
imp 4020 76
= 7 324
imp 4022 76
all 4023
imp 4024 76
= 1275 1385
imp 4026 76
all 4027
imp 4028 76
= 605 647
imp 4030 76
all 4031
imp 4032 76
= 612 2243
imp 4033 4034
+ 647 1
= 4036 260
imp 4037 76
all 4038
imp 4039 76
imp 4040 620
imp 4041 76
imp 4035 4042
imp 4043 76
+ 648 1
= 4045 260
imp 4046 76
all 4047
imp 4048 76
imp 4049 631
s 3789
= 633 4051
v n32
s 4053
= 147 4054
imp 4055 76
all 4056
imp 4057 76
imp 4058 317
all 4059
all 4060
s 1307
* 4062 5
s 4063
= 322 4064
imp 4065 76
all 4066
imp 4067 76
* 1 4064
+ 4069 226
= 17 4070
imp 4071 76
all 4072
imp 4073 76
imp 4074 76
imp 4068 4075
imp 4076 76
imp 4077 76
imp 4061 4078
imp 4079 76
imp 4080 76
imp 277 4081
imp 4082 76
imp 4083 76
all 4084
imp 4085 76
imp 4086 76
all 4087
imp 4088 76
imp 4089 720
imp 4090 76
imp 4091 76
imp 4052 4092
imp 4093 76
imp 4094 76
all 4095
imp 4096 76
imp 4097 76
all 4098
imp 4099 76
imp 4100 76
all 4101
imp 4102 76
imp 4103 76
all 4104
imp 4105 76
imp 4033 4106
imp 4107 76
imp 4050 4108
imp 4109 76
* 5 3789
s 4111
+ 4112 1
= 4113 303
imp 4114 76
all 4115
imp 4116 76
+ 308 4111
= 114 4118
imp 4119 76
all 4120
imp 4121 76
imp 4122 76
imp 4117 4123
imp 4124 76
imp 297 4125
imp 1440 4126
all 4127
all 4128
imp 4129 1475
imp 4130 76
imp 4131 76
imp 277 4132
imp 4133 76
imp 4134 76
all 4135
imp 4136 76
imp 4137 76
all 4138
imp 4139 76
* 897 3789
s 4141
= 7 4142
imp 4143 76
all 4144
imp 4145 76
* 1 4142
+ 4147 5
= 1315 4148
imp 4149 76
all 4150
imp 4151 76
imp 4152 76
imp 4146 4153
imp 4154 76
imp 4155 917
imp 4156 76
imp 4157 76
imp 4140 4158
imp 4159 76
imp 4160 76
imp 1436 4161
imp 4162 76
imp 4163 76
imp 4110 4164
imp 4165 76
imp 4166 76
imp 4044 4167
imp 4168 76
imp 4169 76
all 4170
imp 4171 76
imp 4172 76
all 4173
imp 4174 76
imp 4175 76
all 4176
imp 4177 76
imp 4178 76
all 4179
imp 4180 76
imp 4181 76
all 4182
imp 4183 76
imp 4029 4184
imp 4029 76
imp 4186 161
imp 4187 76
imp 4185 4188
imp 4189 76
imp 4190 538
imp 4191 76
imp 4192 76
imp 245 4193
imp 4194 76
imp 4195 76
all 4196
imp 4197 76
imp 4198 76
all 4199
imp 4200 76
imp 4025 4201
all 4202
imp 4203 76
imp 4021 4204
imp 4205 76
imp 4206 76
imp 207 4207
imp 4208 76
imp 4209 76
all 4210
imp 4211 76
imp 4212 76
all 4213
imp 4214 76
imp 4215 538
imp 4216 76
imp 4217 76
imp 245 4218
imp 4219 76
imp 4220 76
all 4221
imp 4222 76
imp 4223 76
all 4224
imp 4225 76
imp 4005 4226
all 4227
imp 4228 76
imp 4001 4229
imp 4230 76
imp 4231 76
imp 207 4232
imp 4233 76
imp 4234 76
all 4235
imp 4236 76
imp 4237 76
all 4238
imp 4239 76
= 360 3988
imp 4241 76
all 4242
imp 4243 76
+ 3993 114
= 17 4245
imp 4246 76
all 4247
imp 4248 76
imp 4249 76
imp 4244 4250
imp 4251 76
imp 4140 1504
imp 4253 76
imp 4254 76
imp 1436 4255
imp 4256 76
imp 4257 76
imp 4110 4258
imp 4259 76
imp 4260 76
imp 4044 4261
imp 4262 76
imp 4263 76
all 4264
imp 4265 76
imp 4266 76
all 4267
imp 4268 76
imp 4269 76
all 4270
imp 4271 76
imp 4272 76
all 4273
imp 4274 76
imp 4275 76
all 4276
imp 4277 76
imp 4029 4278
imp 4279 4188
imp 4280 76
imp 4281 538
imp 4282 76
imp 4283 76
imp 245 4284
imp 4285 76
imp 4286 76
all 4287
imp 4288 76
imp 4289 76
all 4290
imp 4291 76
imp 4025 4292
all 4293
imp 4294 76
imp 4021 4295
imp 4296 76
imp 4297 76
imp 207 4298
imp 4299 76
imp 4300 76
all 4301
imp 4302 76
imp 4303 76
all 4304
imp 4305 76
imp 4306 538
imp 4307 76
imp 4308 76
imp 245 4309
imp 4310 76
imp 4311 76
all 4312
imp 4313 76
imp 4314 76
all 4315
imp 4316 76
imp 4005 4317
all 4318
imp 4319 76
imp 4252 4320
imp 4321 76
imp 4322 76
imp 207 4323
imp 4324 76
imp 4325 76
all 4326
imp 4327 76
imp 4328 76
all 4329
imp 4330 76
= 209 3988
imp 4332 76
all 4333
imp 4334 76
+ 3993 99
= 17 4336
imp 4337 76
all 4338
imp 4339 76
imp 4340 76
imp 4335 4341
imp 4342 76
imp 3196 3544
imp 4344 76
imp 4345 76
all 4346
imp 4347 76
imp 4348 76
all 4349
imp 4350 76
imp 4351 538
imp 4352 76
imp 4353 76
imp 245 4354
imp 4355 76
imp 4356 76
all 4357
imp 4358 76
imp 4359 76
all 4360
imp 4361 76
imp 4005 4362
all 4363
imp 4364 76
imp 4343 4365
imp 4366 76
imp 4367 76
imp 207 4368
imp 4369 76
imp 4370 76
all 4371
imp 4372 76
imp 4373 76
all 4374
imp 4375 76
* 897 395
* 4377 1
+ 5 4378
= 114 4379
imp 4376 4380
imp 4331 4381
imp 4240 4382
all 4383
s 1110
* 4385 5
s 4386
= 322 4387
imp 4388 76
all 4389
imp 4390 76
* 1 4387
+ 4392 226
= 17 4393
imp 4394 76
all 4395
imp 4396 76
imp 4397 76
imp 4391 4398
imp 4399 76
= 7 600
imp 4401 76
all 4402
imp 4403 76
* 2228 5
s 4405
= 209 4406
imp 4407 76
all 4408
imp 4409 76
* 1 4406
+ 4411 99
= 17 4412
imp 4413 76
all 4414
imp 4415 76
imp 4416 76
imp 4410 4417
imp 4418 76
= 7 607
imp 4420 76
all 4421
imp 4422 76
= 1275 788
imp 4424 76
all 4425
imp 4426 76
= 605 1304
imp 4428 76
all 4429
imp 4430 76
= 612 647
imp 4431 4432
+ 1304 1
= 4434 260
imp 4435 76
all 4436
imp 4437 76
imp 4438 620
imp 4439 76
imp 4433 4440
imp 4441 76
s 1304
+ 4443 1
= 4444 260
imp 4445 76
all 4446
imp 4447 76
imp 4448 631
= 633 1316
v n33
s 4451
= 147 4452
imp 4453 76
all 4454
imp 4455 76
imp 4456 317
all 4457
all 4458
s 3694
* 4460 5
s 4461
= 322 4462
imp 4463 76
all 4464
imp 4465 76
* 1 4462
+ 4467 226
= 17 4468
imp 4469 76
all 4470
imp 4471 76
imp 4472 76
imp 4466 4473
imp 4474 76
imp 4475 76
imp 4459 4476
imp 4477 76
imp 4478 76
imp 277 4479
imp 4480 76
imp 4481 76
all 4482
imp 4483 76
imp 4484 76
all 4485
imp 4486 76
imp 4487 720
imp 4488 76
imp 4489 76
imp 4450 4490
imp 4491 76
imp 4492 76
all 4493
imp 4494 76
imp 4495 76
all 4496
imp 4497 76
imp 4498 76
all 4499
imp 4500 76
imp 4501 76
all 4502
imp 4503 76
imp 4431 4504
imp 4505 76
imp 4449 4506
imp 4507 76
* 5 1315
s 4509
+ 4510 1
= 4511 303
imp 4512 76
all 4513
imp 4514 76
+ 308 4509
= 114 4516
imp 4517 76
all 4518
imp 4519 76
imp 4520 76
imp 4515 4521
imp 4522 76
imp 297 4523
imp 1440 4524
all 4525
all 4526
imp 4527 1475
imp 4528 76
imp 4529 76
imp 277 4530
imp 4531 76
imp 4532 76
all 4533
imp 4534 76
imp 4535 76
all 4536
imp 4537 76
* 897 1315
s 4539
= 7 4540
imp 4541 76
all 4542
imp 4543 76
* 1 4540
+ 4545 5
= 3702 4546
imp 4547 76
all 4548
imp 4549 76
imp 4550 76
imp 4544 4551
imp 4552 76
imp 4553 917
imp 4554 76
imp 4555 76
imp 4538 4556
imp 4557 76
imp 4558 76
imp 1436 4559
imp 4560 76
imp 4561 76
imp 4508 4562
imp 4563 76
imp 4564 76
imp 4442 4565
imp 4566 76
imp 4567 76
all 4568
imp 4569 76
imp 4570 76
all 4571
imp 4572 76
imp 4573 76
all 4574
imp 4575 76
imp 4576 76
all 4577
imp 4578 76
imp 4579 76
all 4580
imp 4581 76
imp 4427 4582
imp 4427 76
imp 4584 161
imp 4585 76
imp 4583 4586
imp 4587 76
imp 4588 538
imp 4589 76
imp 4590 76
imp 245 4591
imp 4592 76
imp 4593 76
all 4594
imp 4595 76
imp 4596 76
all 4597
imp 4598 76
imp 4423 4599
all 4600
imp 4601 76
imp 4419 4602
imp 4603 76
imp 4604 76
imp 207 4605
imp 4606 76
imp 4607 76
all 4608
imp 4609 76
imp 4610 76
all 4611
imp 4612 76
imp 4613 538
imp 4614 76
imp 4615 76
imp 245 4616
imp 4617 76
imp 4618 76
all 4619
imp 4620 76
imp 4621 76
all 4622
imp 4623 76
imp 4404 4624
all 4625
imp 4626 76
imp 4400 4627
imp 4628 76
imp 4629 76
imp 207 4630
imp 4631 76
imp 4632 76
all 4633
imp 4634 76
imp 4635 76
all 4636
imp 4637 76
= 360 4387
imp 4639 76
all 4640
imp 4641 76
+ 4392 114
= 17 4643
imp 4644 76
all 4645
imp 4646 76
imp 4647 76
imp 4642 4648
imp 4649 76
imp 4538 3801
imp 4651 76
imp 4652 76
imp 1436 4653
imp 4654 76
imp 4655 76
imp 4508 4656
imp 4657 76
imp 4658 76
imp 4442 4659
imp 4660 76
imp 4661 76
all 4662
imp 4663 76
imp 4664 76
all 4665
imp 4666 76
imp 4667 76
all 4668
imp 4669 76
imp 4670 76
all 4671
imp 4672 76
imp 4673 76
all 4674
imp 4675 76
imp 4427 4676
imp 4677 4586
imp 4678 76
imp 4679 538
imp 4680 76
imp 4681 76
imp 245 4682
imp 4683 76
imp 4684 76
all 4685
imp 4686 76
imp 4687 76
all 4688
imp 4689 76
imp 4423 4690
all 4691
imp 4692 76
imp 4419 4693
imp 4694 76
imp 4695 76
imp 207 4696
imp 4697 76
imp 4698 76
all 4699
imp 4700 76
imp 4701 76
all 4702
imp 4703 76
imp 4704 538
imp 4705 76
imp 4706 76
imp 245 4707
imp 4708 76
imp 4709 76
all 4710
imp 4711 76
imp 4712 76
all 4713
imp 4714 76
imp 4404 4715
all 4716
imp 4717 76
imp 4650 4718
imp 4719 76
imp 4720 76
imp 207 4721
imp 4722 76
imp 4723 76
all 4724
imp 4725 76
imp 4726 76
all 4727
imp 4728 76
= 209 4387
imp 4730 76
all 4731
imp 4732 76
+ 4392 99
= 17 4734
imp 4735 76
all 4736
imp 4737 76
imp 4738 76
imp 4733 4739
imp 4740 76
= 2219 226
imp 4742 76
all 4743
imp 4744 76
imp 4745 253
= 255 323
imp 4747 76
all 4748
imp 4749 76
= 261 787
= 147 1303
imp 4752 76
all 4753
imp 4754 76
imp 4755 317
all 4756
all 4757
* 2243 5
s 4759
= 322 4760
imp 4761 76
all 4762
imp 4763 76
* 1 4760
+ 4765 226
= 17 4766
imp 4767 76
all 4768
imp 4769 76
imp 4770 76
imp 4764 4771
imp 4772 76
imp 4773 76
imp 4758 4774
imp 4775 76
imp 4776 76
imp 277 4777
imp 4778 76
imp 4779 76
all 4780
imp 4781 76
imp 4782 76
all 4783
imp 4784 76
imp 4785 432
imp 4786 76
imp 4787 76
imp 4751 4788
imp 4789 76
imp 4790 76
all 4791
imp 4792 76
imp 4793 76
all 4794
imp 4795 76
imp 4796 76
all 4797
imp 4798 76
imp 4799 76
all 4800
imp 4801 76
imp 4750 4802
imp 4803 76
imp 4746 4804
imp 4805 76
imp 458 2378
all 4807
all 4808
imp 4809 495
imp 4810 76
imp 4811 76
imp 277 4812
imp 4813 76
imp 4814 76
all 4815
imp 4816 76
imp 4817 76
all 4818
imp 4819 76
imp 4820 508
imp 4821 76
imp 4822 76
imp 4806 4823
imp 4824 76
imp 4825 76
all 4826
imp 4827 76
imp 4828 76
all 4829
imp 4830 76
imp 4831 538
imp 4832 76
imp 4833 76
imp 245 4834
imp 4835 76
imp 4836 76
all 4837
imp 4838 76
imp 4839 76
all 4840
imp 4841 76
imp 4404 4842
all 4843
imp 4844 76
imp 4741 4845
imp 4846 76
imp 4847 76
imp 207 4848
imp 4849 76
imp 4850 76
all 4851
imp 4852 76
imp 4853 76
all 4854
imp 4855 76
* 2026 478
* 4857 1
+ 5 4858
= 17 4859
imp 4856 4860
imp 4729 4861
imp 4638 4862
all 4863
all 4864
= 360 247
imp 4866 76
all 4867
imp 4868 76
s 600
* 4870 5
s 4871
= 322 4872
imp 4873 76
all 4874
imp 4875 76
* 1 4872
+ 4877 226
= 17 4878
imp 4879 76
all 4880
imp 4881 76
imp 4882 76
imp 4876 4883
imp 4884 76
= 7 684
imp 4886 76
all 4887
imp 4888 76
= 599 869
imp 4890 76
all 4891
imp 4892 76
= 605 635
imp 4894 76
all 4895
imp 4896 76
= 612 788
imp 4897 4898
+ 635 1
= 4900 260
imp 4901 76
all 4902
imp 4903 76
imp 4904 620
imp 4905 76
imp 4899 4906
imp 4907 76
s 635
+ 4909 1
= 4910 260
imp 4911 76
all 4912
imp 4913 76
imp 4914 631
= 633 647
= 147 3703
imp 4917 76
all 4918
imp 4919 76
imp 4920 317
all 4921
all 4922
s 4051
* 4924 5
s 4925
= 322 4926
imp 4927 76
all 4928
imp 4929 76
* 1 4926
+ 4931 226
= 17 4932
imp 4933 76
all 4934
imp 4935 76
imp 4936 76
imp 4930 4937
imp 4938 76
imp 4939 76
imp 4923 4940
imp 4941 76
imp 4942 76
imp 277 4943
imp 4944 76
imp 4945 76
all 4946
imp 4947 76
imp 4948 76
all 4949
imp 4950 76
imp 4951 720
imp 4952 76
imp 4953 76
imp 4916 4954
imp 4955 76
imp 4956 76
all 4957
imp 4958 76
imp 4959 76
all 4960
imp 4961 76
imp 4962 76
all 4963
imp 4964 76
imp 4965 76
all 4966
imp 4967 76
imp 4897 4968
imp 4969 76
imp 4915 4970
imp 4971 76
* 5 646
s 4973
+ 4974 1
= 4975 303
imp 4976 76
all 4977
imp 4978 76
+ 308 4973
= 114 4980
imp 4981 76
all 4982
imp 4983 76
imp 4984 76
imp 4979 4985
imp 4986 76
imp 297 4987
imp 849 4988
all 4989
all 4990
imp 4991 885
imp 4992 76
imp 4993 76
imp 277 4994
imp 4995 76
imp 4996 76
all 4997
imp 4998 76
imp 4999 76
all 5000
imp 5001 76
imp 5002 3901
imp 5003 76
imp 5004 76
imp 845 5005
imp 5006 76
imp 5007 76
imp 4972 5008
imp 5009 76
imp 5010 76
imp 4908 5011
imp 5012 76
imp 5013 76
all 5014
imp 5015 76
imp 5016 76
all 5017
imp 5018 76
imp 5019 76
all 5020
imp 5021 76
imp 5022 76
all 5023
imp 5024 76
imp 5025 76
all 5026
imp 5027 76
imp 4893 5028
imp 4893 76
imp 5030 161
imp 5031 76
imp 5029 5032
imp 5033 76
imp 5034 538
imp 5035 76
imp 5036 76
imp 245 5037
imp 5038 76
imp 5039 76
all 5040
imp 5041 76
imp 5042 76
all 5043
imp 5044 76
imp 4889 5045
all 5046
imp 5047 76
imp 4885 5048
imp 5049 76
imp 5050 76
imp 207 5051
imp 5052 76
imp 5053 76
all 5054
imp 5055 76
imp 5056 76
all 5057
imp 5058 76
= 360 4872
imp 5060 76
all 5061
imp 5062 76
+ 4877 114
= 17 5064
imp 5065 76
all 5066
imp 5067 76
imp 5068 76
imp 5063 5069
imp 5070 76
* 897 779
s 5072
= 7 5073
imp 5074 76
all 5075
imp 5076 76
* 1 5073
+ 5078 5
= 1599 5079
imp 5080 76
all 5081
imp 5082 76
imp 5083 76
imp 5077 5084
imp 5085 76
imp 5086 917
imp 5087 76
imp 5088 76
imp 5002 5089
imp 5090 76
imp 5091 76
imp 845 5092
imp 5093 76
imp 5094 76
imp 4972 5095
imp 5096 76
imp 5097 76
imp 4908 5098
imp 5099 76
imp 5100 76
all 5101
imp 5102 76
imp 5103 76
all 5104
imp 5105 76
imp 5106 76
all 5107
imp 5108 76
imp 5109 76
all 5110
imp 5111 76
imp 5112 76
all 5113
imp 5114 76
imp 4893 5115
imp 5116 5032
imp 5117 76
imp 5118 538
imp 5119 76
imp 5120 76
imp 245 5121
imp 5122 76
imp 5123 76
all 5124
imp 5125 76
imp 5126 76
all 5127
imp 5128 76
imp 4889 5129
all 5130
imp 5131 76
imp 5071 5132
imp 5133 76
imp 5134 76
imp 207 5135
imp 5136 76
imp 5137 76
all 5138
imp 5139 76
imp 5140 76
all 5141
imp 5142 76
+ 600 1
= 5144 395
imp 5145 76
all 5146
imp 5147 76
imp 5148 253
= 1068 352
imp 5150 76
all 5151
imp 5152 76
= 1073 676
= 322 1387
imp 5155 76
all 5156
imp 5157 76
+ 1392 226
= 17 5159
imp 5160 76
all 5161
imp 5162 76
imp 5163 76
imp 5158 5164
imp 5165 76
imp 5166 76
imp 1384 5167
imp 5168 76
imp 5169 76
imp 277 5170
imp 5171 76
imp 5172 76
all 5173
imp 5174 76
imp 5175 76
all 5176
imp 5177 76
imp 5178 1140
imp 5179 76
imp 5180 76
imp 5154 5181
imp 5182 76
imp 5183 76
all 5184
imp 5185 76
imp 5186 76
all 5187
imp 5188 76
imp 5189 76
all 5190
imp 5191 76
imp 5192 76
all 5193
imp 5194 76
imp 5153 5195
imp 5196 76
imp 5149 5197
imp 5198 76
* 5 676
s 5200
+ 5201 1
= 5202 303
imp 5203 76
all 5204
imp 5205 76
+ 308 5200
= 114 5207
imp 5208 76
all 5209
imp 5210 76
imp 5211 76
imp 5206 5212
imp 5213 76
imp 297 5214
imp 1165 5215
all 5216
all 5217
imp 5218 1200
imp 5219 76
imp 5220 76
imp 277 5221
imp 5222 76
imp 5223 76
all 5224
imp 5225 76
imp 5226 76
all 5227
imp 5228 76
imp 5229 508
imp 5230 76
imp 5231 76
imp 5199 5232
imp 5233 76
imp 5234 76
all 5235
imp 5236 76
imp 5237 76
all 5238
imp 5239 76
* 576 260
* 5241 1
+ 5 5242
= 17 5243
imp 5240 5244
imp 5143 5245
imp 5059 5246
imp 4869 5247
all 5248
all 5249
all 5250
all 5251
= 322 1253
imp 5253 76
all 5254
imp 5255 76
+ 1258 226
= 17 5257
imp 5258 76
all 5259
imp 5260 76
imp 5261 76
imp 5256 5262
imp 5263 76
= 599 324
imp 5265 76
all 5266
imp 5267 76
imp 849 1456
all 5269
all 5270
imp 5271 885
imp 5272 76
imp 5273 76
imp 277 5274
imp 5275 76
imp 5276 76
all 5277
imp 5278 76
imp 5279 76
all 5280
imp 5281 76
imp 5282 1504
imp 5283 76
imp 5284 76
imp 845 5285
imp 5286 76
imp 5287 76
imp 1365 5288
imp 5289 76
imp 5290 76
imp 1295 5291
imp 5292 76
imp 5293 76
all 5294
imp 5295 76
imp 5296 76
all 5297
imp 5298 76
imp 5299 76
all 5300
imp 5301 76
imp 5302 76
all 5303
imp 5304 76
imp 5305 76
all 5306
imp 5307 76
imp 5268 5308
imp 5268 76
imp 5310 161
imp 5311 76
imp 5309 5312
imp 5313 76
imp 5314 538
imp 5315 76
imp 5316 76
imp 245 5317
imp 5318 76
imp 5319 76
all 5320
imp 5321 76
imp 5322 76
all 5323
imp 5324 76
imp 1272 5325
all 5326
imp 5327 76
imp 5264 5328
imp 5329 76
imp 5330 76
imp 207 5331
imp 5332 76
imp 5333 76
all 5334
imp 5335 76
imp 5336 76
all 5337
imp 5338 76
= 360 1253
imp 5340 76
all 5341
imp 5342 76
+ 1258 114
= 17 5344
imp 5345 76
all 5346
imp 5347 76
imp 5348 76
imp 5343 5349
imp 5350 76
imp 5282 1617
imp 5352 76
imp 5353 76
imp 845 5354
imp 5355 76
imp 5356 76
imp 1365 5357
imp 5358 76
imp 5359 76
imp 1295 5360
imp 5361 76
imp 5362 76
all 5363
imp 5364 76
imp 5365 76
all 5366
imp 5367 76
imp 5368 76
all 5369
imp 5370 76
imp 5371 76
all 5372
imp 5373 76
imp 5374 76
all 5375
imp 5376 76
imp 5268 5377
imp 5378 5312
imp 5379 76
imp 5380 538
imp 5381 76
imp 5382 76
imp 245 5383
imp 5384 76
imp 5385 76
all 5386
imp 5387 76
imp 5388 76
all 5389
imp 5390 76
imp 1272 5391
all 5392
imp 5393 76
imp 5351 5394
imp 5395 76
imp 5396 76
imp 207 5397
imp 5398 76
imp 5399 76
all 5400
imp 5401 76
imp 5402 76
all 5403
imp 5404 76
= 1697 395
imp 5406 76
all 5407
imp 5408 76
imp 5409 253
= 1068 262
imp 5411 76
all 5412
imp 5413 76
= 1073 323
imp 1731 1140
imp 5416 76
imp 5417 76
imp 5415 5418
imp 5419 76
imp 5420 76
all 5421
imp 5422 76
imp 5423 76
all 5424
imp 5425 76
imp 5426 76
all 5427
imp 5428 76
imp 5429 76
all 5430
imp 5431 76
imp 5414 5432
imp 5433 76
imp 5410 5434
imp 5435 76
imp 1165 1768
all 5437
all 5438
imp 5439 1200
imp 5440 76
imp 5441 76
imp 277 5442
imp 5443 76
imp 5444 76
all 5445
imp 5446 76
imp 5447 76
all 5448
imp 5449 76
imp 5450 508
imp 5451 76
imp 5452 76
imp 5436 5453
imp 5454 76
imp 5455 76
all 5456
imp 5457 76
imp 5458 76
all 5459
imp 5460 76
* 247 454
* 5462 1
+ 5 5463
= 17 5464
imp 5461 5465
imp 5405 5466
imp 5339 5467
imp 574 5468
all 5469
all 5470
all 5471
all 5472
* 625 5
s 5474
= 209 5475
imp 5476 76
all 5477
imp 5478 76
* 1 5475
+ 5480 99
= 17 5481
imp 5482 76
all 5483
imp 5484 76
imp 5485 76
imp 5479 5486
imp 5487 76
= 7 1385
imp 5489 76
all 5490
imp 5491 76
= 1275 635
imp 5493 76
all 5494
imp 5495 76
= 605 638
imp 5497 76
all 5498
imp 5499 76
= 612 1304
imp 5500 5501
+ 638 1
= 5503 260
imp 5504 76
all 5505
imp 5506 76
imp 5507 620
imp 5508 76
imp 5502 5509
imp 5510 76
s 638
+ 5512 1
= 5513 260
imp 5514 76
all 5515
imp 5516 76
imp 5517 631
= 633 3703
v n34
s 5520
= 147 5521
imp 5522 76
all 5523
imp 5524 76
imp 5525 317
all 5526
all 5527
s 4054
* 5529 5
s 5530
= 322 5531
imp 5532 76
all 5533
imp 5534 76
* 1 5531
+ 5536 226
= 17 5537
imp 5538 76
all 5539
imp 5540 76
imp 5541 76
imp 5535 5542
imp 5543 76
imp 5544 76
imp 5528 5545
imp 5546 76
imp 5547 76
imp 277 5548
imp 5549 76
imp 5550 76
all 5551
imp 5552 76
imp 5553 76
all 5554
imp 5555 76
imp 5556 720
imp 5557 76
imp 5558 76
imp 5519 5559
imp 5560 76
imp 5561 76
all 5562
imp 5563 76
imp 5564 76
all 5565
imp 5566 76
imp 5567 76
all 5568
imp 5569 76
imp 5570 76
all 5571
imp 5572 76
imp 5500 5573
imp 5574 76
imp 5518 5575
imp 5576 76
* 5 3702
s 5578
+ 5579 1
= 5580 303
imp 5581 76
all 5582
imp 5583 76
+ 308 5578
= 114 5585
imp 5586 76
all 5587
imp 5588 76
imp 5589 76
imp 5584 5590
imp 5591 76
imp 297 5592
imp 1440 5593
all 5594
all 5595
imp 5596 1475
imp 5597 76
imp 5598 76
imp 277 5599
imp 5600 76
imp 5601 76
all 5602
imp 5603 76
imp 5604 76
all 5605
imp 5606 76
* 897 3702
s 5608
= 7 5609
imp 5610 76
all 5611
imp 5612 76
* 1 5609
+ 5614 5
= 1306 5615
imp 5616 76
all 5617
imp 5618 76
imp 5619 76
imp 5613 5620
imp 5621 76
imp 5622 917
imp 5623 76
imp 5624 76
imp 5607 5625
imp 5626 76
imp 5627 76
imp 1436 5628
imp 5629 76
imp 5630 76
imp 5577 5631
imp 5632 76
imp 5633 76
imp 5511 5634
imp 5635 76
imp 5636 76
all 5637
imp 5638 76
imp 5639 76
all 5640
imp 5641 76
imp 5642 76
all 5643
imp 5644 76
imp 5645 76
all 5646
imp 5647 76
imp 5648 76
all 5649
imp 5650 76
imp 5496 5651
imp 5496 76
imp 5653 161
imp 5654 76
imp 5652 5655
imp 5656 76
imp 5657 538
imp 5658 76
imp 5659 76
imp 245 5660
imp 5661 76
imp 5662 76
all 5663
imp 5664 76
imp 5665 76
all 5666
imp 5667 76
imp 5492 5668
all 5669
imp 5670 76
imp 5488 5671
imp 5672 76
imp 5673 76
imp 207 5674
imp 5675 76
imp 5676 76
all 5677
imp 5678 76
imp 5679 76
all 5680
imp 5681 76
imp 5682 538
imp 5683 76
imp 5684 76
imp 245 5685
imp 5686 76
imp 5687 76
all 5688
imp 5689 76
imp 5690 76
all 5691
imp 5692 76
imp 1250 5693
all 5694
imp 5695 76
imp 1246 5696
imp 5697 76
imp 5698 76
imp 207 5699
imp 5700 76
imp 5701 76
all 5702
imp 5703 76
imp 5704 76
all 5705
imp 5706 76
imp 5607 4158
imp 5708 76
imp 5709 76
imp 1436 5710
imp 5711 76
imp 5712 76
imp 5577 5713
imp 5714 76
imp 5715 76
imp 5511 5716
imp 5717 76
imp 5718 76
all 5719
imp 5720 76
imp 5721 76
all 5722
imp 5723 76
imp 5724 76
all 5725
imp 5726 76
imp 5727 76
all 5728
imp 5729 76
imp 5730 76
all 5731
imp 5732 76
imp 5496 5733
imp 5734 5655
imp 5735 76
imp 5736 538
imp 5737 76
imp 5738 76
imp 245 5739
imp 5740 76
imp 5741 76
all 5742
imp 5743 76
imp 5744 76
all 5745
imp 5746 76
imp 5492 5747
all 5748
imp 5749 76
imp 5488 5750
imp 5751 76
imp 5752 76
imp 207 5753
imp 5754 76
imp 5755 76
all 5756
imp 5757 76
imp 5758 76
all 5759
imp 5760 76
imp 5761 538
imp 5762 76
imp 5763 76
imp 245 5764
imp 5765 76
imp 5766 76
all 5767
imp 5768 76
imp 5769 76
all 5770
imp 5771 76
imp 1250 5772
all 5773
imp 5774 76
imp 1598 5775
imp 5776 76
imp 5777 76
imp 207 5778
imp 5779 76
imp 5780 76
all 5781
imp 5782 76
imp 5783 76
all 5784
imp 5785 76
= 615 226
imp 5787 76
all 5788
imp 5789 76
imp 5790 253
= 255 606
imp 5792 76
all 5793
imp 5794 76
= 261 634
= 147 637
imp 5797 76
all 5798
imp 5799 76
imp 5800 317
all 5801
all 5802
* 647 5
s 5804
= 322 5805
imp 5806 76
all 5807
imp 5808 76
* 1 5805
+ 5810 226
= 17 5811
imp 5812 76
all 5813
imp 5814 76
imp 5815 76
imp 5809 5816
imp 5817 76
imp 5818 76
imp 5803 5819
imp 5820 76
imp 5821 76
imp 277 5822
imp 5823 76
imp 5824 76
all 5825
imp 5826 76
imp 5827 76
all 5828
imp 5829 76
imp 5830 432
imp 5831 76
imp 5832 76
imp 5796 5833
imp 5834 76
imp 5835 76
all 5836
imp 5837 76
imp 5838 76
all 5839
imp 5840 76
imp 5841 76
all 5842
imp 5843 76
imp 5844 76
all 5845
imp 5846 76
imp 5795 5847
imp 5848 76
imp 5791 5849
imp 5850 76
imp 458 865
all 5852
all 5853
imp 5854 495
imp 5855 76
imp 5856 76
imp 277 5857
imp 5858 76
imp 5859 76
all 5860
imp 5861 76
imp 5862 76
all 5863
imp 5864 76
imp 5865 508
imp 5866 76
imp 5867 76
imp 5851 5868
imp 5869 76
imp 5870 76
all 5871
imp 5872 76
imp 5873 76
all 5874
imp 5875 76
imp 5876 538
imp 5877 76
imp 5878 76
imp 245 5879
imp 5880 76
imp 5881 76
all 5882
imp 5883 76
imp 5884 76
all 5885
imp 5886 76
imp 1250 5887
all 5888
imp 5889 76
imp 411 5890
imp 5891 76
imp 5892 76
imp 207 5893
imp 5894 76
imp 5895 76
all 5896
imp 5897 76
imp 5898 76
all 5899
imp 5900 76
imp 5901 5244
imp 5786 5902
imp 5707 5903
all 5904
all 5905
all 5906
imp 5473 5907
= 322 3649
imp 5909 76
all 5910
imp 5911 76
+ 3654 226
= 17 5913
imp 5914 76
all 5915
imp 5916 76
imp 5917 76
imp 5912 5918
imp 5919 76
= 599 607
imp 5921 76
all 5922
imp 5923 76
imp 849 3768
all 5925
all 5926
imp 5927 885
imp 5928 76
imp 5929 76
imp 277 5930
imp 5931 76
imp 5932 76
all 5933
imp 5934 76
imp 5935 76
all 5936
imp 5937 76
imp 5938 3801
imp 5939 76
imp 5940 76
imp 845 5941
imp 5942 76
imp 5943 76
imp 3752 5944
imp 5945 76
imp 5946 76
imp 3685 5947
imp 5948 76
imp 5949 76
all 5950
imp 5951 76
imp 5952 76
all 5953
imp 5954 76
imp 5955 76
all 5956
imp 5957 76
imp 5958 76
all 5959
imp 5960 76
imp 5961 76
all 5962
imp 5963 76
imp 5924 5964
imp 5924 76
imp 5966 161
imp 5967 76
imp 5965 5968
imp 5969 76
imp 5970 538
imp 5971 76
imp 5972 76
imp 245 5973
imp 5974 76
imp 5975 76
all 5976
imp 5977 76
imp 5978 76
all 5979
imp 5980 76
imp 3666 5981
all 5982
imp 5983 76
imp 5920 5984
imp 5985 76
imp 5986 76
imp 207 5987
imp 5988 76
imp 5989 76
all 5990
imp 5991 76
imp 5992 76
all 5993
imp 5994 76
= 360 3649
imp 5996 76
all 5997
imp 5998 76
+ 3654 114
= 17 6000
imp 6001 76
all 6002
imp 6003 76
imp 6004 76
imp 5999 6005
imp 6006 76
imp 5938 3901
imp 6008 76
imp 6009 76
imp 845 6010
imp 6011 76
imp 6012 76
imp 3752 6013
imp 6014 76
imp 6015 76
imp 3685 6016
imp 6017 76
imp 6018 76
all 6019
imp 6020 76
imp 6021 76
all 6022
imp 6023 76
imp 6024 76
all 6025
imp 6026 76
imp 6027 76
all 6028
imp 6029 76
imp 6030 76
all 6031
imp 6032 76
imp 5924 6033
imp 6034 5968
imp 6035 76
imp 6036 538
imp 6037 76
imp 6038 76
imp 245 6039
imp 6040 76
imp 6041 76
all 6042
imp 6043 76
imp 6044 76
all 6045
imp 6046 76
imp 3666 6047
all 6048
imp 6049 76
imp 6007 6050
imp 6051 76
imp 6052 76
imp 207 6053
imp 6054 76
imp 6055 76
all 6056
imp 6057 76
imp 6058 76
all 6059
imp 6060 76
= 3006 395
imp 6062 76
all 6063
imp 6064 76
imp 6065 253
= 1068 1267
imp 6067 76
all 6068
imp 6069 76
= 1073 606
imp 3040 1140
imp 6072 76
imp 6073 76
imp 6071 6074
imp 6075 76
imp 6076 76
all 6077
imp 6078 76
imp 6079 76
all 6080
imp 6081 76
imp 6082 76
all 6083
imp 6084 76
imp 6085 76
all 6086
imp 6087 76
imp 6070 6088
imp 6089 76
imp 6066 6090
imp 6091 76
imp 1165 3077
all 6093
all 6094
imp 6095 1200
imp 6096 76
imp 6097 76
imp 277 6098
imp 6099 76
imp 6100 76
all 6101
imp 6102 76
imp 6103 76
all 6104
imp 6105 76
imp 6106 508
imp 6107 76
imp 6108 76
imp 6092 6109
imp 6110 76
imp 6111 76
all 6112
imp 6113 76
imp 6114 76
all 6115
imp 6116 76
* 1110 226
* 6118 1
+ 5 6119
= 17 6120
imp 6117 6121
imp 6061 6122
imp 5995 6123
imp 574 6124
all 6125
all 6126
all 6127
all 6128
s 1385
* 6130 5
s 6131
= 209 6132
imp 6133 76
all 6134
imp 6135 76
* 1 6132
+ 6137 99
= 17 6138
imp 6139 76
all 6140
imp 6141 76
imp 6142 76
imp 6136 6143
imp 6144 76
= 7 788
imp 6146 76
all 6147
imp 6148 76
= 1275 1280
imp 6150 76
all 6151
imp 6152 76
= 605 4051
imp 6154 76
all 6155
imp 6156 76
= 612 638
imp 6157 6158
+ 4051 1
= 6160 260
imp 6161 76
all 6162
imp 6163 76
imp 6164 620
imp 6165 76
imp 6159 6166
imp 6167 76
+ 4924 1
= 6169 260
imp 6170 76
all 6171
imp 6172 76
imp 6173 631
= 633 1307
v n35
s 6176
= 147 6177
imp 6178 76
all 6179
imp 6180 76
imp 6181 317
all 6182
all 6183
s 4452
* 6185 5
s 6186
= 322 6187
imp 6188 76
all 6189
imp 6190 76
* 1 6187
+ 6192 226
= 17 6193
imp 6194 76
all 6195
imp 6196 76
imp 6197 76
imp 6191 6198
imp 6199 76
imp 6200 76
imp 6184 6201
imp 6202 76
imp 6203 76
imp 277 6204
imp 6205 76
imp 6206 76
all 6207
imp 6208 76
imp 6209 76
all 6210
imp 6211 76
imp 6212 720
imp 6213 76
imp 6214 76
imp 6175 6215
imp 6216 76
imp 6217 76
all 6218
imp 6219 76
imp 6220 76
all 6221
imp 6222 76
imp 6223 76
all 6224
imp 6225 76
imp 6226 76
all 6227
imp 6228 76
imp 6157 6229
imp 6230 76
imp 6174 6231
imp 6232 76
* 5 1306
s 6234
+ 6235 1
= 6236 303
imp 6237 76
all 6238
imp 6239 76
+ 308 6234
= 114 6241
imp 6242 76
all 6243
imp 6244 76
imp 6245 76
imp 6240 6246
imp 6247 76
imp 297 6248
imp 1440 6249
all 6250
all 6251
imp 6252 1475
imp 6253 76
imp 6254 76
imp 277 6255
imp 6256 76
imp 6257 76
all 6258
imp 6259 76
imp 6260 76
all 6261
imp 6262 76
* 897 1306
s 6264
= 7 6265
imp 6266 76
all 6267
imp 6268 76
* 1 6265
+ 6270 5
= 3693 6271
imp 6272 76
all 6273
imp 6274 76
imp 6275 76
imp 6269 6276
imp 6277 76
imp 6278 917
imp 6279 76
imp 6280 76
imp 6263 6281
imp 6282 76
imp 6283 76
imp 1436 6284
imp 6285 76
imp 6286 76
imp 6233 6287
imp 6288 76
imp 6289 76
imp 6168 6290
imp 6291 76
imp 6292 76
all 6293
imp 6294 76
imp 6295 76
all 6296
imp 6297 76
imp 6298 76
all 6299
imp 6300 76
imp 6301 76
all 6302
imp 6303 76
imp 6304 76
all 6305
imp 6306 76
imp 6153 6307
imp 6153 76
imp 6309 161
imp 6310 76
imp 6308 6311
imp 6312 76
imp 6313 538
imp 6314 76
imp 6315 76
imp 245 6316
imp 6317 76
imp 6318 76
all 6319
imp 6320 76
imp 6321 76
all 6322
imp 6323 76
imp 6149 6324
all 6325
imp 6326 76
imp 6145 6327
imp 6328 76
imp 6329 76
imp 207 6330
imp 6331 76
imp 6332 76
all 6333
imp 6334 76
imp 6335 76
all 6336
imp 6337 76
imp 6338 538
imp 6339 76
imp 6340 76
imp 245 6341
imp 6342 76
imp 6343 76
all 6344
imp 6345 76
imp 6346 76
all 6347
imp 6348 76
imp 1250 6349
all 6350
imp 6351 76
imp 1246 6352
imp 6353 76
imp 6354 76
imp 207 6355
imp 6356 76
imp 6357 76
all 6358
imp 6359 76
imp 6360 76
all 6361
imp 6362 76
imp 6263 4556
imp 6364 76
imp 6365 76
imp 1436 6366
imp 6367 76
imp 6368 76
imp 6233 6369
imp 6370 76
imp 6371 76
imp 6168 6372
imp 6373 76
imp 6374 76
all 6375
imp 6376 76
imp 6377 76
all 6378
imp 6379 76
imp 6380 76
all 6381
imp 6382 76
imp 6383 76
all 6384
imp 6385 76
imp 6386 76
all 6387
imp 6388 76
imp 6153 6389
imp 6390 6311
imp 6391 76
imp 6392 538
imp 6393 76
imp 6394 76
imp 245 6395
imp 6396 76
imp 6397 76
all 6398
imp 6399 76
imp 6400 76
all 6401
imp 6402 76
imp 6149 6403
all 6404
imp 6405 76
imp 6145 6406
imp 6407 76
imp 6408 76
imp 207 6409
imp 6410 76
imp 6411 76
all 6412
imp 6413 76
imp 6414 76
all 6415
imp 6416 76
imp 6417 538
imp 6418 76
imp 6419 76
imp 245 6420
imp 6421 76
imp 6422 76
all 6423
imp 6424 76
imp 6425 76
all 6426
imp 6427 76
imp 1250 6428
all 6429
imp 6430 76
imp 1598 6431
imp 6432 76
imp 6433 76
imp 207 6434
imp 6435 76
imp 6436 76
all 6437
imp 6438 76
imp 6439 76
all 6440
imp 6441 76
+ 1385 1
= 6443 226
imp 6444 76
all 6445
imp 6446 76
imp 6447 253
= 255 278
imp 6449 76
all 6450
imp 6451 76
= 261 779
= 147 3789
imp 6454 76
all 6455
imp 6456 76
imp 6457 317
all 6458
all 6459
* 1304 5
s 6461
= 322 6462
imp 6463 76
all 6464
imp 6465 76
* 1 6462
+ 6467 226
= 17 6468
imp 6469 76
all 6470
imp 6471 76
imp 6472 76
imp 6466 6473
imp 6474 76
imp 6475 76
imp 6460 6476
imp 6477 76
imp 6478 76
imp 277 6479
imp 6480 76
imp 6481 76
all 6482
imp 6483 76
imp 6484 76
all 6485
imp 6486 76
imp 6487 432
imp 6488 76
imp 6489 76
imp 6453 6490
imp 6491 76
imp 6492 76
all 6493
imp 6494 76
imp 6495 76
all 6496
imp 6497 76
imp 6498 76
all 6499
imp 6500 76
imp 6501 76
all 6502
imp 6503 76
imp 6452 6504
imp 6505 76
imp 6448 6506
imp 6507 76
* 5 779
s 6509
+ 6510 1
= 6511 303
imp 6512 76
all 6513
imp 6514 76
+ 308 6509
= 114 6516
imp 6517 76
all 6518
imp 6519 76
imp 6520 76
imp 6515 6521
imp 6522 76
imp 297 6523
imp 458 6524
all 6525
all 6526
imp 6527 495
imp 6528 76
imp 6529 76
imp 277 6530
imp 6531 76
imp 6532 76
all 6533
imp 6534 76
imp 6535 76
all 6536
imp 6537 76
imp 6538 508
imp 6539 76
imp 6540 76
imp 6508 6541
imp 6542 76
imp 6543 76
all 6544
imp 6545 76
imp 6546 76
all 6547
imp 6548 76
imp 6549 538
imp 6550 76
imp 6551 76
imp 245 6552
imp 6553 76
imp 6554 76
all 6555
imp 6556 76
imp 6557 76
all 6558
imp 6559 76
imp 1250 6560
all 6561
imp 6562 76
imp 411 6563
imp 6564 76
imp 6565 76
imp 207 6566
imp 6567 76
imp 6568 76
all 6569
imp 6570 76
imp 6571 76
all 6572
imp 6573 76
* 247 114
* 6575 1
+ 5 6576
= 17 6577
imp 6574 6578
imp 6442 6579
imp 6363 6580
all 6581
all 6582
all 6583
imp 6129 6584
all 6585
= 322 4008
imp 6587 76
all 6588
imp 6589 76
+ 4013 226
= 17 6591
imp 6592 76
all 6593
imp 6594 76
imp 6595 76
imp 6590 6596
imp 6597 76
= 599 1385
imp 6599 76
all 6600
imp 6601 76
imp 896 4158
imp 6603 76
imp 6604 76
imp 845 6605
imp 6606 76
imp 6607 76
imp 4110 6608
imp 6609 76
imp 6610 76
imp 4044 6611
imp 6612 76
imp 6613 76
all 6614
imp 6615 76
imp 6616 76
all 6617
imp 6618 76
imp 6619 76
all 6620
imp 6621 76
imp 6622 76
all 6623
imp 6624 76
imp 6625 76
all 6626
imp 6627 76
imp 6602 6628
imp 6602 76
imp 6630 161
imp 6631 76
imp 6629 6632
imp 6633 76
imp 6634 538
imp 6635 76
imp 6636 76
imp 245 6637
imp 6638 76
imp 6639 76
all 6640
imp 6641 76
imp 6642 76
all 6643
imp 6644 76
imp 4025 6645
all 6646
imp 6647 76
imp 6598 6648
imp 6649 76
imp 6650 76
imp 207 6651
imp 6652 76
imp 6653 76
all 6654
imp 6655 76
imp 6656 76
all 6657
imp 6658 76
= 360 4008
imp 6660 76
all 6661
imp 6662 76
+ 4013 114
= 17 6664
imp 6665 76
all 6666
imp 6667 76
imp 6668 76
imp 6663 6669
imp 6670 76
imp 896 1504
imp 6672 76
imp 6673 76
imp 845 6674
imp 6675 76
imp 6676 76
imp 4110 6677
imp 6678 76
imp 6679 76
imp 4044 6680
imp 6681 76
imp 6682 76
all 6683
imp 6684 76
imp 6685 76
all 6686
imp 6687 76
imp 6688 76
all 6689
imp 6690 76
imp 6691 76
all 6692
imp 6693 76
imp 6694 76
all 6695
imp 6696 76
imp 6602 6697
imp 6698 6632
imp 6699 76
imp 6700 538
imp 6701 76
imp 6702 76
imp 245 6703
imp 6704 76
imp 6705 76
all 6706
imp 6707 76
imp 6708 76
all 6709
imp 6710 76
imp 4025 6711
all 6712
imp 6713 76
imp 6671 6714
imp 6715 76
imp 6716 76
imp 207 6717
imp 6718 76
imp 6719 76
all 6720
imp 6721 76
imp 6722 76
all 6723
imp 6724 76
= 3131 395
imp 6726 76
all 6727
imp 6728 76
imp 6729 253
= 1068 676
imp 6731 76
all 6732
imp 6733 76
= 1073 278
imp 3175 1140
imp 6736 76
imp 6737 76
imp 6735 6738
imp 6739 76
imp 6740 76
all 6741
imp 6742 76
imp 6743 76
all 6744
imp 6745 76
imp 6746 76
all 6747
imp 6748 76
imp 6749 76
all 6750
imp 6751 76
imp 6734 6752
imp 6753 76
imp 6730 6754
imp 6755 76
imp 6756 1214
imp 6757 76
imp 6758 76
all 6759
imp 6760 76
imp 6761 76
all 6762
imp 6763 76
* 600 226
* 6765 1
+ 5 6766
= 17 6767
imp 6764 6768
imp 6725 6769
imp 6659 6770
imp 574 6771
all 6772
all 6773
all 6774
all 6775
s 788
* 6777 5
s 6778
= 209 6779
imp 6780 76
all 6781
imp 6782 76
* 1 6779
+ 6784 99
= 17 6785
imp 6786 76
all 6787
imp 6788 76
imp 6789 76
imp 6783 6790
imp 6791 76
= 7 635
imp 6793 76
all 6794
imp 6795 76
= 1275 2243
imp 6797 76
all 6798
imp 6799 76
= 605 1316
imp 6801 76
all 6802
imp 6803 76
= 612 4051
imp 6804 6805
+ 1316 1
= 6807 260
imp 6808 76
all 6809
imp 6810 76
imp 6811 620
imp 6812 76
imp 6806 6813
imp 6814 76
+ 1317 1
= 6816 260
imp 6817 76
all 6818
imp 6819 76
imp 6820 631
= 633 3694
v n36
s 6823
= 147 6824
imp 6825 76
all 6826
imp 6827 76
imp 6828 317
all 6829
all 6830
s 5521
* 6832 5
s 6833
= 322 6834
imp 6835 76
all 6836
imp 6837 76
* 1 6834
+ 6839 226
= 17 6840
imp 6841 76
all 6842
imp 6843 76
imp 6844 76
imp 6838 6845
imp 6846 76
imp 6847 76
imp 6831 6848
imp 6849 76
imp 6850 76
imp 277 6851
imp 6852 76
imp 6853 76
all 6854
imp 6855 76
imp 6856 76
all 6857
imp 6858 76
imp 6859 720
imp 6860 76
imp 6861 76
imp 6822 6862
imp 6863 76
imp 6864 76
all 6865
imp 6866 76
imp 6867 76
all 6868
imp 6869 76
imp 6870 76
all 6871
imp 6872 76
imp 6873 76
all 6874
imp 6875 76
imp 6804 6876
imp 6877 76
imp 6821 6878
imp 6879 76
* 897 3693
s 6881
= 7 6882
imp 6883 76
all 6884
imp 6885 76
* 1 6882
+ 6887 5
= 4053 6888
imp 6889 76
all 6890
imp 6891 76
imp 6892 76
imp 6886 6893
imp 6894 76
imp 6895 917
imp 6896 76
imp 6897 76
imp 1486 6898
imp 6899 76
imp 6900 76
imp 1436 6901
imp 6902 76
imp 6903 76
imp 6880 6904
imp 6905 76
imp 6906 76
imp 6815 6907
imp 6908 76
imp 6909 76
all 6910
imp 6911 76
imp 6912 76
all 6913
imp 6914 76
imp 6915 76
all 6916
imp 6917 76
imp 6918 76
all 6919
imp 6920 76
imp 6921 76
all 6922
imp 6923 76
imp 6800 6924
imp 6800 76
imp 6926 161
imp 6927 76
imp 6925 6928
imp 6929 76
imp 6930 538
imp 6931 76
imp 6932 76
imp 245 6933
imp 6934 76
imp 6935 76
all 6936
imp 6937 76
imp 6938 76
all 6939
imp 6940 76
imp 6796 6941
all 6942
imp 6943 76
imp 6792 6944
imp 6945 76
imp 6946 76
imp 207 6947
imp 6948 76
imp 6949 76
all 6950
imp 6951 76
imp 6952 76
all 6953
imp 6954 76
imp 6955 538
imp 6956 76
imp 6957 76
imp 245 6958
imp 6959 76
imp 6960 76
all 6961
imp 6962 76
imp 6963 76
all 6964
imp 6965 76
imp 1250 6966
all 6967
imp 6968 76
imp 1246 6969
imp 6970 76
imp 6971 76
imp 207 6972
imp 6973 76
imp 6974 76
all 6975
imp 6976 76
imp 6977 76
all 6978
imp 6979 76
imp 1486 5625
imp 6981 76
imp 6982 76
imp 1436 6983
imp 6984 76
imp 6985 76
imp 6880 6986
imp 6987 76
imp 6988 76
imp 6815 6989
imp 6990 76
imp 6991 76
all 6992
imp 6993 76
imp 6994 76
all 6995
imp 6996 76
imp 6997 76
all 6998
imp 6999 76
imp 7000 76
all 7001
imp 7002 76
imp 7003 76
all 7004
imp 7005 76
imp 6800 7006
imp 7007 6928
imp 7008 76
imp 7009 538
imp 7010 76
imp 7011 76
imp 245 7012
imp 7013 76
imp 7014 76
all 7015
imp 7016 76
imp 7017 76
all 7018
imp 7019 76
imp 6796 7020
all 7021
imp 7022 76
imp 6792 7023
imp 7024 76
imp 7025 76
imp 207 7026
imp 7027 76
imp 7028 76
all 7029
imp 7030 76
imp 7031 76
all 7032
imp 7033 76
imp 7034 538
imp 7035 76
imp 7036 76
imp 245 7037
imp 7038 76
imp 7039 76
all 7040
imp 7041 76
imp 7042 76
all 7043
imp 7044 76
imp 1250 7045
all 7046
imp 7047 76
imp 1598 7048
imp 7049 76
imp 7050 76
imp 207 7051
imp 7052 76
imp 7053 76
all 7054
imp 7055 76
imp 7056 76
all 7057
imp 7058 76
+ 788 1
= 7060 226
imp 7061 76
all 7062
imp 7063 76
imp 7064 253
= 255 787
imp 7066 76
all 7067
imp 7068 76
= 261 1599
= 147 1315
imp 7071 76
all 7072
imp 7073 76
imp 7074 317
all 7075
all 7076
* 638 5
s 7078
= 322 7079
imp 7080 76
all 7081
imp 7082 76
* 1 7079
+ 7084 226
= 17 7085
imp 7086 76
all 7087
imp 7088 76
imp 7089 76
imp 7083 7090
imp 7091 76
imp 7092 76
imp 7077 7093
imp 7094 76
imp 7095 76
imp 277 7096
imp 7097 76
imp 7098 76
all 7099
imp 7100 76
imp 7101 76
all 7102
imp 7103 76
imp 7104 432
imp 7105 76
imp 7106 76
imp 7070 7107
imp 7108 76
imp 7109 76
all 7110
imp 7111 76
imp 7112 76
all 7113
imp 7114 76
imp 7115 76
all 7116
imp 7117 76
imp 7118 76
all 7119
imp 7120 76
imp 7069 7121
imp 7122 76
imp 7065 7123
imp 7124 76
imp 7125 1785
imp 7126 76
imp 7127 76
all 7128
imp 7129 76
imp 7130 76
all 7131
imp 7132 76
imp 7133 538
imp 7134 76
imp 7135 76
imp 245 7136
imp 7137 76
imp 7138 76
all 7139
imp 7140 76
imp 7141 76
all 7142
imp 7143 76
imp 1250 7144
all 7145
imp 7146 76
imp 411 7147
imp 7148 76
imp 7149 76
imp 207 7150
imp 7151 76
imp 7152 76
all 7153
imp 7154 76
imp 7155 76
all 7156
imp 7157 76
* 1110 114
* 7159 1
+ 5 7160
= 17 7161
imp 7158 7162
imp 7059 7163
imp 6980 7164
all 7165
all 7166
all 7167
imp 6776 7168
all 7169
all 7170
imp 896 4556
imp 7172 76
imp 7173 76
imp 845 7174
imp 7175 76
imp 7176 76
imp 741 7177
imp 7178 76
imp 7179 76
imp 624 7180
imp 7181 76
imp 7182 76
all 7183
imp 7184 76
imp 7185 76
all 7186
imp 7187 76
imp 7188 76
all 7189
imp 7190 76
imp 7191 76
all 7192
imp 7193 76
imp 7194 76
all 7195
imp 7196 76
imp 604 7197
imp 7198 950
imp 7199 76
imp 7200 538
imp 7201 76
imp 7202 76
imp 245 7203
imp 7204 76
imp 7205 76
all 7206
imp 7207 76
imp 7208 76
all 7209
imp 7210 76
imp 596 7211
all 7212
imp 7213 76
imp 592 7214
imp 7215 76
imp 7216 76
imp 207 7217
imp 7218 76
imp 7219 76
all 7220
imp 7221 76
imp 7222 76
all 7223
imp 7224 76
imp 896 3801
imp 7226 76
imp 7227 76
imp 845 7228
imp 7229 76
imp 7230 76
imp 741 7231
imp 7232 76
imp 7233 76
imp 624 7234
imp 7235 76
imp 7236 76
all 7237
imp 7238 76
imp 7239 76
all 7240
imp 7241 76
imp 7242 76
all 7243
imp 7244 76
imp 7245 76
all 7246
imp 7247 76
imp 7248 76
all 7249
imp 7250 76
imp 604 7251
imp 7252 950
imp 7253 76
imp 7254 538
imp 7255 76
imp 7256 76
imp 245 7257
imp 7258 76
imp 7259 76
all 7260
imp 7261 76
imp 7262 76
all 7263
imp 7264 76
imp 596 7265
all 7266
imp 7267 76
imp 989 7268
imp 7269 76
imp 7270 76
imp 207 7271
imp 7272 76
imp 7273 76
all 7274
imp 7275 76
imp 7276 76
all 7277
imp 7278 76
imp 7279 1227
imp 7225 7280
imp 574 7281
all 7282
all 7283
all 7284
all 7285
* 897 4053
s 7287
= 7 7288
imp 7289 76
all 7290
imp 7291 76
* 1 7288
+ 7293 5
= 4451 7294
imp 7295 76
all 7296
imp 7297 76
imp 7298 76
imp 7292 7299
imp 7300 76
imp 7301 917
imp 7302 76
imp 7303 76
imp 1486 7304
imp 7305 76
imp 7306 76
imp 1436 7307
imp 7308 76
imp 7309 76
imp 1365 7310
imp 7311 76
imp 7312 76
imp 1295 7313
imp 7314 76
imp 7315 76
all 7316
imp 7317 76
imp 7318 76
all 7319
imp 7320 76
imp 7321 76
all 7322
imp 7323 76
imp 7324 76
all 7325
imp 7326 76
imp 7327 76
all 7328
imp 7329 76
imp 1279 7330
imp 7331 1534
imp 7332 76
imp 7333 538
imp 7334 76
imp 7335 76
imp 245 7336
imp 7337 76
imp 7338 76
all 7339
imp 7340 76
imp 7341 76
all 7342
imp 7343 76
imp 1272 7344
all 7345
imp 7346 76
imp 1266 7347
imp 7348 76
imp 7349 76
imp 207 7350
imp 7351 76
imp 7352 76
all 7353
imp 7354 76
imp 7355 76
all 7356
imp 7357 76
imp 7358 538
imp 7359 76
imp 7360 76
imp 245 7361
imp 7362 76
imp 7363 76
all 7364
imp 7365 76
imp 7366 76
all 7367
imp 7368 76
imp 1250 7369
all 7370
imp 7371 76
imp 1246 7372
imp 7373 76
imp 7374 76
imp 207 7375
imp 7376 76
imp 7377 76
all 7378
imp 7379 76
imp 7380 76
all 7381
imp 7382 76
imp 1486 6281
imp 7384 76
imp 7385 76
imp 1436 7386
imp 7387 76
imp 7388 76
imp 1365 7389
imp 7390 76
imp 7391 76
imp 1295 7392
imp 7393 76
imp 7394 76
all 7395
imp 7396 76
imp 7397 76
all 7398
imp 7399 76
imp 7400 76
all 7401
imp 7402 76
imp 7403 76
all 7404
imp 7405 76
imp 7406 76
all 7407
imp 7408 76
imp 1279 7409
imp 7410 1534
imp 7411 76
imp 7412 538
imp 7413 76
imp 7414 76
imp 245 7415
imp 7416 76
imp 7417 76
all 7418
imp 7419 76
imp 7420 76
all 7421
imp 7422 76
imp 1272 7423
all 7424
imp 7425 76
imp 1266 7426
imp 7427 76
imp 7428 76
imp 207 7429
imp 7430 76
imp 7431 76
all 7432
imp 7433 76
imp 7434 76
all 7435
imp 7436 76
imp 7437 538
imp 7438 76
imp 7439 76
imp 245 7440
imp 7441 76
imp 7442 76
all 7443
imp 7444 76
imp 7445 76
all 7446
imp 7447 76
imp 1250 7448
all 7449
imp 7450 76
imp 1598 7451
imp 7452 76
imp 7453 76
imp 207 7454
imp 7455 76
imp 7456 76
all 7457
imp 7458 76
imp 7459 76
all 7460
imp 7461 76
imp 7462 1823
imp 7383 7463
all 7464
all 7465
all 7466
imp 7286 7467
all 7468
all 7469
all 7470
imp 896 5625
imp 7472 76
imp 7473 76
imp 845 7474
imp 7475 76
imp 7476 76
imp 741 7477
imp 7478 76
imp 7479 76
imp 624 7480
imp 7481 76
imp 7482 76
all 7483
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
imp 604 7497
imp 7498 950
imp 7499 76
imp 7500 538
imp 7501 76
imp 7502 76
imp 245 7503
imp 7504 76
imp 7505 76
all 7506
imp 7507 76
imp 7508 76
all 7509
imp 7510 76
imp 596 7511
all 7512
imp 7513 76
imp 592 7514
imp 7515 76
imp 7516 76
imp 207 7517
imp 7518 76
imp 7519 76
all 7520
imp 7521 76
imp 7522 76
all 7523
imp 7524 76
= 1315 997
imp 7526 76
all 7527
imp 7528 76
imp 7529 76
imp 995 7530
imp 7531 76
imp 7532 917
imp 7533 76
imp 7534 76
imp 896 7535
imp 7536 76
imp 7537 76
imp 845 7538
imp 7539 76
imp 7540 76
imp 741 7541
imp 7542 76
imp 7543 76
imp 624 7544
imp 7545 76
imp 7546 76
all 7547
imp 7548 76
imp 7549 76
all 7550
imp 7551 76
imp 7552 76
all 7553
imp 7554 76
imp 7555 76
all 7556
imp 7557 76
imp 7558 76
all 7559
imp 7560 76
imp 604 7561
imp 7562 950
imp 7563 76
imp 7564 538
imp 7565 76
imp 7566 76
imp 245 7567
imp 7568 76
imp 7569 76
all 7570
imp 7571 76
imp 7572 76
all 7573
imp 7574 76
imp 596 7575
all 7576
imp 7577 76
imp 989 7578
imp 7579 76
imp 7580 76
imp 207 7581
imp 7582 76
imp 7583 76
all 7584
imp 7585 76
imp 7586 76
all 7587
imp 7588 76
imp 7589 1227
imp 7525 7590
imp 574 7591
all 7592
all 7593
all 7594
all 7595
* 897 4451
s 7597
= 7 7598
imp 7599 76
all 7600
imp 7601 76
* 1 7598
+ 7603 5
= 5520 7604
imp 7605 76
all 7606
imp 7607 76
imp 7608 76
imp 7602 7609
imp 7610 76
imp 7611 917
imp 7612 76
imp 7613 76
imp 1486 7614
imp 7615 76
imp 7616 76
imp 1436 7617
imp 7618 76
imp 7619 76
imp 1365 7620
imp 7621 76
imp 7622 76
imp 1295 7623
imp 7624 76
imp 7625 76
all 7626
imp 7627 76
imp 7628 76
all 7629
imp 7630 76
imp 7631 76
all 7632
imp 7633 76
imp 7634 76
all 7635
imp 7636 76
imp 7637 76
all 7638
imp 7639 76
imp 1279 7640
imp 7641 1534
imp 7642 76
imp 7643 538
imp 7644 76
imp 7645 76
imp 245 7646
imp 7647 76
imp 7648 76
all 7649
imp 7650 76
imp 7651 76
all 7652
imp 7653 76
imp 1272 7654
all 7655
imp 7656 76
imp 1266 7657
imp 7658 76
imp 7659 76
imp 207 7660
imp 7661 76
imp 7662 76
all 7663
imp 7664 76
imp 7665 76
all 7666
imp 7667 76
imp 7668 538
imp 7669 76
imp 7670 76
imp 245 7671
imp 7672 76
imp 7673 76
all 7674
imp 7675 76
imp 7676 76
all 7677
imp 7678 76
imp 1250 7679
all 7680
imp 7681 76
imp 1246 7682
imp 7683 76
imp 7684 76
imp 207 7685
imp 7686 76
imp 7687 76
all 7688
imp 7689 76
imp 7690 76
all 7691
imp 7692 76
= 4053 1607
imp 7694 76
all 7695
imp 7696 76
imp 7697 76
imp 1605 7698
imp 7699 76
imp 7700 917
imp 7701 76
imp 7702 76
imp 1486 7703
imp 7704 76
imp 7705 76
imp 1436 7706
imp 7707 76
imp 7708 76
imp 1365 7709
imp 7710 76
imp 7711 76
imp 1295 7712
imp 7713 76
imp 7714 76
all 7715
imp 7716 76
imp 7717 76
all 7718
imp 7719 76
imp 7720 76
all 7721
imp 7722 76
imp 7723 76
all 7724
imp 7725 76
imp 7726 76
all 7727
imp 7728 76
imp 1279 7729
imp 7730 1534
imp 7731 76
imp 7732 538
imp 7733 76
imp 7734 76
imp 245 7735
imp 7736 76
imp 7737 76
all 7738
imp 7739 76
imp 7740 76
all 7741
imp 7742 76
imp 1272 7743
all 7744
imp 7745 76
imp 1266 7746
imp 7747 76
imp 7748 76
imp 207 7749
imp 7750 76
imp 7751 76
all 7752
imp 7753 76
imp 7754 76
all 7755
imp 7756 76
imp 7757 538
imp 7758 76
imp 7759 76
imp 245 7760
imp 7761 76
imp 7762 76
all 7763
imp 7764 76
imp 7765 76
all 7766
imp 7767 76
imp 1250 7768
all 7769
imp 7770 76
imp 1598 7771
imp 7772 76
imp 7773 76
imp 207 7774
imp 7775 76
imp 7776 76
all 7777
imp 7778 76
imp 7779 76
all 7780
imp 7781 76
imp 7782 1823
imp 7693 7783
all 7784
all 7785
all 7786
imp 7596 7787
all 7788
all 7789
all 7790
all 7791
imp 896 6281
imp 7793 76
imp 7794 76
imp 845 7795
imp 7796 76
imp 7797 76
imp 741 7798
imp 7799 76
imp 7800 76
imp 624 7801
imp 7802 76
imp 7803 76
all 7804
imp 7805 76
imp 7806 76
all 7807
imp 7808 76
imp 7809 76
all 7810
imp 7811 76
imp 7812 76
all 7813
imp 7814 76
imp 7815 76
all 7816
imp 7817 76
imp 604 7818
imp 7819 950
imp 7820 76
imp 7821 538
imp 7822 76
imp 7823 76
imp 245 7824
imp 7825 76
imp 7826 76
all 7827
imp 7828 76
imp 7829 76
all 7830
imp 7831 76
imp 596 7832
all 7833
imp 7834 76
imp 592 7835
imp 7836 76
imp 7837 76
imp 207 7838
imp 7839 76
imp 7840 76
all 7841
imp 7842 76
imp 7843 76
all 7844
imp 7845 76
imp 7846 1228
imp 574 7847
all 7848
all 7849
all 7850
all 7851
* 897 5520
s 7853
= 7 7854
imp 7855 76
all 7856
imp 7857 76
* 1 7854
+ 7859 5
= 6176 7860
imp 7861 76
all 7862
imp 7863 76
imp 7864 76
imp 7858 7865
imp 7866 76
imp 7867 917
imp 7868 76
imp 7869 76
imp 1486 7870
imp 7871 76
imp 7872 76
imp 1436 7873
imp 7874 76
imp 7875 76
imp 1365 7876
imp 7877 76
imp 7878 76
imp 1295 7879
imp 7880 76
imp 7881 76
all 7882
imp 7883 76
imp 7884 76
all 7885
imp 7886 76
imp 7887 76
all 7888
imp 7889 76
imp 7890 76
all 7891
imp 7892 76
imp 7893 76
all 7894
imp 7895 76
imp 1279 7896
imp 7897 1534
imp 7898 76
imp 7899 538
imp 7900 76
imp 7901 76
imp 245 7902
imp 7903 76
imp 7904 76
all 7905
imp 7906 76
imp 7907 76
all 7908
imp 7909 76
imp 1272 7910
all 7911
imp 7912 76
imp 1266 7913
imp 7914 76
imp 7915 76
imp 207 7916
imp 7917 76
imp 7918 76
all 7919
imp 7920 76
imp 7921 76
all 7922
imp 7923 76
imp 7924 538
imp 7925 76
imp 7926 76
imp 245 7927
imp 7928 76
imp 7929 76
all 7930
imp 7931 76
imp 7932 76
all 7933
imp 7934 76
imp 1250 7935
all 7936
imp 7937 76
imp 1246 7938
imp 7939 76
imp 7940 76
imp 207 7941
imp 7942 76
imp 7943 76
all 7944
imp 7945 76
imp 7946 76
all 7947
imp 7948 76
imp 7949 1824
all 7950
all 7951
all 7952
imp 7852 7953
all 7954
all 7955
all 7956
all 7957
all 7958
= 4053 905
imp 7960 76
all 7961
imp 7962 76
imp 7963 76
imp 903 7964
imp 7965 76
imp 7966 917
imp 7967 76
imp 7968 76
imp 896 7969
imp 7970 76
imp 7971 76
imp 845 7972
imp 7973 76
imp 7974 76
imp 741 7975
imp 7976 76
imp 7977 76
imp 624 7978
imp 7979 76
imp 7980 76
all 7981
imp 7982 76
imp 7983 76
all 7984
imp 7985 76
imp 7986 76
all 7987
imp 7988 76
imp 7989 76
all 7990
imp 7991 76
imp 7992 76
all 7993
imp 7994 76
imp 604 7995
imp 7996 950
imp 7997 76
imp 7998 538
imp 7999 76
imp 8000 76
imp 245 8001
imp 8002 76
imp 8003 76
all 8004
imp 8005 76
imp 8006 76
all 8007
imp 8008 76
imp 596 8009
all 8010
imp 8011 76
imp 592 8012
imp 8013 76
imp 8014 76
imp 207 8015
imp 8016 76
imp 8017 76
all 8018
imp 8019 76
imp 8020 76
all 8021
imp 8022 76
imp 8023 1228
imp 574 8024
all 8025
all 8026
all 8027
all 8028
= 6823 1494
imp 8030 76
all 8031
imp 8032 76
imp 8033 76
imp 1492 8034
imp 8035 76
imp 8036 917
imp 8037 76
imp 8038 76
imp 1486 8039
imp 8040 76
imp 8041 76
imp 1436 8042
imp 8043 76
imp 8044 76
imp 1365 8045
imp 8046 76
imp 8047 76
imp 1295 8048
imp 8049 76
imp 8050 76
all 8051
imp 8052 76
imp 8053 76
all 8054
imp 8055 76
imp 8056 76
all 8057
imp 8058 76
imp 8059 76
all 8060
imp 8061 76
imp 8062 76
all 8063
imp 8064 76
imp 1279 8065
imp 8066 1534
imp 8067 76
imp 8068 538
imp 8069 76
imp 8070 76
imp 245 8071
imp 8072 76
imp 8073 76
all 8074
imp 8075 76
imp 8076 76
all 8077
imp 8078 76
imp 1272 8079
all 8080
imp 8081 76
imp 1266 8082
imp 8083 76
imp 8084 76
imp 207 8085
imp 8086 76
imp 8087 76
all 8088
imp 8089 76
imp 8090 76
all 8091
imp 8092 76
imp 8093 538
imp 8094 76
imp 8095 76
imp 245 8096
imp 8097 76
imp 8098 76
all 8099
imp 8100 76
imp 8101 76
all 8102
imp 8103 76
imp 1250 8104
all 8105
imp 8106 76
imp 1246 8107
imp 8108 76
imp 8109 76
imp 207 8110
imp 8111 76
imp 8112 76
all 8113
imp 8114 76
imp 8115 76
all 8116
imp 8117 76
imp 8118 1824
all 8119
all 8120
all 8121
imp 8029 8122
all 8123
all 8124
all 8125
all 8126
all 8127
all 8128
mp 1837 3234 3234
spec 1836 575 8130
spec 8129 454 8131
spec 7959 260 8132
spec 7792 478 8133
spec 7471 395 8134
spec 7171 226 8135
spec 6586 114 8136
spec 5908 396 8137
= 100 684
imp 8139 76
all 8140
imp 8141 76
* 321 646
s 8143
= 147 8144
imp 8145 76
all 8146
imp 8147 76
* 1 8144
+ 8149 17
= 1303 8150
imp 8151 76
all 8152
imp 8153 76
imp 8154 76
imp 8148 8155
imp 8156 76
imp 8157 1923
imp 8158 76
imp 8159 76
all 8160
imp 8161 76
imp 8162 76
all 8163
imp 8164 76
imp 8165 538
imp 8166 76
imp 8167 76
imp 245 8168
imp 8169 76
imp 8170 76
all 8171
imp 8172 76
imp 8173 76
all 8174
imp 8175 76
imp 1865 8176
all 8177
imp 8178 76
imp 1861 8179
imp 8180 76
imp 8181 76
imp 207 8182
imp 8183 76
imp 8184 76
all 8185
imp 8186 76
imp 8187 76
all 8188
imp 8189 76
* 321 779
s 8191
= 147 8192
imp 8193 76
all 8194
imp 8195 76
* 1 8192
+ 8197 17
= 1599 8198
imp 8199 76
all 8200
imp 8201 76
imp 8202 76
imp 8196 8203
imp 8204 76
imp 8205 1923
imp 8206 76
imp 8207 76
all 8208
imp 8209 76
imp 8210 76
all 8211
imp 8212 76
imp 8213 538
imp 8214 76
imp 8215 76
imp 245 8216
imp 8217 76
imp 8218 76
all 8219
imp 8220 76
imp 8221 76
all 8222
imp 8223 76
imp 1865 8224
all 8225
imp 8226 76
imp 1968 8227
imp 8228 76
imp 8229 76
imp 207 8230
imp 8231 76
imp 8232 76
all 8233
imp 8234 76
imp 8235 76
all 8236
imp 8237 76
* 17 246
+ 1 8239
= 5 8240
imp 8238 8241
imp 8190 8242
imp 8142 8243
all 8244
all 8245
all 8246
= 322 1110
imp 8248 76
all 8249
imp 8250 76
= 100 1268
imp 8252 76
all 8253
imp 8254 76
* 321 1303
s 8256
= 147 8257
imp 8258 76
all 8259
imp 8260 76
* 1 8257
+ 8262 17
= 637 8263
imp 8264 76
all 8265
imp 8266 76
imp 8267 76
imp 8261 8268
imp 8269 76
imp 8270 1923
imp 8271 76
imp 8272 76
all 8273
imp 8274 76
imp 8275 76
all 8276
imp 8277 76
imp 8278 538
imp 8279 76
imp 8280 76
imp 245 8281
imp 8282 76
imp 8283 76
all 8284
imp 8285 76
imp 8286 76
all 8287
imp 8288 76
imp 1865 8289
all 8290
imp 8291 76
imp 1861 8292
imp 8293 76
imp 8294 76
imp 207 8295
imp 8296 76
imp 8297 76
all 8298
imp 8299 76
imp 8300 76
all 8301
imp 8302 76
* 321 1599
s 8304
= 147 8305
imp 8306 76
all 8307
imp 8308 76
* 1 8305
+ 8310 17
= 646 8311
imp 8312 76
all 8313
imp 8314 76
imp 8315 76
imp 8309 8316
imp 8317 76
imp 8318 1923
imp 8319 76
imp 8320 76
all 8321
imp 8322 76
imp 8323 76
all 8324
imp 8325 76
imp 8326 538
imp 8327 76
imp 8328 76
imp 245 8329
imp 8330 76
imp 8331 76
all 8332
imp 8333 76
imp 8334 76
all 8335
imp 8336 76
imp 1865 8337
all 8338
imp 8339 76
imp 1968 8340
imp 8341 76
imp 8342 76
imp 207 8343
imp 8344 76
imp 8345 76
all 8346
imp 8347 76
imp 8348 76
all 8349
imp 8350 76
* 17 1109
+ 1 8352
= 5 8353
imp 8351 8354
imp 8303 8355
imp 8255 8356
all 8357
all 8358
all 8359
= 1697 478
imp 8361 76
all 8362
imp 8363 76
imp 8364 253
= 2033 262
imp 8366 76
all 8367
imp 8368 76
= 2038 323
imp 1731 2103
imp 8371 76
imp 8372 76
imp 8370 8373
imp 8374 76
imp 8375 76
all 8376
imp 8377 76
imp 8378 76
all 8379
imp 8380 76
imp 8381 76
all 8382
imp 8383 76
imp 8384 76
all 8385
imp 8386 76
imp 8369 8387
imp 8388 76
imp 8365 8389
imp 8390 76
imp 2128 1768
all 8392
all 8393
imp 8394 2163
imp 8395 76
imp 8396 76
imp 277 8397
imp 8398 76
imp 8399 76
all 8400
imp 8401 76
imp 8402 76
all 8403
imp 8404 76
imp 8405 508
imp 8406 76
imp 8407 76
imp 8391 8408
imp 8409 76
imp 8410 76
all 8411
imp 8412 76
imp 8413 76
all 8414
imp 8415 76
= 3267 1253
imp 8417 76
all 8418
imp 8419 76
+ 1258 395
= 17 8421
imp 8422 76
all 8423
imp 8424 76
imp 8425 76
imp 8420 8426
imp 8427 76
= 2208 324
imp 8429 76
all 8430
imp 8431 76
imp 282 1456
all 8433
all 8434
imp 8435 2394
imp 8436 76
imp 8437 76
imp 277 8438
imp 8439 76
imp 8440 76
all 8441
imp 8442 76
imp 8443 76
all 8444
imp 8445 76
imp 8446 1504
imp 8447 76
imp 8448 76
imp 2362 8449
imp 8450 76
imp 8451 76
imp 1365 8452
imp 8453 76
imp 8454 76
imp 1295 8455
imp 8456 76
imp 8457 76
all 8458
imp 8459 76
imp 8460 76
all 8461
imp 8462 76
imp 8463 76
all 8464
imp 8465 76
imp 8466 76
all 8467
imp 8468 76
imp 8469 76
all 8470
imp 8471 76
imp 8432 8472
imp 8432 76
imp 8474 161
imp 8475 76
imp 8473 8476
imp 8477 76
imp 8478 538
imp 8479 76
imp 8480 76
imp 245 8481
imp 8482 76
imp 8483 76
all 8484
imp 8485 76
imp 8486 76
all 8487
imp 8488 76
imp 1272 8489
all 8490
imp 8491 76
imp 8428 8492
imp 8493 76
imp 8494 76
imp 207 8495
imp 8496 76
imp 8497 76
all 8498
imp 8499 76
imp 8500 76
all 8501
imp 8502 76
imp 8446 1617
imp 8504 76
imp 8505 76
imp 2362 8506
imp 8507 76
imp 8508 76
imp 1365 8509
imp 8510 76
imp 8511 76
imp 1295 8512
imp 8513 76
imp 8514 76
all 8515
imp 8516 76
imp 8517 76
all 8518
imp 8519 76
imp 8520 76
all 8521
imp 8522 76
imp 8523 76
all 8524
imp 8525 76
imp 8526 76
all 8527
imp 8528 76
imp 8432 8529
imp 8530 8476
imp 8531 76
imp 8532 538
imp 8533 76
imp 8534 76
imp 245 8535
imp 8536 76
imp 8537 76
all 8538
imp 8539 76
imp 8540 76
all 8541
imp 8542 76
imp 1272 8543
all 8544
imp 8545 76
imp 5264 8546
imp 8547 76
imp 8548 76
imp 207 8549
imp 8550 76
imp 8551 76
all 8552
imp 8553 76
imp 8554 76
all 8555
imp 8556 76
+ 17 5463
= 99 8558
imp 8557 8559
imp 8503 8560
imp 8416 8561
imp 8360 8562
imp 8251 8563
= 3267 600
imp 8565 76
all 8566
imp 8567 76
= 100 869
imp 8569 76
all 8570
imp 8571 76
* 321 637
s 8573
= 147 8574
imp 8575 76
all 8576
imp 8577 76
* 1 8574
+ 8579 17
= 3789 8580
imp 8581 76
all 8582
imp 8583 76
imp 8584 76
imp 8578 8585
imp 8586 76
imp 8587 1923
imp 8588 76
imp 8589 76
all 8590
imp 8591 76
imp 8592 76
all 8593
imp 8594 76
imp 8595 538
imp 8596 76
imp 8597 76
imp 245 8598
imp 8599 76
imp 8600 76
all 8601
imp 8602 76
imp 8603 76
all 8604
imp 8605 76
imp 1865 8606
all 8607
imp 8608 76
imp 1861 8609
imp 8610 76
imp 8611 76
imp 207 8612
imp 8613 76
imp 8614 76
all 8615
imp 8616 76
imp 8617 76
all 8618
imp 8619 76
imp 1968 8179
imp 8621 76
imp 8622 76
imp 207 8623
imp 8624 76
imp 8625 76
all 8626
imp 8627 76
imp 8628 76
all 8629
imp 8630 76
* 17 352
+ 1 8632
= 5 8633
imp 8631 8634
imp 8620 8635
imp 8572 8636
all 8637
all 8638
all 8639
= 3006 260
imp 8641 76
all 8642
imp 8643 76
imp 8644 253
= 605 1267
imp 8646 76
all 8647
imp 8648 76
= 633 606
imp 711 429
imp 8651 76
imp 8652 76
imp 3040 8653
imp 8654 76
imp 8655 76
imp 8650 8656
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
imp 8649 8670
imp 8671 76
imp 8645 8672
imp 8673 76
imp 3306 3077
all 8675
all 8676
imp 8677 3365
imp 8678 76
imp 8679 76
imp 277 8680
imp 8681 76
imp 8682 76
all 8683
imp 8684 76
imp 8685 76
all 8686
imp 8687 76
imp 8688 508
imp 8689 76
imp 8690 76
imp 8674 8691
imp 8692 76
imp 8693 76
all 8694
imp 8695 76
imp 8696 76
all 8697
imp 8698 76
= 3985 3649
imp 8700 76
all 8701
imp 8702 76
+ 3654 478
= 17 8704
imp 8705 76
all 8706
imp 8707 76
imp 8708 76
imp 8703 8709
imp 8710 76
+ 99 246
s 8712
+ 8713 1
= 8714 607
imp 8715 76
all 8716
imp 8717 76
= 322 676
imp 8719 76
all 8720
imp 8721 76
imp 8722 746
+ 676 1
= 8724 226
imp 8725 76
all 8726
imp 8727 76
+ 278 99
= 8729 260
= 360 3150
imp 8731 76
all 8732
imp 8733 76
+ 3155 114
= 17 8735
imp 8736 76
all 8737
imp 8738 76
imp 8739 76
imp 8734 8740
imp 8741 76
imp 8742 76
imp 3148 8743
imp 8744 76
imp 8745 76
imp 277 8746
imp 8747 76
imp 8748 76
all 8749
imp 8750 76
imp 8751 76
all 8752
imp 8753 76
imp 8754 821
imp 8755 76
imp 8756 76
imp 778 8757
imp 8758 76
imp 8759 76
imp 8730 8760
imp 8761 76
imp 8762 76
all 8763
imp 8764 76
imp 8765 76
all 8766
imp 8767 76
imp 8768 76
all 8769
imp 8770 76
imp 8771 76
all 8772
imp 8773 76
imp 8728 8774
imp 8775 76
imp 8723 8776
imp 8777 76
= 147 787
imp 8779 76
all 8780
imp 8781 76
imp 8782 3768
all 8783
all 8784
* 607 5
s 8786
= 360 8787
imp 8788 76
all 8789
imp 8790 76
* 1 8787
+ 8792 114
= 17 8793
imp 8794 76
all 8795
imp 8796 76
imp 8797 76
imp 8791 8798
imp 8799 76
imp 8800 76
imp 8785 8801
imp 8802 76
imp 8803 76
imp 277 8804
imp 8805 76
imp 8806 76
all 8807
imp 8808 76
imp 8809 76
all 8810
imp 8811 76
imp 8812 3801
imp 8813 76
imp 8814 76
imp 8778 8815
imp 8816 76
imp 8817 76
imp 3752 8818
imp 8819 76
imp 8820 76
imp 3685 8821
imp 8822 76
imp 8823 76
all 8824
imp 8825 76
imp 8826 76
all 8827
imp 8828 76
imp 8829 76
all 8830
imp 8831 76
imp 8832 76
all 8833
imp 8834 76
imp 8835 76
all 8836
imp 8837 76
imp 8718 8838
imp 8718 76
imp 8840 161
imp 8841 76
imp 8839 8842
imp 8843 76
imp 8844 538
imp 8845 76
imp 8846 76
imp 245 8847
imp 8848 76
imp 8849 76
all 8850
imp 8851 76
imp 8852 76
all 8853
imp 8854 76
imp 3666 8855
all 8856
imp 8857 76
imp 8711 8858
imp 8859 76
imp 8860 76
imp 207 8861
imp 8862 76
imp 8863 76
all 8864
imp 8865 76
imp 8866 76
all 8867
imp 8868 76
imp 8812 3901
imp 8870 76
imp 8871 76
imp 8778 8872
imp 8873 76
imp 8874 76
imp 3752 8875
imp 8876 76
imp 8877 76
imp 3685 8878
imp 8879 76
imp 8880 76
all 8881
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
imp 8718 8895
imp 8896 8842
imp 8897 76
imp 8898 538
imp 8899 76
imp 8900 76
imp 245 8901
imp 8902 76
imp 8903 76
all 8904
imp 8905 76
imp 8906 76
all 8907
imp 8908 76
imp 3666 8909
all 8910
imp 8911 76
imp 6007 8912
imp 8913 76
imp 8914 76
imp 207 8915
imp 8916 76
imp 8917 76
all 8918
imp 8919 76
imp 8920 76
all 8921
imp 8922 76
* 1110 575
* 8924 1
+ 5 8925
= 114 8926
imp 8923 8927
imp 8869 8928
imp 8699 8929
imp 8640 8930
imp 8568 8931
all 8932
= 3985 684
imp 8934 76
all 8935
imp 8936 76
= 100 324
imp 8938 76
all 8939
imp 8940 76
* 321 3789
s 8942
= 147 8943
imp 8944 76
all 8945
imp 8946 76
* 1 8943
+ 8948 17
= 1315 8949
imp 8950 76
all 8951
imp 8952 76
imp 8953 76
imp 8947 8954
imp 8955 76
imp 8956 1923
imp 8957 76
imp 8958 76
all 8959
imp 8960 76
imp 8961 76
all 8962
imp 8963 76
imp 8964 538
imp 8965 76
imp 8966 76
imp 245 8967
imp 8968 76
imp 8969 76
all 8970
imp 8971 76
imp 8972 76
all 8973
imp 8974 76
imp 1865 8975
all 8976
imp 8977 76
imp 1861 8978
imp 8979 76
imp 8980 76
imp 207 8981
imp 8982 76
imp 8983 76
all 8984
imp 8985 76
imp 8986 76
all 8987
imp 8988 76
imp 1968 8292
imp 8990 76
imp 8991 76
imp 207 8992
imp 8993 76
imp 8994 76
all 8995
imp 8996 76
imp 8997 76
all 8998
imp 8999 76
* 17 262
+ 1 9001
= 5 9002
imp 9000 9003
imp 8989 9004
imp 8941 9005
all 9006
all 9007
all 9008
= 3131 454
imp 9010 76
all 9011
imp 9012 76
imp 9013 253
+ 454 1
= 9015 676
imp 9016 76
all 9017
imp 9018 76
+ 1109 99
= 9020 278
imp 2042 1475
imp 9022 76
imp 9023 76
imp 277 9024
imp 9025 76
imp 9026 76
all 9027
imp 9028 76
imp 9029 76
all 9030
imp 9031 76
imp 9032 429
imp 9033 76
imp 9034 76
imp 3175 9035
imp 9036 76
imp 9037 76
imp 9021 9038
imp 9039 76
imp 9040 76
all 9041
imp 9042 76
imp 9043 76
all 9044
imp 9045 76
imp 9046 76
all 9047
imp 9048 76
imp 9049 76
all 9050
imp 9051 76
imp 9019 9052
imp 9053 76
imp 9014 9054
imp 9055 76
imp 356 3527
all 9057
all 9058
imp 9059 3421
imp 9060 76
imp 9061 76
imp 277 9062
imp 9063 76
imp 9064 76
all 9065
imp 9066 76
imp 9067 76
all 9068
imp 9069 76
imp 9070 508
imp 9071 76
imp 9072 76
imp 9056 9073
imp 9074 76
imp 9075 76
all 9076
imp 9077 76
imp 9078 76
all 9079
imp 9080 76
+ 99 1109
s 9082
+ 9083 1
= 9084 1385
imp 9085 76
all 9086
imp 9087 76
= 322 323
imp 9089 76
all 9090
imp 9091 76
imp 9092 746
+ 323 1
= 9094 226
imp 9095 76
all 9096
imp 9097 76
+ 787 99
= 9099 260
= 360 4760
imp 9101 76
all 9102
imp 9103 76
+ 4765 114
= 17 9105
imp 9106 76
all 9107
imp 9108 76
imp 9109 76
imp 9104 9110
imp 9111 76
imp 9112 76
imp 4758 9113
imp 9114 76
imp 9115 76
imp 277 9116
imp 9117 76
imp 9118 76
all 9119
imp 9120 76
imp 9121 76
all 9122
imp 9123 76
imp 9124 821
imp 9125 76
imp 9126 76
imp 778 9127
imp 9128 76
imp 9129 76
imp 9100 9130
imp 9131 76
imp 9132 76
all 9133
imp 9134 76
imp 9135 76
all 9136
imp 9137 76
imp 9138 76
all 9139
imp 9140 76
imp 9141 76
all 9142
imp 9143 76
imp 9098 9144
imp 9145 76
imp 9093 9146
imp 9147 76
imp 1381 4126
all 9149
all 9150
imp 9151 1401
imp 9152 76
imp 9153 76
imp 277 9154
imp 9155 76
imp 9156 76
all 9157
imp 9158 76
imp 9159 76
all 9160
imp 9161 76
imp 9162 4158
imp 9163 76
imp 9164 76
imp 9148 9165
imp 9166 76
imp 9167 76
imp 4110 9168
imp 9169 76
imp 9170 76
imp 4044 9171
imp 9172 76
imp 9173 76
all 9174
imp 9175 76
imp 9176 76
all 9177
imp 9178 76
imp 9179 76
all 9180
imp 9181 76
imp 9182 76
all 9183
imp 9184 76
imp 9185 76
all 9186
imp 9187 76
imp 9088 9188
imp 9088 76
imp 9190 161
imp 9191 76
imp 9189 9192
imp 9193 76
imp 9194 538
imp 9195 76
imp 9196 76
imp 245 9197
imp 9198 76
imp 9199 76
all 9200
imp 9201 76
imp 9202 76
all 9203
imp 9204 76
imp 4025 9205
all 9206
imp 9207 76
imp 6598 9208
imp 9209 76
imp 9210 76
imp 207 9211
imp 9212 76
imp 9213 76
all 9214
imp 9215 76
imp 9216 76
all 9217
imp 9218 76
imp 9162 1504
imp 9220 76
imp 9221 76
imp 9148 9222
imp 9223 76
imp 9224 76
imp 4110 9225
imp 9226 76
imp 9227 76
imp 4044 9228
imp 9229 76
imp 9230 76
all 9231
imp 9232 76
imp 9233 76
all 9234
imp 9235 76
imp 9236 76
all 9237
imp 9238 76
imp 9239 76
all 9240
imp 9241 76
imp 9242 76
all 9243
imp 9244 76
imp 9088 9245
imp 9246 9192
imp 9247 76
imp 9248 538
imp 9249 76
imp 9250 76
imp 245 9251
imp 9252 76
imp 9253 76
all 9254
imp 9255 76
imp 9256 76
all 9257
imp 9258 76
imp 4025 9259
all 9260
imp 9261 76
imp 6671 9262
imp 9263 76
imp 9264 76
imp 207 9265
imp 9266 76
imp 9267 76
all 9268
imp 9269 76
imp 9270 76
all 9271
imp 9272 76
* 600 246
* 9274 1
+ 5 9275
= 17 9276
imp 9273 9277
imp 9219 9278
imp 9081 9279
imp 9009 9280
imp 8937 9281
all 9282
all 9283
+ 897 1
= 9285 1268
imp 9286 76
all 9287
imp 9288 76
= 100 607
imp 9290 76
all 9291
imp 9292 76
* 321 1315
s 9294
= 147 9295
imp 9296 76
all 9297
imp 9298 76
* 1 9295
+ 9300 17
= 3702 9301
imp 9302 76
all 9303
imp 9304 76
imp 9305 76
imp 9299 9306
imp 9307 76
imp 9308 1923
imp 9309 76
imp 9310 76
all 9311
imp 9312 76
imp 9313 76
all 9314
imp 9315 76
imp 9316 538
imp 9317 76
imp 9318 76
imp 245 9319
imp 9320 76
imp 9321 76
all 9322
imp 9323 76
imp 9324 76
all 9325
imp 9326 76
imp 1865 9327
all 9328
imp 9329 76
imp 1861 9330
imp 9331 76
imp 9332 76
imp 207 9333
imp 9334 76
imp 9335 76
all 9336
imp 9337 76
imp 9338 76
all 9339
imp 9340 76
imp 1968 8609
imp 9342 76
imp 9343 76
imp 207 9344
imp 9345 76
imp 9346 76
all 9347
imp 9348 76
imp 9349 76
all 9350
imp 9351 76
imp 9352 2019
imp 9341 9353
imp 9293 9354
all 9355
all 9356
all 9357
= 2219 575
imp 9359 76
all 9360
imp 9361 76
imp 9362 253
+ 575 1
= 9364 323
imp 9365 76
all 9366
imp 9367 76
+ 352 99
= 9369 787
imp 1077 885
imp 9371 76
imp 9372 76
imp 277 9373
imp 9374 76
imp 9375 76
all 9376
imp 9377 76
imp 9378 76
all 9379
imp 9380 76
imp 9381 429
imp 9382 76
imp 9383 76
imp 4785 9384
imp 9385 76
imp 9386 76
imp 9370 9387
imp 9388 76
imp 9389 76
all 9390
imp 9391 76
imp 9392 76
all 9393
imp 9394 76
imp 9395 76
all 9396
imp 9397 76
imp 9398 76
all 9399
imp 9400 76
imp 9368 9401
imp 9402 76
imp 9363 9403
imp 9404 76
imp 1105 2378
all 9406
all 9407
= 209 1112
imp 9409 76
all 9410
imp 9411 76
+ 1117 99
= 17 9413
imp 9414 76
all 9415
imp 9416 76
imp 9417 76
imp 9412 9418
imp 9419 76
imp 9420 76
imp 9408 9421
imp 9422 76
imp 9423 76
imp 277 9424
imp 9425 76
imp 9426 76
all 9427
imp 9428 76
imp 9429 76
all 9430
imp 9431 76
imp 9432 508
imp 9433 76
imp 9434 76
imp 9405 9435
imp 9436 76
imp 9437 76
all 9438
imp 9439 76
imp 9440 76
all 9441
imp 9442 76
= 322 4406
imp 9444 76
all 9445
imp 9446 76
+ 4411 226
= 17 9448
imp 9449 76
all 9450
imp 9451 76
imp 9452 76
imp 9447 9453
imp 9454 76
+ 99 352
s 9456
+ 9457 1
= 9458 788
imp 9459 76
all 9460
imp 9461 76
= 322 606
imp 9463 76
all 9464
imp 9465 76
imp 9466 746
+ 606 1
= 9468 226
imp 9469 76
all 9470
imp 9471 76
+ 634 99
= 9473 260
= 360 5805
imp 9475 76
all 9476
imp 9477 76
+ 5810 114
= 17 9479
imp 9480 76
all 9481
imp 9482 76
imp 9483 76
imp 9478 9484
imp 9485 76
imp 9486 76
imp 5803 9487
imp 9488 76
imp 9489 76
imp 277 9490
imp 9491 76
imp 9492 76
all 9493
imp 9494 76
imp 9495 76
all 9496
imp 9497 76
imp 9498 821
imp 9499 76
imp 9500 76
imp 778 9501
imp 9502 76
imp 9503 76
imp 9474 9504
imp 9505 76
imp 9506 76
all 9507
imp 9508 76
imp 9509 76
all 9510
imp 9511 76
imp 9512 76
all 9513
imp 9514 76
imp 9515 76
all 9516
imp 9517 76
imp 9472 9518
imp 9519 76
imp 9467 9520
imp 9521 76
imp 783 4524
all 9523
all 9524
imp 9525 804
imp 9526 76
imp 9527 76
imp 277 9528
imp 9529 76
imp 9530 76
all 9531
imp 9532 76
imp 9533 76
all 9534
imp 9535 76
imp 9536 4556
imp 9537 76
imp 9538 76
imp 9522 9539
imp 9540 76
imp 9541 76
imp 4508 9542
imp 9543 76
imp 9544 76
imp 4442 9545
imp 9546 76
imp 9547 76
all 9548
imp 9549 76
imp 9550 76
all 9551
imp 9552 76
imp 9553 76
all 9554
imp 9555 76
imp 9556 76
all 9557
imp 9558 76
imp 9559 76
all 9560
imp 9561 76
imp 9462 9562
imp 9462 76
imp 9564 161
imp 9565 76
imp 9563 9566
imp 9567 76
imp 9568 538
imp 9569 76
imp 9570 76
imp 245 9571
imp 9572 76
imp 9573 76
all 9574
imp 9575 76
imp 9576 76
all 9577
imp 9578 76
imp 4423 9579
all 9580
imp 9581 76
imp 9455 9582
imp 9583 76
imp 9584 76
imp 207 9585
imp 9586 76
imp 9587 76
all 9588
imp 9589 76
imp 9590 76
all 9591
imp 9592 76
= 360 4406
imp 9594 76
all 9595
imp 9596 76
+ 4411 114
= 17 9598
imp 9599 76
all 9600
imp 9601 76
imp 9602 76
imp 9597 9603
imp 9604 76
imp 9536 3801
imp 9606 76
imp 9607 76
imp 9522 9608
imp 9609 76
imp 9610 76
imp 4508 9611
imp 9612 76
imp 9613 76
imp 4442 9614
imp 9615 76
imp 9616 76
all 9617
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
imp 9462 9631
imp 9632 9566
imp 9633 76
imp 9634 538
imp 9635 76
imp 9636 76
imp 245 9637
imp 9638 76
imp 9639 76
all 9640
imp 9641 76
imp 9642 76
all 9643
imp 9644 76
imp 4423 9645
all 9646
imp 9647 76
imp 9605 9648
imp 9649 76
imp 9650 76
imp 207 9651
imp 9652 76
imp 9653 76
all 9654
imp 9655 76
imp 9656 76
all 9657
imp 9658 76
* 684 99
* 9660 1
+ 5 9661
= 17 9662
imp 9659 9663
imp 9593 9664
imp 9443 9665
imp 9358 9666
imp 9289 9667
all 9668
all 9669
all 9670
= 322 869
imp 9672 76
all 9673
imp 9674 76
= 100 1385
imp 9676 76
all 9677
imp 9678 76
* 321 3702
s 9680
= 147 9681
imp 9682 76
all 9683
imp 9684 76
* 1 9681
+ 9686 17
= 1306 9687
imp 9688 76
all 9689
imp 9690 76
imp 9691 76
imp 9685 9692
imp 9693 76
imp 9694 1923
imp 9695 76
imp 9696 76
all 9697
imp 9698 76
imp 9699 76
all 9700
imp 9701 76
imp 9702 538
imp 9703 76
imp 9704 76
imp 245 9705
imp 9706 76
imp 9707 76
all 9708
imp 9709 76
imp 9710 76
all 9711
imp 9712 76
imp 1865 9713
all 9714
imp 9715 76
imp 1861 9716
imp 9717 76
imp 9718 76
imp 207 9719
imp 9720 76
imp 9721 76
all 9722
imp 9723 76
imp 9724 76
all 9725
imp 9726 76
imp 1968 8978
imp 9728 76
imp 9729 76
imp 207 9730
imp 9731 76
imp 9732 76
all 9733
imp 9734 76
imp 9735 76
all 9736
imp 9737 76
imp 9738 2019
imp 9727 9739
imp 9679 9740
all 9741
all 9742
all 9743
= 615 478
imp 9745 76
all 9746
imp 9747 76
imp 9748 253
= 2033 606
imp 9750 76
all 9751
imp 9752 76
= 2038 634
imp 5830 2103
imp 9755 76
imp 9756 76
imp 9754 9757
imp 9758 76
imp 9759 76
all 9760
imp 9761 76
imp 9762 76
all 9763
imp 9764 76
imp 9765 76
all 9766
imp 9767 76
imp 9768 76
all 9769
imp 9770 76
imp 9753 9771
imp 9772 76
imp 9749 9773
imp 9774 76
imp 2128 865
all 9776
all 9777
imp 9778 2163
imp 9779 76
imp 9780 76
imp 277 9781
imp 9782 76
imp 9783 76
all 9784
imp 9785 76
imp 9786 76
all 9787
imp 9788 76
imp 9789 508
imp 9790 76
imp 9791 76
imp 9775 9792
imp 9793 76
imp 9794 76
all 9795
imp 9796 76
imp 9797 76
all 9798
imp 9799 76
= 322 5475
imp 9801 76
all 9802
imp 9803 76
+ 5480 226
= 17 9805
imp 9806 76
all 9807
imp 9808 76
imp 9809 76
imp 9804 9810
imp 9811 76
= 2208 635
imp 9813 76
all 9814
imp 9815 76
imp 282 5593
all 9817
all 9818
imp 9819 2394
imp 9820 76
imp 9821 76
imp 277 9822
imp 9823 76
imp 9824 76
all 9825
imp 9826 76
imp 9827 76
all 9828
imp 9829 76
imp 9830 5625
imp 9831 76
imp 9832 76
imp 2362 9833
imp 9834 76
imp 9835 76
imp 5577 9836
imp 9837 76
imp 9838 76
imp 5511 9839
imp 9840 76
imp 9841 76
all 9842
imp 9843 76
imp 9844 76
all 9845
imp 9846 76
imp 9847 76
all 9848
imp 9849 76
imp 9850 76
all 9851
imp 9852 76
imp 9853 76
all 9854
imp 9855 76
imp 9816 9856
imp 9816 76
imp 9858 161
imp 9859 76
imp 9857 9860
imp 9861 76
imp 9862 538
imp 9863 76
imp 9864 76
imp 245 9865
imp 9866 76
imp 9867 76
all 9868
imp 9869 76
imp 9870 76
all 9871
imp 9872 76
imp 5492 9873
all 9874
imp 9875 76
imp 9812 9876
imp 9877 76
imp 9878 76
imp 207 9879
imp 9880 76
imp 9881 76
all 9882
imp 9883 76
imp 9884 76
all 9885
imp 9886 76
= 360 5475
imp 9888 76
all 9889
imp 9890 76
+ 5480 114
= 17 9892
imp 9893 76
all 9894
imp 9895 76
imp 9896 76
imp 9891 9897
imp 9898 76
imp 9830 4158
imp 9900 76
imp 9901 76
imp 2362 9902
imp 9903 76
imp 9904 76
imp 5577 9905
imp 9906 76
imp 9907 76
imp 5511 9908
imp 9909 76
imp 9910 76
all 9911
imp 9912 76
imp 9913 76
all 9914
imp 9915 76
imp 9916 76
all 9917
imp 9918 76
imp 9919 76
all 9920
imp 9921 76
imp 9922 76
all 9923
imp 9924 76
imp 9816 9925
imp 9926 9860
imp 9927 76
imp 9928 538
imp 9929 76
imp 9930 76
imp 245 9931
imp 9932 76
imp 9933 76
all 9934
imp 9935 76
imp 9936 76
all 9937
imp 9938 76
imp 5492 9939
all 9940
imp 9941 76
imp 9899 9942
imp 9943 76
imp 9944 76
imp 207 9945
imp 9946 76
imp 9947 76
all 9948
imp 9949 76
imp 9950 76
all 9951
imp 9952 76
* 1268 99
* 9954 1
+ 5 9955
= 17 9956
imp 9953 9957
imp 9887 9958
imp 9800 9959
imp 9744 9960
imp 9675 9961
all 9962
all 9963
all 9964
all 9965
= 322 324
imp 9967 76
all 9968
imp 9969 76
= 100 788
imp 9971 76
all 9972
imp 9973 76
* 321 1306
s 9975
= 147 9976
imp 9977 76
all 9978
imp 9979 76
* 1 9976
+ 9981 17
= 3693 9982
imp 9983 76
all 9984
imp 9985 76
imp 9986 76
imp 9980 9987
imp 9988 76
imp 9989 1923
imp 9990 76
imp 9991 76
all 9992
imp 9993 76
imp 9994 76
all 9995
imp 9996 76
imp 9997 538
imp 9998 76
imp 9999 76
imp 245 10000
imp 10001 76
imp 10002 76
all 10003
imp 10004 76
imp 10005 76
all 10006
imp 10007 76
imp 1865 10008
all 10009
imp 10010 76
imp 1861 10011
imp 10012 76
imp 10013 76
imp 207 10014
imp 10015 76
imp 10016 76
all 10017
imp 10018 76
imp 10019 76
all 10020
imp 10021 76
imp 1968 9330
imp 10023 76
imp 10024 76
imp 207 10025
imp 10026 76
imp 10027 76
all 10028
imp 10029 76
imp 10030 76
all 10031
imp 10032 76
imp 10033 2019
imp 10022 10034
imp 9974 10035
all 10036
all 10037
all 10038
= 6443 478
imp 10040 76
all 10041
imp 10042 76
imp 10043 253
= 2033 278
imp 10045 76
all 10046
imp 10047 76
= 2038 779
imp 6487 2103
imp 10050 76
imp 10051 76
imp 10049 10052
imp 10053 76
imp 10054 76
all 10055
imp 10056 76
imp 10057 76
all 10058
imp 10059 76
imp 10060 76
all 10061
imp 10062 76
imp 10063 76
all 10064
imp 10065 76
imp 10048 10066
imp 10067 76
imp 10044 10068
imp 10069 76
imp 10070 2177
imp 10071 76
imp 10072 76
all 10073
imp 10074 76
imp 10075 76
all 10076
imp 10077 76
= 322 6132
imp 10079 76
all 10080
imp 10081 76
+ 6137 226
= 17 10083
imp 10084 76
all 10085
imp 10086 76
imp 10087 76
imp 10082 10088
imp 10089 76
= 2208 1280
imp 10091 76
all 10092
imp 10093 76
imp 2405 6281
imp 10095 76
imp 10096 76
imp 2362 10097
imp 10098 76
imp 10099 76
imp 6233 10100
imp 10101 76
imp 10102 76
imp 6168 10103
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
imp 10114 76
all 10115
imp 10116 76
imp 10117 76
all 10118
imp 10119 76
imp 10094 10120
imp 10094 76
imp 10122 161
imp 10123 76
imp 10121 10124
imp 10125 76
imp 10126 538
imp 10127 76
imp 10128 76
imp 245 10129
imp 10130 76
imp 10131 76
all 10132
imp 10133 76
imp 10134 76
all 10135
imp 10136 76
imp 6149 10137
all 10138
imp 10139 76
imp 10090 10140
imp 10141 76
imp 10142 76
imp 207 10143
imp 10144 76
imp 10145 76
all 10146
imp 10147 76
imp 10148 76
all 10149
imp 10150 76
= 360 6132
imp 10152 76
all 10153
imp 10154 76
+ 6137 114
= 17 10156
imp 10157 76
all 10158
imp 10159 76
imp 10160 76
imp 10155 10161
imp 10162 76
imp 2405 4556
imp 10164 76
imp 10165 76
imp 2362 10166
imp 10167 76
imp 10168 76
imp 6233 10169
imp 10170 76
imp 10171 76
imp 6168 10172
imp 10173 76
imp 10174 76
all 10175
imp 10176 76
imp 10177 76
all 10178
imp 10179 76
imp 10180 76
all 10181
imp 10182 76
imp 10183 76
all 10184
imp 10185 76
imp 10186 76
all 10187
imp 10188 76
imp 10094 10189
imp 10190 10124
imp 10191 76
imp 10192 538
imp 10193 76
imp 10194 76
imp 245 10195
imp 10196 76
imp 10197 76
all 10198
imp 10199 76
imp 10200 76
all 10201
imp 10202 76
imp 6149 10203
all 10204
imp 10205 76
imp 10163 10206
imp 10207 76
imp 10208 76
imp 207 10209
imp 10210 76
imp 10211 76
all 10212
imp 10213 76
imp 10214 76
all 10215
imp 10216 76
* 869 99
* 10218 1
+ 5 10219
= 17 10220
imp 10217 10221
imp 10151 10222
imp 10078 10223
imp 10039 10224
imp 9970 10225
all 10226
all 10227
all 10228
all 10229
all 10230
* 321 3693
s 10232
= 147 10233
imp 10234 76
all 10235
imp 10236 76
* 1 10233
+ 10238 17
= 4053 10239
imp 10240 76
all 10241
imp 10242 76
imp 10243 76
imp 10237 10244
imp 10245 76
imp 10246 1923
imp 10247 76
imp 10248 76
all 10249
imp 10250 76
imp 10251 76
all 10252
imp 10253 76
imp 10254 538
imp 10255 76
imp 10256 76
imp 245 10257
imp 10258 76
imp 10259 76
all 10260
imp 10261 76
imp 10262 76
all 10263
imp 10264 76
imp 1865 10265
all 10266
imp 10267 76
imp 1861 10268
imp 10269 76
imp 10270 76
imp 207 10271
imp 10272 76
imp 10273 76
all 10274
imp 10275 76
imp 10276 76
all 10277
imp 10278 76
imp 1968 9716
imp 10280 76
imp 10281 76
imp 207 10282
imp 10283 76
imp 10284 76
all 10285
imp 10286 76
imp 10287 76
all 10288
imp 10289 76
imp 10290 2019
imp 10279 10291
imp 1846 10292
all 10293
all 10294
all 10295
imp 2405 6898
imp 10297 76
imp 10298 76
imp 2362 10299
imp 10300 76
imp 10301 76
imp 2292 10302
imp 10303 76
imp 10304 76
imp 2227 10305
imp 10306 76
imp 10307 76
all 10308
imp 10309 76
imp 10310 76
all 10311
imp 10312 76
imp 10313 76
all 10314
imp 10315 76
imp 10316 76
all 10317
imp 10318 76
imp 10319 76
all 10320
imp 10321 76
imp 2212 10322
imp 10323 2453
imp 10324 76
imp 10325 538
imp 10326 76
imp 10327 76
imp 245 10328
imp 10329 76
imp 10330 76
all 10331
imp 10332 76
imp 10333 76
all 10334
imp 10335 76
imp 2205 10336
all 10337
imp 10338 76
imp 2201 10339
imp 10340 76
imp 10341 76
imp 207 10342
imp 10343 76
imp 10344 76
all 10345
imp 10346 76
imp 10347 76
all 10348
imp 10349 76
imp 2405 5625
imp 10351 76
imp 10352 76
imp 2362 10353
imp 10354 76
imp 10355 76
imp 2292 10356
imp 10357 76
imp 10358 76
imp 2227 10359
imp 10360 76
imp 10361 76
all 10362
imp 10363 76
imp 10364 76
all 10365
imp 10366 76
imp 10367 76
all 10368
imp 10369 76
imp 10370 76
all 10371
imp 10372 76
imp 10373 76
all 10374
imp 10375 76
imp 2212 10376
imp 10377 2453
imp 10378 76
imp 10379 538
imp 10380 76
imp 10381 76
imp 245 10382
imp 10383 76
imp 10384 76
all 10385
imp 10386 76
imp 10387 76
all 10388
imp 10389 76
imp 2205 10390
all 10391
imp 10392 76
imp 2492 10393
imp 10394 76
imp 10395 76
imp 207 10396
imp 10397 76
imp 10398 76
all 10399
imp 10400 76
imp 10401 76
all 10402
imp 10403 76
imp 10404 2568
imp 10350 10405
imp 2185 10406
imp 10296 10407
imp 1842 10408
all 10409
all 10410
all 10411
all 10412
all 10413
all 10414
* 321 4053
s 10416
= 147 10417
imp 10418 76
all 10419
imp 10420 76
* 1 10417
+ 10422 17
= 4451 10423
imp 10424 76
all 10425
imp 10426 76
imp 10427 76
imp 10421 10428
imp 10429 76
imp 10430 1923
imp 10431 76
imp 10432 76
all 10433
imp 10434 76
imp 10435 76
all 10436
imp 10437 76
imp 10438 538
imp 10439 76
imp 10440 76
imp 245 10441
imp 10442 76
imp 10443 76
all 10444
imp 10445 76
imp 10446 76
all 10447
imp 10448 76
imp 1865 10449
all 10450
imp 10451 76
imp 1861 10452
imp 10453 76
imp 10454 76
imp 207 10455
imp 10456 76
imp 10457 76
all 10458
imp 10459 76
imp 10460 76
all 10461
imp 10462 76
= 3693 1976
imp 10464 76
all 10465
imp 10466 76
imp 10467 76
imp 1974 10468
imp 10469 76
imp 10470 1923
imp 10471 76
imp 10472 76
all 10473
imp 10474 76
imp 10475 76
all 10476
imp 10477 76
imp 10478 538
imp 10479 76
imp 10480 76
imp 245 10481
imp 10482 76
imp 10483 76
all 10484
imp 10485 76
imp 10486 76
all 10487
imp 10488 76
imp 1865 10489
all 10490
imp 10491 76
imp 1968 10492
imp 10493 76
imp 10494 76
imp 207 10495
imp 10496 76
imp 10497 76
all 10498
imp 10499 76
imp 10500 76
all 10501
imp 10502 76
imp 10503 2019
imp 10463 10504
imp 1846 10505
all 10506
all 10507
all 10508
imp 2405 7304
imp 10510 76
imp 10511 76
imp 2362 10512
imp 10513 76
imp 10514 76
imp 2292 10515
imp 10516 76
imp 10517 76
imp 2227 10518
imp 10519 76
imp 10520 76
all 10521
imp 10522 76
imp 10523 76
all 10524
imp 10525 76
imp 10526 76
all 10527
imp 10528 76
imp 10529 76
all 10530
imp 10531 76
imp 10532 76
all 10533
imp 10534 76
imp 2212 10535
imp 10536 2453
imp 10537 76
imp 10538 538
imp 10539 76
imp 10540 76
imp 245 10541
imp 10542 76
imp 10543 76
all 10544
imp 10545 76
imp 10546 76
all 10547
imp 10548 76
imp 2205 10549
all 10550
imp 10551 76
imp 2201 10552
imp 10553 76
imp 10554 76
imp 207 10555
imp 10556 76
imp 10557 76
all 10558
imp 10559 76
imp 10560 76
all 10561
imp 10562 76
= 3693 2500
imp 10564 76
all 10565
imp 10566 76
imp 10567 76
imp 2498 10568
imp 10569 76
imp 10570 917
imp 10571 76
imp 10572 76
imp 2405 10573
imp 10574 76
imp 10575 76
imp 2362 10576
imp 10577 76
imp 10578 76
imp 2292 10579
imp 10580 76
imp 10581 76
imp 2227 10582
imp 10583 76
imp 10584 76
all 10585
imp 10586 76
imp 10587 76
all 10588
imp 10589 76
imp 10590 76
all 10591
imp 10592 76
imp 10593 76
all 10594
imp 10595 76
imp 10596 76
all 10597
imp 10598 76
imp 2212 10599
imp 10600 2453
imp 10601 76
imp 10602 538
imp 10603 76
imp 10604 76
imp 245 10605
imp 10606 76
imp 10607 76
all 10608
imp 10609 76
imp 10610 76
all 10611
imp 10612 76
imp 2205 10613
all 10614
imp 10615 76
imp 2492 10616
imp 10617 76
imp 10618 76
imp 207 10619
imp 10620 76
imp 10621 76
all 10622
imp 10623 76
imp 10624 76
all 10625
imp 10626 76
imp 10627 2568
imp 10563 10628
imp 2185 10629
imp 10509 10630
imp 1842 10631
all 10632
all 10633
all 10634
all 10635
all 10636
all 10637
all 10638
* 321 4451
s 10640
= 147 10641
imp 10642 76
all 10643
imp 10644 76
* 1 10641
+ 10646 17
= 5520 10647
imp 10648 76
all 10649
imp 10650 76
imp 10651 76
imp 10645 10652
imp 10653 76
imp 10654 1923
imp 10655 76
imp 10656 76
all 10657
imp 10658 76
imp 10659 76
all 10660
imp 10661 76
imp 10662 538
imp 10663 76
imp 10664 76
imp 245 10665
imp 10666 76
imp 10667 76
all 10668
imp 10669 76
imp 10670 76
all 10671
imp 10672 76
imp 1865 10673
all 10674
imp 10675 76
imp 1861 10676
imp 10677 76
imp 10678 76
imp 207 10679
imp 10680 76
imp 10681 76
all 10682
imp 10683 76
imp 10684 76
all 10685
imp 10686 76
imp 10687 2020
imp 1846 10688
all 10689
all 10690
all 10691
imp 2405 7614
imp 10693 76
imp 10694 76
imp 2362 10695
imp 10696 76
imp 10697 76
imp 2292 10698
imp 10699 76
imp 10700 76
imp 2227 10701
imp 10702 76
imp 10703 76
all 10704
imp 10705 76
imp 10706 76
all 10707
imp 10708 76
imp 10709 76
all 10710
imp 10711 76
imp 10712 76
all 10713
imp 10714 76
imp 10715 76
all 10716
imp 10717 76
imp 2212 10718
imp 10719 2453
imp 10720 76
imp 10721 538
imp 10722 76
imp 10723 76
imp 245 10724
imp 10725 76
imp 10726 76
all 10727
imp 10728 76
imp 10729 76
all 10730
imp 10731 76
imp 2205 10732
all 10733
imp 10734 76
imp 2201 10735
imp 10736 76
imp 10737 76
imp 207 10738
imp 10739 76
imp 10740 76
all 10741
imp 10742 76
imp 10743 76
all 10744
imp 10745 76
imp 10746 2569
imp 2185 10747
imp 10692 10748
imp 1842 10749
all 10750
all 10751
all 10752
all 10753
all 10754
all 10755
all 10756
all 10757
= 6176 1873
imp 10759 76
all 10760
imp 10761 76
imp 10762 76
imp 1871 10763
imp 10764 76
imp 10765 1923
imp 10766 76
imp 10767 76
all 10768
imp 10769 76
imp 10770 76
all 10771
imp 10772 76
imp 10773 538
imp 10774 76
imp 10775 76
imp 245 10776
imp 10777 76
imp 10778 76
all 10779
imp 10780 76
imp 10781 76
all 10782
imp 10783 76
imp 1865 10784
all 10785
imp 10786 76
imp 1861 10787
imp 10788 76
imp 10789 76
imp 207 10790
imp 10791 76
imp 10792 76
all 10793
imp 10794 76
imp 10795 76
all 10796
imp 10797 76
imp 10798 2020
imp 1846 10799
all 10800
all 10801
all 10802
= 6176 2413
imp 10804 76
all 10805
imp 10806 76
imp 10807 76
imp 2411 10808
imp 10809 76
imp 10810 917
imp 10811 76
imp 10812 76
imp 2405 10813
imp 10814 76
imp 10815 76
imp 2362 10816
imp 10817 76
imp 10818 76
imp 2292 10819
imp 10820 76
imp 10821 76
imp 2227 10822
imp 10823 76
imp 10824 76
all 10825
imp 10826 76
imp 10827 76
all 10828
imp 10829 76
imp 10830 76
all 10831
imp 10832 76
imp 10833 76
all 10834
imp 10835 76
imp 10836 76
all 10837
imp 10838 76
imp 2212 10839
imp 10840 2453
imp 10841 76
imp 10842 538
imp 10843 76
imp 10844 76
imp 245 10845
imp 10846 76
imp 10847 76
all 10848
imp 10849 76
imp 10850 76
all 10851
imp 10852 76
imp 2205 10853
all 10854
imp 10855 76
imp 2201 10856
imp 10857 76
imp 10858 76
imp 207 10859
imp 10860 76
imp 10861 76
all 10862
imp 10863 76
imp 10864 76
all 10865
imp 10866 76
imp 10867 2569
imp 2185 10868
imp 10803 10869
imp 1842 10870
all 10871
all 10872
all 10873
all 10874
all 10875
all 10876
all 10877
all 10878
all 10879
mp 2584 3234 3234
spec 2583 262 10881
spec 10880 352 10882
spec 10758 1109 10883
spec 10639 246 10884
spec 10415 575 10885
spec 10231 454 10886
spec 9966 99 10887
spec 9671 260 10888
spec 9284 17 10889
spec 8933 5 10890
spec 8564 1 10891
mp 4869 10892 3234
mp 8247 10893 3234
mp 5240 10894 3234
mp 5059 10895 3234
mp 5143 10896 3234
intro 10897
intro 10898
intro 10899
intro 10900
gen 10901
gen 10902
gen 10903
gen 10904
mp 5252 8138 10905
spec 4865 17 10906
spec 4384 5 10907
spec 3984 1 10908
mp 3634 10909 3234
mp 3620 10910 3234
mp 3003 10911 3234
subst 3242 1821 3240 3606 10912
mp 3241 3234 10913
intro 10914
gen 10915
mp 3005 3238 10916
intro 10917
dne 10918
intro 10919
intro 10920
intro 10921
intro 10922
gen 10923
gen 10924
gen 10925
gen 10926
gen 10927
gen 10928
gen 10929
gen 10930
gen 10931
gen 10932
intro 10933
intro 10934
intro 10935
intro 10936
intro 10937
intro 3234
mp 2977 10938 10939
intro 10940
= 147 479
imp 10942 76
all 10943
imp 10944 76
imp 10945 2824
all 10946
all 10947
s 321
* 10949 5
s 10950
= 360 10951
imp 10952 76
all 10953
imp 10954 76
* 1 10951
+ 10956 114
= 17 10957
imp 10958 76
all 10959
imp 10960 76
imp 10961 76
imp 10955 10962
imp 10963 76
imp 10964 76
imp 10948 10965
imp 10966 76
imp 10967 76
imp 277 10968
imp 10969 76
imp 10970 76
all 10971
imp 10972 76
imp 10973 76
all 10974
imp 10975 76
= 209 10951
imp 10977 76
all 10978
imp 10979 76
+ 10956 99
= 17 10981
imp 10982 76
all 10983
imp 10984 76
imp 10985 76
imp 10980 10986
imp 10987 76
imp 10988 76
imp 10948 10989
imp 10990 76
imp 10991 76
imp 277 10992
imp 10993 76
imp 10994 76
all 10995
imp 10996 76
imp 10997 76
all 10998
imp 10999 76
imp 11000 91
imp 10976 11001
all 11002
all 11003
imp 2867 11004
all 11005
imp 2678 2773
all 11007
all 11008
= 360 194
imp 11010 76
all 11011
imp 11012 76
+ 199 114
= 17 11014
imp 11015 76
all 11016
imp 11017 76
imp 11018 76
imp 11013 11019
imp 11020 76
imp 11021 76
imp 11009 11022
imp 11023 76
imp 11024 76
imp 277 11025
imp 11026 76
imp 11027 76
all 11028
imp 11029 76
imp 11030 76
all 11031
imp 11032 76
imp 11009 2710
imp 11034 76
imp 11035 76
imp 277 11036
imp 11037 76
imp 11038 76
all 11039
imp 11040 76
imp 11041 76
all 11042
imp 11043 76
imp 11044 91
imp 11033 11045
all 11046
all 11047
ind 2867
= 17 1
imp 2678 2824
all 11051
all 11052
imp 11053 2710
imp 11054 76
imp 11055 76
imp 277 11056
imp 11057 76
imp 11058 76
all 11059
imp 11060 76
imp 11061 76
all 11062
imp 11063 76
imp 11064 2722
spec 2724 17 3234
spec 11065 1 11066
mp 11044 11067 3234
subst 3247 1 191 11068 3602
spec 11065 5 11066
mp 11033 11070 3234
subst 11050 191 1 11069 11071
intro 11072
intro 11073
gen 11074
gen 11075
mp 11048 11049 11076
* 5 454
s 11078
+ 11079 1
= 11080 303
imp 11081 76
all 11082
imp 11083 76
+ 308 11078
= 114 11085
imp 11086 76
all 11087
imp 11088 76
imp 11089 76
imp 11084 11090
imp 11091 76
imp 297 11092
imp 391 11093
all 11094
all 11095
imp 11096 412
imp 11097 76
imp 11098 76
imp 277 11099
imp 11100 76
imp 11101 76
all 11102
imp 11103 76
imp 11104 76
all 11105
imp 11106 76
* 1 114
= 17 11108
imp 11109 76
imp 11107 11110
imp 11111 76
imp 11112 76
all 11113
= 147 897
imp 11115 76
all 11116
imp 11117 76
imp 11118 11093
all 11119
all 11120
s 396
* 11122 5
s 11123
= 209 11124
imp 11125 76
all 11126
imp 11127 76
* 1 11124
+ 11129 99
= 17 11130
imp 11131 76
all 11132
imp 11133 76
imp 11134 76
imp 11128 11135
imp 11136 76
imp 11137 76
imp 11121 11138
imp 11139 76
imp 11140 76
imp 277 11141
imp 11142 76
imp 11143 76
all 11144
imp 11145 76
imp 11146 76
all 11147
imp 11148 76
* 5 575
s 11150
+ 11151 1
= 11152 303
imp 11153 76
all 11154
imp 11155 76
+ 308 11150
= 114 11157
imp 11158 76
all 11159
imp 11160 76
imp 11161 76
imp 11156 11162
imp 11163 76
imp 297 11164
imp 458 11165
all 11166
all 11167
imp 11168 495
imp 11169 76
imp 11170 76
imp 277 11171
imp 11172 76
imp 11173 76
all 11174
imp 11175 76
imp 11176 76
all 11177
imp 11178 76
* 1 226
= 5 11180
imp 11181 76
imp 11179 11182
imp 11183 76
imp 11184 76
all 11185
imp 11186 76
imp 11149 11187
imp 2757 11165
all 11189
all 11190
imp 11191 2793
imp 11192 76
imp 11193 76
imp 277 11194
imp 11195 76
imp 11196 76
all 11197
imp 11198 76
imp 11199 76
all 11200
imp 11201 76
* 5 246
s 11203
+ 11204 1
= 11205 303
imp 11206 76
all 11207
imp 11208 76
+ 308 11203
= 114 11210
imp 11211 76
all 11212
imp 11213 76
imp 11214 76
imp 11209 11215
imp 11216 76
imp 297 11217
imp 2808 11218
all 11219
all 11220
imp 11221 2828
imp 11222 76
imp 11223 76
imp 277 11224
imp 11225 76
imp 11226 76
all 11227
imp 11228 76
imp 11229 76
all 11230
imp 11231 76
* 1 395
= 5 11233
imp 11234 76
imp 11232 11235
imp 11236 76
imp 11237 76
all 11238
imp 11239 76
imp 11202 11240
all 11241
spec 2850 99 3234
spec 11242 17 11243
spec 11188 5 11244
mp 10976 11245 3234
= 17 11180
imp 11247 76
imp 11179 11248
imp 11249 76
imp 11250 76
all 11251
= 360 11124
imp 11253 76
all 11254
imp 11255 76
+ 11129 114
= 17 11257
imp 11258 76
all 11259
imp 11260 76
imp 11261 76
imp 11256 11262
imp 11263 76
imp 11264 76
imp 11121 11265
imp 11266 76
imp 11267 76
imp 277 11268
imp 11269 76
imp 11270 76
all 11271
imp 11272 76
imp 11273 76
all 11274
imp 11275 76
= 147 2026
imp 11277 76
all 11278
imp 11279 76
imp 11280 11165
all 11281
all 11282
s 479
* 11284 5
s 11285
= 209 11286
imp 11287 76
all 11288
imp 11289 76
* 1 11286
+ 11291 99
= 17 11292
imp 11293 76
all 11294
imp 11295 76
imp 11296 76
imp 11290 11297
imp 11298 76
imp 11299 76
imp 11283 11300
imp 11301 76
imp 11302 76
imp 277 11303
imp 11304 76
imp 11305 76
all 11306
imp 11307 76
imp 11308 76
all 11309
imp 11310 76
imp 1165 11218
all 11312
all 11313
imp 11314 1200
imp 11315 76
imp 11316 76
imp 277 11317
imp 11318 76
imp 11319 76
all 11320
imp 11321 76
imp 11322 76
all 11323
imp 11324 76
imp 11325 11235
imp 11326 76
imp 11327 76
all 11328
imp 11329 76
imp 11311 11330
imp 2757 11218
all 11332
all 11333
imp 11334 2793
imp 11335 76
imp 11336 76
imp 277 11337
imp 11338 76
imp 11339 76
all 11340
imp 11341 76
imp 11342 76
all 11343
imp 11344 76
imp 2808 2144
all 11346
all 11347
imp 11348 2828
imp 11349 76
imp 11350 76
imp 277 11351
imp 11352 76
imp 11353 76
all 11354
imp 11355 76
imp 11356 76
all 11357
imp 11358 76
* 1 478
= 5 11360
imp 11361 76
imp 11359 11362
imp 11363 76
imp 11364 76
all 11365
imp 11366 76
imp 11345 11367
all 11368
spec 2850 114 3234
spec 11369 99 11370
spec 11331 5 11371
mp 11276 11372 3234
= 99 17
= 114 1
* 5 226
= 2017 1
= 1 99
mp 11247 3234 3234
intro 11379
intro 11380
mp 11249 3234 11381
intro 11382
dne 11383
refl 17
law 11385
subst 11378 17 11180 11384 11386
= 2017 11233
= 360 481
imp 11389 76
all 11390
imp 11391 76
+ 486 114
= 17 11393
imp 11394 76
all 11395
imp 11396 76
imp 11397 76
imp 11392 11398
imp 11399 76
imp 11400 76
imp 11168 11401
imp 11402 76
imp 11403 76
imp 277 11404
imp 11405 76
imp 11406 76
all 11407
imp 11408 76
imp 11409 76
all 11410
imp 11411 76
= 322 1186
imp 11413 76
all 11414
imp 11415 76
+ 1191 226
= 17 11417
imp 11418 76
all 11419
imp 11420 76
imp 11421 76
imp 11416 11422
imp 11423 76
imp 11424 76
imp 11314 11425
imp 11426 76
imp 11427 76
imp 277 11428
imp 11429 76
imp 11430 76
all 11431
imp 11432 76
imp 11433 76
all 11434
imp 11435 76
imp 11325 11050
imp 11436 11437
= 360 2149
imp 11439 76
all 11440
imp 11441 76
+ 2154 114
= 17 11443
imp 11444 76
all 11445
imp 11446 76
imp 11447 76
imp 11442 11448
imp 11449 76
imp 11450 76
imp 2147 11451
imp 11452 76
imp 11453 76
imp 277 11454
imp 11455 76
imp 11456 76
all 11457
imp 11458 76
imp 11459 76
all 11460
imp 11461 76
imp 2174 91
imp 11462 11463
all 11464
spec 11465 5 3234
spec 11438 1 11466
= 99 11376
imp 11468 76
imp 11412 11469
mp 11412 3234 3234
intro 11471
intro 11472
mp 11470 3234 11473
intro 11474
dne 11475
mp 11412 11467 11476
mp 11179 3234 3234
intro 11478
intro 11479
mp 11249 3234 11480
intro 11481
dne 11482
mp 11179 11477 11483
refl 11376
law 11485
subst 11388 5 1 11484 11486
subst 11377 11180 17 11387 11487
mp 11468 3234 3234
intro 11489
intro 11490
mp 11470 3234 11491
intro 11492
dne 11493
subst 11375 11376 17 11488 11494
mp 11374 3234 11495
intro 11496
gen 11497
mp 11252 11373 11498
intro 11499
dne 11500
mp 37 3234 11501
intro 11502
gen 11503
mp 11114 11246 11504
intro 11505
dne 11506
intro 11507
intro 11508
gen 11509
gen 11510
intro 11511
gen 11512
mp 11006 11077 11513
gen 11514
mp 2869 10941 11515
intro 11516
imp 11114 76
= 99 11180
imp 11519 76
imp 11179 11520
imp 11521 76
imp 11522 76
all 11523
imp 11524 76
* 321 17
s 11526
= 7 11527
imp 11528 76
all 11529
imp 11530 76
* 1 11527
+ 11532 5
= 99 11533
imp 11534 76
all 11535
imp 11536 76
imp 11537 76
imp 11531 11538
imp 11539 76
imp 11540 76
all 11541
= 226 290
imp 11543 76
all 11544
imp 11545 76
imp 11546 76
imp 288 11547
imp 11548 76
imp 11549 76
all 11550
imp 11551 76
all 11552
spec 2752 5 3234
spec 11553 1 11554
spec 2750 99 11555
= 114 11233
imp 11557 76
imp 11325 11558
imp 11559 76
imp 11560 76
all 11561
imp 11562 76
spec 11561 1 3234
= 114 270
imp 11565 76
all 11566
imp 11567 76
imp 11568 76
imp 269 11569
imp 11570 76
= 395 290
imp 11572 76
all 11573
imp 11574 76
imp 11575 76
imp 288 11576
imp 11577 76
= 395 11085
imp 11579 76
all 11580
imp 11581 76
imp 11582 76
imp 11084 11583
imp 11584 76
imp 11578 11585
imp 391 11586
all 11587
all 11588
= 147 398
imp 11590 76
all 11591
imp 11592 76
+ 403 17
= 114 11594
imp 11595 76
all 11596
imp 11597 76
imp 11598 76
imp 11593 11599
imp 11600 76
imp 11601 76
imp 11589 11602
imp 11603 76
imp 11604 76
imp 11571 11605
imp 11606 76
imp 11607 76
all 11608
imp 11609 76
spec 11177 17 3234
* 191 17
s 11612
= 265 11613
imp 11614 76
all 11615
imp 11616 76
* 1 11613
+ 11618 191
= 99 11619
imp 11620 76
all 11621
imp 11622 76
imp 11623 76
imp 11617 11624
imp 11625 76
* 146 114
s 11627
= 7 11628
imp 11629 76
all 11630
imp 11631 76
* 1 11628
+ 11633 5
= 226 11634
imp 11635 76
all 11636
imp 11637 76
imp 11638 76
imp 11632 11639
imp 11640 76
* 301 114
s 11642
= 2811 11643
imp 11644 76
all 11645
imp 11646 76
* 1 11643
+ 11648 2809
= 226 11649
imp 11650 76
all 11651
imp 11652 76
imp 11653 76
imp 11647 11654
imp 11655 76
imp 11641 11656
imp 2808 11657
all 11658
all 11659
imp 11660 11541
imp 11661 76
imp 11662 76
imp 11626 11663
imp 11664 76
spec 11608 5 3234
mp 11626 3234 3234
= 209 897
imp 11668 76
all 11669
imp 11670 76
* 208 226
s 11672
= 7 11673
imp 11674 76
all 11675
imp 11676 76
* 1 11673
+ 11678 5
= 395 11679
imp 11680 76
all 11681
imp 11682 76
imp 11683 76
imp 11677 11684
imp 11685 76
* 522 226
s 11687
= 11080 11688
imp 11689 76
all 11690
imp 11691 76
* 1 11688
+ 11693 11078
= 395 11694
imp 11695 76
all 11696
imp 11697 76
imp 11698 76
imp 11692 11699
imp 11700 76
imp 11686 11701
imp 11671 11702
* 146 395
s 11704
= 7 11705
imp 11706 76
all 11707
imp 11708 76
* 1 11705
+ 11710 5
= 478 11711
imp 11712 76
all 11713
imp 11714 76
imp 11715 76
imp 11709 11716
imp 11717 76
* 301 395
s 11719
= 11152 11720
imp 11721 76
all 11722
imp 11723 76
* 1 11720
+ 11725 11150
= 478 11726
imp 11727 76
all 11728
imp 11729 76
imp 11730 76
imp 11724 11731
imp 11732 76
imp 11718 11733
imp 11280 11734
all 11735
spec 11736 5 3234
spec 11703 1 11737
= 2033 479
imp 11739 76
all 11740
imp 11741 76
= 209 260
imp 11743 76
all 11744
imp 11745 76
= 605 5
imp 11747 76
all 11748
imp 11749 76
= 209 5
imp 11751 76
all 11752
imp 11753 76
imp 11750 11754
imp 11746 11755
= 360 17
imp 11757 76
all 11758
imp 11759 76
= 360 5
imp 11761 76
all 11762
imp 11763 76
imp 95 11764
imp 11760 11765
all 11766
spec 112 6 3234
spec 11767 395 11768
spec 11756 396 11769
mp 2808 11770 3234
spec 89 395 3234
mp 11742 11771 11772
mp 10945 11738 11773
mp 11641 11774 3234
intro 11775
intro 11776
gen 11777
gen 11778
mp 11660 3234 11779
mp 11540 11780 3234
intro 11781
mp 11662 11667 11782
intro 11783
mp 11665 11666 11784
intro 11785
mp 11610 11611 11786
intro 11787
mp 11179 3234 11788
* 10949 17
s 11790
= 2681 11791
imp 11792 76
all 11793
imp 11794 76
* 1 11791
+ 11796 2679
= 99 11797
imp 11798 76
all 11799
imp 11800 76
imp 11801 76
imp 11795 11802
imp 11803 76
= 360 11791
imp 11805 76
all 11806
imp 11807 76
+ 11796 114
= 99 11809
imp 11810 76
all 11811
imp 11812 76
imp 11813 76
imp 11808 11814
imp 11815 76
* 11122 99
s 11817
= 322 11818
imp 11819 76
all 11820
imp 11821 76
* 1 11818
+ 11823 226
= 114 11824
imp 11825 76
all 11826
imp 11827 76
imp 11828 76
imp 11822 11829
imp 11830 76
= 7 11818
imp 11832 76
all 11833
imp 11834 76
+ 11823 5
= 114 11836
imp 11837 76
all 11838
imp 11839 76
imp 11840 76
imp 11835 11841
imp 11842 76
imp 11843 11375
imp 11831 11844
* 11284 114
s 11846
= 147 11847
imp 11848 76
all 11849
imp 11850 76
* 1 11847
+ 11852 17
= 226 11853
imp 11854 76
all 11855
imp 11856 76
imp 11857 76
imp 11851 11858
imp 11859 76
= 7 11847
imp 11861 76
all 11862
imp 11863 76
+ 11852 5
= 226 11865
imp 11866 76
all 11867
imp 11868 76
imp 11869 76
imp 11864 11870
imp 11871 76
imp 11872 91
imp 11860 11873
all 11874
= 147 11673
imp 11876 76
all 11877
imp 11878 76
+ 11678 17
= 395 11880
imp 11881 76
all 11882
imp 11883 76
imp 11884 76
imp 11879 11885
imp 11886 76
imp 11686 91
imp 11887 11888
all 11889
all 11890
= 478 238
imp 11892 76
all 11893
imp 11894 76
imp 11895 76
imp 236 11896
imp 11897 76
= 478 2660
imp 11899 76
all 11900
imp 11901 76
imp 11902 76
imp 2659 11903
imp 11904 76
imp 11905 91
imp 11898 11906
all 11907
all 11908
all 11909
spec 2673 17 3234
spec 11910 5 11911
spec 11891 210 11912
spec 11875 99 11913
spec 11845 11180 11914
mp 11816 11915 3234
= 322 321
imp 11917 76
all 11918
imp 11919 76
= 3267 396
imp 11921 76
all 11922
imp 11923 76
s 2565
= 7 11925
imp 11926 76
all 11927
imp 11928 76
* 1 11925
+ 11930 5
= 114 11931
imp 11932 76
all 11933
imp 11934 76
imp 11935 76
imp 11929 11936
imp 11937 76
= 2760 11818
imp 11939 76
all 11940
imp 11941 76
+ 11823 2758
= 114 11943
imp 11944 76
all 11945
imp 11946 76
imp 11947 76
imp 11942 11948
imp 11949 76
imp 11938 11950
imp 11924 11951
imp 10945 11657
all 11953
spec 11954 114 3234
spec 11952 1 11955
spec 79 210 3234
mp 11920 11956 11957
mp 11540 11958 3234
mp 11804 11916 11959
mp 11519 11789 11960
intro 11961
mp 11522 11564 11962
intro 11963
mp 11563 3234 11964
intro 11965
gen 11966
mp 11542 11556 11967
intro 11968
dne 11969
intro 11970
mp 2792 3234 3234
intro 11972
intro 11973
mp 2794 3234 11974
intro 11975
dne 11976
mp 2792 11971 11977
intro 11978
mp 2776 3234 3234
intro 11980
intro 11981
mp 2794 3234 11982
intro 11983
dne 11984
mp 2776 11979 11985
intro 11986
mp 2795 3234 3234
intro 11988
intro 11989
mp 2797 3234 11990
intro 11991
dne 11992
mp 2795 11987 11993
intro 11994
mp 277 3234 3234
intro 11996
intro 11997
mp 2797 3234 11998
intro 11999
dne 12000
mp 277 11995 12001
intro 12002
mp 2798 12003 3234
mp 11525 3234 12004
intro 12005
gen 12006
mp 2800 3234 12007
intro 12008
dne 12009
mp 11518 3234 12010
intro 12011
gen 12012
mp 2803 3234 12013
intro 12014
dne 12015
intro 12016
gen 12017
gen 12018
gen 12019
mp 2851 11517 12020
intro 12021
imp 2650 76
all 12023
* 232 1
+ 12025 5
= 12026 17
imp 12027 76
all 12028
imp 12029 76
imp 12030 76
imp 2659 12031
imp 12032 76
imp 12033 76
all 12034
imp 12035 76
* 163 5
spec 2741 12037 3234
spec 12036 17 12038
imp 2667 76
all 12040
imp 12041 76
spec 12040 1 3234
= 12026 226
imp 12044 76
all 12045
imp 12046 76
imp 12047 76
imp 2659 12048
imp 12049 76
imp 12050 2667
* 146 226
s 12052
= 7 12053
imp 12054 76
all 12055
imp 12056 76
* 12053 1
+ 12058 5
= 12059 395
imp 12060 76
all 12061
imp 12062 76
imp 12063 76
imp 12057 12064
imp 12065 76
* 1 12053
+ 12067 5
= 395 12068
imp 12069 76
all 12070
imp 12071 76
imp 12072 76
imp 12057 12073
imp 12074 76
imp 12066 12075
all 12076
= 2643 478
imp 12078 76
all 12079
imp 12080 76
imp 12081 76
imp 288 12082
imp 12083 76
= 478 290
imp 12085 76
all 12086
imp 12087 76
imp 12088 76
imp 288 12089
imp 12090 76
imp 12084 12091
all 12092
all 12093
spec 2746 99 3234
spec 12094 17 12095
spec 12077 5 12096
spec 12051 1 12097
mp 2650 12098 3234
mp 297 12043 12099
intro 12100
mp 12042 3234 12101
intro 12102
gen 12103
mp 12024 12039 12104
intro 12105
dne 12106
gen 12107
gen 12108
gen 12109
mp 2753 12022 12110
intro 12111
mp 288 3234 3234
intro 12113
intro 12114
mp 2649 3234 12115
intro 12116
dne 12117
mp 288 3234 12118
mp 2647 3234 3234
intro 12120
intro 12121
mp 2649 3234 12122
intro 12123
dne 12124
spec 240 1 3234
= 226 1
* 232 5
+ 12128 17
= 12129 42
= 12025 237
spec 59 284 3234
spec 12131 1 12132
refl 2643
law 12134
subst 12130 2642 289 12133 12135
= 1 12129
subst 12137 2643 114 3234 12135
subst 12127 2643 290 12136 12138
mp 291 12126 12139
intro 12140
mp 242 3234 12141
intro 12142
gen 12143
mp 2646 12125 12144
intro 12145
dne 12146
mp 294 12119 12147
intro 12148
intro 12149
gen 12150
gen 12151
gen 12152
gen 12153
mp 2747 12112 12154
intro 12155
= 2628 146
imp 12157 76
all 12158
imp 12159 76
imp 12160 76
imp 2627 12161
imp 12162 76
imp 12163 76
all 12164
imp 12165 76
imp 2740 12166
all 12167
= 7 146
imp 12169 76
all 12170
imp 12171 76
* 146 1
+ 12173 5
= 12174 0
imp 12175 76
all 12176
imp 12177 76
imp 12178 76
imp 12172 12179
imp 12180 76
imp 12181 76
all 12182
imp 12183 76
ind 2740
+ 51 0
= 12186 0
imp 12187 76
all 12188
imp 12189 76
imp 12190 76
imp 2729 12191
imp 12192 76
spec 12182 0 3234
spec 2729 1 3234
mp 2729 3234 12195
* 163 0
+ 12197 0
= 12198 0
spec 12188 0 3234
* 6 0
+ 12201 0
= 12202 1
mul0 163
law 12204
add0 12197
law 12206
subst 12203 12197 0 12205 12207
mp 12199 12200 12208
intro 12209
mp 12190 12196 12210
intro 12211
mp 12193 12194 12212
intro 12213
mp 12184 12185 12214
= 7 210
imp 12216 76
all 12217
imp 12218 76
+ 2599 5
= 12220 208
imp 12221 76
all 12222
imp 12223 76
imp 12224 76
imp 12219 12225
imp 12226 76
imp 12227 76
all 12228
imp 12229 76
mp 2734 3234 3234
intro 12231
intro 12232
mp 2736 3234 12233
intro 12234
dne 12235
* 321 1
+ 12237 5
= 12238 210
imp 12239 76
all 12240
imp 12241 76
imp 12242 76
imp 2873 12243
imp 12244 76
imp 12245 76
all 12246
imp 12247 76
= 6 208
imp 12249 76
+ 301 1
= 12251 210
imp 12252 76
all 12253
imp 12254 76
+ 2599 146
= 12256 208
imp 12257 76
all 12258
imp 12259 76
imp 12260 76
imp 12255 12261
imp 12262 76
spec 12246 6 3234
= 147 210
imp 12265 76
all 12266
imp 12267 76
= 146 1
imp 12269 76
+ 522 1
= 12271 5
imp 12272 76
all 12273
imp 12274 76
imp 12270 12275
imp 11754 12276
spec 185 6 3234
spec 12277 208 12278
mp 12268 12279 3234
mp 12250 12280 3234
mp 12255 3234 12281
+ 2615 6
= 12283 146
spec 12258 1 3234
+ 211 146
= 12286 1
s 2628
+ 211 17
s 12289
= 12290 163
refl 12288
law 12292
subst 12291 2628 17 3234 12293
addS 2615 5
law 12295
subst 12287 12288 146 12294 12296
mp 12284 12285 12297
intro 12298
mp 12260 12282 12299
intro 12300
mp 12263 12264 12301
intro 12302
mp 12248 3234 12303
intro 12304
= 192 210
imp 12306 76
all 12307
imp 12308 76
+ 2599 0
= 12310 208
imp 12311 76
all 12312
imp 12313 76
imp 12314 76
imp 12309 12315
imp 12316 76
spec 12246 0 3234
spec 2729 99 3234
mp 12309 3234 12319
* 208 163
+ 12321 0
= 12322 146
spec 12312 163 3234
* 210 6
+ 12325 0
= 12326 1
+ 2615 208
+ 211 210
= 12329 1
+ 57 1
+ 57 146
= 12331 12332
= 1 210
= 1 146
refl 6
law 12336
subst 12335 6 208 3234 12337
refl 208
law 12339
subst 12334 208 6 12338 12340
+ 51 6
refl 12342
law 12343
subst 12333 6 208 12341 12344
subst 12330 12283 146 12297 12345
mulS 208 1
law 12347
add0 12321
law 12349
subst 12327 12321 12328 12348 12350
subst 12327 12328 146 12346 12351
mp 12323 12324 12352
intro 12353
mp 12314 12320 12354
intro 12355
mp 12317 12318 12356
intro 12357
mp 12248 3234 12358
intro 12359
mp 12250 12305 12360
intro 12361
dne 12362
mp 12248 3234 12363
intro 12364
gen 12365
mp 2733 12236 12366
intro 12367
dne 12368
intro 12369
mp 2627 3234 3234
intro 12371
intro 12372
mp 2736 3234 12373
intro 12374
dne 12375
mp 2627 12370 12376
mp 12230 3234 12377
intro 12378
gen 12379
mp 2739 3234 12380
intro 12381
dne 12382
intro 12383
gen 12384
mp 12168 12215 12385
gen 12386
mp 2742 12156 12387
intro 12388
imp 84 2729
spec 153 0 3234
spec 12390 1 12391
spec 84 1 3234
mp 84 12392 12393
gen 12394
mp 2730 12389 12395
intro 12396
= 5 191
= 17 191
= 360 11613
imp 12400 76
all 12401
imp 12402 76
+ 11618 114
= 99 12404
imp 12405 76
all 12406
imp 12407 76
imp 12408 76
imp 12403 12409
imp 12410 76
= 7 11613
imp 12412 76
all 12413
imp 12414 76
+ 11618 5
= 99 12416
imp 12417 76
all 12418
imp 12419 76
imp 12420 76
imp 12415 12421
imp 12422 76
imp 12423 3242
imp 12411 12424
* 191 99
s 12426
= 147 12427
imp 12428 76
all 12429
imp 12430 76
* 1 12427
+ 12432 17
= 114 12433
imp 12434 76
all 12435
imp 12436 76
imp 12437 76
imp 12431 12438
imp 12439 76
= 7 12427
imp 12441 76
all 12442
imp 12443 76
+ 12432 5
= 114 12445
imp 12446 76
all 12447
imp 12448 76
imp 12449 76
imp 12444 12450
imp 12451 76
imp 12452 91
imp 12440 12453
all 12454
= 395 238
imp 12456 76
all 12457
imp 12458 76
imp 12459 76
imp 236 12460
imp 12461 76
= 395 2660
imp 12463 76
all 12464
imp 12465 76
imp 12466 76
imp 2659 12467
imp 12468 76
imp 12469 91
imp 12462 12470
all 12471
all 12472
all 12473
spec 2673 5 3234
spec 12474 1 12475
spec 2671 0 12476
spec 12455 17 12477
spec 12425 191 12478
mp 2709 12479 3234
mp 277 12480 3234
intro 12481
mp 2709 3234 3234
intro 12483
intro 12484
mp 2711 3234 12485
intro 12486
dne 12487
mp 2709 12482 12488
intro 12489
mp 2697 3234 3234
intro 12491
intro 12492
mp 2711 3234 12493
intro 12494
dne 12495
mp 2697 12490 12496
intro 12497
mp 2712 3234 3234
intro 12499
intro 12500
mp 2714 3234 12501
intro 12502
dne 12503
mp 2712 12498 12504
intro 12505
mp 2714 3234 11998
intro 12507
dne 12508
mp 277 12506 12509
intro 12510
mp 2715 12511 3234
mp 12399 3234 12512
intro 12513
gen 12514
mp 2717 3234 12515
intro 12516
dne 12517
mp 12398 3234 12518
intro 12519
gen 12520
mp 2720 3234 12521
intro 12522
dne 12523
intro 12524
gen 12525
gen 12526
mp 2725 12397 12527
intro 12528
+ 12025 17
= 12530 226
imp 12531 76
all 12532
imp 12533 76
imp 12534 76
imp 236 12535
imp 12536 76
* 210 226
s 12538
= 209 12539
imp 12540 76
all 12541
imp 12542 76
* 12539 1
+ 12544 99
= 12545 395
imp 12546 76
all 12547
imp 12548 76
imp 12549 76
imp 12543 12550
imp 12551 76
= 7 12539
imp 12553 76
all 12554
imp 12555 76
+ 12544 5
= 12557 395
imp 12558 76
all 12559
imp 12560 76
imp 12561 76
imp 12556 12562
imp 12563 76
imp 12564 11050
imp 12552 12565
* 321 395
s 12567
= 147 12568
imp 12569 76
all 12570
imp 12571 76
* 12568 1
+ 12573 17
= 12574 478
imp 12575 76
all 12576
imp 12577 76
imp 12578 76
imp 12572 12579
imp 12580 76
= 7 12568
imp 12582 76
all 12583
imp 12584 76
+ 12573 5
= 12586 478
imp 12587 76
all 12588
imp 12589 76
imp 12590 76
imp 12585 12591
imp 12592 76
imp 12593 91
imp 12581 12594
all 12595
= 2616 260
imp 12597 76
all 12598
imp 12599 76
imp 12600 76
imp 2614 12601
imp 12602 76
= 2628 260
imp 12604 76
all 12605
imp 12606 76
imp 12607 76
imp 2627 12608
imp 12609 76
imp 12610 91
imp 12603 12611
all 12612
all 12613
spec 2640 114 3234
spec 12614 283 12615
spec 12596 5 12616
spec 12566 1 12617
* 1 12539
+ 12619 5
= 395 12620
imp 12621 76
all 12622
imp 12623 76
imp 12624 76
imp 12556 12625
imp 12626 76
imp 12627 12564
* 11705 1
+ 12629 5
= 12630 478
imp 12631 76
all 12632
imp 12633 76
imp 12634 76
imp 11709 12635
imp 12636 76
imp 11718 12637
all 12638
= 260 290
imp 12640 76
all 12641
imp 12642 76
imp 12643 76
imp 288 12644
imp 12645 76
= 2643 260
imp 12647 76
all 12648
imp 12649 76
imp 12650 76
imp 288 12651
imp 12652 76
imp 12646 12653
all 12654
all 12655
spec 2654 114 3234
spec 12656 99 12657
spec 12639 17 12658
spec 12628 5 12659
mp 245 12660 3234
mp 12537 12618 12661
spec 12628 1 12659
mp 2667 12663 3234
mp 12050 12662 12664
intro 12665
intro 12666
gen 12667
gen 12668
gen 12669
gen 12670
gen 12671
mp 2674 12529 12672
intro 12673
mp 296 3234 12115
intro 12675
dne 12676
mp 288 3234 12677
mp 294 3234 3234
intro 12679
intro 12680
mp 296 3234 12681
intro 12682
dne 12683
spec 12532 1 3234
= 12129 1
= 1 226
refl 114
law 12688
subst 12687 114 290 3234 12689
subst 12686 290 114 12690 12136
mp 2644 12685 12691
intro 12692
mp 12534 3234 12693
intro 12694
gen 12695
mp 293 12684 12696
intro 12697
dne 12698
mp 2647 12678 12699
intro 12700
intro 12701
gen 12702
gen 12703
gen 12704
gen 12705
mp 2655 12674 12706
intro 12707
imp 2601 76
all 12709
= 2597 12289
+ 1 114
+ 1 99
= 12712 12713
= 114 99
imp 12714 12715
+ 1 226
= 12717 13
= 226 5
imp 12718 12719
all 12720
spec 46 99 3234
spec 12721 17 12722
spec 12716 211 12723
+ 11526 114
= 12725 1
= 395 1
+ 12237 99
+ 11526 99
= 12728 12729
= 1 17
= 8 99
imp 12732 76
all 12733
imp 12734 76
imp 12735 11050
imp 108 12736
spec 189 5 3234
spec 12737 1 12738
= 209 321
imp 12740 76
all 12741
imp 12742 76
= 360 396
imp 12744 76
all 12745
imp 12746 76
+ 1847 99
= 12748 395
+ 12237 114
= 12750 395
imp 12751 174
imp 12749 12752
imp 12747 12753
+ 397 114
= 12755 478
* 396 1
+ 12757 226
= 12758 478
imp 12759 174
imp 12756 12760
imp 1842 12761
all 12762
= 3267 897
imp 12764 76
all 12765
imp 12766 76
+ 480 226
= 12768 260
* 479 1
+ 12770 17
= 12771 260
imp 12772 174
imp 12769 12773
imp 12767 12774
all 12775
all 12776
= 360 2026
imp 12778 76
all 12779
imp 12780 76
+ 1185 99
= 12782 454
* 897 1
+ 12784 17
= 12785 454
imp 12786 174
imp 12783 12787
imp 12781 12788
all 12789
all 12790
all 12791
= 2597 575
= 2600 575
imp 12794 174
imp 12793 12795
imp 2596 12796
all 12797
all 12798
all 12799
all 12800
spec 2609 226 3234
spec 12801 114 12802
spec 12792 17 12803
spec 12777 99 12804
spec 12763 1 12805
spec 12754 5 12806
mp 12743 12807 3234
mp 2601 12808 3234
mp 2598 12809 3234
mp 95 12739 12810
= 322 396
imp 12812 76
all 12813
imp 12814 76
= 12725 395
= 12728 395
imp 12817 12735
imp 12816 12818
imp 12815 12819
= 3267 479
imp 12821 76
all 12822
imp 12823 76
+ 397 226
= 12825 478
+ 12757 114
= 12827 478
imp 12828 174
imp 12826 12829
imp 12824 12830
all 12831
= 3985 897
imp 12833 76
all 12834
imp 12835 76
+ 480 395
= 12837 260
imp 12838 12773
imp 12836 12839
all 12840
all 12841
spec 12792 99 12803
spec 12842 17 12843
spec 12832 5 12844
spec 12820 1 12845
mp 2596 12846 3234
mp 2598 12847 3234
mp 2601 12848 3234
mp 174 12811 12849
refl 5
law 12851
subst 12731 5 1 12850 12852
subst 3247 1 5 12853 3602
refl 12289
law 12855
subst 12730 5 1 12854 12856
= 1 12748
refl 2600
law 12859
subst 12858 2600 226 3234 12860
subst 12727 2600 12289 12857 12861
subst 12726 226 12289 12862 3234
mp 12711 12724 12863
mp 11374 3234 12864
intro 12865
gen 12866
mp 12710 3234 12867
intro 12868
dne 12869
mp 37 3234 12870
intro 12871
gen 12872
mp 2619 3234 12873
intro 12874
dne 12875
intro 12876
mp 2632 3234 3234
intro 12878
intro 12879
mp 2634 3234 12880
intro 12881
dne 12882
mp 2632 12877 12883
intro 12884
mp 2634 3234 12373
intro 12886
dne 12887
mp 2627 12885 12888
intro 12889
mp 2635 12890 3234
intro 12891
mp 2620 3234 3234
intro 12893
intro 12894
mp 2622 3234 12895
intro 12896
dne 12897
mp 2620 12892 12898
intro 12899
mp 2614 3234 3234
intro 12901
intro 12902
mp 2622 3234 12903
intro 12904
dne 12905
mp 2614 12900 12906
intro 12907
mp 2623 12908 3234
intro 12909
intro 12910
gen 12911
gen 12912
gen 12913
gen 12914
mp 2641 12708 12915
intro 12916
s 12725
+ 12918 1
= 12919 12725
imp 12920 76
all 12921
imp 12922 76
spec 159 2597 3234
+ 12748 1
= 12925 12725
imp 12926 76
all 12927
imp 12928 76
= 12919 12748
imp 12930 76
all 12931
imp 12932 76
+ 2565 226
s 12934
+ 12935 1
* 396 17
+ 12937 114
= 12936 12938
imp 12939 76
all 12940
imp 12941 76
+ 12938 1
= 12943 5
imp 12944 76
all 12945
imp 12946 76
= 12936 5
imp 12948 76
all 12949
imp 12950 76
imp 12947 12951
imp 12942 12952
* 479 114
+ 12954 395
s 12955
+ 12956 1
= 12957 17
imp 12958 76
all 12959
imp 12960 76
= 12957 5
imp 12962 76
all 12963
imp 12964 76
imp 95 12965
imp 12961 12966
all 12967
s 2597
spec 112 12969 3234
spec 12968 2600 12970
spec 12953 2597 12971
+ 11526 321
+ 12973 1
= 12974 12748
imp 12975 76
all 12976
imp 12977 76
= 12919 12973
imp 12979 76
all 12980
imp 12981 76
+ 2565 396
= 12936 12983
imp 12984 76
all 12985
imp 12986 76
+ 12983 1
= 12988 5
imp 12989 76
all 12990
imp 12991 76
imp 12992 12951
imp 12987 12993
spec 12968 12329 12970
spec 12994 2600 12995
+ 11526 210
+ 12997 1
= 12998 12973
imp 12999 76
all 13000
imp 13001 76
= 12919 12997
imp 13003 76
all 13004
imp 13005 76
+ 2565 321
= 12936 13007
imp 13008 76
all 13009
imp 13010 76
+ 13007 1
= 13012 5
imp 13013 76
all 13014
imp 13015 76
imp 13016 12951
imp 13011 13017
+ 211 208
spec 12968 13019 12970
spec 13018 12329 13020
= 12969 13019
= 12918 1
imp 13023 12951
spec 97 12969 3234
spec 13024 13019 13025
= 1 12997
addS 211 99
law 13028
refl 13019
law 13030
subst 13027 13019 12969 13029 13031
mp 13022 13026 13032
mp 13006 13021 13033
+ 11526 1
= 13035 11526
imp 13036 76
all 13037
imp 13038 76
+ 2565 1
= 13040 2565
imp 13041 76
all 13042
imp 13043 76
= 322 5
imp 13045 76
all 13046
imp 13047 76
+ 2565 5
= 13012 13049
imp 13050 76
all 13051
imp 13052 76
imp 13048 13053
imp 13044 13054
+ 12954 1
= 13056 12954
imp 13057 76
all 13058
imp 13059 76
+ 12954 17
+ 13061 1
+ 12954 5
= 13062 13063
imp 13064 76
all 13065
imp 13066 76
imp 95 13067
imp 13060 13068
all 13069
* 897 226
+ 13071 1
= 13072 99
imp 13073 76
all 13074
imp 13075 76
+ 13071 17
+ 13077 1
= 13078 122
imp 13079 76
all 13080
imp 13081 76
imp 95 13082
imp 13076 13083
all 13084
all 13085
spec 131 211 3234
spec 13086 211 13087
spec 13070 208 13088
spec 13055 210 13089
spec 79 211 3234
mp 13039 13090 13091
mp 2596 13092 3234
mp 13002 13034 13093
mp 12982 12996 13094
+ 1847 1
= 13096 12748
imp 13097 76
all 13098
imp 13099 76
= 12974 1847
imp 13101 76
all 13102
imp 13103 76
= 12988 12937
imp 13105 76
all 13106
imp 13107 76
+ 12937 1
= 13109 5
imp 13110 76
all 13111
imp 13112 76
imp 13113 12992
imp 13108 13114
+ 12954 479
+ 13116 1
= 13117 17
imp 13118 76
all 13119
imp 13120 76
= 13117 5
imp 13122 76
all 13123
imp 13124 76
imp 95 13125
imp 13121 13126
all 13127
spec 112 12329 3234
spec 13128 2599 13129
spec 13115 2600 13130
* 321 146
+ 13132 1
= 13133 1847
imp 13134 76
all 13135
imp 13136 76
= 12974 13132
imp 13138 76
all 13139
imp 13140 76
* 396 208
= 12988 13142
imp 13143 76
all 13144
imp 13145 76
+ 13142 1
= 13147 5
imp 13148 76
all 13149
imp 13150 76
imp 13151 12992
imp 13146 13152
spec 13128 12325 13129
spec 13153 2599 13154
= 12329 12325
= 12973 1
imp 13157 12992
spec 97 12329 3234
spec 13158 12325 13159
= 1 13132
mulS 210 5
law 13162
refl 12325
law 13164
subst 13161 12325 12329 13163 13165
mp 13156 13160 13166
mp 13141 13155 13167
= 13147 397
imp 13169 76
all 13170
imp 13171 76
imp 11754 13172
imp 11924 13173
= 3985 479
imp 13175 76
all 13176
imp 13177 76
* 479 17
+ 13179 1
= 13180 480
imp 13181 76
all 13182
imp 13183 76
imp 95 13184
imp 13178 13185
all 13186
= 9285 99
imp 13188 76
all 13189
imp 13190 76
* 897 17
+ 13192 1
= 13193 135
imp 13194 76
all 13195
imp 13196 76
imp 95 13197
imp 13191 13198
all 13199
all 13200
spec 144 210 3234
spec 13201 210 13202
spec 13187 6 13203
spec 13174 1 13204
mp 11920 13205 11957
mp 182 13206 3234
mp 13137 13168 13207
mp 13104 13131 13208
= 2600 2600
spec 13098 17 3234
mp 13210 13211 12860
intro 13212
mp 13100 13209 13213
mp 12978 13095 13214
mp 12933 12972 13215
= 2600 2597
= 12748 1
imp 13218 12947
spec 97 2600 3234
spec 13219 2597 13220
= 1 12725
refl 2597
law 13223
subst 13222 2597 226 3234 13224
subst 13218 226 2597 13225 3234
mp 13217 13221 13226
mp 12929 13216 13227
mp 12923 12924 13228
intro 13229
imp 174 76
spec 2591 1 3234
spec 2590 5 13232
mp 13231 13233 3234
mp 182 13230 13234
intro 13235
dne 13236
intro 13237
intro 13238
intro 13239
gen 13240
gen 13241
gen 13242
gen 13243
gen 13244
gen 13245
mp 2610 12917 13246
intro 13247
imp 3247 76
spec 185 1 3234
spec 184 5 13250
imp 108 76
imp 13252 12735
spec 176 5 3234
spec 13253 1 13254
mp 170 13255 3234
mp 174 13251 13256
imp 11050 108
spec 97 5 3234
spec 13258 1 13259
subst 3247 1 5 3234 3602
mp 91 13260 13261
mp 95 3234 13262
intro 13263
mp 13249 13257 13264
intro 13265
gen 13266
gen 13267
mp 2592 13248 13268
intro 13269
mp 2585 13270 10939
intro 13271
mp 1838 13272 10939
intro 13273
mp 570 13274 10939
intro 13275
= 147 17
imp 13277 76
all 13278
imp 13279 76
spec 159 5 3234
= 209 17
imp 13282 76
all 13283
imp 13284 76
imp 95 11754
imp 13285 13286
spec 11767 1 11768
spec 13287 5 13288
imp 11050 76
imp 13290 11754
imp 108 13291
spec 185 5 3234
spec 13292 1 13293
mp 95 13294 3234
mp 178 13295 3234
mp 182 13289 13296
mp 174 13297 3234
mp 13280 13281 13298
intro 13299
dne 13300
intro 13301
intro 13302
gen 13303
gen 13304
mp 190 13276 13305
intro 13306
spec 168 1 3234
mp 162 13308 3234
= 360 99
imp 13310 76
all 13311
imp 13312 76
spec 13311 1 3234
+ 210 5
= 13315 1
= 1 120
refl 122
law 13318
subst 13317 122 17 3234 13319
subst 11378 17 122 13320 11386
= 13315 115
subst 12731 5 163 3234 12852
+ 191 12713
+ 99 163
+ 114 6
= 1 13326
= 13326 1
+ 99 192
+ 191 5
+ 114 13330
= 13331 1
+ 191 100
+ 114 5
+ 191 13334
= 13335 192
= 115 12712
spec 15 99 3234
spec 13337 1 13338
refl 13333
law 13340
subst 13336 100 12713 13339 13341
+ 114 192
+ 191 115
= 13343 13344
+ 226 8
+ 5 255
= 13346 13347
all 13348
spec 34 99 3234
spec 13349 191 13350
spec 13345 1 13351
subst 13332 13333 13324 13342 13352
= 13326 115
= 6 1
+ 1 191
spec 15 1 3234
spec 14 191 13357
+ 5 191
= 1 13359
= 13359 1
+ 1 0
s 13362
+ 5 0
s 13364
= 13365 163
add0 1
law 13367
refl 13363
law 13369
subst 13366 13362 1 13368 13370
addS 1 0
law 13372
subst 13361 13363 163 13371 13373
refl 13356
law 13375
subst 13360 13356 163 13374 13376
subst 13355 13356 192 13358 13377
refl 13325
law 13379
subst 13354 163 192 13378 13380
subst 13328 13329 13324 13353 13381
subst 13327 13325 13324 13382 13380
+ 191 99
+ 13384 1
+ 191 114
+ 13386 5
= 13387 1
+ 13386 1
= 13389 13344
+ 13330 1
+ 191 8
= 13391 13392
all 13393
spec 23 191 3234
spec 13394 99 13395
spec 13390 1 13396
subst 13388 13333 13324 13342 13397
= 13315 13
= 210 1
+ 99 191
spec 13337 191 13338
+ 114 191
= 1 13403
= 13403 1
+ 99 0
s 13406
+ 114 0
s 13408
= 13409 163
add0 99
law 13411
refl 13407
law 13413
subst 13410 13406 99 13412 13414
addS 99 0
law 13416
subst 13405 13407 208 13415 13417
refl 13401
law 13419
subst 13404 13401 208 13418 13420
subst 13400 13401 13384 13402 13421
refl 209
law 13423
subst 13399 208 13384 13422 13424
subst 13316 13385 13324 13398 13425
subst 13316 13324 13325 13383 13426
subst 13322 163 5 13323 13427
subst 13316 122 17 13321 13428
mp 13282 13314 13429
intro 13430
mp 13313 3234 13431
intro 13432
gen 13433
mp 166 13309 13434
intro 13435
dne 13436
mp 13285 3234 13437
intro 13438
= 99 100
subst 3247 1 0 3234 3602
= 1 13406
+ 17 0
add0 17
law 13444
refl 13443
law 13446
subst 13442 13443 17 13445 13447
subst 13440 0 1 13441 13448
subst 3242 25 5 3234 13449
mp 37 3234 13450
intro 13451
dne 13452
mp 13285 3234 13453
intro 13454
mp 162 13439 13455
intro 13456
dne 13457
mp 13285 3234 13458
intro 13459
gen 13460
mp 94 3234 13461
intro 13462
dne 13463
intro 13464
intro 13465
gen 13466
gen 13467
mp 186 13307 13468
intro 13469
imp 182 76
= 8 146
imp 13472 76
all 13473
imp 13474 76
imp 13471 13475
all 13476
imp 176 13477
all 13478
imp 84 76
= 8 0
imp 13481 76
all 13482
imp 13483 76
imp 13480 13484
all 13485
ind 176
mp 84 3234 12393
intro 13488
dne 13489
intro 13490
gen 13491
mp 13486 13487 13492
= 25 208
imp 13494 76
all 13495
imp 13496 76
= 8 210
imp 13498 76
all 13499
imp 13500 76
spec 153 1 3234
spec 152 17 13502
= 115 5
imp 13504 76
all 13505
imp 13506 76
imp 13507 76
= 8 114
imp 13509 76
all 13510
imp 13511 76
imp 13508 13512
spec 13513 1 3234
= 360 6
imp 13515 76
all 13516
imp 13517 76
imp 13507 13518
spec 153 17 3234
spec 13519 1 13520
mp 108 13521 3234
subst 11764 163 5 13323 13522
mp 13285 3234 13523
intro 13524
mp 13252 13514 13525
mp 12735 13503 13526
subst 13501 163 5 13323 13527
mp 13497 3234 13528
intro 13529
gen 13530
mp 166 13309 13531
intro 13532
dne 13533
mp 13475 3234 13534
intro 13535
= 8 208
imp 13537 76
all 13538
imp 13539 76
spec 84 6 3234
subst 13540 0 1 13441 13541
mp 13475 3234 13542
intro 13543
mp 162 13536 13544
intro 13545
dne 13546
intro 13547
gen 13548
intro 13549
gen 13550
mp 13479 13493 13551
mp 177 13470 13552
intro 13553
= 163 0
imp 13555 76
= 6 163
imp 13557 76
all 13558
imp 13559 76
imp 13556 13560
imp 168 13561
all 13562
= 0 0
imp 13564 76
= 0 163
imp 13566 76
all 13567
imp 13568 76
imp 13565 13569
ind 168
refl 0
law 13572
mp 13564 3234 13573
intro 13574
dne 13575
intro 13576
mp 13570 13571 13577
= 163 163
spec 13558 1 3234
refl 163
law 13581
mp 13579 13580 13582
intro 13583
intro 13584
intro 13585
gen 13586
mp 13563 13578 13587
mp 169 13554 13588
intro 13589
nz 1
law 13591
+ 5 163
= 13593 13364
+ 1 6
= 13595 13362
= 6 0
imp 13596 13597
+ 1 146
= 13599 13
= 146 5
imp 13600 13601
all 13602
spec 46 163 3234
spec 13603 0 13604
spec 13598 5 13605
+ 17 6
= 13607 1
+ 146 5
= 13609 1
= 1 13443
add0 5
law 13612
refl 13364
law 13614
subst 13611 13364 5 13613 13615
subst 13610 5 13364 13616 3234
+ 191 13
= 1 13609
+ 191 17
+ 13620 5
= 13621 1
+ 191 18
= 13623 192
= 25 42
spec 15 5 3234
spec 13625 1 13626
refl 13392
law 13628
subst 13624 8 13 13627 13629
+ 13620 1
+ 191 25
= 13631 13632
spec 13394 5 13395
spec 13633 1 13634
subst 13622 13392 13618 13630 13635
= 13609 13
spec 13625 191 13626
+ 17 191
= 1 13639
= 13639 1
s 13443
= 13642 163
refl 13365
law 13644
subst 13643 13364 5 13613 13645
addS 5 0
law 13647
subst 13641 13365 6 13646 13648
refl 13359
law 13650
subst 13640 13359 6 13649 13651
subst 12269 13359 13330 13638 13652
refl 7
law 13654
subst 13637 6 13330 13653 13655
subst 13610 13391 13618 13636 13656
subst 13619 7 13618 13657 13655
+ 5 192
+ 17 13330
= 13660 1
+ 17 192
= 13662 13632
+ 99 8
+ 5 100
= 13664 13665
all 13666
spec 34 5 3234
spec 13667 191 13668
spec 13663 1 13669
subst 13661 13392 13618 13630 13670
= 13607 25
refl 13593
law 13673
subst 13672 163 192 13378 13674
subst 13608 13659 13618 13671 13675
subst 13608 13618 7 13658 13676
subst 13608 7 13364 13617 13677
mp 13594 13606 13678
mp 13555 13592 13679
mp 76 3234 13680
intro 13681
gen 13682
mp 157 3234 13683
intro 13684
dne 13685
intro 13686
gen 13687
mp 160 13590 13688
intro 13689
= 209 146
imp 13691 76
all 13692
imp 13693 76
spec 13692 1 3234
+ 208 5
= 13696 163
= 1 122
refl 25
law 13699
subst 13698 25 5 3234 13700
subst 12731 5 25 13701 12852
= 13696 1
+ 191 42
s 25
s 122
= 1 13706
= 13706 1
+ 42 191
+ 5 99
+ 13710 191
= 13711 1
+ 1 13620
= 13659 13392
spec 34 1 3234
spec 33 191 13715
spec 13714 17 13716
+ 1 13639
+ 5 13401
= 13719 8
= 100 12713
spec 15 17 3234
spec 13721 191 13722
refl 13718
law 13724
subst 13720 13639 13620 13723 13725
+ 13710 1
= 13727 13665
spec 23 1 3234
spec 22 17 13729
spec 13728 191 13730
subst 13712 13718 13713 13726 13731
subst 13712 13713 13704 13717 13732
s 42
= 1 13711
+ 42 0
s 13736
+ 13710 0
s 13738
= 13739 163
add0 42
law 13741
refl 13737
law 13743
subst 13740 13736 42 13742 13744
addS 42 0
law 13746
subst 13712 13737 13734 13745 13747
refl 13709
law 13749
subst 13735 13709 13734 13748 13750
= 13706 163
spec 13721 1 13722
refl 13705
law 13754
subst 13752 25 42 13753 13755
subst 13708 13734 13709 13751 13756
subst 13708 13709 13704 13733 13757
subst 13707 13705 13704 13758 13755
+ 13384 5
= 13760 1
+ 191 122
= 13762 192
refl 13632
law 13764
subst 13763 25 42 13753 13765
= 13385 13333
spec 13394 17 13395
spec 13767 1 13768
subst 13761 13632 13704 13766 13769
= 13696 13
= 208 1
= 1 13401
= 13401 1
= 13407 163
refl 13642
law 13776
subst 13775 13443 17 13445 13777
addS 17 0
law 13779
subst 13774 13642 146 13778 13780
refl 13639
law 13782
subst 13773 13639 146 13781 13783
subst 13772 13639 13620 13723 13784
refl 147
law 13786
subst 13771 146 13620 13785 13787
subst 13703 13631 13704 13770 13788
subst 13703 13704 13705 13759 13789
subst 13697 25 5 13702 13790
mp 148 13695 13791
intro 13792
mp 13694 3234 13793
intro 13794
gen 13795
mp 94 3234 13796
intro 13797
dne 13798
intro 13799
gen 13800
gen 13801
mp 154 13690 13802
intro 13803
* 226 99
+ 13805 1
= 13806 133
imp 13807 76
all 13808
imp 13809 76
* 395 114
+ 13811 1
= 13812 13805
imp 13813 76
all 13814
imp 13815 76
* 5 99
* 114 1
+ 13817 13818
+ 13805 13819
= 13820 133
spec 13814 13819 3234
* 17 114
+ 13823 57
+ 13811 13824
= 13825 2840
+ 226 5
+ 395 17
= 1 13828
refl 13827
law 13830
subst 13829 13827 114 3234 13831
subst 12687 114 13827 13832 12689
* 13828 5
+ 13823 13834
+ 13811 13835
* 13828 1
= 13836 13837
= 1 13334
refl 100
law 13840
subst 13839 100 17 3234 13841
subst 11378 17 100 13842 11386
= 13836 1
* 99 226
+ 13817 13845
+ 11180 13846
+ 57 13847
* 13827 100
* 13828 13334
= 1 13850
= 13850 1
+ 5 226
* 13853 12713
+ 17 395
+ 5 114
* 13855 13856
= 13857 1
+ 57 13817
+ 11180 13845
+ 13859 13860
* 5 17
+ 13862 13823
* 114 395
+ 2679 13864
+ 13863 13865
= 13866 1
+ 13817 13860
+ 57 13868
+ 13823 13865
+ 13862 13870
+ 13862 1
= 13871 13872
+ 2679 1
+ 13823 13874
+ 13823 1
+ 2679 13876
= 13875 13877
+ 13845 8
+ 13845 1
+ 5 13880
= 13879 13881
all 13882
spec 34 13817 3234
spec 13883 11180 13884
spec 13878 13845 13885
refl 13869
law 13887
subst 13873 13868 13847 13886 13888
+ 13863 1
+ 13862 13876
= 13890 13891
* 17 99
+ 13893 5
+ 13894 1
+ 13893 8
= 13895 13896
all 13897
spec 23 57 3234
spec 13898 13817 13899
spec 13892 13860 13900
subst 13867 13869 13848 13889 13901
* 5 12713
* 226 12713
+ 13903 13904
* 17 13856
* 395 13856
+ 13906 13907
= 13908 1
+ 13859 13904
+ 13863 13907
= 13911 13890
= 13907 1
* 226 1
+ 13914 13805
* 395 5
+ 13916 13811
= 13917 1
+ 11180 13805
+ 2679 13811
= 13920 13874
* 395 1
= 13922 11233
spec 59 226 3234
spec 13923 99 13924
refl 13919
law 13926
subst 13921 13805 13845 13925 13927
+ 1 13811
= 13917 13929
spec 13923 1 13924
refl 13915
law 13932
subst 13930 13914 11180 13931 13933
subst 13918 13919 13860 13928 13934
* 395 8
+ 13916 13922
= 13936 13937
* 478 8
* 478 5
* 478 1
+ 13940 13941
= 13939 13942
all 13943
spec 67 226 3234
spec 13944 1 13945
spec 13938 99 13946
subst 13913 13915 13860 13935 13947
refl 13910
law 13949
subst 13912 13904 13860 13948 13950
+ 1 13907
= 13908 13952
= 13906 1
+ 52 13817
+ 62 13823
+ 1 13823
= 13956 13957
* 1 17
= 63 13959
spec 59 5 3234
spec 13960 1 13961
refl 13955
law 13963
subst 13958 52 57 13962 13964
* 99 8
* 99 1
+ 135 13967
= 13966 13968
all 13969
spec 67 5 3234
spec 13970 1 13971
spec 65 99 13972
subst 13954 13955 13859 13965 13973
refl 13905
law 13975
subst 13953 13903 13859 13974 13976
subst 13909 13910 13861 13951 13977
* 13855 1
+ 63 13922
= 13979 13980
* 122 1
+ 13967 52
= 13982 13983
all 13984
spec 73 5 3234
spec 13985 226 13986
spec 13981 12713 13987
subst 13858 13905 13861 13978 13988
subst 13858 13861 13848 13902 13989
* 13853 100
* 13855 13334
= 13992 13979
refl 13991
law 13994
subst 13993 100 12713 13339 13995
* 1 13334
= 13850 13997
+ 1 395
= 1068 13999
spec 15 226 3234
spec 14000 5 14001
refl 13849
law 14003
subst 13998 13827 13853 14002 14004
subst 13852 13991 13854 13996 14005
subst 13852 13854 13848 13990 14006
subst 13851 13849 13848 14007 14004
+ 11180 13817
+ 57 14009
+ 13845 14010
+ 2679 13823
+ 13862 14012
+ 13864 14013
= 14014 1
+ 13845 14009
+ 57 14016
+ 13864 14012
+ 13862 14018
= 14019 13872
= 14018 1
+ 13845 13817
+ 11180 14022
+ 13864 13823
+ 2679 14024
= 14025 13874
+ 13864 1
+ 1 13864
= 14027 14028
spec 15 13845 3234
spec 14029 13817 14030
refl 14023
law 14032
subst 14026 14022 13846 14031 14033
+ 13864 13874
+ 2679 14027
= 14035 14036
* 226 478
+ 14038 8
+ 14038 1
+ 5 14040
= 14039 14041
all 14042
spec 34 13845 3234
spec 14043 11180 14044
spec 14037 13817 14045
subst 14021 14023 13847 14034 14046
refl 14017
law 14048
subst 14020 14016 13847 14047 14049
+ 13864 13872
+ 13862 14027
= 14051 14052
spec 14043 57 14044
spec 14053 14009 14054
subst 14015 14017 13848 14050 14055
* 13827 1
+ 13817 14057
+ 13845 14058
+ 13864 13835
= 14060 14027
= 13835 1
+ 57 11180
+ 13817 14063
+ 13862 2679
+ 13823 14065
= 14066 1
+ 13817 11180
+ 57 14068
+ 13823 2679
+ 13862 14070
= 14071 13872
= 13876 13957
spec 15 13817 3234
spec 14073 11180 14074
refl 14069
law 14076
subst 14072 14068 14009 14075 14077
+ 13823 13872
= 14079 13891
spec 13883 57 13884
spec 14080 11180 14081
subst 14067 14069 14010 14078 14082
= 13835 13876
= 13834 1
* 13853 1
* 13855 5
= 14087 1
+ 52 13914
+ 62 13916
= 14090 1
+ 57 13914
+ 13862 13916
= 14093 13872
refl 14092
law 14095
subst 14094 13914 11180 13931 14096
+ 1 13916
= 14090 14098
refl 14089
law 14100
subst 14099 52 57 13962 14101
subst 14091 14092 14063 14097 14102
spec 13981 1 13987
subst 14088 14089 14063 14103 14104
= 13834 57
refl 14057
law 14107
subst 14106 13827 13853 14002 14108
subst 14085 14086 14063 14105 14109
refl 14058
law 14111
subst 14084 14057 14063 14110 14112
subst 14062 14064 14010 14083 14113
refl 14059
law 14115
subst 14061 14058 14010 14114 14116
+ 1 13835
= 13836 14118
+ 13805 14058
refl 14120
law 14121
subst 14119 13805 13845 13925 14122
subst 13844 14059 14011 14117 14123
subst 13844 14011 13848 14056 14124
subst 13844 13848 13849 14008 14125
subst 13838 100 17 13843 14126
subst 13826 13827 114 13833 14127
mp 13821 13822 14128
intro 14129
mp 13816 3234 14130
intro 14131
gen 14132
mp 103 3234 14133
intro 14134
dne 14135
mp 13810 3234 14136
intro 14137
gen 14138
mp 118 3234 14139
intro 14140
dne 14141
intro 14142
intro 14143
gen 14144
gen 14145
gen 14146
gen 14147
mp 145 13804 14148
intro 14149
+ 226 99
+ 14151 1
= 14152 120
imp 14153 76
all 14154
imp 14155 76
+ 395 114
+ 14157 1
= 14158 14151
imp 14159 76
all 14160
imp 14161 76
+ 14151 8
= 14163 120
spec 14160 8 3234
+ 14157 18
= 14166 12713
+ 13828 1
= 14166 14168
= 14166 1
+ 99 226
+ 5 14171
+ 1 14172
+ 13827 100
+ 13828 13334
= 1 14175
= 14175 1
+ 13853 12713
+ 13855 13856
= 14179 1
+ 1 14171
+ 5 14181
spec 13667 1 13668
spec 32 14171 14183
+ 226 12713
+ 5 14185
+ 395 13856
+ 17 14187
= 14188 25
= 14187 1
+ 1 14151
+ 5 14157
= 14192 8
spec 14000 99 14001
refl 14191
law 14195
subst 14193 14151 14171 14194 14196
+ 395 8
+ 5 1068
= 14198 14199
+ 478 8
+ 5 2033
= 14201 14202
all 14203
spec 34 226 3234
spec 14204 1 14205
spec 14200 99 14206
subst 14190 14191 14181 14197 14207
refl 14186
law 14209
subst 14189 14185 14181 14208 14210
+ 13855 1
+ 17 1068
= 14212 14213
+ 122 1
= 14215 13664
all 14216
spec 23 5 3234
spec 14217 226 14218
spec 14214 12713 14219
subst 14180 14186 14182 14211 14220
subst 14180 14182 14173 14184 14221
+ 13853 100
+ 13855 13334
= 14224 14212
refl 14223
law 14226
subst 14225 100 12713 13339 14227
+ 1 13334
= 14175 14229
refl 14174
law 14231
subst 14230 13827 13853 14002 14232
subst 14177 14223 14178 14228 14233
subst 14177 14178 14173 14222 14234
subst 14176 14174 14173 14235 14232
+ 14171 13
+ 114 395
+ 5 17
+ 14238 14239
= 14240 1
+ 1 13853
+ 99 14242
+ 5 13855
+ 114 14244
= 14245 1
+ 99 13853
+ 1 14247
+ 114 13855
+ 5 14249
= 14250 8
+ 114 25
+ 17 115
= 14252 14253
spec 13349 5 13350
spec 14254 226 14255
refl 14248
law 14257
subst 14251 14247 14172 14256 14258
+ 114 8
+ 5 115
= 14260 14261
spec 13349 1 13350
spec 14262 13853 14263
subst 14246 14248 14173 14259 14264
+ 226 13
+ 99 14266
+ 395 14239
+ 114 14268
= 14269 115
= 14268 1
+ 1 13827
+ 5 13828
= 14273 8
refl 14272
law 14275
subst 14274 13827 13853 14002 14276
spec 14200 5 14206
subst 14271 14272 14242 14277 14278
refl 14267
law 14280
subst 14270 14266 14242 14279 14281
+ 14238 1
+ 114 1068
= 14283 14284
+ 13827 1
= 14286 13346
all 14287
spec 23 99 3234
spec 14288 226 14289
spec 14285 13 14290
subst 14241 14267 14243 14282 14291
subst 14241 14243 14173 14265 14292
+ 14171 8
+ 14238 18
= 14295 14283
refl 14294
law 14297
subst 14296 8 13 13627 14298
+ 1 18
= 14166 14300
refl 14163
law 14302
subst 14301 14151 14171 14194 14303
subst 14170 14294 14237 14299 14304
subst 14170 14237 14173 14293 14305
subst 14170 14173 14174 14236 14306
subst 14169 100 17 13843 14307
subst 14167 13827 114 13833 14308
mp 14164 14165 14309
intro 14310
mp 14162 3234 14311
intro 14312
gen 14313
mp 103 3234 14314
intro 14315
dne 14316
mp 14156 3234 14317
intro 14318
gen 14319
mp 118 3234 14320
intro 14321
dne 14322
intro 14323
intro 14324
gen 14325
gen 14326
gen 14327
gen 14328
mp 132 14150 14329
intro 14330
= 115 17
imp 14332 76
all 14333
imp 14334 76
= 255 99
imp 14336 76
all 14337
imp 14338 76
= 14260 17
spec 14337 8 3234
+ 226 18
= 14342 1
= 14342 13
= 1 114
+ 226 17
= 1 14346
refl 13334
law 14348
subst 14347 13334 99 3234 14349
refl 99
law 14351
subst 14345 99 13334 14350 14352
+ 1 13856
+ 13334 1
+ 14346 5
= 1 14356
= 14356 1
+ 13856 1
+ 17 226
+ 14360 5
= 14361 1
+ 5 12712
spec 32 114 14183
+ 17 13827
= 14365 25
= 255 12717
spec 15 114 3234
spec 14367 1 14368
refl 14261
law 14370
subst 14366 115 12712 14369 14371
+ 14360 1
+ 17 255
= 14373 14374
spec 14217 114 14218
spec 14375 1 14376
subst 14362 14261 14363 14372 14377
subst 14362 14363 14354 14364 14378
= 14356 13
spec 14367 5 14368
refl 14355
law 14382
subst 14380 13334 13856 14381 14383
subst 14358 14359 14354 14379 14384
subst 14357 14355 14354 14385 14383
+ 114 13
+ 226 14239
= 14388 1
+ 5 14346
= 14390 8
refl 14229
law 14392
subst 14391 13334 13856 14381 14393
all 14200
spec 34 114 3234
spec 14395 1 14396
spec 13348 5 14397
subst 14389 14229 14354 14394 14398
= 14342 255
refl 14260
law 14401
subst 14400 8 13 13627 14402
subst 14343 14387 14354 14399 14403
subst 14343 14354 14355 14386 14404
subst 14344 13334 99 14353 14405
subst 14343 100 17 13843 14406
mp 14340 14341 14407
intro 14408
mp 14339 3234 14409
intro 14410
gen 14411
mp 103 3234 14412
intro 14413
dne 14414
mp 14335 3234 14415
intro 14416
gen 14417
mp 103 3234 14418
intro 14419
dne 14420
intro 14421
intro 14422
gen 14423
gen 14424
gen 14425
mp 113 14331 14426
intro 14427
= 13364 1
spec 93 0 3234
= 13443 1
subst 14431 5 1 3234 13613
mp 14429 14430 14432
intro 14433
intro 14434
gen 14435
gen 14436
mp 98 14428 14437
intro 14438
= 13356 163
spec 87 191 3234
= 1 6
subst 14442 163 192 13378 13582
subst 13361 192 163 14443 13358
mp 14440 14441 14444
intro 14445
gen 14446
mp 90 14439 14447
intro 14448
spec 82 1 3234
spec 3 1 3234
mp 3 14450 14451
intro 14452
gen 14453
mp 85 14449 14454
intro 14455
= 13362 1
spec 77 0 3234
mp 14457 14458 13368
intro 14459
gen 14460
mp 80 14456 14461
intro 14462
+ 99 17
* 14464 5
= 14465 1
* 1 18
* 5 14464
= 14468 1
+ 13959 57
+ 13817 13862
= 14471 1
+ 63 57
+ 135 13862
+ 135 1
= 14474 14475
spec 59 1 3234
spec 58 5 14477
refl 14473
law 14479
subst 14476 57 52 14478 14480
+ 1 13862
= 14471 14482
spec 58 17 14477
refl 14470
law 14485
subst 14483 13959 63 14484 14486
subst 14472 14473 70 14481 14487
* 5 100
+ 13817 52
= 14489 14490
spec 67 1 3234
spec 66 17 14492
spec 14491 5 14493
subst 14469 14470 70 14488 14494
* 14464 1
* 1 14464
= 14496 14497
spec 59 18 3234
spec 14498 1 14499
subst 14466 14467 70 14495 14500
gen 14501
gen 14502
gen 14503
mp 74 14463 14504
intro 14505
* 17 13593
* 17 163
+ 62 14508
= 14507 14509
imp 65 14510
all 14511
* 5 13362
* 5 0
+ 52 14514
= 14513 14515
ind 65
* 17 13364
= 14518 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 14522 14523
* 17 0
= 1 14525
mul0 5
law 14527
refl 14514
law 14529
subst 14526 14514 0 14528 14530
refl 14521
law 14532
subst 14524 0 14514 14531 14533
= 1 14522
add0 52
law 14536
subst 14535 14521 52 14537 14533
subst 14520 14521 14515 14534 14538
= 14518 63
refl 14513
law 14541
subst 14540 13362 1 13368 14542
subst 14519 52 14515 14539 14543
mp 14516 14517 14544
* 99 13607
= 14546 1
* 17 9
* 99 520
= 14549 1
+ 61 17
* 99 18
+ 14552 99
= 14553 1
+ 64 17
+ 913 135
+ 14556 99
= 14557 1
+ 63 17
+ 62 14559
+ 135 99
+ 913 14561
+ 913 1
= 14562 14563
* 99 6
= 1 14565
mulS 17 1
law 14567
refl 14508
law 14569
subst 14566 14508 14559 14568 14570
refl 14560
law 14572
subst 14564 14559 14508 14571 14573
+ 14556 1
+ 913 14475
= 14575 14576
* 114 99
+ 14578 5
+ 14579 1
+ 14578 8
= 14580 14581
all 14582
spec 23 62 3234
spec 14583 63 14584
spec 14577 17 14585
subst 14558 14560 14509 14574 14586
= 14553 12713
refl 14551
law 14589
subst 14588 61 64 3234 14590
subst 14554 14555 14509 14587 14591
mulS 17 8
law 14593
subst 14550 14551 14509 14592 14594
= 14546 13967
addS 5 1
law 14597
refl 14507
law 14599
subst 14596 13593 9 14598 14600
subst 14547 14548 14509 14595 14601
intro 14602
gen 14603
mp 14512 14545 14604
gen 14605
gen 14606
mp 68 14506 14607
intro 14608
* 5 163
= 14610 12037
imp 58 14611
all 14612
* 1 0
= 14614 48
ind 58
= 14514 1
* 0 5
= 1 14618
spec 49 1 3234
refl 48
law 14621
subst 14619 48 0 14620 14622
mul0 1
law 14624
subst 14617 0 48 14623 14625
mp 14615 14616 14626
* 17 6
= 14628 1
+ 52 5
+ 62 17
= 14631 1
+ 57 5
* 6 17
= 1 14634
spec 55 1 3234
spec 54 5 14636
refl 12037
law 14638
subst 14635 12037 14633 14637 14639
= 14631 42
refl 14630
law 14642
subst 14641 52 57 3234 14643
subst 14632 14633 12037 14640 14644
mulS 5 1
law 14646
subst 14629 14630 12037 14645 14647
intro 14648
gen 14649
mp 14613 14627 14650
gen 14651
mp 60 14609 14652
intro 14653
* 6 163
+ 14610 163
= 14655 14656
imp 54 14657
all 14658
+ 14614 0
= 12197 14660
ind 54
= 12201 1
= 0 1
+ 14514 0
= 1 14665
add0 14614
law 14667
refl 14660
law 14669
subst 14666 14660 14614 14668 14670
= 1 14514
refl 14614
law 14673
subst 14672 14614 0 14625 14674
subst 14664 14614 14660 14671 14675
subst 14663 0 14660 14676 12205
mp 14661 14662 14677
* 146 6
= 14679 1
+ 298 146
= 14681 1
+ 53 6
+ 62 5
+ 14684 146
= 14685 1
+ 53 5
s 14687
+ 14684 17
s 14689
= 14690 1
+ 14630 1
s 14692
+ 14631 5
s 14694
= 14695 1
+ 14630 163
+ 14631 6
= 14698 13595
= 1 14628
refl 14610
law 14701
subst 14700 14610 14630 14647 14702
refl 14697
law 14704
subst 14699 14630 14610 14703 14705
= 1 14698
addS 14630 1
law 14708
subst 14707 14697 14693 14709 14705
subst 14696 14697 14656 14706 14710
= 14690 163
+ 14684 1
+ 14523 5
= 14713 14714
+ 913 5
+ 14716 1
+ 14563 5
= 14717 14718
all 14719
spec 29 52 3234
spec 14720 1 14721
spec 14715 5 14722
refl 14688
law 14724
subst 14712 14687 14692 14723 14725
subst 14691 14693 14656 14711 14726
addS 53 5
law 14728
subst 14686 14688 14656 14727 14729
= 14681 13599
subst 14731 51 53 3234 12344
subst 14682 14683 14656 14730 14732
mulS 6 1
law 14734
subst 14680 12342 14656 14733 14735
intro 14736
gen 14737
mp 14659 14678 14738
gen 14739
mp 56 14654 14740
intro 14741
* 0 163
= 14743 0
imp 49 14744
all 14745
* 0 0
= 14747 0
ind 49
mul0 0
law 14750
mp 14748 14749 14751
* 0 6
= 14753 1
+ 48 0
+ 14618 0
= 14756 1
add0 48
law 14758
subst 14757 48 0 3234 14759
mulS 0 1
law 14761
subst 14754 14755 0 14760 14762
intro 14763
gen 14764
mp 14746 14752 14765
mp 50 14742 14766
intro 14767
= 100 25
imp 14769 11374
= 115 8
= 114 5
imp 14771 14772
all 14773
spec 40 17 3234
spec 14774 5 14775
spec 14770 1 14776
= 122 1
= 13710 1
spec 14 5 13357
subst 14779 13 8 14780 3234
subst 14778 42 8 14781 13753
mp 36 14777 14782
intro 14783
gen 14784
gen 14785
gen 14786
mp 47 14768 14787
intro 14788
+ 17 163
= 14790 13593
imp 14791 37
imp 38 14792
all 14793
= 13364 13362
imp 14795 91
ind 38
subst 14431 13362 1 13368 3234
subst 11050 13364 1 14798 13616
intro 14799
mp 14796 14797 14800
= 13705 9
inj 25 8
law 14803
+ 99 6
= 14805 1
subst 14806 13593 9 14598 3234
= 1 14805
addS 17 1
law 14809
refl 14790
law 14811
subst 14808 14790 13705 14810 14812
subst 13708 14790 9 14807 14813
mp 14802 14804 14814
mp 36 3234 14815
intro 14816
intro 14817
gen 14818
mp 14794 14801 14819
gen 14820
gen 14821
mp 41 14789 14822
intro 14823
+ 99 18
= 14825 1
+ 14464 5
= 14827 1
+ 14239 1
+ 17 99
+ 14830 1
+ 17 100
= 14831 14832
spec 14217 17 14218
spec 14833 1 14834
= 14827 13
spec 13721 5 13722
refl 19
law 14838
subst 14836 18 14239 14837 14839
subst 14828 14829 31 14835 14840
= 1 14827
+ 14464 1
+ 99 25
= 14843 14844
= 14355 14260
all 14846
spec 23 17 3234
spec 14847 5 14848
spec 14845 1 14849
subst 14842 19 20 14850 14839
subst 14826 19 31 14841 14851
gen 14852
gen 14853
gen 14854
mp 35 14824 14855
intro 14856
+ 17 13
+ 122 17
= 1 14859
spec 14847 1 14848
spec 14216 5 14861
refl 26
law 14863
subst 14860 26 14858 14862 14864
= 14825 100
refl 20
law 14867
subst 14866 8 13 13627 14868
subst 14826 14858 26 14865 14869
subst 14828 20 26 14870 14850
gen 14871
gen 14872
gen 14873
mp 30 14857 14874
intro 14875
+ 18 163
+ 17 13593
= 14877 14878
imp 21 14879
all 14880
+ 8 0
+ 5 13362
= 14882 14883
ind 21
+ 18 0
= 14886 1
= 18 25
= 1 13364
refl 13362
law 14890
subst 14889 13362 1 13368 14891
refl 8
law 14893
subst 14888 1 13362 14892 14894
add0 8
law 14896
subst 14887 8 14883 14895 14897
mp 14884 14885 14898
+ 14464 6
= 14900 1
s 19
s 14827
= 14903 1
s 20
s 14825
= 14906 1
+ 17 9
+ 99 520
= 14909 100
= 1 13607
subst 14911 13593 9 14598 13674
refl 14908
law 14913
subst 14910 9 13593 14912 14914
= 1 14909
addS 17 8
law 14917
subst 14916 14908 14905 14918 14914
subst 14907 14908 14878 14915 14919
= 14903 163
refl 14902
law 14922
subst 14921 19 20 3234 14923
subst 14904 14905 14878 14920 14924
addS 18 1
law 14926
subst 14901 14902 14878 14925 14927
intro 14928
gen 14929
mp 14881 14899 14930
gen 14931
gen 14932
mp 24 14876 14933
intro 14934
+ 163 5
= 13593 14936
imp 14 14937
all 14938
= 13362 2
ind 14
+ 0 5
= 1 14942
refl 2
law 14944
subst 14943 2 1 14451 14945
subst 14429 1 2 14946 13368
mp 14940 14941 14947
= 520 1
s 13
+ 6 17
= 1 14951
spec 11 1 3234
spec 10 5 14953
refl 14936
law 14955
subst 14952 14936 14950 14954 14956
= 520 163
refl 9
law 14959
subst 14958 8 13 3234 14960
subst 14949 14950 14936 14957 14961
subst 13608 9 14936 14962 14598
intro 14963
gen 14964
mp 14939 14948 14965
gen 14966
mp 16 14935 14967
intro 14968
+ 6 163
s 13593
= 14970 14971
imp 10 14972
all 14973
+ 163 0
= 14975 13363
ind 10
+ 6 0
= 14978 1
subst 13557 1 13362 14892 13582
add0 163
law 14981
subst 14979 163 13363 14980 14982
mp 14976 14977 14983
+ 146 6
= 14985 1
s 7
s 13609
= 14988 1
s 9
s 520
= 14991 163
refl 14990
law 14993
subst 14992 9 13593 14912 14994
= 14988 163
refl 14987
law 14997
subst 14996 7 9 3234 14998
subst 14989 14990 14971 14995 14999
addS 6 1
law 15001
subst 14986 14987 14971 15000 15002
intro 15003
gen 15004
mp 14974 14984 15005
gen 15006
mp 12 14969 15007
intro 15008
+ 0 163
= 15010 163
imp 3 15011
all 15012
+ 0 0
= 15014 0
ind 3
add0 0
law 15017
mp 15015 15016 15018
+ 0 6
= 15020 1
s 2
s 14942
= 15023 163
refl 15022
law 15025
subst 15024 2 1 3234 15026
addS 0 1
law 15028
subst 15021 15022 163 15027 15029
intro 15030
gen 15031
mp 15013 15019 15032
mp 4 15009 15033"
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
