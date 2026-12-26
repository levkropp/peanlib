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
v n10
s 66
* 67 4
s 68
= 24 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 22
= 12 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
v n11
= 43 83
imp 84 8
all 85
imp 86 8
v n8
+ 88 22
s 89
+ 90 2
v n15
= 91 92
imp 93 8
all 94
imp 95 8
v n13
+ 97 2
v n20
= 98 99
imp 100 8
all 101
imp 102 8
v n12
+ 104 25
v n19
= 105 106
imp 103 107
+ 99 2
= 109 97
imp 110 8
all 111
imp 112 8
= 25 0
imp 113 114
imp 115 8
imp 108 116
imp 117 8
s 99
+ 119 2
= 120 97
imp 121 8
all 122
imp 123 8
= 22 0
imp 124 125
v n16
+ 127 22
v n23
= 128 129
s 1
+ 131 2
= 132 6
imp 133 8
all 134
imp 135 8
+ 13 1
= 12 137
imp 138 8
all 139
imp 140 8
imp 141 8
imp 136 142
imp 143 8
v n28
= 50 145
imp 146 8
all 147
imp 148 8
* 49 22
s 150
= 43 151
imp 152 8
all 153
imp 154 8
* 2 151
+ 156 4
= 25 157
imp 158 8
all 159
imp 160 8
imp 161 8
imp 155 162
imp 163 8
* 49 4
s 165
+ 166 2
s 49
* 168 22
s 169
= 167 170
imp 171 8
all 172
imp 173 8
* 2 170
+ 175 165
= 25 176
imp 177 8
all 178
imp 179 8
imp 180 8
imp 174 181
imp 182 8
imp 164 183
imp 149 184
all 185
all 186
s 44
+ 188 2
v n26
s 190
* 191 4
s 192
= 189 193
imp 194 8
all 195
imp 196 8
* 2 193
+ 198 44
= 12 199
imp 200 8
all 201
imp 202 8
imp 203 8
imp 197 204
imp 205 8
imp 206 8
imp 187 207
imp 208 8
imp 209 8
imp 144 210
imp 211 8
imp 212 8
all 213
imp 214 8
imp 215 8
all 216
imp 217 8
v n21
= 50 219
imp 220 8
all 221
imp 222 8
imp 223 184
all 224
all 225
+ 26 2
s 106
* 228 4
s 229
= 227 230
imp 231 8
all 232
imp 233 8
* 2 230
+ 235 25
= 12 236
imp 237 8
all 238
imp 239 8
imp 240 8
imp 234 241
imp 242 8
imp 243 8
imp 226 244
imp 245 8
imp 246 8
imp 144 247
imp 248 8
imp 249 8
all 250
imp 251 8
imp 252 8
all 253
imp 254 8
= 50 88
imp 256 8
all 257
imp 258 8
imp 259 184
all 260
all 261
v n6
s 263
* 264 4
s 265
= 24 266
imp 267 8
all 268
imp 269 8
* 2 266
+ 271 22
= 12 272
imp 273 8
all 274
imp 275 8
imp 276 8
imp 270 277
imp 278 8
imp 279 8
imp 262 280
imp 281 8
imp 282 8
imp 144 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
* 4 2
v n7
* 292 293
= 294 12
imp 295 8
imp 291 296
imp 297 8
imp 298 8
imp 255 299
imp 300 8
imp 301 8
imp 218 302
imp 303 8
imp 304 8
imp 130 305
imp 306 8
imp 307 8
all 308
imp 309 8
imp 310 8
all 311
imp 312 8
imp 313 8
all 314
imp 315 8
imp 316 8
all 317
imp 318 8
imp 103 319
imp 320 8
imp 126 321
imp 322 8
= 189 88
imp 324 8
all 325
imp 326 8
= 12 0
imp 327 328
+ 88 2
= 330 44
imp 331 8
all 332
imp 333 8
+ 83 22
= 335 88
= 50 97
imp 337 8
all 338
imp 339 8
imp 340 184
all 341
all 342
s 83
* 344 4
s 345
= 189 346
imp 347 8
all 348
imp 349 8
* 2 346
+ 351 44
= 12 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 350 357
imp 358 8
imp 359 8
imp 343 360
imp 361 8
imp 362 8
imp 144 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
= 50 127
imp 372 8
all 373
imp 374 8
imp 375 184
all 376
all 377
v n14
s 379
* 380 4
s 381
= 227 382
imp 383 8
all 384
imp 385 8
* 2 382
+ 387 25
= 12 388
imp 389 8
all 390
imp 391 8
imp 392 8
imp 386 393
imp 394 8
imp 395 8
imp 378 396
imp 397 8
imp 398 8
imp 144 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 8
all 405
imp 406 8
* 292 263
= 408 12
imp 409 8
imp 291 410
imp 411 8
imp 412 8
imp 407 413
imp 414 8
imp 415 8
imp 371 416
imp 417 8
imp 418 8
imp 336 419
imp 420 8
imp 421 8
all 422
imp 423 8
imp 424 8
all 425
imp 426 8
imp 427 8
all 428
imp 429 8
imp 430 8
all 431
imp 432 8
imp 334 433
imp 434 8
imp 329 435
imp 436 8
= 50 104
imp 438 8
all 439
imp 440 8
* 4 129
s 442
+ 443 2
= 444 170
imp 445 8
all 446
imp 447 8
+ 175 442
= 25 449
imp 450 8
all 451
imp 452 8
imp 453 8
imp 448 454
imp 455 8
imp 164 456
imp 441 457
all 458
all 459
= 227 69
imp 461 8
all 462
imp 463 8
+ 74 25
= 12 465
imp 466 8
all 467
imp 468 8
imp 469 8
imp 464 470
imp 471 8
imp 472 8
imp 460 473
imp 474 8
imp 475 8
imp 144 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 481 8
all 482
imp 483 8
s 97
* 485 219
s 486
= 43 487
imp 488 8
all 489
imp 490 8
v n22
* 2 487
+ 493 4
= 492 494
imp 495 8
all 496
imp 497 8
imp 498 8
imp 491 499
imp 500 8
* 22 12
* 502 4
* 503 2
= 44 504
imp 505 8
imp 501 506
imp 507 8
imp 508 8
imp 484 509
imp 510 8
imp 511 8
imp 437 512
imp 513 8
imp 514 8
imp 323 515
imp 516 8
imp 517 8
imp 118 518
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
imp 96 535
imp 96 8
= 2 0
imp 537 538
imp 539 8
imp 536 540
imp 541 8
+ 12 4
s 543
+ 544 2
s 23
* 546 25
s 547
= 545 548
imp 549 8
all 550
imp 551 8
* 2 548
+ 553 543
= 44 554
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
imp 65 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 570 8
all 571
imp 572 8
imp 87 573
all 574
imp 575 8
imp 82 576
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
imp 65 590
imp 591 8
imp 592 8
all 593
imp 594 8
imp 595 8
all 596
imp 597 8
imp 48 598
all 599
imp 600 8
imp 41 601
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
imp 612 8
all 613
imp 614 8
all 615
all 616
all 617
all 618
all 619
all 620
+ 22 88
s 622
+ 623 2
= 624 92
imp 625 8
all 626
imp 627 8
= 330 99
imp 629 8
all 630
imp 631 8
+ 293 25
= 633 106
imp 632 634
= 109 88
imp 636 8
all 637
imp 638 8
imp 639 114
imp 640 8
imp 635 641
imp 642 8
= 120 88
imp 644 8
all 645
imp 646 8
imp 647 125
= 335 129
imp 407 299
imp 650 8
imp 651 8
imp 218 652
imp 653 8
imp 654 8
imp 649 655
imp 656 8
imp 657 8
all 658
imp 659 8
imp 660 8
all 661
imp 662 8
imp 663 8
all 664
imp 665 8
imp 666 8
all 667
imp 668 8
imp 632 669
imp 670 8
imp 648 671
imp 672 8
= 189 97
imp 674 8
all 675
imp 676 8
imp 677 328
= 98 44
imp 679 8
all 680
imp 681 8
= 128 88
imp 255 413
imp 684 8
imp 685 8
imp 371 686
imp 687 8
imp 688 8
imp 683 689
imp 690 8
imp 691 8
all 692
imp 693 8
imp 694 8
all 695
imp 696 8
imp 697 8
all 698
imp 699 8
imp 700 8
all 701
imp 702 8
imp 682 703
imp 704 8
imp 678 705
imp 706 8
v n17
= 50 708
imp 709 8
all 710
imp 711 8
imp 712 457
all 713
all 714
s 92
* 716 4
s 717
= 227 718
imp 719 8
all 720
imp 721 8
* 2 718
+ 723 25
= 12 724
imp 725 8
all 726
imp 727 8
imp 728 8
imp 722 729
imp 730 8
imp 731 8
imp 715 732
imp 733 8
imp 734 8
imp 144 735
imp 736 8
imp 737 8
all 738
imp 739 8
imp 740 8
all 741
imp 742 8
s 88
* 744 219
s 745
= 43 746
imp 747 8
all 748
imp 749 8
* 2 746
+ 751 4
= 492 752
imp 753 8
all 754
imp 755 8
imp 756 8
imp 750 757
imp 758 8
imp 759 506
imp 760 8
imp 761 8
imp 743 762
imp 763 8
imp 764 8
imp 707 765
imp 766 8
imp 767 8
imp 673 768
imp 769 8
imp 770 8
imp 643 771
imp 772 8
imp 773 8
all 774
imp 775 8
imp 776 8
all 777
imp 778 8
imp 779 8
all 780
imp 781 8
imp 782 8
all 783
imp 784 8
imp 785 8
all 786
imp 787 8
imp 628 788
imp 628 8
imp 790 538
imp 791 8
imp 789 792
imp 793 8
imp 794 562
imp 795 8
imp 796 8
imp 65 797
imp 798 8
imp 799 8
all 800
imp 801 8
imp 802 8
all 803
imp 804 8
imp 87 805
all 806
imp 807 8
imp 82 808
imp 809 8
imp 810 8
imp 21 811
imp 812 8
imp 813 8
all 814
imp 815 8
imp 816 8
all 817
imp 818 8
imp 819 562
imp 820 8
imp 821 8
imp 65 822
imp 823 8
imp 824 8
all 825
imp 826 8
imp 827 8
all 828
imp 829 8
imp 48 830
all 831
imp 832 8
imp 41 833
imp 834 8
imp 835 8
imp 21 836
imp 837 8
imp 838 8
all 839
imp 840 8
imp 841 8
all 842
imp 843 8
imp 844 8
all 845
imp 846 8
all 847
all 848
all 849
all 850
all 851
all 852
s 293
* 854 4
s 855
= 189 856
imp 857 8
all 858
imp 859 8
* 2 856
+ 861 44
= 12 862
imp 863 8
all 864
imp 865 8
imp 866 8
imp 860 867
imp 868 8
= 43 88
imp 870 8
all 871
imp 872 8
+ 293 2
= 874 379
imp 875 8
all 876
imp 877 8
+ 263 22
= 879 97
imp 878 880
+ 379 2
= 882 293
imp 883 8
all 884
imp 885 8
imp 886 125
imp 887 8
imp 881 888
imp 889 8
* 854 92
s 891
= 24 892
imp 893 8
all 894
imp 895 8
* 2 892
+ 897 22
= 127 898
imp 899 8
all 900
imp 901 8
imp 902 8
imp 896 903
imp 904 8
+ 380 2
= 906 293
imp 907 8
all 908
imp 909 8
= 4 0
imp 910 911
+ 66 22
= 913 708
= 50 492
imp 915 8
all 916
imp 917 8
imp 918 184
all 919
all 920
* 119 4
s 922
= 189 923
imp 924 8
all 925
imp 926 8
* 2 923
+ 928 44
= 12 929
imp 930 8
all 931
imp 932 8
imp 933 8
imp 927 934
imp 935 8
imp 936 8
imp 921 937
imp 938 8
imp 939 8
imp 144 940
imp 941 8
imp 942 8
all 943
imp 944 8
imp 945 8
all 946
imp 947 8
= 50 92
imp 949 8
all 950
imp 951 8
imp 952 184
all 953
all 954
* 485 4
s 956
= 227 957
imp 958 8
all 959
imp 960 8
* 2 957
+ 962 25
= 12 963
imp 964 8
all 965
imp 966 8
imp 967 8
imp 961 968
imp 969 8
imp 970 8
imp 955 971
imp 972 8
imp 973 8
imp 144 974
imp 975 8
imp 976 8
all 977
imp 978 8
imp 979 8
all 980
imp 981 8
* 292 44
= 983 12
imp 984 8
imp 291 985
imp 986 8
imp 987 8
imp 982 988
imp 989 8
imp 990 8
imp 948 991
imp 992 8
imp 993 8
imp 914 994
imp 995 8
imp 996 8
all 997
imp 998 8
imp 999 8
all 1000
imp 1001 8
imp 1002 8
all 1003
imp 1004 8
imp 1005 8
all 1006
imp 1007 8
imp 878 1008
imp 1009 8
imp 912 1010
imp 1011 8
* 4 708
s 1013
+ 1014 2
= 1015 170
imp 1016 8
all 1017
imp 1018 8
+ 175 1013
= 25 1020
imp 1021 8
all 1022
imp 1023 8
imp 1024 8
imp 1019 1025
imp 1026 8
imp 164 1027
imp 259 1028
all 1029
all 1030
imp 1031 280
imp 1032 8
imp 1033 8
imp 144 1034
imp 1035 8
imp 1036 8
all 1037
imp 1038 8
imp 1039 8
all 1040
imp 1041 8
* 12 4
* 1043 2
= 25 1044
imp 1045 8
imp 1042 1046
imp 1047 8
imp 1048 8
imp 1012 1049
imp 1050 8
imp 1051 8
imp 905 1052
imp 1053 8
imp 1054 8
imp 890 1055
imp 1056 8
imp 1057 8
all 1058
imp 1059 8
imp 1060 8
all 1061
imp 1062 8
imp 1063 8
all 1064
imp 1065 8
imp 1066 8
all 1067
imp 1068 8
imp 1069 562
imp 1070 8
imp 1071 8
imp 65 1072
imp 1073 8
imp 1074 8
all 1075
imp 1076 8
imp 1077 8
all 1078
imp 1079 8
imp 873 1080
all 1081
imp 1082 8
imp 869 1083
imp 1084 8
imp 1085 8
imp 21 1086
imp 1087 8
imp 1088 8
all 1089
imp 1090 8
imp 1091 8
all 1092
imp 1093 8
= 227 856
imp 1095 8
all 1096
imp 1097 8
+ 861 25
= 12 1099
imp 1100 8
all 1101
imp 1102 8
imp 1103 8
imp 1098 1104
imp 1105 8
s 708
* 4 1107
s 1108
+ 1109 2
= 1110 170
imp 1111 8
all 1112
imp 1113 8
+ 175 1108
= 25 1115
imp 1116 8
all 1117
imp 1118 8
imp 1119 8
imp 1114 1120
imp 1121 8
imp 164 1122
imp 259 1123
all 1124
all 1125
imp 1126 280
imp 1127 8
imp 1128 8
imp 144 1129
imp 1130 8
imp 1131 8
all 1132
imp 1133 8
imp 1134 8
all 1135
imp 1136 8
imp 1137 1046
imp 1138 8
imp 1139 8
imp 1012 1140
imp 1141 8
imp 1142 8
imp 905 1143
imp 1144 8
imp 1145 8
imp 890 1146
imp 1147 8
imp 1148 8
all 1149
imp 1150 8
imp 1151 8
all 1152
imp 1153 8
imp 1154 8
all 1155
imp 1156 8
imp 1157 8
all 1158
imp 1159 8
imp 1160 562
imp 1161 8
imp 1162 8
imp 65 1163
imp 1164 8
imp 1165 8
all 1166
imp 1167 8
imp 1168 8
all 1169
imp 1170 8
imp 873 1171
all 1172
imp 1173 8
imp 1106 1174
imp 1175 8
imp 1176 8
imp 21 1177
imp 1178 8
imp 1179 8
all 1180
imp 1181 8
imp 1182 8
all 1183
imp 1184 8
= 24 856
imp 1186 8
all 1187
imp 1188 8
+ 861 22
= 12 1190
imp 1191 8
all 1192
imp 1193 8
imp 1194 8
imp 1189 1195
imp 1196 8
s 104
* 1198 4
s 1199
= 24 1200
imp 1201 8
all 1202
imp 1203 8
* 2 1200
+ 1205 22
= 12 1206
imp 1207 8
all 1208
imp 1209 8
imp 1210 8
imp 1204 1211
imp 1212 8
= 43 97
imp 1214 8
all 1215
imp 1216 8
imp 1217 573
all 1218
imp 1219 8
imp 1213 1220
imp 1221 8
imp 1222 8
imp 21 1223
imp 1224 8
imp 1225 8
all 1226
imp 1227 8
imp 1228 8
all 1229
imp 1230 8
imp 1231 562
imp 1232 8
imp 1233 8
imp 65 1234
imp 1235 8
imp 1236 8
all 1237
imp 1238 8
imp 1239 8
all 1240
imp 1241 8
imp 873 1242
all 1243
imp 1244 8
imp 1197 1245
imp 1246 8
imp 1247 8
imp 21 1248
imp 1249 8
imp 1250 8
all 1251
imp 1252 8
imp 1253 8
all 1254
imp 1255 8
+ 12 2
= 4 1257
imp 1256 1258
imp 1185 1259
imp 1094 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
all 1267
* 188 4
s 1269
= 227 1270
imp 1271 8
all 1272
imp 1273 8
* 2 1270
+ 1275 25
= 12 1276
imp 1277 8
all 1278
imp 1279 8
imp 1280 8
imp 1274 1281
imp 1282 8
= 43 263
imp 1284 8
all 1285
imp 1286 8
= 24 346
imp 1288 8
all 1289
imp 1290 8
+ 351 22
= 12 1292
imp 1293 8
all 1294
imp 1295 8
imp 1296 8
imp 1291 1297
imp 1298 8
= 43 104
imp 1300 8
all 1301
imp 1302 8
= 91 127
imp 1304 8
all 1305
imp 1306 8
= 98 219
imp 1308 8
all 1309
imp 1310 8
= 105 99
imp 1311 1312
+ 219 2
= 1314 97
imp 1315 8
all 1316
imp 1317 8
imp 1318 114
imp 1319 8
imp 1313 1320
imp 1321 8
s 219
+ 1323 2
= 1324 97
imp 1325 8
all 1326
imp 1327 8
imp 1328 125
v n24
= 128 1330
v n29
= 50 1332
imp 1333 8
all 1334
imp 1335 8
imp 1336 184
all 1337
all 1338
v n27
s 1340
* 1341 4
s 1342
= 189 1343
imp 1344 8
all 1345
imp 1346 8
* 2 1343
+ 1348 44
= 12 1349
imp 1350 8
all 1351
imp 1352 8
imp 1353 8
imp 1347 1354
imp 1355 8
imp 1356 8
imp 1339 1357
imp 1358 8
imp 1359 8
imp 144 1360
imp 1361 8
imp 1362 8
all 1363
imp 1364 8
imp 1365 8
all 1366
imp 1367 8
imp 1368 302
imp 1369 8
imp 1370 8
imp 1331 1371
imp 1372 8
imp 1373 8
all 1374
imp 1375 8
imp 1376 8
all 1377
imp 1378 8
imp 1379 8
all 1380
imp 1381 8
imp 1382 8
all 1383
imp 1384 8
imp 1311 1385
imp 1386 8
imp 1329 1387
imp 1388 8
* 4 1330
s 1390
+ 1391 2
= 1392 170
imp 1393 8
all 1394
imp 1395 8
+ 175 1390
= 25 1397
imp 1398 8
all 1399
imp 1400 8
imp 1401 8
imp 1396 1402
imp 1403 8
imp 164 1404
imp 441 1405
all 1406
all 1407
imp 1408 473
imp 1409 8
imp 1410 8
imp 144 1411
imp 1412 8
imp 1413 8
all 1414
imp 1415 8
imp 1416 8
all 1417
imp 1418 8
* 485 492
s 1420
= 43 1421
imp 1422 8
all 1423
imp 1424 8
* 2 1421
+ 1426 4
= 129 1427
imp 1428 8
all 1429
imp 1430 8
imp 1431 8
imp 1425 1432
imp 1433 8
imp 1434 506
imp 1435 8
imp 1436 8
imp 1419 1437
imp 1438 8
imp 1439 8
imp 437 1440
imp 1441 8
imp 1442 8
imp 1389 1443
imp 1444 8
imp 1445 8
imp 1322 1446
imp 1447 8
imp 1448 8
all 1449
imp 1450 8
imp 1451 8
all 1452
imp 1453 8
imp 1454 8
all 1455
imp 1456 8
imp 1457 8
all 1458
imp 1459 8
imp 1460 8
all 1461
imp 1462 8
imp 1307 1463
imp 1307 8
imp 1465 538
imp 1466 8
imp 1464 1467
imp 1468 8
imp 1469 562
imp 1470 8
imp 1471 8
imp 65 1472
imp 1473 8
imp 1474 8
all 1475
imp 1476 8
imp 1477 8
all 1478
imp 1479 8
imp 1303 1480
all 1481
imp 1482 8
imp 1299 1483
imp 1484 8
imp 1485 8
imp 21 1486
imp 1487 8
imp 1488 8
all 1489
imp 1490 8
imp 1491 8
all 1492
imp 1493 8
imp 1494 562
imp 1495 8
imp 1496 8
imp 65 1497
imp 1498 8
imp 1499 8
all 1500
imp 1501 8
imp 1502 8
all 1503
imp 1504 8
imp 1287 1505
all 1506
imp 1507 8
imp 1283 1508
imp 1509 8
imp 1510 8
imp 21 1511
imp 1512 8
imp 1513 8
all 1514
imp 1515 8
imp 1516 8
all 1517
imp 1518 8
= 43 293
imp 1520 8
all 1521
imp 1522 8
= 624 127
imp 1524 8
all 1525
imp 1526 8
= 330 219
imp 1528 8
all 1529
imp 1530 8
= 633 99
imp 1531 1532
= 1314 88
imp 1534 8
all 1535
imp 1536 8
imp 1537 114
imp 1538 8
imp 1533 1539
imp 1540 8
= 1324 88
imp 1542 8
all 1543
imp 1544 8
imp 1545 125
= 335 1330
imp 1368 652
imp 1548 8
imp 1549 8
imp 1547 1550
imp 1551 8
imp 1552 8
all 1553
imp 1554 8
imp 1555 8
all 1556
imp 1557 8
imp 1558 8
all 1559
imp 1560 8
imp 1561 8
all 1562
imp 1563 8
imp 1531 1564
imp 1565 8
imp 1546 1566
imp 1567 8
imp 712 1405
all 1569
all 1570
imp 1571 732
imp 1572 8
imp 1573 8
imp 144 1574
imp 1575 8
imp 1576 8
all 1577
imp 1578 8
imp 1579 8
all 1580
imp 1581 8
* 744 492
s 1583
= 43 1584
imp 1585 8
all 1586
imp 1587 8
* 2 1584
+ 1589 4
= 129 1590
imp 1591 8
all 1592
imp 1593 8
imp 1594 8
imp 1588 1595
imp 1596 8
imp 1597 506
imp 1598 8
imp 1599 8
imp 1582 1600
imp 1601 8
imp 1602 8
imp 707 1603
imp 1604 8
imp 1605 8
imp 1568 1606
imp 1607 8
imp 1608 8
imp 1541 1609
imp 1610 8
imp 1611 8
all 1612
imp 1613 8
imp 1614 8
all 1615
imp 1616 8
imp 1617 8
all 1618
imp 1619 8
imp 1620 8
all 1621
imp 1622 8
imp 1623 8
all 1624
imp 1625 8
imp 1527 1626
imp 1527 8
imp 1628 538
imp 1629 8
imp 1627 1630
imp 1631 8
imp 1632 562
imp 1633 8
imp 1634 8
imp 65 1635
imp 1636 8
imp 1637 8
all 1638
imp 1639 8
imp 1640 8
all 1641
imp 1642 8
imp 87 1643
all 1644
imp 1645 8
imp 82 1646
imp 1647 8
imp 1648 8
imp 21 1649
imp 1650 8
imp 1651 8
all 1652
imp 1653 8
imp 1654 8
all 1655
imp 1656 8
imp 1657 562
imp 1658 8
imp 1659 8
imp 65 1660
imp 1661 8
imp 1662 8
all 1663
imp 1664 8
imp 1665 8
all 1666
imp 1667 8
imp 1523 1668
all 1669
imp 1670 8
imp 279 1671
imp 1672 8
imp 1673 8
imp 21 1674
imp 1675 8
imp 1676 8
all 1677
imp 1678 8
imp 1679 8
all 1680
imp 1681 8
= 4 2
imp 1682 1683
imp 1519 1684
all 1685
all 1686
all 1687
all 1688
all 1689
all 1690
all 1691
all 1692
+ 22 2
v n9
s 1695
= 1694 1696
imp 1697 8
all 1698
imp 1699 8
* 188 106
s 1701
= 50 1702
imp 1703 8
all 1704
imp 1705 8
* 2 1702
+ 1707 12
= 99 1708
imp 1709 8
all 1710
imp 1711 8
imp 1712 8
imp 1706 1713
imp 1714 8
+ 67 2
= 1716 44
imp 1717 8
all 1718
imp 1719 8
imp 1720 538
+ 44 2
= 1722 66
imp 1723 8
all 1724
imp 1725 8
= 89 97
v n18
= 50 1728
imp 1729 8
all 1730
imp 1731 8
imp 1732 184
all 1733
all 1734
s 127
* 1736 4
s 1737
= 189 1738
imp 1739 8
all 1740
imp 1741 8
* 2 1738
+ 1743 44
= 12 1744
imp 1745 8
all 1746
imp 1747 8
imp 1748 8
imp 1742 1749
imp 1750 8
imp 1751 8
imp 1735 1752
imp 1753 8
imp 1754 8
imp 144 1755
imp 1756 8
imp 1757 8
all 1758
imp 1759 8
imp 1760 8
all 1761
imp 1762 8
= 227 346
imp 1764 8
all 1765
imp 1766 8
+ 351 25
= 12 1768
imp 1769 8
all 1770
imp 1771 8
imp 1772 8
imp 1767 1773
imp 1774 8
imp 1775 8
imp 343 1776
imp 1777 8
imp 1778 8
imp 144 1779
imp 1780 8
imp 1781 8
all 1782
imp 1783 8
imp 1784 8
all 1785
imp 1786 8
* 292 25
= 1788 12
imp 1789 8
imp 291 1790
imp 1791 8
imp 1792 8
imp 1787 1793
imp 1794 8
imp 1795 8
imp 1763 1796
imp 1797 8
imp 1798 8
imp 1727 1799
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
imp 1810 8
all 1811
imp 1812 8
imp 1726 1813
imp 1814 8
imp 1721 1815
imp 1816 8
= 12 292
imp 1818 8
imp 1817 1819
imp 1820 8
imp 1821 8
imp 1715 1822
imp 1823 8
imp 1824 8
all 1825
imp 1826 8
imp 1827 8
all 1828
imp 1829 8
imp 1830 562
imp 1831 8
imp 1832 8
imp 65 1833
imp 1834 8
imp 1835 8
all 1836
imp 1837 8
imp 1838 8
all 1839
imp 1840 8
imp 1287 1841
all 1842
imp 1843 8
imp 1283 1844
imp 1845 8
imp 1846 8
imp 21 1847
imp 1848 8
imp 1849 8
all 1850
imp 1851 8
imp 1852 8
all 1853
imp 1854 8
= 24 1270
imp 1856 8
all 1857
imp 1858 8
+ 1275 22
= 12 1860
imp 1861 8
all 1862
imp 1863 8
imp 1864 8
imp 1859 1865
imp 1866 8
* 188 708
s 1868
= 50 1869
imp 1870 8
all 1871
imp 1872 8
* 2 1869
+ 1874 12
= 1728 1875
imp 1876 8
all 1877
imp 1878 8
imp 1879 8
imp 1873 1880
imp 1881 8
imp 1882 1822
imp 1883 8
imp 1884 8
all 1885
imp 1886 8
imp 1887 8
all 1888
imp 1889 8
imp 1890 562
imp 1891 8
imp 1892 8
imp 65 1893
imp 1894 8
imp 1895 8
all 1896
imp 1897 8
imp 1898 8
all 1899
imp 1900 8
imp 1287 1901
all 1902
imp 1903 8
imp 1867 1904
imp 1905 8
imp 1906 8
imp 21 1907
imp 1908 8
imp 1909 8
all 1910
imp 1911 8
imp 1912 8
all 1913
imp 1914 8
* 12 263
+ 2 1916
= 4 1917
imp 1915 1918
imp 1855 1919
imp 1700 1920
all 1921
all 1922
all 1923
= 50 66
imp 1925 8
all 1926
imp 1927 8
* 4 1696
s 1929
+ 1930 2
= 1931 170
imp 1932 8
all 1933
imp 1934 8
+ 175 1929
= 25 1936
imp 1937 8
all 1938
imp 1939 8
imp 1940 8
imp 1935 1941
imp 1942 8
imp 164 1943
imp 1928 1944
all 1945
all 1946
* 744 4
s 1948
= 189 1949
imp 1950 8
all 1951
imp 1952 8
* 2 1949
+ 1954 44
= 12 1955
imp 1956 8
all 1957
imp 1958 8
imp 1959 8
imp 1953 1960
imp 1961 8
imp 1962 8
imp 1947 1963
imp 1964 8
imp 1965 8
imp 144 1966
imp 1967 8
imp 1968 8
all 1969
imp 1970 8
imp 1971 8
all 1972
imp 1973 8
s 744
* 1975 4
s 1976
= 227 1977
imp 1978 8
all 1979
imp 1980 8
* 2 1977
+ 1982 25
= 12 1983
imp 1984 8
all 1985
imp 1986 8
imp 1987 8
imp 1981 1988
imp 1989 8
= 43 1696
imp 1991 8
all 1992
imp 1993 8
s 485
* 1995 4
s 1996
= 24 1997
imp 1998 8
all 1999
imp 2000 8
* 2 1997
+ 2002 22
= 12 2003
imp 2004 8
all 2005
imp 2006 8
imp 2007 8
imp 2001 2008
imp 2009 8
= 43 380
imp 2011 8
all 2012
imp 2013 8
= 624 1736
imp 2015 8
all 2016
imp 2017 8
= 330 1323
imp 2019 8
all 2020
imp 2021 8
= 633 119
imp 2022 2023
imp 1545 114
imp 2025 8
imp 2024 2026
imp 2027 8
s 1323
+ 2029 2
= 2030 88
imp 2031 8
all 2032
imp 2033 8
imp 2034 125
s 1330
= 335 2036
s 1332
= 50 2038
imp 2039 8
all 2040
imp 2041 8
imp 2042 184
all 2043
all 2044
s 1341
* 2046 4
s 2047
= 189 2048
imp 2049 8
all 2050
imp 2051 8
* 2 2048
+ 2053 44
= 12 2054
imp 2055 8
all 2056
imp 2057 8
imp 2058 8
imp 2052 2059
imp 2060 8
imp 2061 8
imp 2045 2062
imp 2063 8
imp 2064 8
imp 144 2065
imp 2066 8
imp 2067 8
all 2068
imp 2069 8
imp 2070 8
all 2071
imp 2072 8
imp 2073 652
imp 2074 8
imp 2075 8
imp 2037 2076
imp 2077 8
imp 2078 8
all 2079
imp 2080 8
imp 2081 8
all 2082
imp 2083 8
imp 2084 8
all 2085
imp 2086 8
imp 2087 8
all 2088
imp 2089 8
imp 2022 2090
imp 2091 8
imp 2035 2092
imp 2093 8
* 744 1330
s 2095
= 43 2096
imp 2097 8
all 2098
imp 2099 8
v n25
* 2 2096
+ 2102 4
= 2101 2103
imp 2104 8
all 2105
imp 2106 8
imp 2107 8
imp 2100 2108
imp 2109 8
imp 2110 506
imp 2111 8
imp 2112 8
imp 1582 2113
imp 2114 8
imp 2115 8
imp 707 2116
imp 2117 8
imp 2118 8
imp 2094 2119
imp 2120 8
imp 2121 8
imp 2028 2122
imp 2123 8
imp 2124 8
all 2125
imp 2126 8
imp 2127 8
all 2128
imp 2129 8
imp 2130 8
all 2131
imp 2132 8
imp 2133 8
all 2134
imp 2135 8
imp 2136 8
all 2137
imp 2138 8
imp 2018 2139
imp 2018 8
imp 2141 538
imp 2142 8
imp 2140 2143
imp 2144 8
imp 2145 562
imp 2146 8
imp 2147 8
imp 65 2148
imp 2149 8
imp 2150 8
all 2151
imp 2152 8
imp 2153 8
all 2154
imp 2155 8
imp 2014 2156
all 2157
imp 2158 8
imp 2010 2159
imp 2160 8
imp 2161 8
imp 21 2162
imp 2163 8
imp 2164 8
all 2165
imp 2166 8
imp 2167 8
all 2168
imp 2169 8
imp 2170 562
imp 2171 8
imp 2172 8
imp 65 2173
imp 2174 8
imp 2175 8
all 2176
imp 2177 8
imp 2178 8
all 2179
imp 2180 8
imp 1994 2181
all 2182
imp 2183 8
imp 1990 2184
imp 2185 8
imp 2186 8
imp 21 2187
imp 2188 8
imp 2189 8
all 2190
imp 2191 8
imp 2192 8
all 2193
imp 2194 8
= 24 1977
imp 2196 8
all 2197
imp 2198 8
+ 1982 22
= 12 2200
imp 2201 8
all 2202
imp 2203 8
imp 2204 8
imp 2199 2205
imp 2206 8
imp 2094 1606
imp 2208 8
imp 2209 8
imp 2028 2210
imp 2211 8
imp 2212 8
all 2213
imp 2214 8
imp 2215 8
all 2216
imp 2217 8
imp 2218 8
all 2219
imp 2220 8
imp 2221 8
all 2222
imp 2223 8
imp 2224 8
all 2225
imp 2226 8
imp 2018 2227
imp 2228 2143
imp 2229 8
imp 2230 562
imp 2231 8
imp 2232 8
imp 65 2233
imp 2234 8
imp 2235 8
all 2236
imp 2237 8
imp 2238 8
all 2239
imp 2240 8
imp 2014 2241
all 2242
imp 2243 8
imp 2010 2244
imp 2245 8
imp 2246 8
imp 21 2247
imp 2248 8
imp 2249 8
all 2250
imp 2251 8
imp 2252 8
all 2253
imp 2254 8
imp 2255 562
imp 2256 8
imp 2257 8
imp 65 2258
imp 2259 8
imp 2260 8
all 2261
imp 2262 8
imp 2263 8
all 2264
imp 2265 8
imp 1994 2266
all 2267
imp 2268 8
imp 2207 2269
imp 2270 8
imp 2271 8
imp 21 2272
imp 2273 8
imp 2274 8
all 2275
imp 2276 8
imp 2277 8
all 2278
imp 2279 8
* 188 22
* 2281 12
+ 2 2282
= 4 2283
imp 2280 2284
imp 2195 2285
imp 1974 2286
imp 1924 2287
all 2288
all 2289
all 2290
all 2291
all 2292
all 2293
all 2294
all 2295
all 2296
all 2297
= 1694 188
imp 2299 8
all 2300
imp 2301 8
* 188 92
s 2303
= 50 2304
imp 2305 8
all 2306
imp 2307 8
* 2 2304
+ 2309 12
= 127 2310
imp 2311 8
all 2312
imp 2313 8
imp 2314 8
imp 2308 2315
imp 2316 8
imp 2317 1822
imp 2318 8
imp 2319 8
all 2320
imp 2321 8
imp 2322 8
all 2323
imp 2324 8
imp 2325 562
imp 2326 8
imp 2327 8
imp 65 2328
imp 2329 8
imp 2330 8
all 2331
imp 2332 8
imp 2333 8
all 2334
imp 2335 8
imp 1287 2336
all 2337
imp 2338 8
imp 1283 2339
imp 2340 8
imp 2341 8
imp 21 2342
imp 2343 8
imp 2344 8
all 2345
imp 2346 8
imp 2347 8
all 2348
imp 2349 8
* 188 97
s 2351
= 50 2352
imp 2353 8
all 2354
imp 2355 8
* 2 2352
+ 2357 12
= 379 2358
imp 2359 8
all 2360
imp 2361 8
imp 2362 8
imp 2356 2363
imp 2364 8
imp 2365 1822
imp 2366 8
imp 2367 8
all 2368
imp 2369 8
imp 2370 8
all 2371
imp 2372 8
imp 2373 562
imp 2374 8
imp 2375 8
imp 65 2376
imp 2377 8
imp 2378 8
all 2379
imp 2380 8
imp 2381 8
all 2382
imp 2383 8
imp 1287 2384
all 2385
imp 2386 8
imp 1867 2387
imp 2388 8
imp 2389 8
imp 21 2390
imp 2391 8
imp 2392 8
all 2393
imp 2394 8
imp 2395 8
all 2396
imp 2397 8
* 12 22
+ 2 2399
= 4 2400
imp 2398 2401
imp 2350 2402
imp 2302 2403
all 2404
all 2405
all 2406
+ 854 2
s 67
* 2409 4
s 2410
= 2408 2411
imp 2412 8
all 2413
imp 2414 8
* 2 2411
+ 2416 293
= 12 2417
imp 2418 8
all 2419
imp 2420 8
imp 2421 8
imp 2415 2422
imp 2423 8
= 43 344
imp 2425 8
all 2426
imp 2427 8
= 874 1107
imp 2429 8
all 2430
imp 2431 8
= 879 1736
imp 2432 2433
+ 1107 2
= 2435 293
imp 2436 8
all 2437
imp 2438 8
imp 2439 125
imp 2440 8
imp 2434 2441
imp 2442 8
* 854 99
s 2444
= 24 2445
imp 2446 8
all 2447
imp 2448 8
* 2 2445
+ 2450 22
= 219 2451
imp 2452 8
all 2453
imp 2454 8
imp 2455 8
imp 2449 2456
imp 2457 8
s 1107
+ 2459 2
= 2460 293
imp 2461 8
all 2462
imp 2463 8
imp 2464 911
= 913 119
s 2101
= 50 2467
imp 2468 8
all 2469
imp 2470 8
imp 2471 184
all 2472
all 2473
s 129
s 2475
* 2476 4
s 2477
= 189 2478
imp 2479 8
all 2480
imp 2481 8
* 2 2478
+ 2483 44
= 12 2484
imp 2485 8
all 2486
imp 2487 8
imp 2488 8
imp 2482 2489
imp 2490 8
imp 2491 8
imp 2474 2492
imp 2493 8
imp 2494 8
imp 144 2495
imp 2496 8
imp 2497 8
all 2498
imp 2499 8
imp 2500 8
all 2501
imp 2502 8
imp 2503 991
imp 2504 8
imp 2505 8
imp 2466 2506
imp 2507 8
imp 2508 8
all 2509
imp 2510 8
imp 2511 8
all 2512
imp 2513 8
imp 2514 8
all 2515
imp 2516 8
imp 2517 8
all 2518
imp 2519 8
imp 2432 2520
imp 2521 8
imp 2465 2522
imp 2523 8
* 4 106
s 2525
+ 2526 2
= 2527 170
imp 2528 8
all 2529
imp 2530 8
+ 175 2525
= 25 2532
imp 2533 8
all 2534
imp 2535 8
imp 2536 8
imp 2531 2537
imp 2538 8
imp 164 2539
imp 259 2540
all 2541
all 2542
imp 2543 280
imp 2544 8
imp 2545 8
imp 144 2546
imp 2547 8
imp 2548 8
all 2549
imp 2550 8
imp 2551 8
all 2552
imp 2553 8
imp 2554 1046
imp 2555 8
imp 2556 8
imp 2524 2557
imp 2558 8
imp 2559 8
imp 2458 2560
imp 2561 8
imp 2562 8
imp 2443 2563
imp 2564 8
imp 2565 8
all 2566
imp 2567 8
imp 2568 8
all 2569
imp 2570 8
imp 2571 8
all 2572
imp 2573 8
imp 2574 8
all 2575
imp 2576 8
imp 2577 562
imp 2578 8
imp 2579 8
imp 65 2580
imp 2581 8
imp 2582 8
all 2583
imp 2584 8
imp 2585 8
all 2586
imp 2587 8
imp 2428 2588
all 2589
imp 2590 8
imp 2424 2591
imp 2592 8
imp 2593 8
imp 21 2594
imp 2595 8
imp 2596 8
all 2597
imp 2598 8
imp 2599 8
all 2600
imp 2601 8
+ 264 2
= 2603 2411
imp 2604 8
all 2605
imp 2606 8
+ 2416 263
= 12 2608
imp 2609 8
all 2610
imp 2611 8
imp 2612 8
imp 2607 2613
imp 2614 8
* 854 1728
s 2616
= 24 2617
imp 2618 8
all 2619
imp 2620 8
* 2 2617
+ 2622 22
= 106 2623
imp 2624 8
all 2625
imp 2626 8
imp 2627 8
imp 2621 2628
imp 2629 8
imp 2630 2560
imp 2631 8
imp 2632 8
imp 2443 2633
imp 2634 8
imp 2635 8
all 2636
imp 2637 8
imp 2638 8
all 2639
imp 2640 8
imp 2641 8
all 2642
imp 2643 8
imp 2644 8
all 2645
imp 2646 8
imp 2647 562
imp 2648 8
imp 2649 8
imp 65 2650
imp 2651 8
imp 2652 8
all 2653
imp 2654 8
imp 2655 8
all 2656
imp 2657 8
imp 2428 2658
all 2659
imp 2660 8
imp 2615 2661
imp 2662 8
imp 2663 8
imp 21 2664
imp 2665 8
imp 2666 8
all 2667
imp 2668 8
imp 2669 8
all 2670
imp 2671 8
= 189 2411
imp 2673 8
all 2674
imp 2675 8
+ 2416 44
= 12 2677
imp 2678 8
all 2679
imp 2680 8
imp 2681 8
imp 2676 2682
imp 2683 8
* 4 228
s 2685
+ 2686 2
= 2687 170
imp 2688 8
all 2689
imp 2690 8
+ 175 2685
= 25 2692
imp 2693 8
all 2694
imp 2695 8
imp 2696 8
imp 2691 2697
imp 2698 8
imp 164 2699
imp 259 2700
all 2701
all 2702
imp 2703 280
imp 2704 8
imp 2705 8
imp 144 2706
imp 2707 8
imp 2708 8
all 2709
imp 2710 8
imp 2711 8
all 2712
imp 2713 8
imp 2714 1046
imp 2715 8
imp 2716 8
imp 2524 2717
imp 2718 8
imp 2719 8
imp 2458 2720
imp 2721 8
imp 2722 8
imp 2443 2723
imp 2724 8
imp 2725 8
all 2726
imp 2727 8
imp 2728 8
all 2729
imp 2730 8
imp 2731 8
all 2732
imp 2733 8
imp 2734 8
all 2735
imp 2736 8
imp 2737 562
imp 2738 8
imp 2739 8
imp 65 2740
imp 2741 8
imp 2742 8
all 2743
imp 2744 8
imp 2745 8
all 2746
imp 2747 8
imp 2428 2748
all 2749
imp 2750 8
imp 2684 2751
imp 2752 8
imp 2753 8
imp 21 2754
imp 2755 8
imp 2756 8
all 2757
imp 2758 8
imp 2759 8
all 2760
imp 2761 8
= 227 2411
imp 2763 8
all 2764
imp 2765 8
+ 2416 25
= 12 2767
imp 2768 8
all 2769
imp 2770 8
imp 2771 8
imp 2766 2772
imp 2773 8
imp 2630 2720
imp 2775 8
imp 2776 8
imp 2443 2777
imp 2778 8
imp 2779 8
all 2780
imp 2781 8
imp 2782 8
all 2783
imp 2784 8
imp 2785 8
all 2786
imp 2787 8
imp 2788 8
all 2789
imp 2790 8
imp 2791 562
imp 2792 8
imp 2793 8
imp 65 2794
imp 2795 8
imp 2796 8
all 2797
imp 2798 8
imp 2799 8
all 2800
imp 2801 8
imp 2428 2802
all 2803
imp 2804 8
imp 2774 2805
imp 2806 8
imp 2807 8
imp 21 2808
imp 2809 8
imp 2810 8
all 2811
imp 2812 8
imp 2813 8
all 2814
imp 2815 8
* 4 67
s 2817
+ 2818 2
= 2819 170
imp 2820 8
all 2821
imp 2822 8
+ 175 2817
= 25 2824
imp 2825 8
all 2826
imp 2827 8
imp 2828 8
imp 2823 2829
imp 2830 8
imp 164 2831
imp 441 2832
all 2833
all 2834
imp 82 8
imp 2835 2836
imp 2837 8
imp 2838 8
imp 144 2839
imp 2840 8
imp 2841 8
all 2842
imp 2843 8
imp 2844 8
all 2845
imp 2846 8
+ 12 22
+ 4 25
* 854 263
* 2850 2
+ 2849 2851
= 2848 2852
imp 2847 2853
imp 2816 2854
imp 2762 2855
imp 2672 2856
imp 2602 2857
all 2858
all 2859
all 2860
all 2861
all 2862
all 2863
imp 2407 2864
all 2865
all 2866
all 2867
all 2868
all 2869
all 2870
imp 2298 2871
imp 1693 2872
imp 1268 2873
imp 853 2874
imp 621 2875"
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
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
* 54 1
* 17 44
= 67 68
all 69
all 70
all 71
+ 39 1
* 39 5
s 74
= 73 75
bot
imp 76 77
all 78
imp 79 77
* 1 75
+ 81 0
= 17 82
imp 83 77
all 84
imp 85 77
imp 86 77
imp 80 87
imp 88 77
v n3
s 90
+ 91 1
v n4
s 93
* 94 5
s 95
= 92 96
imp 97 77
all 98
imp 99 77
* 1 96
+ 101 90
= 17 102
imp 103 77
all 104
imp 105 77
imp 106 77
imp 100 107
imp 108 77
v n5
= 7 110
imp 111 77
all 112
imp 113 77
s 17
+ 115 1
* 91 93
s 117
= 116 118
imp 119 77
all 120
imp 121 77
* 1 118
+ 123 17
= 110 124
imp 125 77
all 126
imp 127 77
imp 128 77
imp 122 129
imp 130 77
v n10
s 132
* 133 5
s 134
= 92 135
imp 136 77
all 137
imp 138 77
* 1 135
+ 140 90
= 17 141
imp 142 77
all 143
imp 144 77
imp 145 77
imp 139 146
imp 147 77
v n11
= 7 149
imp 150 77
all 151
imp 152 77
v n8
+ 154 90
s 155
+ 156 1
v n15
= 157 158
imp 159 77
all 160
imp 161 77
v n13
+ 163 1
v n20
= 164 165
imp 166 77
all 167
imp 168 77
v n12
+ 170 93
v n19
= 171 172
imp 169 173
+ 165 1
= 175 163
imp 176 77
all 177
imp 178 77
= 93 0
imp 179 180
imp 181 77
imp 174 182
imp 183 77
s 165
+ 185 1
= 186 163
imp 187 77
all 188
imp 189 77
= 90 0
imp 190 191
v n16
+ 193 90
v n23
= 194 195
s 39
+ 197 1
= 198 75
imp 199 77
all 200
imp 201 77
+ 81 39
= 17 203
imp 204 77
all 205
imp 206 77
imp 207 77
imp 202 208
imp 209 77
v n28
= 116 211
imp 212 77
all 213
imp 214 77
* 115 90
s 216
= 7 217
imp 218 77
all 219
imp 220 77
* 1 217
+ 222 5
= 93 223
imp 224 77
all 225
imp 226 77
imp 227 77
imp 221 228
imp 229 77
* 115 5
s 231
+ 232 1
s 115
* 234 90
s 235
= 233 236
imp 237 77
all 238
imp 239 77
* 1 236
+ 241 231
= 93 242
imp 243 77
all 244
imp 245 77
imp 246 77
imp 240 247
imp 248 77
imp 230 249
imp 215 250
all 251
all 252
s 110
+ 254 1
v n26
s 256
* 257 5
s 258
= 255 259
imp 260 77
all 261
imp 262 77
* 1 259
+ 264 110
= 17 265
imp 266 77
all 267
imp 268 77
imp 269 77
imp 263 270
imp 271 77
imp 272 77
imp 253 273
imp 274 77
imp 275 77
imp 210 276
imp 277 77
imp 278 77
all 279
imp 280 77
imp 281 77
all 282
imp 283 77
v n21
= 116 285
imp 286 77
all 287
imp 288 77
imp 289 250
all 290
all 291
+ 94 1
s 172
* 294 5
s 295
= 293 296
imp 297 77
all 298
imp 299 77
* 1 296
+ 301 93
= 17 302
imp 303 77
all 304
imp 305 77
imp 306 77
imp 300 307
imp 308 77
imp 309 77
imp 292 310
imp 311 77
imp 312 77
imp 210 313
imp 314 77
imp 315 77
all 316
imp 317 77
imp 318 77
all 319
imp 320 77
= 116 154
imp 322 77
all 323
imp 324 77
imp 325 250
all 326
all 327
v n6
s 329
* 330 5
s 331
= 92 332
imp 333 77
all 334
imp 335 77
* 1 332
+ 337 90
= 17 338
imp 339 77
all 340
imp 341 77
imp 342 77
imp 336 343
imp 344 77
imp 345 77
imp 328 346
imp 347 77
imp 348 77
imp 210 349
imp 350 77
imp 351 77
all 352
imp 353 77
imp 354 77
all 355
imp 356 77
v n7
* 44 358
= 359 17
imp 360 77
imp 357 361
imp 362 77
imp 363 77
imp 321 364
imp 365 77
imp 366 77
imp 284 367
imp 368 77
imp 369 77
imp 196 370
imp 371 77
imp 372 77
all 373
imp 374 77
imp 375 77
all 376
imp 377 77
imp 378 77
all 379
imp 380 77
imp 381 77
all 382
imp 383 77
imp 169 384
imp 385 77
imp 192 386
imp 387 77
= 255 154
imp 389 77
all 390
imp 391 77
= 17 0
imp 392 393
+ 154 1
= 395 110
imp 396 77
all 397
imp 398 77
+ 149 90
= 400 154
= 116 163
imp 402 77
all 403
imp 404 77
imp 405 250
all 406
all 407
s 149
* 409 5
s 410
= 255 411
imp 412 77
all 413
imp 414 77
* 1 411
+ 416 110
= 17 417
imp 418 77
all 419
imp 420 77
imp 421 77
imp 415 422
imp 423 77
imp 424 77
imp 408 425
imp 426 77
imp 427 77
imp 210 428
imp 429 77
imp 430 77
all 431
imp 432 77
imp 433 77
all 434
imp 435 77
= 116 193
imp 437 77
all 438
imp 439 77
imp 440 250
all 441
all 442
v n14
s 444
* 445 5
s 446
= 293 447
imp 448 77
all 449
imp 450 77
* 1 447
+ 452 93
= 17 453
imp 454 77
all 455
imp 456 77
imp 457 77
imp 451 458
imp 459 77
imp 460 77
imp 443 461
imp 462 77
imp 463 77
imp 210 464
imp 465 77
imp 466 77
all 467
imp 468 77
imp 469 77
all 470
imp 471 77
* 44 329
= 473 17
imp 474 77
imp 357 475
imp 476 77
imp 477 77
imp 472 478
imp 479 77
imp 480 77
imp 436 481
imp 482 77
imp 483 77
imp 401 484
imp 485 77
imp 486 77
all 487
imp 488 77
imp 489 77
all 490
imp 491 77
imp 492 77
all 493
imp 494 77
imp 495 77
all 496
imp 497 77
imp 399 498
imp 499 77
imp 394 500
imp 501 77
= 116 170
imp 503 77
all 504
imp 505 77
* 5 195
s 507
+ 508 1
= 509 236
imp 510 77
all 511
imp 512 77
+ 241 507
= 93 514
imp 515 77
all 516
imp 517 77
imp 518 77
imp 513 519
imp 520 77
imp 230 521
imp 506 522
all 523
all 524
= 293 135
imp 526 77
all 527
imp 528 77
+ 140 93
= 17 530
imp 531 77
all 532
imp 533 77
imp 534 77
imp 529 535
imp 536 77
imp 537 77
imp 525 538
imp 539 77
imp 540 77
imp 210 541
imp 542 77
imp 543 77
all 544
imp 545 77
imp 546 77
all 547
imp 548 77
s 163
* 550 285
s 551
= 7 552
imp 553 77
all 554
imp 555 77
v n22
* 1 552
+ 558 5
= 557 559
imp 560 77
all 561
imp 562 77
imp 563 77
imp 556 564
imp 565 77
* 90 17
* 567 5
* 568 1
= 110 569
imp 570 77
imp 566 571
imp 572 77
imp 573 77
imp 549 574
imp 575 77
imp 576 77
imp 502 577
imp 578 77
imp 579 77
imp 388 580
imp 581 77
imp 582 77
imp 184 583
imp 584 77
imp 585 77
all 586
imp 587 77
imp 588 77
all 589
imp 590 77
imp 591 77
all 592
imp 593 77
imp 594 77
all 595
imp 596 77
imp 597 77
all 598
imp 599 77
imp 162 600
imp 162 77
= 1 0
imp 602 603
imp 604 77
imp 601 605
imp 606 77
s 18
+ 608 1
s 91
* 610 93
s 611
= 609 612
imp 613 77
all 614
imp 615 77
* 1 612
+ 617 18
= 110 618
imp 619 77
all 620
imp 621 77
imp 622 77
imp 616 623
imp 624 77
imp 625 77
imp 607 626
imp 627 77
imp 628 77
imp 131 629
imp 630 77
imp 631 77
all 632
imp 633 77
imp 634 77
all 635
imp 636 77
imp 153 637
all 638
imp 639 77
imp 148 640
imp 641 77
imp 642 77
imp 89 643
imp 644 77
imp 645 77
all 646
imp 647 77
imp 648 77
all 649
imp 650 77
imp 651 626
imp 652 77
imp 653 77
imp 131 654
imp 655 77
imp 656 77
all 657
imp 658 77
imp 659 77
all 660
imp 661 77
imp 114 662
all 663
imp 664 77
imp 109 665
imp 666 77
imp 667 77
imp 89 668
imp 669 77
imp 670 77
all 671
imp 672 77
imp 673 77
all 674
imp 675 77
imp 676 77
all 677
imp 678 77
all 679
all 680
all 681
all 682
all 683
all 684
imp 685 685
+ 90 154
s 687
+ 688 1
= 689 158
imp 690 77
all 691
imp 692 77
= 395 165
imp 694 77
all 695
imp 696 77
+ 358 93
= 698 172
imp 697 699
= 175 154
imp 701 77
all 702
imp 703 77
imp 704 180
imp 705 77
imp 700 706
imp 707 77
= 186 154
imp 709 77
all 710
imp 711 77
imp 712 191
= 400 195
imp 472 364
imp 715 77
imp 716 77
imp 284 717
imp 718 77
imp 719 77
imp 714 720
imp 721 77
imp 722 77
all 723
imp 724 77
imp 725 77
all 726
imp 727 77
imp 728 77
all 729
imp 730 77
imp 731 77
all 732
imp 733 77
imp 697 734
imp 735 77
imp 713 736
imp 737 77
= 255 163
imp 739 77
all 740
imp 741 77
imp 742 393
= 164 110
imp 744 77
all 745
imp 746 77
= 194 154
imp 321 478
imp 749 77
imp 750 77
imp 436 751
imp 752 77
imp 753 77
imp 748 754
imp 755 77
imp 756 77
all 757
imp 758 77
imp 759 77
all 760
imp 761 77
imp 762 77
all 763
imp 764 77
imp 765 77
all 766
imp 767 77
imp 747 768
imp 769 77
imp 743 770
imp 771 77
v n17
= 116 773
imp 774 77
all 775
imp 776 77
imp 777 522
all 778
all 779
s 158
* 781 5
s 782
= 293 783
imp 784 77
all 785
imp 786 77
* 1 783
+ 788 93
= 17 789
imp 790 77
all 791
imp 792 77
imp 793 77
imp 787 794
imp 795 77
imp 796 77
imp 780 797
imp 798 77
imp 799 77
imp 210 800
imp 801 77
imp 802 77
all 803
imp 804 77
imp 805 77
all 806
imp 807 77
s 154
* 809 285
s 810
= 7 811
imp 812 77
all 813
imp 814 77
* 1 811
+ 816 5
= 557 817
imp 818 77
all 819
imp 820 77
imp 821 77
imp 815 822
imp 823 77
imp 824 571
imp 825 77
imp 826 77
imp 808 827
imp 828 77
imp 829 77
imp 772 830
imp 831 77
imp 832 77
imp 738 833
imp 834 77
imp 835 77
imp 708 836
imp 837 77
imp 838 77
all 839
imp 840 77
imp 841 77
all 842
imp 843 77
imp 844 77
all 845
imp 846 77
imp 847 77
all 848
imp 849 77
imp 850 77
all 851
imp 852 77
imp 693 853
imp 693 77
imp 855 603
imp 856 77
imp 854 857
imp 858 77
imp 859 626
imp 860 77
imp 861 77
imp 131 862
imp 863 77
imp 864 77
all 865
imp 866 77
imp 867 77
all 868
imp 869 77
imp 153 870
all 871
imp 872 77
imp 148 873
imp 874 77
imp 875 77
imp 89 876
imp 877 77
imp 878 77
all 879
imp 880 77
imp 881 77
all 882
imp 883 77
imp 884 626
imp 885 77
imp 886 77
imp 131 887
imp 888 77
imp 889 77
all 890
imp 891 77
imp 892 77
all 893
imp 894 77
imp 114 895
all 896
imp 897 77
imp 109 898
imp 899 77
imp 900 77
imp 89 901
imp 902 77
imp 903 77
all 904
imp 905 77
imp 906 77
all 907
imp 908 77
imp 909 77
all 910
imp 911 77
all 912
all 913
all 914
all 915
all 916
all 917
imp 918 918
s 358
* 920 5
s 921
= 255 922
imp 923 77
all 924
imp 925 77
* 1 922
+ 927 110
= 17 928
imp 929 77
all 930
imp 931 77
imp 932 77
imp 926 933
imp 934 77
= 7 154
imp 936 77
all 937
imp 938 77
+ 358 1
= 940 444
imp 941 77
all 942
imp 943 77
+ 329 90
= 945 163
imp 944 946
+ 444 1
= 948 358
imp 949 77
all 950
imp 951 77
imp 952 191
imp 953 77
imp 947 954
imp 955 77
* 920 158
s 957
= 92 958
imp 959 77
all 960
imp 961 77
* 1 958
+ 963 90
= 193 964
imp 965 77
all 966
imp 967 77
imp 968 77
imp 962 969
imp 970 77
+ 445 1
= 972 358
imp 973 77
all 974
imp 975 77
= 5 0
imp 976 977
+ 132 90
= 979 773
= 116 557
imp 981 77
all 982
imp 983 77
imp 984 250
all 985
all 986
* 185 5
s 988
= 255 989
imp 990 77
all 991
imp 992 77
* 1 989
+ 994 110
= 17 995
imp 996 77
all 997
imp 998 77
imp 999 77
imp 993 1000
imp 1001 77
imp 1002 77
imp 987 1003
imp 1004 77
imp 1005 77
imp 210 1006
imp 1007 77
imp 1008 77
all 1009
imp 1010 77
imp 1011 77
all 1012
imp 1013 77
= 116 158
imp 1015 77
all 1016
imp 1017 77
imp 1018 250
all 1019
all 1020
* 550 5
s 1022
= 293 1023
imp 1024 77
all 1025
imp 1026 77
* 1 1023
+ 1028 93
= 17 1029
imp 1030 77
all 1031
imp 1032 77
imp 1033 77
imp 1027 1034
imp 1035 77
imp 1036 77
imp 1021 1037
imp 1038 77
imp 1039 77
imp 210 1040
imp 1041 77
imp 1042 77
all 1043
imp 1044 77
imp 1045 77
all 1046
imp 1047 77
* 44 110
= 1049 17
imp 1050 77
imp 357 1051
imp 1052 77
imp 1053 77
imp 1048 1054
imp 1055 77
imp 1056 77
imp 1014 1057
imp 1058 77
imp 1059 77
imp 980 1060
imp 1061 77
imp 1062 77
all 1063
imp 1064 77
imp 1065 77
all 1066
imp 1067 77
imp 1068 77
all 1069
imp 1070 77
imp 1071 77
all 1072
imp 1073 77
imp 944 1074
imp 1075 77
imp 978 1076
imp 1077 77
* 5 773
s 1079
+ 1080 1
= 1081 236
imp 1082 77
all 1083
imp 1084 77
+ 241 1079
= 93 1086
imp 1087 77
all 1088
imp 1089 77
imp 1090 77
imp 1085 1091
imp 1092 77
imp 230 1093
imp 325 1094
all 1095
all 1096
imp 1097 346
imp 1098 77
imp 1099 77
imp 210 1100
imp 1101 77
imp 1102 77
all 1103
imp 1104 77
imp 1105 77
all 1106
imp 1107 77
= 93 67
imp 1109 77
imp 1108 1110
imp 1111 77
imp 1112 77
imp 1078 1113
imp 1114 77
imp 1115 77
imp 971 1116
imp 1117 77
imp 1118 77
imp 956 1119
imp 1120 77
imp 1121 77
all 1122
imp 1123 77
imp 1124 77
all 1125
imp 1126 77
imp 1127 77
all 1128
imp 1129 77
imp 1130 77
all 1131
imp 1132 77
imp 1133 626
imp 1134 77
imp 1135 77
imp 131 1136
imp 1137 77
imp 1138 77
all 1139
imp 1140 77
imp 1141 77
all 1142
imp 1143 77
imp 939 1144
all 1145
imp 1146 77
imp 935 1147
imp 1148 77
imp 1149 77
imp 89 1150
imp 1151 77
imp 1152 77
all 1153
imp 1154 77
imp 1155 77
all 1156
imp 1157 77
= 293 922
imp 1159 77
all 1160
imp 1161 77
+ 927 93
= 17 1163
imp 1164 77
all 1165
imp 1166 77
imp 1167 77
imp 1162 1168
imp 1169 77
s 773
* 5 1171
s 1172
+ 1173 1
= 1174 236
imp 1175 77
all 1176
imp 1177 77
+ 241 1172
= 93 1179
imp 1180 77
all 1181
imp 1182 77
imp 1183 77
imp 1178 1184
imp 1185 77
imp 230 1186
imp 325 1187
all 1188
all 1189
imp 1190 346
imp 1191 77
imp 1192 77
imp 210 1193
imp 1194 77
imp 1195 77
all 1196
imp 1197 77
imp 1198 77
all 1199
imp 1200 77
imp 1201 1110
imp 1202 77
imp 1203 77
imp 1078 1204
imp 1205 77
imp 1206 77
imp 971 1207
imp 1208 77
imp 1209 77
imp 956 1210
imp 1211 77
imp 1212 77
all 1213
imp 1214 77
imp 1215 77
all 1216
imp 1217 77
imp 1218 77
all 1219
imp 1220 77
imp 1221 77
all 1222
imp 1223 77
imp 1224 626
imp 1225 77
imp 1226 77
imp 131 1227
imp 1228 77
imp 1229 77
all 1230
imp 1231 77
imp 1232 77
all 1233
imp 1234 77
imp 939 1235
all 1236
imp 1237 77
imp 1170 1238
imp 1239 77
imp 1240 77
imp 89 1241
imp 1242 77
imp 1243 77
all 1244
imp 1245 77
imp 1246 77
all 1247
imp 1248 77
= 92 922
imp 1250 77
all 1251
imp 1252 77
+ 927 90
= 17 1254
imp 1255 77
all 1256
imp 1257 77
imp 1258 77
imp 1253 1259
imp 1260 77
s 170
* 1262 5
s 1263
= 92 1264
imp 1265 77
all 1266
imp 1267 77
* 1 1264
+ 1269 90
= 17 1270
imp 1271 77
all 1272
imp 1273 77
imp 1274 77
imp 1268 1275
imp 1276 77
= 7 163
imp 1278 77
all 1279
imp 1280 77
imp 1281 637
all 1282
imp 1283 77
imp 1277 1284
imp 1285 77
imp 1286 77
imp 89 1287
imp 1288 77
imp 1289 77
all 1290
imp 1291 77
imp 1292 77
all 1293
imp 1294 77
imp 1295 626
imp 1296 77
imp 1297 77
imp 131 1298
imp 1299 77
imp 1300 77
all 1301
imp 1302 77
imp 1303 77
all 1304
imp 1305 77
imp 939 1306
all 1307
imp 1308 77
imp 1261 1309
imp 1310 77
imp 1311 77
imp 89 1312
imp 1313 77
imp 1314 77
all 1315
imp 1316 77
imp 1317 77
all 1318
imp 1319 77
= 5 25
imp 1320 1321
imp 1249 1322
imp 1158 1323
all 1324
all 1325
all 1326
all 1327
all 1328
all 1329
all 1330
imp 1331 1331
* 254 5
s 1333
= 293 1334
imp 1335 77
all 1336
imp 1337 77
* 1 1334
+ 1339 93
= 17 1340
imp 1341 77
all 1342
imp 1343 77
imp 1344 77
imp 1338 1345
imp 1346 77
= 7 329
imp 1348 77
all 1349
imp 1350 77
= 92 411
imp 1352 77
all 1353
imp 1354 77
+ 416 90
= 17 1356
imp 1357 77
all 1358
imp 1359 77
imp 1360 77
imp 1355 1361
imp 1362 77
= 7 170
imp 1364 77
all 1365
imp 1366 77
= 157 193
imp 1368 77
all 1369
imp 1370 77
= 164 285
imp 1372 77
all 1373
imp 1374 77
= 171 165
imp 1375 1376
+ 285 1
= 1378 163
imp 1379 77
all 1380
imp 1381 77
imp 1382 180
imp 1383 77
imp 1377 1384
imp 1385 77
s 285
+ 1387 1
= 1388 163
imp 1389 77
all 1390
imp 1391 77
imp 1392 191
v n24
= 194 1394
v n29
= 116 1396
imp 1397 77
all 1398
imp 1399 77
imp 1400 250
all 1401
all 1402
v n27
s 1404
* 1405 5
s 1406
= 255 1407
imp 1408 77
all 1409
imp 1410 77
* 1 1407
+ 1412 110
= 17 1413
imp 1414 77
all 1415
imp 1416 77
imp 1417 77
imp 1411 1418
imp 1419 77
imp 1420 77
imp 1403 1421
imp 1422 77
imp 1423 77
imp 210 1424
imp 1425 77
imp 1426 77
all 1427
imp 1428 77
imp 1429 77
all 1430
imp 1431 77
imp 1432 367
imp 1433 77
imp 1434 77
imp 1395 1435
imp 1436 77
imp 1437 77
all 1438
imp 1439 77
imp 1440 77
all 1441
imp 1442 77
imp 1443 77
all 1444
imp 1445 77
imp 1446 77
all 1447
imp 1448 77
imp 1375 1449
imp 1450 77
imp 1393 1451
imp 1452 77
* 5 1394
s 1454
+ 1455 1
= 1456 236
imp 1457 77
all 1458
imp 1459 77
+ 241 1454
= 93 1461
imp 1462 77
all 1463
imp 1464 77
imp 1465 77
imp 1460 1466
imp 1467 77
imp 230 1468
imp 506 1469
all 1470
all 1471
imp 1472 538
imp 1473 77
imp 1474 77
imp 210 1475
imp 1476 77
imp 1477 77
all 1478
imp 1479 77
imp 1480 77
all 1481
imp 1482 77
* 550 557
s 1484
= 7 1485
imp 1486 77
all 1487
imp 1488 77
* 1 1485
+ 1490 5
= 195 1491
imp 1492 77
all 1493
imp 1494 77
imp 1495 77
imp 1489 1496
imp 1497 77
imp 1498 571
imp 1499 77
imp 1500 77
imp 1483 1501
imp 1502 77
imp 1503 77
imp 502 1504
imp 1505 77
imp 1506 77
imp 1453 1507
imp 1508 77
imp 1509 77
imp 1386 1510
imp 1511 77
imp 1512 77
all 1513
imp 1514 77
imp 1515 77
all 1516
imp 1517 77
imp 1518 77
all 1519
imp 1520 77
imp 1521 77
all 1522
imp 1523 77
imp 1524 77
all 1525
imp 1526 77
imp 1371 1527
imp 1371 77
imp 1529 603
imp 1530 77
imp 1528 1531
imp 1532 77
imp 1533 626
imp 1534 77
imp 1535 77
imp 131 1536
imp 1537 77
imp 1538 77
all 1539
imp 1540 77
imp 1541 77
all 1542
imp 1543 77
imp 1367 1544
all 1545
imp 1546 77
imp 1363 1547
imp 1548 77
imp 1549 77
imp 89 1550
imp 1551 77
imp 1552 77
all 1553
imp 1554 77
imp 1555 77
all 1556
imp 1557 77
imp 1558 626
imp 1559 77
imp 1560 77
imp 131 1561
imp 1562 77
imp 1563 77
all 1564
imp 1565 77
imp 1566 77
all 1567
imp 1568 77
imp 1351 1569
all 1570
imp 1571 77
imp 1347 1572
imp 1573 77
imp 1574 77
imp 89 1575
imp 1576 77
imp 1577 77
all 1578
imp 1579 77
imp 1580 77
all 1581
imp 1582 77
= 7 358
imp 1584 77
all 1585
imp 1586 77
= 689 193
imp 1588 77
all 1589
imp 1590 77
= 395 285
imp 1592 77
all 1593
imp 1594 77
= 698 165
imp 1595 1596
= 1378 154
imp 1598 77
all 1599
imp 1600 77
imp 1601 180
imp 1602 77
imp 1597 1603
imp 1604 77
= 1388 154
imp 1606 77
all 1607
imp 1608 77
imp 1609 191
= 400 1394
imp 1432 717
imp 1612 77
imp 1613 77
imp 1611 1614
imp 1615 77
imp 1616 77
all 1617
imp 1618 77
imp 1619 77
all 1620
imp 1621 77
imp 1622 77
all 1623
imp 1624 77
imp 1625 77
all 1626
imp 1627 77
imp 1595 1628
imp 1629 77
imp 1610 1630
imp 1631 77
imp 777 1469
all 1633
all 1634
imp 1635 797
imp 1636 77
imp 1637 77
imp 210 1638
imp 1639 77
imp 1640 77
all 1641
imp 1642 77
imp 1643 77
all 1644
imp 1645 77
* 809 557
s 1647
= 7 1648
imp 1649 77
all 1650
imp 1651 77
* 1 1648
+ 1653 5
= 195 1654
imp 1655 77
all 1656
imp 1657 77
imp 1658 77
imp 1652 1659
imp 1660 77
imp 1661 571
imp 1662 77
imp 1663 77
imp 1646 1664
imp 1665 77
imp 1666 77
imp 772 1667
imp 1668 77
imp 1669 77
imp 1632 1670
imp 1671 77
imp 1672 77
imp 1605 1673
imp 1674 77
imp 1675 77
all 1676
imp 1677 77
imp 1678 77
all 1679
imp 1680 77
imp 1681 77
all 1682
imp 1683 77
imp 1684 77
all 1685
imp 1686 77
imp 1687 77
all 1688
imp 1689 77
imp 1591 1690
imp 1591 77
imp 1692 603
imp 1693 77
imp 1691 1694
imp 1695 77
imp 1696 626
imp 1697 77
imp 1698 77
imp 131 1699
imp 1700 77
imp 1701 77
all 1702
imp 1703 77
imp 1704 77
all 1705
imp 1706 77
imp 153 1707
all 1708
imp 1709 77
imp 148 1710
imp 1711 77
imp 1712 77
imp 89 1713
imp 1714 77
imp 1715 77
all 1716
imp 1717 77
imp 1718 77
all 1719
imp 1720 77
imp 1721 626
imp 1722 77
imp 1723 77
imp 131 1724
imp 1725 77
imp 1726 77
all 1727
imp 1728 77
imp 1729 77
all 1730
imp 1731 77
imp 1587 1732
all 1733
imp 1734 77
imp 345 1735
imp 1736 77
imp 1737 77
imp 89 1738
imp 1739 77
imp 1740 77
all 1741
imp 1742 77
imp 1743 77
all 1744
imp 1745 77
= 5 1
imp 1746 1747
imp 1583 1748
all 1749
all 1750
all 1751
all 1752
all 1753
all 1754
all 1755
all 1756
imp 1757 1757
+ 90 1
v n9
s 1760
= 1759 1761
imp 1762 77
all 1763
imp 1764 77
* 254 172
s 1766
= 116 1767
imp 1768 77
all 1769
imp 1770 77
* 1 1767
+ 1772 17
= 165 1773
imp 1774 77
all 1775
imp 1776 77
imp 1777 77
imp 1771 1778
imp 1779 77
+ 133 1
= 1781 110
imp 1782 77
all 1783
imp 1784 77
imp 1785 603
+ 110 1
= 1787 132
imp 1788 77
all 1789
imp 1790 77
= 155 163
v n18
= 116 1793
imp 1794 77
all 1795
imp 1796 77
imp 1797 250
all 1798
all 1799
s 193
* 1801 5
s 1802
= 255 1803
imp 1804 77
all 1805
imp 1806 77
* 1 1803
+ 1808 110
= 17 1809
imp 1810 77
all 1811
imp 1812 77
imp 1813 77
imp 1807 1814
imp 1815 77
imp 1816 77
imp 1800 1817
imp 1818 77
imp 1819 77
imp 210 1820
imp 1821 77
imp 1822 77
all 1823
imp 1824 77
imp 1825 77
all 1826
imp 1827 77
= 293 411
imp 1829 77
all 1830
imp 1831 77
+ 416 93
= 17 1833
imp 1834 77
all 1835
imp 1836 77
imp 1837 77
imp 1832 1838
imp 1839 77
imp 1840 77
imp 408 1841
imp 1842 77
imp 1843 77
imp 210 1844
imp 1845 77
imp 1846 77
all 1847
imp 1848 77
imp 1849 77
all 1850
imp 1851 77
* 44 93
= 1853 17
imp 1854 77
imp 357 1855
imp 1856 77
imp 1857 77
imp 1852 1858
imp 1859 77
imp 1860 77
imp 1828 1861
imp 1862 77
imp 1863 77
imp 1792 1864
imp 1865 77
imp 1866 77
all 1867
imp 1868 77
imp 1869 77
all 1870
imp 1871 77
imp 1872 77
all 1873
imp 1874 77
imp 1875 77
all 1876
imp 1877 77
imp 1791 1878
imp 1879 77
imp 1786 1880
imp 1881 77
= 17 44
imp 1883 77
imp 1882 1884
imp 1885 77
imp 1886 77
imp 1780 1887
imp 1888 77
imp 1889 77
all 1890
imp 1891 77
imp 1892 77
all 1893
imp 1894 77
imp 1895 626
imp 1896 77
imp 1897 77
imp 131 1898
imp 1899 77
imp 1900 77
all 1901
imp 1902 77
imp 1903 77
all 1904
imp 1905 77
imp 1351 1906
all 1907
imp 1908 77
imp 1347 1909
imp 1910 77
imp 1911 77
imp 89 1912
imp 1913 77
imp 1914 77
all 1915
imp 1916 77
imp 1917 77
all 1918
imp 1919 77
= 92 1334
imp 1921 77
all 1922
imp 1923 77
+ 1339 90
= 17 1925
imp 1926 77
all 1927
imp 1928 77
imp 1929 77
imp 1924 1930
imp 1931 77
* 254 773
s 1933
= 116 1934
imp 1935 77
all 1936
imp 1937 77
* 1 1934
+ 1939 17
= 1793 1940
imp 1941 77
all 1942
imp 1943 77
imp 1944 77
imp 1938 1945
imp 1946 77
imp 1947 1887
imp 1948 77
imp 1949 77
all 1950
imp 1951 77
imp 1952 77
all 1953
imp 1954 77
imp 1955 626
imp 1956 77
imp 1957 77
imp 131 1958
imp 1959 77
imp 1960 77
all 1961
imp 1962 77
imp 1963 77
all 1964
imp 1965 77
imp 1351 1966
all 1967
imp 1968 77
imp 1932 1969
imp 1970 77
imp 1971 77
imp 89 1972
imp 1973 77
imp 1974 77
all 1975
imp 1976 77
imp 1977 77
all 1978
imp 1979 77
* 17 329
+ 1 1981
= 5 1982
imp 1980 1983
imp 1920 1984
imp 1765 1985
all 1986
all 1987
all 1988
= 116 132
imp 1990 77
all 1991
imp 1992 77
* 5 1761
s 1994
+ 1995 1
= 1996 236
imp 1997 77
all 1998
imp 1999 77
+ 241 1994
= 93 2001
imp 2002 77
all 2003
imp 2004 77
imp 2005 77
imp 2000 2006
imp 2007 77
imp 230 2008
imp 1993 2009
all 2010
all 2011
* 809 5
s 2013
= 255 2014
imp 2015 77
all 2016
imp 2017 77
* 1 2014
+ 2019 110
= 17 2020
imp 2021 77
all 2022
imp 2023 77
imp 2024 77
imp 2018 2025
imp 2026 77
imp 2027 77
imp 2012 2028
imp 2029 77
imp 2030 77
imp 210 2031
imp 2032 77
imp 2033 77
all 2034
imp 2035 77
imp 2036 77
all 2037
imp 2038 77
s 809
* 2040 5
s 2041
= 293 2042
imp 2043 77
all 2044
imp 2045 77
* 1 2042
+ 2047 93
= 17 2048
imp 2049 77
all 2050
imp 2051 77
imp 2052 77
imp 2046 2053
imp 2054 77
= 7 1761
imp 2056 77
all 2057
imp 2058 77
s 550
* 2060 5
s 2061
= 92 2062
imp 2063 77
all 2064
imp 2065 77
* 1 2062
+ 2067 90
= 17 2068
imp 2069 77
all 2070
imp 2071 77
imp 2072 77
imp 2066 2073
imp 2074 77
= 7 445
imp 2076 77
all 2077
imp 2078 77
= 689 1801
imp 2080 77
all 2081
imp 2082 77
= 395 1387
imp 2084 77
all 2085
imp 2086 77
= 698 185
imp 2087 2088
imp 1609 180
imp 2090 77
imp 2089 2091
imp 2092 77
s 1387
+ 2094 1
= 2095 154
imp 2096 77
all 2097
imp 2098 77
imp 2099 191
s 1394
= 400 2101
s 1396
= 116 2103
imp 2104 77
all 2105
imp 2106 77
imp 2107 250
all 2108
all 2109
s 1405
* 2111 5
s 2112
= 255 2113
imp 2114 77
all 2115
imp 2116 77
* 1 2113
+ 2118 110
= 17 2119
imp 2120 77
all 2121
imp 2122 77
imp 2123 77
imp 2117 2124
imp 2125 77
imp 2126 77
imp 2110 2127
imp 2128 77
imp 2129 77
imp 210 2130
imp 2131 77
imp 2132 77
all 2133
imp 2134 77
imp 2135 77
all 2136
imp 2137 77
imp 2138 717
imp 2139 77
imp 2140 77
imp 2102 2141
imp 2142 77
imp 2143 77
all 2144
imp 2145 77
imp 2146 77
all 2147
imp 2148 77
imp 2149 77
all 2150
imp 2151 77
imp 2152 77
all 2153
imp 2154 77
imp 2087 2155
imp 2156 77
imp 2100 2157
imp 2158 77
* 809 1394
s 2160
= 7 2161
imp 2162 77
all 2163
imp 2164 77
v n25
* 1 2161
+ 2167 5
= 2166 2168
imp 2169 77
all 2170
imp 2171 77
imp 2172 77
imp 2165 2173
imp 2174 77
imp 2175 571
imp 2176 77
imp 2177 77
imp 1646 2178
imp 2179 77
imp 2180 77
imp 772 2181
imp 2182 77
imp 2183 77
imp 2159 2184
imp 2185 77
imp 2186 77
imp 2093 2187
imp 2188 77
imp 2189 77
all 2190
imp 2191 77
imp 2192 77
all 2193
imp 2194 77
imp 2195 77
all 2196
imp 2197 77
imp 2198 77
all 2199
imp 2200 77
imp 2201 77
all 2202
imp 2203 77
imp 2083 2204
imp 2083 77
imp 2206 603
imp 2207 77
imp 2205 2208
imp 2209 77
imp 2210 626
imp 2211 77
imp 2212 77
imp 131 2213
imp 2214 77
imp 2215 77
all 2216
imp 2217 77
imp 2218 77
all 2219
imp 2220 77
imp 2079 2221
all 2222
imp 2223 77
imp 2075 2224
imp 2225 77
imp 2226 77
imp 89 2227
imp 2228 77
imp 2229 77
all 2230
imp 2231 77
imp 2232 77
all 2233
imp 2234 77
imp 2235 626
imp 2236 77
imp 2237 77
imp 131 2238
imp 2239 77
imp 2240 77
all 2241
imp 2242 77
imp 2243 77
all 2244
imp 2245 77
imp 2059 2246
all 2247
imp 2248 77
imp 2055 2249
imp 2250 77
imp 2251 77
imp 89 2252
imp 2253 77
imp 2254 77
all 2255
imp 2256 77
imp 2257 77
all 2258
imp 2259 77
= 92 2042
imp 2261 77
all 2262
imp 2263 77
+ 2047 90
= 17 2265
imp 2266 77
all 2267
imp 2268 77
imp 2269 77
imp 2264 2270
imp 2271 77
imp 2159 1670
imp 2273 77
imp 2274 77
imp 2093 2275
imp 2276 77
imp 2277 77
all 2278
imp 2279 77
imp 2280 77
all 2281
imp 2282 77
imp 2283 77
all 2284
imp 2285 77
imp 2286 77
all 2287
imp 2288 77
imp 2289 77
all 2290
imp 2291 77
imp 2083 2292
imp 2293 2208
imp 2294 77
imp 2295 626
imp 2296 77
imp 2297 77
imp 131 2298
imp 2299 77
imp 2300 77
all 2301
imp 2302 77
imp 2303 77
all 2304
imp 2305 77
imp 2079 2306
all 2307
imp 2308 77
imp 2075 2309
imp 2310 77
imp 2311 77
imp 89 2312
imp 2313 77
imp 2314 77
all 2315
imp 2316 77
imp 2317 77
all 2318
imp 2319 77
imp 2320 626
imp 2321 77
imp 2322 77
imp 131 2323
imp 2324 77
imp 2325 77
all 2326
imp 2327 77
imp 2328 77
all 2329
imp 2330 77
imp 2059 2331
all 2332
imp 2333 77
imp 2272 2334
imp 2335 77
imp 2336 77
imp 89 2337
imp 2338 77
imp 2339 77
all 2340
imp 2341 77
imp 2342 77
all 2343
imp 2344 77
* 254 90
* 2346 17
+ 1 2347
= 5 2348
imp 2345 2349
imp 2260 2350
imp 2039 2351
imp 1989 2352
all 2353
all 2354
all 2355
all 2356
all 2357
all 2358
all 2359
all 2360
all 2361
all 2362
imp 2363 2363
s 409
* 2365 5
s 2366
= 92 2367
imp 2368 77
all 2369
imp 2370 77
* 1 2367
+ 2372 90
= 17 2373
imp 2374 77
all 2375
imp 2376 77
imp 2377 77
imp 2371 2378
imp 2379 77
= 7 1262
imp 2381 77
all 2382
imp 2383 77
s 1801
* 2385 5
s 2386
= 92 2387
imp 2388 77
all 2389
imp 2390 77
* 1 2387
+ 2392 90
= 17 2393
imp 2394 77
all 2395
imp 2396 77
imp 2397 77
imp 2391 2398
imp 2399 77
= 7 1171
imp 2401 77
all 2402
imp 2403 77
= 157 294
imp 2405 77
all 2406
imp 2407 77
= 164 2101
imp 2409 77
all 2410
imp 2411 77
s 195
= 171 2413
imp 2412 2414
+ 2101 1
= 2416 163
imp 2417 77
all 2418
imp 2419 77
imp 2420 180
imp 2421 77
imp 2415 2422
imp 2423 77
s 2101
+ 2425 1
= 2426 163
imp 2427 77
all 2428
imp 2429 77
imp 2430 191
= 194 1405
v n32
s 2433
= 116 2434
imp 2435 77
all 2436
imp 2437 77
imp 2438 250
all 2439
all 2440
v n30
s 2442
s 2443
* 2444 5
s 2445
= 255 2446
imp 2447 77
all 2448
imp 2449 77
* 1 2446
+ 2451 110
= 17 2452
imp 2453 77
all 2454
imp 2455 77
imp 2456 77
imp 2450 2457
imp 2458 77
imp 2459 77
imp 2441 2460
imp 2461 77
imp 2462 77
imp 210 2463
imp 2464 77
imp 2465 77
all 2466
imp 2467 77
imp 2468 77
all 2469
imp 2470 77
imp 2471 367
imp 2472 77
imp 2473 77
imp 2432 2474
imp 2475 77
imp 2476 77
all 2477
imp 2478 77
imp 2479 77
all 2480
imp 2481 77
imp 2482 77
all 2483
imp 2484 77
imp 2485 77
all 2486
imp 2487 77
imp 2412 2488
imp 2489 77
imp 2431 2490
imp 2491 77
* 5 256
s 2493
+ 2494 1
= 2495 236
imp 2496 77
all 2497
imp 2498 77
+ 241 2493
= 93 2500
imp 2501 77
all 2502
imp 2503 77
imp 2504 77
imp 2499 2505
imp 2506 77
imp 230 2507
imp 506 2508
all 2509
all 2510
imp 2511 538
imp 2512 77
imp 2513 77
imp 210 2514
imp 2515 77
imp 2516 77
all 2517
imp 2518 77
imp 2519 77
all 2520
imp 2521 77
* 550 1404
s 2523
= 7 2524
imp 2525 77
all 2526
imp 2527 77
* 1 2524
+ 2529 5
= 211 2530
imp 2531 77
all 2532
imp 2533 77
imp 2534 77
imp 2528 2535
imp 2536 77
imp 2537 571
imp 2538 77
imp 2539 77
imp 2522 2540
imp 2541 77
imp 2542 77
imp 502 2543
imp 2544 77
imp 2545 77
imp 2492 2546
imp 2547 77
imp 2548 77
imp 2424 2549
imp 2550 77
imp 2551 77
all 2552
imp 2553 77
imp 2554 77
all 2555
imp 2556 77
imp 2557 77
all 2558
imp 2559 77
imp 2560 77
all 2561
imp 2562 77
imp 2563 77
all 2564
imp 2565 77
imp 2408 2566
imp 2408 77
imp 2568 603
imp 2569 77
imp 2567 2570
imp 2571 77
imp 2572 626
imp 2573 77
imp 2574 77
imp 131 2575
imp 2576 77
imp 2577 77
all 2578
imp 2579 77
imp 2580 77
all 2581
imp 2582 77
imp 2404 2583
all 2584
imp 2585 77
imp 2400 2586
imp 2587 77
imp 2588 77
imp 89 2589
imp 2590 77
imp 2591 77
all 2592
imp 2593 77
imp 2594 77
all 2595
imp 2596 77
imp 2597 626
imp 2598 77
imp 2599 77
imp 131 2600
imp 2601 77
imp 2602 77
all 2603
imp 2604 77
imp 2605 77
all 2606
imp 2607 77
imp 2384 2608
all 2609
imp 2610 77
imp 2380 2611
imp 2612 77
imp 2613 77
imp 89 2614
imp 2615 77
imp 2616 77
all 2617
imp 2618 77
imp 2619 77
all 2620
imp 2621 77
imp 2622 77
all 2623
s 1171
* 2625 5
s 2626
= 92 2627
imp 2628 77
all 2629
imp 2630 77
* 1 2627
+ 2632 90
= 17 2633
imp 2634 77
all 2635
imp 2636 77
imp 2637 77
imp 2631 2638
imp 2639 77
s 1793
= 7 2641
imp 2642 77
all 2643
imp 2644 77
= 157 185
imp 2646 77
all 2647
imp 2648 77
s 2166
= 164 2650
imp 2651 77
all 2652
imp 2653 77
= 171 2101
imp 2654 2655
+ 2650 1
= 2657 163
imp 2658 77
all 2659
imp 2660 77
imp 2661 180
imp 2662 77
imp 2656 2663
imp 2664 77
s 2650
+ 2666 1
= 2667 163
imp 2668 77
all 2669
imp 2670 77
imp 2671 191
s 211
= 194 2673
v n33
s 2675
= 116 2676
imp 2677 77
all 2678
imp 2679 77
imp 2680 250
all 2681
all 2682
v n31
s 2684
s 2685
* 2686 5
s 2687
= 255 2688
imp 2689 77
all 2690
imp 2691 77
* 1 2688
+ 2693 110
= 17 2694
imp 2695 77
all 2696
imp 2697 77
imp 2698 77
imp 2692 2699
imp 2700 77
imp 2701 77
imp 2683 2702
imp 2703 77
imp 2704 77
imp 210 2705
imp 2706 77
imp 2707 77
all 2708
imp 2709 77
imp 2710 77
all 2711
imp 2712 77
imp 2713 367
imp 2714 77
imp 2715 77
imp 2674 2716
imp 2717 77
imp 2718 77
all 2719
imp 2720 77
imp 2721 77
all 2722
imp 2723 77
imp 2724 77
all 2725
imp 2726 77
imp 2727 77
all 2728
imp 2729 77
imp 2654 2730
imp 2731 77
imp 2672 2732
imp 2733 77
* 5 1404
s 2735
+ 2736 1
= 2737 236
imp 2738 77
all 2739
imp 2740 77
+ 241 2735
= 93 2742
imp 2743 77
all 2744
imp 2745 77
imp 2746 77
imp 2741 2747
imp 2748 77
imp 230 2749
imp 506 2750
all 2751
all 2752
imp 2753 538
imp 2754 77
imp 2755 77
imp 210 2756
imp 2757 77
imp 2758 77
all 2759
imp 2760 77
imp 2761 77
all 2762
imp 2763 77
* 550 211
s 2765
= 7 2766
imp 2767 77
all 2768
imp 2769 77
* 1 2766
+ 2771 5
= 1396 2772
imp 2773 77
all 2774
imp 2775 77
imp 2776 77
imp 2770 2777
imp 2778 77
imp 2779 571
imp 2780 77
imp 2781 77
imp 2764 2782
imp 2783 77
imp 2784 77
imp 502 2785
imp 2786 77
imp 2787 77
imp 2734 2788
imp 2789 77
imp 2790 77
imp 2665 2791
imp 2792 77
imp 2793 77
all 2794
imp 2795 77
imp 2796 77
all 2797
imp 2798 77
imp 2799 77
all 2800
imp 2801 77
imp 2802 77
all 2803
imp 2804 77
imp 2805 77
all 2806
imp 2807 77
imp 2649 2808
imp 2649 77
imp 2810 603
imp 2811 77
imp 2809 2812
imp 2813 77
imp 2814 626
imp 2815 77
imp 2816 77
imp 131 2817
imp 2818 77
imp 2819 77
all 2820
imp 2821 77
imp 2822 77
all 2823
imp 2824 77
imp 2645 2825
all 2826
imp 2827 77
imp 2640 2828
imp 2829 77
imp 2830 77
imp 89 2831
imp 2832 77
imp 2833 77
all 2834
imp 2835 77
imp 2836 77
all 2837
imp 2838 77
imp 2839 626
imp 2840 77
imp 2841 77
imp 131 2842
imp 2843 77
imp 2844 77
all 2845
imp 2846 77
imp 2847 77
all 2848
imp 2849 77
imp 114 2850
all 2851
imp 2852 77
imp 109 2853
imp 2854 77
imp 2855 77
imp 89 2856
imp 2857 77
imp 2858 77
all 2859
imp 2860 77
imp 2861 77
all 2862
imp 2863 77
imp 2864 77
all 2865
imp 2866 77
= 157 1387
imp 2868 77
all 2869
imp 2870 77
= 164 257
imp 2872 77
all 2873
imp 2874 77
= 171 2650
imp 2875 2876
+ 257 1
= 2878 163
imp 2879 77
all 2880
imp 2881 77
imp 2882 180
imp 2883 77
imp 2877 2884
imp 2885 77
s 257
+ 2887 1
= 2888 163
imp 2889 77
all 2890
imp 2891 77
imp 2892 191
= 194 2103
v n34
s 2895
= 116 2896
imp 2897 77
all 2898
imp 2899 77
imp 2900 250
all 2901
all 2902
s 2434
* 2904 5
s 2905
= 255 2906
imp 2907 77
all 2908
imp 2909 77
* 1 2906
+ 2911 110
= 17 2912
imp 2913 77
all 2914
imp 2915 77
imp 2916 77
imp 2910 2917
imp 2918 77
imp 2919 77
imp 2903 2920
imp 2921 77
imp 2922 77
imp 210 2923
imp 2924 77
imp 2925 77
all 2926
imp 2927 77
imp 2928 77
all 2929
imp 2930 77
imp 2931 367
imp 2932 77
imp 2933 77
imp 2894 2934
imp 2935 77
imp 2936 77
all 2937
imp 2938 77
imp 2939 77
all 2940
imp 2941 77
imp 2942 77
all 2943
imp 2944 77
imp 2945 77
all 2946
imp 2947 77
imp 2875 2948
imp 2949 77
imp 2893 2950
imp 2951 77
* 5 211
s 2953
+ 2954 1
= 2955 236
imp 2956 77
all 2957
imp 2958 77
+ 241 2953
= 93 2960
imp 2961 77
all 2962
imp 2963 77
imp 2964 77
imp 2959 2965
imp 2966 77
imp 230 2967
imp 506 2968
all 2969
all 2970
imp 2971 538
imp 2972 77
imp 2973 77
imp 210 2974
imp 2975 77
imp 2976 77
all 2977
imp 2978 77
imp 2979 77
all 2980
imp 2981 77
* 550 1396
s 2983
= 7 2984
imp 2985 77
all 2986
imp 2987 77
* 1 2984
+ 2989 5
= 2442 2990
imp 2991 77
all 2992
imp 2993 77
imp 2994 77
imp 2988 2995
imp 2996 77
imp 2997 571
imp 2998 77
imp 2999 77
imp 2982 3000
imp 3001 77
imp 3002 77
imp 502 3003
imp 3004 77
imp 3005 77
imp 2952 3006
imp 3007 77
imp 3008 77
imp 2886 3009
imp 3010 77
imp 3011 77
all 3012
imp 3013 77
imp 3014 77
all 3015
imp 3016 77
imp 3017 77
all 3018
imp 3019 77
imp 3020 77
all 3021
imp 3022 77
imp 3023 77
all 3024
imp 3025 77
imp 2871 3026
imp 2871 77
imp 3028 603
imp 3029 77
imp 3027 3030
imp 3031 77
imp 3032 626
imp 3033 77
imp 3034 77
imp 131 3035
imp 3036 77
imp 3037 77
all 3038
imp 3039 77
imp 3040 77
all 3041
imp 3042 77
imp 153 3043
all 3044
imp 3045 77
imp 148 3046
imp 3047 77
imp 3048 77
imp 89 3049
imp 3050 77
imp 3051 77
all 3052
imp 3053 77
imp 3054 77
all 3055
imp 3056 77
imp 3057 626
imp 3058 77
imp 3059 77
imp 131 3060
imp 3061 77
imp 3062 77
all 3063
imp 3064 77
imp 3065 77
all 3066
imp 3067 77
imp 114 3068
all 3069
imp 3070 77
imp 109 3071
imp 3072 77
imp 3073 77
imp 89 3074
imp 3075 77
imp 3076 77
all 3077
imp 3078 77
imp 3079 77
all 3080
imp 3081 77
imp 3082 77
all 3083
imp 3084 77
all 3085
s 557
= 157 3087
imp 3088 77
all 3089
imp 3090 77
= 164 1405
imp 3092 77
all 3093
imp 3094 77
= 171 257
imp 3095 3096
+ 1405 1
= 3098 163
imp 3099 77
all 3100
imp 3101 77
imp 3102 180
imp 3103 77
imp 3097 3104
imp 3105 77
+ 2111 1
= 3107 163
imp 3108 77
all 3109
imp 3110 77
imp 3111 191
= 194 2443
v n35
s 3114
= 116 3115
imp 3116 77
all 3117
imp 3118 77
imp 3119 250
all 3120
all 3121
s 2676
* 3123 5
s 3124
= 255 3125
imp 3126 77
all 3127
imp 3128 77
* 1 3125
+ 3130 110
= 17 3131
imp 3132 77
all 3133
imp 3134 77
imp 3135 77
imp 3129 3136
imp 3137 77
imp 3138 77
imp 3122 3139
imp 3140 77
imp 3141 77
imp 210 3142
imp 3143 77
imp 3144 77
all 3145
imp 3146 77
imp 3147 77
all 3148
imp 3149 77
imp 3150 367
imp 3151 77
imp 3152 77
imp 3113 3153
imp 3154 77
imp 3155 77
all 3156
imp 3157 77
imp 3158 77
all 3159
imp 3160 77
imp 3161 77
all 3162
imp 3163 77
imp 3164 77
all 3165
imp 3166 77
imp 3095 3167
imp 3168 77
imp 3112 3169
imp 3170 77
* 550 2442
s 3172
= 7 3173
imp 3174 77
all 3175
imp 3176 77
* 1 3173
+ 3178 5
= 2684 3179
imp 3180 77
all 3181
imp 3182 77
imp 3183 77
imp 3177 3184
imp 3185 77
imp 3186 571
imp 3187 77
imp 3188 77
imp 549 3189
imp 3190 77
imp 3191 77
imp 502 3192
imp 3193 77
imp 3194 77
imp 3171 3195
imp 3196 77
imp 3197 77
imp 3106 3198
imp 3199 77
imp 3200 77
all 3201
imp 3202 77
imp 3203 77
all 3204
imp 3205 77
imp 3206 77
all 3207
imp 3208 77
imp 3209 77
all 3210
imp 3211 77
imp 3212 77
all 3213
imp 3214 77
imp 3091 3215
imp 3091 77
imp 3217 603
imp 3218 77
imp 3216 3219
imp 3220 77
imp 3221 626
imp 3222 77
imp 3223 77
imp 131 3224
imp 3225 77
imp 3226 77
all 3227
imp 3228 77
imp 3229 77
all 3230
imp 3231 77
imp 153 3232
all 3233
imp 3234 77
imp 148 3235
imp 3236 77
imp 3237 77
imp 89 3238
imp 3239 77
imp 3240 77
all 3241
imp 3242 77
imp 3243 77
all 3244
imp 3245 77
imp 3246 626
imp 3247 77
imp 3248 77
imp 131 3249
imp 3250 77
imp 3251 77
all 3252
imp 3253 77
imp 3254 77
all 3255
imp 3256 77
imp 114 3257
all 3258
imp 3259 77
imp 109 3260
imp 3261 77
imp 3262 77
imp 89 3263
imp 3264 77
imp 3265 77
all 3266
imp 3267 77
imp 3268 77
all 3269
imp 3270 77
imp 3271 77
all 3272
imp 3273 77
all 3274
all 3275
* 550 2684
s 3277
= 7 3278
imp 3279 77
all 3280
imp 3281 77
* 1 3278
+ 3283 5
= 2433 3284
imp 3285 77
all 3286
imp 3287 77
imp 3288 77
imp 3282 3289
imp 3290 77
imp 3291 571
imp 3292 77
imp 3293 77
imp 549 3294
imp 3295 77
imp 3296 77
imp 502 3297
imp 3298 77
imp 3299 77
imp 388 3300
imp 3301 77
imp 3302 77
imp 184 3303
imp 3304 77
imp 3305 77
all 3306
imp 3307 77
imp 3308 77
all 3309
imp 3310 77
imp 3311 77
all 3312
imp 3313 77
imp 3314 77
all 3315
imp 3316 77
imp 3317 77
all 3318
imp 3319 77
imp 162 3320
imp 3321 605
imp 3322 77
imp 3323 626
imp 3324 77
imp 3325 77
imp 131 3326
imp 3327 77
imp 3328 77
all 3329
imp 3330 77
imp 3331 77
all 3332
imp 3333 77
imp 153 3334
all 3335
imp 3336 77
imp 148 3337
imp 3338 77
imp 3339 77
imp 89 3340
imp 3341 77
imp 3342 77
all 3343
imp 3344 77
imp 3345 77
all 3346
imp 3347 77
imp 3348 626
imp 3349 77
imp 3350 77
imp 131 3351
imp 3352 77
imp 3353 77
all 3354
imp 3355 77
imp 3356 77
all 3357
imp 3358 77
imp 114 3359
all 3360
imp 3361 77
imp 109 3362
imp 3363 77
imp 3364 77
imp 89 3365
imp 3366 77
imp 3367 77
all 3368
imp 3369 77
imp 3370 77
all 3371
imp 3372 77
imp 3373 77
all 3374
imp 3375 77
all 3376
all 3377
all 3378
= 2675 559
imp 3380 77
all 3381
imp 3382 77
imp 3383 77
imp 556 3384
imp 3385 77
imp 3386 571
imp 3387 77
imp 3388 77
imp 549 3389
imp 3390 77
imp 3391 77
imp 502 3392
imp 3393 77
imp 3394 77
imp 388 3395
imp 3396 77
imp 3397 77
imp 184 3398
imp 3399 77
imp 3400 77
all 3401
imp 3402 77
imp 3403 77
all 3404
imp 3405 77
imp 3406 77
all 3407
imp 3408 77
imp 3409 77
all 3410
imp 3411 77
imp 3412 77
all 3413
imp 3414 77
imp 162 3415
imp 3416 605
imp 3417 77
imp 3418 626
imp 3419 77
imp 3420 77
imp 131 3421
imp 3422 77
imp 3423 77
all 3424
imp 3425 77
imp 3426 77
all 3427
imp 3428 77
imp 153 3429
all 3430
imp 3431 77
imp 148 3432
imp 3433 77
imp 3434 77
imp 89 3435
imp 3436 77
imp 3437 77
all 3438
imp 3439 77
imp 3440 77
all 3441
imp 3442 77
imp 3443 626
imp 3444 77
imp 3445 77
imp 131 3446
imp 3447 77
imp 3448 77
all 3449
imp 3450 77
imp 3451 77
all 3452
imp 3453 77
imp 114 3454
all 3455
imp 3456 77
imp 109 3457
imp 3458 77
imp 3459 77
imp 89 3460
imp 3461 77
imp 3462 77
all 3463
imp 3464 77
imp 3465 77
all 3466
imp 3467 77
imp 3468 77
all 3469
imp 3470 77
all 3471
all 3472
all 3473
all 3474
hyp
mp 685 3476 3476
spec 684 149 3477
spec 3475 132 3478
spec 3379 920 3479
spec 3276 110 3480
spec 3086 920 3481
spec 2867 920 3482
+ 90 93
+ 17 110
* 809 358
* 3486 5
+ 3485 3487
= 3484 3488
s 1262
* 3490 5
s 3491
= 92 3492
imp 3493 77
all 3494
imp 3495 77
* 1 3492
+ 3497 90
= 17 3498
imp 3499 77
all 3500
imp 3501 77
imp 3502 77
imp 3496 3503
imp 3504 77
= 7 550
imp 3506 77
all 3507
imp 3508 77
* 550 256
s 3510
= 7 3511
imp 3512 77
all 3513
imp 3514 77
* 1 3511
+ 3516 5
= 1404 3517
imp 3518 77
all 3519
imp 3520 77
imp 3521 77
imp 3515 3522
imp 3523 77
imp 3524 571
imp 3525 77
imp 3526 77
imp 2764 3527
imp 3528 77
imp 3529 77
imp 502 3530
imp 3531 77
imp 3532 77
imp 2734 3533
imp 3534 77
imp 3535 77
imp 2665 3536
imp 3537 77
imp 3538 77
all 3539
imp 3540 77
imp 3541 77
all 3542
imp 3543 77
imp 3544 77
all 3545
imp 3546 77
imp 3547 77
all 3548
imp 3549 77
imp 3550 77
all 3551
imp 3552 77
imp 2649 3553
imp 3554 2812
imp 3555 77
imp 3556 626
imp 3557 77
imp 3558 77
imp 131 3559
imp 3560 77
imp 3561 77
all 3562
imp 3563 77
imp 3564 77
all 3565
imp 3566 77
imp 2645 3567
all 3568
imp 3569 77
imp 2640 3570
imp 3571 77
imp 3572 77
imp 89 3573
imp 3574 77
imp 3575 77
all 3576
imp 3577 77
imp 3578 77
all 3579
imp 3580 77
imp 3581 626
imp 3582 77
imp 3583 77
imp 131 3584
imp 3585 77
imp 3586 77
all 3587
imp 3588 77
imp 3589 77
all 3590
imp 3591 77
imp 3509 3592
all 3593
imp 3594 77
imp 3505 3595
imp 3596 77
imp 3597 77
imp 89 3598
imp 3599 77
imp 3600 77
all 3601
imp 3602 77
imp 3603 77
all 3604
imp 3605 77
imp 3606 77
all 3607
s 2641
* 3609 5
s 3610
= 92 3611
imp 3612 77
all 3613
imp 3614 77
* 1 3611
+ 3616 90
= 17 3617
imp 3618 77
all 3619
imp 3620 77
imp 3621 77
imp 3615 3622
imp 3623 77
= 7 294
imp 3625 77
all 3626
imp 3627 77
imp 2982 2540
imp 3629 77
imp 3630 77
imp 502 3631
imp 3632 77
imp 3633 77
imp 2952 3634
imp 3635 77
imp 3636 77
imp 2886 3637
imp 3638 77
imp 3639 77
all 3640
imp 3641 77
imp 3642 77
all 3643
imp 3644 77
imp 3645 77
all 3646
imp 3647 77
imp 3648 77
all 3649
imp 3650 77
imp 3651 77
all 3652
imp 3653 77
imp 2871 3654
imp 3655 3030
imp 3656 77
imp 3657 626
imp 3658 77
imp 3659 77
imp 131 3660
imp 3661 77
imp 3662 77
all 3663
imp 3664 77
imp 3665 77
all 3666
imp 3667 77
imp 3628 3668
all 3669
imp 3670 77
imp 3624 3671
imp 3672 77
imp 3673 77
imp 89 3674
imp 3675 77
imp 3676 77
all 3677
imp 3678 77
imp 3679 77
all 3680
imp 3681 77
imp 3682 626
imp 3683 77
imp 3684 77
imp 131 3685
imp 3686 77
imp 3687 77
all 3688
imp 3689 77
imp 3690 77
all 3691
imp 3692 77
imp 114 3693
all 3694
imp 3695 77
imp 109 3696
imp 3697 77
imp 3698 77
imp 89 3699
imp 3700 77
imp 3701 77
all 3702
imp 3703 77
imp 3704 77
all 3705
imp 3706 77
imp 3707 77
all 3708
imp 3709 77
* 5 1396
s 3711
+ 3712 1
= 3713 236
imp 3714 77
all 3715
imp 3716 77
+ 241 3711
= 93 3718
imp 3719 77
all 3720
imp 3721 77
imp 3722 77
imp 3717 3723
imp 3724 77
imp 230 3725
imp 506 3726
all 3727
all 3728
imp 3729 538
imp 3730 77
imp 3731 77
imp 210 3732
imp 3733 77
imp 3734 77
all 3735
imp 3736 77
imp 3737 77
all 3738
imp 3739 77
imp 3740 2782
imp 3741 77
imp 3742 77
imp 502 3743
imp 3744 77
imp 3745 77
imp 3171 3746
imp 3747 77
imp 3748 77
imp 3106 3749
imp 3750 77
imp 3751 77
all 3752
imp 3753 77
imp 3754 77
all 3755
imp 3756 77
imp 3757 77
all 3758
imp 3759 77
imp 3760 77
all 3761
imp 3762 77
imp 3763 77
all 3764
imp 3765 77
imp 3091 3766
imp 3767 3219
imp 3768 77
imp 3769 626
imp 3770 77
imp 3771 77
imp 131 3772
imp 3773 77
imp 3774 77
all 3775
imp 3776 77
imp 3777 77
all 3778
imp 3779 77
imp 153 3780
all 3781
imp 3782 77
imp 148 3783
imp 3784 77
imp 3785 77
imp 89 3786
imp 3787 77
imp 3788 77
all 3789
imp 3790 77
imp 3791 77
all 3792
imp 3793 77
imp 3794 626
imp 3795 77
imp 3796 77
imp 131 3797
imp 3798 77
imp 3799 77
all 3800
imp 3801 77
imp 3802 77
all 3803
imp 3804 77
imp 114 3805
all 3806
imp 3807 77
imp 109 3808
imp 3809 77
imp 3810 77
imp 89 3811
imp 3812 77
imp 3813 77
all 3814
imp 3815 77
imp 3816 77
all 3817
imp 3818 77
imp 3819 77
all 3820
imp 3821 77
all 3822
= 157 2413
imp 3824 77
all 3825
imp 3826 77
= 164 2673
imp 3828 77
all 3829
imp 3830 77
= 171 1405
imp 3831 3832
+ 2673 1
= 3834 163
imp 3835 77
all 3836
imp 3837 77
imp 3838 180
imp 3839 77
imp 3833 3840
imp 3841 77
s 2673
+ 3843 1
= 3844 163
imp 3845 77
all 3846
imp 3847 77
imp 3848 191
= 194 2685
v n36
s 3851
= 116 3852
imp 3853 77
all 3854
imp 3855 77
imp 3856 250
all 3857
all 3858
s 2896
* 3860 5
s 3861
= 255 3862
imp 3863 77
all 3864
imp 3865 77
* 1 3862
+ 3867 110
= 17 3868
imp 3869 77
all 3870
imp 3871 77
imp 3872 77
imp 3866 3873
imp 3874 77
imp 3875 77
imp 3859 3876
imp 3877 77
imp 3878 77
imp 210 3879
imp 3880 77
imp 3881 77
all 3882
imp 3883 77
imp 3884 77
all 3885
imp 3886 77
imp 3887 367
imp 3888 77
imp 3889 77
imp 3850 3890
imp 3891 77
imp 3892 77
all 3893
imp 3894 77
imp 3895 77
all 3896
imp 3897 77
imp 3898 77
all 3899
imp 3900 77
imp 3901 77
all 3902
imp 3903 77
imp 3831 3904
imp 3905 77
imp 3849 3906
imp 3907 77
imp 549 3000
imp 3909 77
imp 3910 77
imp 502 3911
imp 3912 77
imp 3913 77
imp 3908 3914
imp 3915 77
imp 3916 77
imp 3842 3917
imp 3918 77
imp 3919 77
all 3920
imp 3921 77
imp 3922 77
all 3923
imp 3924 77
imp 3925 77
all 3926
imp 3927 77
imp 3928 77
all 3929
imp 3930 77
imp 3931 77
all 3932
imp 3933 77
imp 3827 3934
imp 3827 77
imp 3936 603
imp 3937 77
imp 3935 3938
imp 3939 77
imp 3940 626
imp 3941 77
imp 3942 77
imp 131 3943
imp 3944 77
imp 3945 77
all 3946
imp 3947 77
imp 3948 77
all 3949
imp 3950 77
imp 153 3951
all 3952
imp 3953 77
imp 148 3954
imp 3955 77
imp 3956 77
imp 89 3957
imp 3958 77
imp 3959 77
all 3960
imp 3961 77
imp 3962 77
all 3963
imp 3964 77
imp 3965 626
imp 3966 77
imp 3967 77
imp 131 3968
imp 3969 77
imp 3970 77
all 3971
imp 3972 77
imp 3973 77
all 3974
imp 3975 77
imp 114 3976
all 3977
imp 3978 77
imp 109 3979
imp 3980 77
imp 3981 77
imp 89 3982
imp 3983 77
imp 3984 77
all 3985
imp 3986 77
imp 3987 77
all 3988
imp 3989 77
imp 3990 77
all 3991
imp 3992 77
all 3993
all 3994
imp 388 3195
imp 3996 77
imp 3997 77
imp 184 3998
imp 3999 77
imp 4000 77
all 4001
imp 4002 77
imp 4003 77
all 4004
imp 4005 77
imp 4006 77
all 4007
imp 4008 77
imp 4009 77
all 4010
imp 4011 77
imp 4012 77
all 4013
imp 4014 77
imp 162 4015
imp 4016 605
imp 4017 77
imp 4018 626
imp 4019 77
imp 4020 77
imp 131 4021
imp 4022 77
imp 4023 77
all 4024
imp 4025 77
imp 4026 77
all 4027
imp 4028 77
imp 153 4029
all 4030
imp 4031 77
imp 148 4032
imp 4033 77
imp 4034 77
imp 89 4035
imp 4036 77
imp 4037 77
all 4038
imp 4039 77
imp 4040 77
all 4041
imp 4042 77
imp 4043 626
imp 4044 77
imp 4045 77
imp 131 4046
imp 4047 77
imp 4048 77
all 4049
imp 4050 77
imp 4051 77
all 4052
imp 4053 77
imp 114 4054
all 4055
imp 4056 77
imp 109 4057
imp 4058 77
imp 4059 77
imp 89 4060
imp 4061 77
imp 4062 77
all 4063
imp 4064 77
imp 4065 77
all 4066
imp 4067 77
imp 4068 77
all 4069
imp 4070 77
all 4071
all 4072
all 4073
= 2433 559
imp 4075 77
all 4076
imp 4077 77
imp 4078 77
imp 556 4079
imp 4080 77
imp 4081 571
imp 4082 77
imp 4083 77
imp 549 4084
imp 4085 77
imp 4086 77
imp 502 4087
imp 4088 77
imp 4089 77
imp 388 4090
imp 4091 77
imp 4092 77
imp 184 4093
imp 4094 77
imp 4095 77
all 4096
imp 4097 77
imp 4098 77
all 4099
imp 4100 77
imp 4101 77
all 4102
imp 4103 77
imp 4104 77
all 4105
imp 4106 77
imp 4107 77
all 4108
imp 4109 77
imp 162 4110
imp 4111 605
imp 4112 77
imp 4113 626
imp 4114 77
imp 4115 77
imp 131 4116
imp 4117 77
imp 4118 77
all 4119
imp 4120 77
imp 4121 77
all 4122
imp 4123 77
imp 153 4124
all 4125
imp 4126 77
imp 148 4127
imp 4128 77
imp 4129 77
imp 89 4130
imp 4131 77
imp 4132 77
all 4133
imp 4134 77
imp 4135 77
all 4136
imp 4137 77
imp 4138 626
imp 4139 77
imp 4140 77
imp 131 4141
imp 4142 77
imp 4143 77
all 4144
imp 4145 77
imp 4146 77
all 4147
imp 4148 77
imp 114 4149
all 4150
imp 4151 77
imp 109 4152
imp 4153 77
imp 4154 77
imp 89 4155
imp 4156 77
imp 4157 77
all 4158
imp 4159 77
imp 4160 77
all 4161
imp 4162 77
imp 4163 77
all 4164
imp 4165 77
all 4166
all 4167
all 4168
all 4169
spec 684 132 3477
spec 4170 1760 4171
spec 4074 809 4172
spec 3995 329 4173
spec 3823 809 4174
spec 3710 809 4175
+ 93 110
+ 90 329
* 1761 154
* 4179 17
+ 4178 4180
= 4177 4181
= 689 1387
imp 4183 77
all 4184
imp 4185 77
= 395 257
imp 4187 77
all 4188
imp 4189 77
= 698 2650
imp 4190 4191
= 2878 154
imp 4193 77
all 4194
imp 4195 77
imp 4196 180
imp 4197 77
imp 4192 4198
imp 4199 77
= 2888 154
imp 4201 77
all 4202
imp 4203 77
imp 4204 191
= 400 2103
imp 2931 717
imp 4207 77
imp 4208 77
imp 4206 4209
imp 4210 77
imp 4211 77
all 4212
imp 4213 77
imp 4214 77
all 4215
imp 4216 77
imp 4217 77
all 4218
imp 4219 77
imp 4220 77
all 4221
imp 4222 77
imp 4190 4223
imp 4224 77
imp 4205 4225
imp 4226 77
imp 777 2968
all 4228
all 4229
imp 4230 797
imp 4231 77
imp 4232 77
imp 210 4233
imp 4234 77
imp 4235 77
all 4236
imp 4237 77
imp 4238 77
all 4239
imp 4240 77
* 809 1396
s 4242
= 7 4243
imp 4244 77
all 4245
imp 4246 77
* 1 4243
+ 4248 5
= 2442 4249
imp 4250 77
all 4251
imp 4252 77
imp 4253 77
imp 4247 4254
imp 4255 77
imp 4256 571
imp 4257 77
imp 4258 77
imp 4241 4259
imp 4260 77
imp 4261 77
imp 772 4262
imp 4263 77
imp 4264 77
imp 4227 4265
imp 4266 77
imp 4267 77
imp 4200 4268
imp 4269 77
imp 4270 77
all 4271
imp 4272 77
imp 4273 77
all 4274
imp 4275 77
imp 4276 77
all 4277
imp 4278 77
imp 4279 77
all 4280
imp 4281 77
imp 4282 77
all 4283
imp 4284 77
imp 4186 4285
imp 4186 77
imp 4287 603
imp 4288 77
imp 4286 4289
imp 4290 77
imp 4291 626
imp 4292 77
imp 4293 77
imp 131 4294
imp 4295 77
imp 4296 77
all 4297
imp 4298 77
imp 4299 77
all 4300
imp 4301 77
imp 3628 4302
all 4303
imp 4304 77
imp 3624 4305
imp 4306 77
imp 4307 77
imp 89 4308
imp 4309 77
imp 4310 77
all 4311
imp 4312 77
imp 4313 77
all 4314
imp 4315 77
imp 4316 626
imp 4317 77
imp 4318 77
imp 131 4319
imp 4320 77
imp 4321 77
all 4322
imp 4323 77
imp 4324 77
all 4325
imp 4326 77
imp 2079 4327
all 4328
imp 4329 77
imp 2075 4330
imp 4331 77
imp 4332 77
imp 89 4333
imp 4334 77
imp 4335 77
all 4336
imp 4337 77
imp 4338 77
all 4339
imp 4340 77
imp 4341 77
all 4342
s 294
* 4344 5
s 4345
= 92 4346
imp 4347 77
all 4348
imp 4349 77
* 1 4346
+ 4351 90
= 17 4352
imp 4353 77
all 4354
imp 4355 77
imp 4356 77
imp 4350 4357
imp 4358 77
= 7 185
imp 4360 77
all 4361
imp 4362 77
= 689 3087
imp 4364 77
all 4365
imp 4366 77
= 395 1405
imp 4368 77
all 4369
imp 4370 77
= 698 257
imp 4371 4372
= 3098 154
imp 4374 77
all 4375
imp 4376 77
imp 4377 180
imp 4378 77
imp 4373 4379
imp 4380 77
= 3107 154
imp 4382 77
all 4383
imp 4384 77
imp 4385 191
= 400 2443
imp 3150 717
imp 4388 77
imp 4389 77
imp 4387 4390
imp 4391 77
imp 4392 77
all 4393
imp 4394 77
imp 4395 77
all 4396
imp 4397 77
imp 4398 77
all 4399
imp 4400 77
imp 4401 77
all 4402
imp 4403 77
imp 4371 4404
imp 4405 77
imp 4386 4406
imp 4407 77
imp 777 3726
all 4409
all 4410
imp 4411 797
imp 4412 77
imp 4413 77
imp 210 4414
imp 4415 77
imp 4416 77
all 4417
imp 4418 77
imp 4419 77
all 4420
imp 4421 77
* 809 2442
s 4423
= 7 4424
imp 4425 77
all 4426
imp 4427 77
* 1 4424
+ 4429 5
= 2684 4430
imp 4431 77
all 4432
imp 4433 77
imp 4434 77
imp 4428 4435
imp 4436 77
imp 4437 571
imp 4438 77
imp 4439 77
imp 4422 4440
imp 4441 77
imp 4442 77
imp 772 4443
imp 4444 77
imp 4445 77
imp 4408 4446
imp 4447 77
imp 4448 77
imp 4381 4449
imp 4450 77
imp 4451 77
all 4452
imp 4453 77
imp 4454 77
all 4455
imp 4456 77
imp 4457 77
all 4458
imp 4459 77
imp 4460 77
all 4461
imp 4462 77
imp 4463 77
all 4464
imp 4465 77
imp 4367 4466
imp 4367 77
imp 4468 603
imp 4469 77
imp 4467 4470
imp 4471 77
imp 4472 626
imp 4473 77
imp 4474 77
imp 131 4475
imp 4476 77
imp 4477 77
all 4478
imp 4479 77
imp 4480 77
all 4481
imp 4482 77
imp 4363 4483
all 4484
imp 4485 77
imp 4359 4486
imp 4487 77
imp 4488 77
imp 89 4489
imp 4490 77
imp 4491 77
all 4492
imp 4493 77
imp 4494 77
all 4495
imp 4496 77
imp 4497 626
imp 4498 77
imp 4499 77
imp 131 4500
imp 4501 77
imp 4502 77
all 4503
imp 4504 77
imp 4505 77
all 4506
imp 4507 77
imp 114 4508
all 4509
imp 4510 77
imp 109 4511
imp 4512 77
imp 4513 77
imp 89 4514
imp 4515 77
imp 4516 77
all 4517
imp 4518 77
imp 4519 77
all 4520
imp 4521 77
imp 4522 77
all 4523
imp 4524 77
= 689 2413
imp 4526 77
all 4527
imp 4528 77
= 395 2673
imp 4530 77
all 4531
imp 4532 77
= 698 1405
imp 4533 4534
= 3834 154
imp 4536 77
all 4537
imp 4538 77
imp 4539 180
imp 4540 77
imp 4535 4541
imp 4542 77
= 3844 154
imp 4544 77
all 4545
imp 4546 77
imp 4547 191
= 400 2685
imp 3887 717
imp 4550 77
imp 4551 77
imp 4549 4552
imp 4553 77
imp 4554 77
all 4555
imp 4556 77
imp 4557 77
all 4558
imp 4559 77
imp 4560 77
all 4561
imp 4562 77
imp 4563 77
all 4564
imp 4565 77
imp 4533 4566
imp 4567 77
imp 4548 4568
imp 4569 77
* 5 2442
s 4571
+ 4572 1
= 4573 236
imp 4574 77
all 4575
imp 4576 77
+ 241 4571
= 93 4578
imp 4579 77
all 4580
imp 4581 77
imp 4582 77
imp 4577 4583
imp 4584 77
imp 230 4585
imp 777 4586
all 4587
all 4588
imp 4589 797
imp 4590 77
imp 4591 77
imp 210 4592
imp 4593 77
imp 4594 77
all 4595
imp 4596 77
imp 4597 77
all 4598
imp 4599 77
* 809 2684
s 4601
= 7 4602
imp 4603 77
all 4604
imp 4605 77
* 1 4602
+ 4607 5
= 2433 4608
imp 4609 77
all 4610
imp 4611 77
imp 4612 77
imp 4606 4613
imp 4614 77
imp 4615 571
imp 4616 77
imp 4617 77
imp 4600 4618
imp 4619 77
imp 4620 77
imp 772 4621
imp 4622 77
imp 4623 77
imp 4570 4624
imp 4625 77
imp 4626 77
imp 4543 4627
imp 4628 77
imp 4629 77
all 4630
imp 4631 77
imp 4632 77
all 4633
imp 4634 77
imp 4635 77
all 4636
imp 4637 77
imp 4638 77
all 4639
imp 4640 77
imp 4641 77
all 4642
imp 4643 77
imp 4529 4644
imp 4529 77
imp 4646 603
imp 4647 77
imp 4645 4648
imp 4649 77
imp 4650 626
imp 4651 77
imp 4652 77
imp 131 4653
imp 4654 77
imp 4655 77
all 4656
imp 4657 77
imp 4658 77
all 4659
imp 4660 77
imp 153 4661
all 4662
imp 4663 77
imp 148 4664
imp 4665 77
imp 4666 77
imp 89 4667
imp 4668 77
imp 4669 77
all 4670
imp 4671 77
imp 4672 77
all 4673
imp 4674 77
imp 4675 626
imp 4676 77
imp 4677 77
imp 131 4678
imp 4679 77
imp 4680 77
all 4681
imp 4682 77
imp 4683 77
all 4684
imp 4685 77
imp 114 4686
all 4687
imp 4688 77
imp 109 4689
imp 4690 77
imp 4691 77
imp 89 4692
imp 4693 77
imp 4694 77
all 4695
imp 4696 77
imp 4697 77
all 4698
imp 4699 77
imp 4700 77
all 4701
imp 4702 77
all 4703
= 689 2101
imp 4705 77
all 4706
imp 4707 77
= 395 2103
imp 4709 77
all 4710
imp 4711 77
= 698 2673
imp 4712 4713
+ 2103 1
= 4715 154
imp 4716 77
all 4717
imp 4718 77
imp 4719 180
imp 4720 77
imp 4714 4721
imp 4722 77
s 2103
+ 4724 1
= 4725 154
imp 4726 77
all 4727
imp 4728 77
imp 4729 191
= 400 2434
v n37
s 4732
= 116 4733
imp 4734 77
all 4735
imp 4736 77
imp 4737 250
all 4738
all 4739
s 3115
* 4741 5
s 4742
= 255 4743
imp 4744 77
all 4745
imp 4746 77
* 1 4743
+ 4748 110
= 17 4749
imp 4750 77
all 4751
imp 4752 77
imp 4753 77
imp 4747 4754
imp 4755 77
imp 4756 77
imp 4740 4757
imp 4758 77
imp 4759 77
imp 210 4760
imp 4761 77
imp 4762 77
all 4763
imp 4764 77
imp 4765 77
all 4766
imp 4767 77
imp 4768 717
imp 4769 77
imp 4770 77
imp 4731 4771
imp 4772 77
imp 4773 77
all 4774
imp 4775 77
imp 4776 77
all 4777
imp 4778 77
imp 4779 77
all 4780
imp 4781 77
imp 4782 77
all 4783
imp 4784 77
imp 4712 4785
imp 4786 77
imp 4730 4787
imp 4788 77
* 809 2433
s 4790
= 7 4791
imp 4792 77
all 4793
imp 4794 77
* 1 4791
+ 4796 5
= 2675 4797
imp 4798 77
all 4799
imp 4800 77
imp 4801 77
imp 4795 4802
imp 4803 77
imp 4804 571
imp 4805 77
imp 4806 77
imp 808 4807
imp 4808 77
imp 4809 77
imp 772 4810
imp 4811 77
imp 4812 77
imp 4789 4813
imp 4814 77
imp 4815 77
imp 4723 4816
imp 4817 77
imp 4818 77
all 4819
imp 4820 77
imp 4821 77
all 4822
imp 4823 77
imp 4824 77
all 4825
imp 4826 77
imp 4827 77
all 4828
imp 4829 77
imp 4830 77
all 4831
imp 4832 77
imp 4708 4833
imp 4708 77
imp 4835 603
imp 4836 77
imp 4834 4837
imp 4838 77
imp 4839 626
imp 4840 77
imp 4841 77
imp 131 4842
imp 4843 77
imp 4844 77
all 4845
imp 4846 77
imp 4847 77
all 4848
imp 4849 77
imp 153 4850
all 4851
imp 4852 77
imp 148 4853
imp 4854 77
imp 4855 77
imp 89 4856
imp 4857 77
imp 4858 77
all 4859
imp 4860 77
imp 4861 77
all 4862
imp 4863 77
imp 4864 626
imp 4865 77
imp 4866 77
imp 131 4867
imp 4868 77
imp 4869 77
all 4870
imp 4871 77
imp 4872 77
all 4873
imp 4874 77
imp 114 4875
all 4876
imp 4877 77
imp 109 4878
imp 4879 77
imp 4880 77
imp 89 4881
imp 4882 77
imp 4883 77
all 4884
imp 4885 77
imp 4886 77
all 4887
imp 4888 77
imp 4889 77
all 4890
imp 4891 77
all 4892
all 4893
* 809 2675
s 4895
= 7 4896
imp 4897 77
all 4898
imp 4899 77
* 1 4896
+ 4901 5
= 2895 4902
imp 4903 77
all 4904
imp 4905 77
imp 4906 77
imp 4900 4907
imp 4908 77
imp 4909 571
imp 4910 77
imp 4911 77
imp 808 4912
imp 4913 77
imp 4914 77
imp 772 4915
imp 4916 77
imp 4917 77
imp 738 4918
imp 4919 77
imp 4920 77
imp 708 4921
imp 4922 77
imp 4923 77
all 4924
imp 4925 77
imp 4926 77
all 4927
imp 4928 77
imp 4929 77
all 4930
imp 4931 77
imp 4932 77
all 4933
imp 4934 77
imp 4935 77
all 4936
imp 4937 77
imp 693 4938
imp 4939 857
imp 4940 77
imp 4941 626
imp 4942 77
imp 4943 77
imp 131 4944
imp 4945 77
imp 4946 77
all 4947
imp 4948 77
imp 4949 77
all 4950
imp 4951 77
imp 153 4952
all 4953
imp 4954 77
imp 148 4955
imp 4956 77
imp 4957 77
imp 89 4958
imp 4959 77
imp 4960 77
all 4961
imp 4962 77
imp 4963 77
all 4964
imp 4965 77
imp 4966 626
imp 4967 77
imp 4968 77
imp 131 4969
imp 4970 77
imp 4971 77
all 4972
imp 4973 77
imp 4974 77
all 4975
imp 4976 77
imp 114 4977
all 4978
imp 4979 77
imp 109 4980
imp 4981 77
imp 4982 77
imp 89 4983
imp 4984 77
imp 4985 77
all 4986
imp 4987 77
imp 4988 77
all 4989
imp 4990 77
imp 4991 77
all 4992
imp 4993 77
all 4994
all 4995
all 4996
= 3114 817
imp 4998 77
all 4999
imp 5000 77
imp 5001 77
imp 815 5002
imp 5003 77
imp 5004 571
imp 5005 77
imp 5006 77
imp 808 5007
imp 5008 77
imp 5009 77
imp 772 5010
imp 5011 77
imp 5012 77
imp 738 5013
imp 5014 77
imp 5015 77
imp 708 5016
imp 5017 77
imp 5018 77
all 5019
imp 5020 77
imp 5021 77
all 5022
imp 5023 77
imp 5024 77
all 5025
imp 5026 77
imp 5027 77
all 5028
imp 5029 77
imp 5030 77
all 5031
imp 5032 77
imp 693 5033
imp 5034 857
imp 5035 77
imp 5036 626
imp 5037 77
imp 5038 77
imp 131 5039
imp 5040 77
imp 5041 77
all 5042
imp 5043 77
imp 5044 77
all 5045
imp 5046 77
imp 153 5047
all 5048
imp 5049 77
imp 148 5050
imp 5051 77
imp 5052 77
imp 89 5053
imp 5054 77
imp 5055 77
all 5056
imp 5057 77
imp 5058 77
all 5059
imp 5060 77
imp 5061 626
imp 5062 77
imp 5063 77
imp 131 5064
imp 5065 77
imp 5066 77
all 5067
imp 5068 77
imp 5069 77
all 5070
imp 5071 77
imp 114 5072
all 5073
imp 5074 77
imp 109 5075
imp 5076 77
imp 5077 77
imp 89 5078
imp 5079 77
imp 5080 77
all 5081
imp 5082 77
imp 5083 77
all 5084
imp 5085 77
imp 5086 77
all 5087
imp 5088 77
all 5089
all 5090
all 5091
all 5092
mp 918 3476 3476
spec 917 163 5094
spec 5093 170 5095
spec 4997 1761 5096
spec 4894 358 5097
spec 4704 1761 5098
spec 4525 1761 5099
+ 110 329
+ 93 358
* 133 1760
* 5103 90
+ 5102 5104
= 5101 5105
s 445
* 5107 5
s 5108
= 92 5109
imp 5110 77
all 5111
imp 5112 77
* 1 5109
+ 5114 90
= 17 5115
imp 5116 77
all 5117
imp 5118 77
imp 5119 77
imp 5113 5120
imp 5121 77
= 7 781
imp 5123 77
all 5124
imp 5125 77
* 809 211
s 5127
= 7 5128
imp 5129 77
all 5130
imp 5131 77
* 1 5128
+ 5133 5
= 1396 5134
imp 5135 77
all 5136
imp 5137 77
imp 5138 77
imp 5132 5139
imp 5140 77
imp 5141 571
imp 5142 77
imp 5143 77
imp 4422 5144
imp 5145 77
imp 5146 77
imp 772 5147
imp 5148 77
imp 5149 77
imp 4408 5150
imp 5151 77
imp 5152 77
imp 4381 5153
imp 5154 77
imp 5155 77
all 5156
imp 5157 77
imp 5158 77
all 5159
imp 5160 77
imp 5161 77
all 5162
imp 5163 77
imp 5164 77
all 5165
imp 5166 77
imp 5167 77
all 5168
imp 5169 77
imp 4367 5170
imp 5171 4470
imp 5172 77
imp 5173 626
imp 5174 77
imp 5175 77
imp 131 5176
imp 5177 77
imp 5178 77
all 5179
imp 5180 77
imp 5181 77
all 5182
imp 5183 77
imp 4363 5184
all 5185
imp 5186 77
imp 4359 5187
imp 5188 77
imp 5189 77
imp 89 5190
imp 5191 77
imp 5192 77
all 5193
imp 5194 77
imp 5195 77
all 5196
imp 5197 77
imp 5198 626
imp 5199 77
imp 5200 77
imp 131 5201
imp 5202 77
imp 5203 77
all 5204
imp 5205 77
imp 5206 77
all 5207
imp 5208 77
imp 5126 5209
all 5210
imp 5211 77
imp 5122 5212
imp 5213 77
imp 5214 77
imp 89 5215
imp 5216 77
imp 5217 77
all 5218
imp 5219 77
imp 5220 77
all 5221
imp 5222 77
imp 5223 77
all 5224
s 185
* 5226 5
s 5227
= 92 5228
imp 5229 77
all 5230
imp 5231 77
* 1 5228
+ 5233 90
= 17 5234
imp 5235 77
all 5236
imp 5237 77
imp 5238 77
imp 5232 5239
imp 5240 77
= 7 1387
imp 5242 77
all 5243
imp 5244 77
imp 4600 4259
imp 5246 77
imp 5247 77
imp 772 5248
imp 5249 77
imp 5250 77
imp 4570 5251
imp 5252 77
imp 5253 77
imp 4543 5254
imp 5255 77
imp 5256 77
all 5257
imp 5258 77
imp 5259 77
all 5260
imp 5261 77
imp 5262 77
all 5263
imp 5264 77
imp 5265 77
all 5266
imp 5267 77
imp 5268 77
all 5269
imp 5270 77
imp 4529 5271
imp 5272 4648
imp 5273 77
imp 5274 626
imp 5275 77
imp 5276 77
imp 131 5277
imp 5278 77
imp 5279 77
all 5280
imp 5281 77
imp 5282 77
all 5283
imp 5284 77
imp 5245 5285
all 5286
imp 5287 77
imp 5241 5288
imp 5289 77
imp 5290 77
imp 89 5291
imp 5292 77
imp 5293 77
all 5294
imp 5295 77
imp 5296 77
all 5297
imp 5298 77
imp 5299 626
imp 5300 77
imp 5301 77
imp 131 5302
imp 5303 77
imp 5304 77
all 5305
imp 5306 77
imp 5307 77
all 5308
imp 5309 77
imp 114 5310
all 5311
imp 5312 77
imp 109 5313
imp 5314 77
imp 5315 77
imp 89 5316
imp 5317 77
imp 5318 77
all 5319
imp 5320 77
imp 5321 77
all 5322
imp 5323 77
imp 5324 77
all 5325
imp 5326 77
* 5 2684
s 5328
+ 5329 1
= 5330 236
imp 5331 77
all 5332
imp 5333 77
+ 241 5328
= 93 5335
imp 5336 77
all 5337
imp 5338 77
imp 5339 77
imp 5334 5340
imp 5341 77
imp 230 5342
imp 777 5343
all 5344
all 5345
imp 5346 797
imp 5347 77
imp 5348 77
imp 210 5349
imp 5350 77
imp 5351 77
all 5352
imp 5353 77
imp 5354 77
all 5355
imp 5356 77
imp 5357 4440
imp 5358 77
imp 5359 77
imp 772 5360
imp 5361 77
imp 5362 77
imp 4789 5363
imp 5364 77
imp 5365 77
imp 4723 5366
imp 5367 77
imp 5368 77
all 5369
imp 5370 77
imp 5371 77
all 5372
imp 5373 77
imp 5374 77
all 5375
imp 5376 77
imp 5377 77
all 5378
imp 5379 77
imp 5380 77
all 5381
imp 5382 77
imp 4708 5383
imp 5384 4837
imp 5385 77
imp 5386 626
imp 5387 77
imp 5388 77
imp 131 5389
imp 5390 77
imp 5391 77
all 5392
imp 5393 77
imp 5394 77
all 5395
imp 5396 77
imp 153 5397
all 5398
imp 5399 77
imp 148 5400
imp 5401 77
imp 5402 77
imp 89 5403
imp 5404 77
imp 5405 77
all 5406
imp 5407 77
imp 5408 77
all 5409
imp 5410 77
imp 5411 626
imp 5412 77
imp 5413 77
imp 131 5414
imp 5415 77
imp 5416 77
all 5417
imp 5418 77
imp 5419 77
all 5420
imp 5421 77
imp 114 5422
all 5423
imp 5424 77
imp 109 5425
imp 5426 77
imp 5427 77
imp 89 5428
imp 5429 77
imp 5430 77
all 5431
imp 5432 77
imp 5433 77
all 5434
imp 5435 77
imp 5436 77
all 5437
imp 5438 77
all 5439
= 689 2650
imp 5441 77
all 5442
imp 5443 77
= 395 2443
imp 5445 77
all 5446
imp 5447 77
= 698 2103
imp 5448 5449
+ 2443 1
= 5451 154
imp 5452 77
all 5453
imp 5454 77
imp 5455 180
imp 5456 77
imp 5450 5457
imp 5458 77
+ 2444 1
= 5460 154
imp 5461 77
all 5462
imp 5463 77
imp 5464 191
= 400 2676
v n38
s 5467
= 116 5468
imp 5469 77
all 5470
imp 5471 77
imp 5472 250
all 5473
all 5474
s 3852
* 5476 5
s 5477
= 255 5478
imp 5479 77
all 5480
imp 5481 77
* 1 5478
+ 5483 110
= 17 5484
imp 5485 77
all 5486
imp 5487 77
imp 5488 77
imp 5482 5489
imp 5490 77
imp 5491 77
imp 5475 5492
imp 5493 77
imp 5494 77
imp 210 5495
imp 5496 77
imp 5497 77
all 5498
imp 5499 77
imp 5500 77
all 5501
imp 5502 77
imp 5503 717
imp 5504 77
imp 5505 77
imp 5466 5506
imp 5507 77
imp 5508 77
all 5509
imp 5510 77
imp 5511 77
all 5512
imp 5513 77
imp 5514 77
all 5515
imp 5516 77
imp 5517 77
all 5518
imp 5519 77
imp 5448 5520
imp 5521 77
imp 5465 5522
imp 5523 77
imp 808 4618
imp 5525 77
imp 5526 77
imp 772 5527
imp 5528 77
imp 5529 77
imp 5524 5530
imp 5531 77
imp 5532 77
imp 5459 5533
imp 5534 77
imp 5535 77
all 5536
imp 5537 77
imp 5538 77
all 5539
imp 5540 77
imp 5541 77
all 5542
imp 5543 77
imp 5544 77
all 5545
imp 5546 77
imp 5547 77
all 5548
imp 5549 77
imp 5444 5550
imp 5444 77
imp 5552 603
imp 5553 77
imp 5551 5554
imp 5555 77
imp 5556 626
imp 5557 77
imp 5558 77
imp 131 5559
imp 5560 77
imp 5561 77
all 5562
imp 5563 77
imp 5564 77
all 5565
imp 5566 77
imp 153 5567
all 5568
imp 5569 77
imp 148 5570
imp 5571 77
imp 5572 77
imp 89 5573
imp 5574 77
imp 5575 77
all 5576
imp 5577 77
imp 5578 77
all 5579
imp 5580 77
imp 5581 626
imp 5582 77
imp 5583 77
imp 131 5584
imp 5585 77
imp 5586 77
all 5587
imp 5588 77
imp 5589 77
all 5590
imp 5591 77
imp 114 5592
all 5593
imp 5594 77
imp 109 5595
imp 5596 77
imp 5597 77
imp 89 5598
imp 5599 77
imp 5600 77
all 5601
imp 5602 77
imp 5603 77
all 5604
imp 5605 77
imp 5606 77
all 5607
imp 5608 77
all 5609
all 5610
imp 738 4813
imp 5612 77
imp 5613 77
imp 708 5614
imp 5615 77
imp 5616 77
all 5617
imp 5618 77
imp 5619 77
all 5620
imp 5621 77
imp 5622 77
all 5623
imp 5624 77
imp 5625 77
all 5626
imp 5627 77
imp 5628 77
all 5629
imp 5630 77
imp 693 5631
imp 5632 857
imp 5633 77
imp 5634 626
imp 5635 77
imp 5636 77
imp 131 5637
imp 5638 77
imp 5639 77
all 5640
imp 5641 77
imp 5642 77
all 5643
imp 5644 77
imp 153 5645
all 5646
imp 5647 77
imp 148 5648
imp 5649 77
imp 5650 77
imp 89 5651
imp 5652 77
imp 5653 77
all 5654
imp 5655 77
imp 5656 77
all 5657
imp 5658 77
imp 5659 626
imp 5660 77
imp 5661 77
imp 131 5662
imp 5663 77
imp 5664 77
all 5665
imp 5666 77
imp 5667 77
all 5668
imp 5669 77
imp 114 5670
all 5671
imp 5672 77
imp 109 5673
imp 5674 77
imp 5675 77
imp 89 5676
imp 5677 77
imp 5678 77
all 5679
imp 5680 77
imp 5681 77
all 5682
imp 5683 77
imp 5684 77
all 5685
imp 5686 77
all 5687
all 5688
all 5689
= 2895 817
imp 5691 77
all 5692
imp 5693 77
imp 5694 77
imp 815 5695
imp 5696 77
imp 5697 571
imp 5698 77
imp 5699 77
imp 808 5700
imp 5701 77
imp 5702 77
imp 772 5703
imp 5704 77
imp 5705 77
imp 738 5706
imp 5707 77
imp 5708 77
imp 708 5709
imp 5710 77
imp 5711 77
all 5712
imp 5713 77
imp 5714 77
all 5715
imp 5716 77
imp 5717 77
all 5718
imp 5719 77
imp 5720 77
all 5721
imp 5722 77
imp 5723 77
all 5724
imp 5725 77
imp 693 5726
imp 5727 857
imp 5728 77
imp 5729 626
imp 5730 77
imp 5731 77
imp 131 5732
imp 5733 77
imp 5734 77
all 5735
imp 5736 77
imp 5737 77
all 5738
imp 5739 77
imp 153 5740
all 5741
imp 5742 77
imp 148 5743
imp 5744 77
imp 5745 77
imp 89 5746
imp 5747 77
imp 5748 77
all 5749
imp 5750 77
imp 5751 77
all 5752
imp 5753 77
imp 5754 626
imp 5755 77
imp 5756 77
imp 131 5757
imp 5758 77
imp 5759 77
all 5760
imp 5761 77
imp 5762 77
all 5763
imp 5764 77
imp 114 5765
all 5766
imp 5767 77
imp 109 5768
imp 5769 77
imp 5770 77
imp 89 5771
imp 5772 77
imp 5773 77
all 5774
imp 5775 77
imp 5776 77
all 5777
imp 5778 77
imp 5779 77
all 5780
imp 5781 77
all 5782
all 5783
all 5784
all 5785
spec 917 170 5094
spec 5786 149 5787
spec 5690 133 5788
spec 5611 154 5789
spec 5440 133 5790
spec 5327 133 5791
+ 329 358
+ 110 154
* 409 132
* 5795 93
+ 5794 5796
= 5793 5797
+ 358 154
= 5799 1
+ 155 358
+ 1760 93
+ 5802 154
= 5803 1
+ 154 5
+ 5805 358
+ 1760 17
+ 5807 154
= 5808 1
+ 1 5796
+ 154 5810
+ 5811 358
* 1262 149
* 5813 110
+ 5 5814
+ 1760 5815
+ 5816 154
= 5817 1
+ 358 17
+ 5819 154
+ 5820 5796
+ 1 1760
+ 5822 5814
+ 329 1760
+ 5824 5814
= 5823 5825
= 1 155
= 1 329
= 255 5109
imp 5829 77
all 5830
imp 5831 77
+ 5114 110
= 17 5833
imp 5834 77
all 5835
imp 5836 77
imp 5837 77
imp 5832 5838
imp 5839 77
imp 4363 3780
all 5841
imp 5842 77
imp 4359 5843
imp 5844 77
imp 5845 77
imp 89 5846
imp 5847 77
imp 5848 77
all 5849
imp 5850 77
imp 5851 77
all 5852
imp 5853 77
imp 5854 626
imp 5855 77
imp 5856 77
imp 131 5857
imp 5858 77
imp 5859 77
all 5860
imp 5861 77
imp 5862 77
all 5863
imp 5864 77
imp 5126 5865
all 5866
imp 5867 77
imp 5840 5868
imp 5869 77
imp 5870 77
imp 89 5871
imp 5872 77
imp 5873 77
all 5874
imp 5875 77
imp 5876 77
all 5877
imp 5878 77
+ 809 1
= 5880 5109
imp 5881 77
all 5882
imp 5883 77
+ 5114 154
= 17 5885
imp 5886 77
all 5887
imp 5888 77
imp 5889 77
imp 5884 5890
imp 5891 77
= 940 1387
imp 5893 77
all 5894
imp 5895 77
= 945 185
imp 5896 5897
= 1388 358
imp 5899 77
all 5900
imp 5901 77
imp 5902 191
imp 5903 77
imp 5898 5904
imp 5905 77
* 920 557
s 5907
= 92 5908
imp 5909 77
all 5910
imp 5911 77
* 1 5908
+ 5913 90
= 195 5914
imp 5915 77
all 5916
imp 5917 77
imp 5918 77
imp 5912 5919
imp 5920 77
= 2095 358
imp 5922 77
all 5923
imp 5924 77
imp 5925 977
= 979 2101
imp 2138 1057
imp 5928 77
imp 5929 77
imp 5927 5930
imp 5931 77
imp 5932 77
all 5933
imp 5934 77
imp 5935 77
all 5936
imp 5937 77
imp 5938 77
all 5939
imp 5940 77
imp 5941 77
all 5942
imp 5943 77
imp 5896 5944
imp 5945 77
imp 5926 5946
imp 5947 77
* 5 2413
s 5949
+ 5950 1
= 5951 236
imp 5952 77
all 5953
imp 5954 77
+ 241 5949
= 93 5956
imp 5957 77
all 5958
imp 5959 77
imp 5960 77
imp 5955 5961
imp 5962 77
imp 230 5963
imp 325 5964
all 5965
all 5966
imp 5967 346
imp 5968 77
imp 5969 77
imp 210 5970
imp 5971 77
imp 5972 77
all 5973
imp 5974 77
imp 5975 77
all 5976
imp 5977 77
imp 5978 1110
imp 5979 77
imp 5980 77
imp 5948 5981
imp 5982 77
imp 5983 77
imp 5921 5984
imp 5985 77
imp 5986 77
imp 5906 5987
imp 5988 77
imp 5989 77
all 5990
imp 5991 77
imp 5992 77
all 5993
imp 5994 77
imp 5995 77
all 5996
imp 5997 77
imp 5998 77
all 5999
imp 6000 77
imp 6001 626
imp 6002 77
imp 6003 77
imp 131 6004
imp 6005 77
imp 6006 77
all 6007
imp 6008 77
imp 6009 77
all 6010
imp 6011 77
imp 5126 6012
all 6013
imp 6014 77
imp 5892 6015
imp 6016 77
imp 6017 77
imp 89 6018
imp 6019 77
imp 6020 77
all 6021
imp 6022 77
imp 6023 77
all 6024
imp 6025 77
= 1781 5109
imp 6027 77
all 6028
imp 6029 77
+ 5114 132
= 17 6031
imp 6032 77
all 6033
imp 6034 77
imp 6035 77
imp 6030 6036
imp 6037 77
imp 325 522
all 6039
all 6040
imp 6041 346
imp 6042 77
imp 6043 77
imp 210 6044
imp 6045 77
imp 6046 77
all 6047
imp 6048 77
imp 6049 77
all 6050
imp 6051 77
imp 6052 1110
imp 6053 77
imp 6054 77
imp 5948 6055
imp 6056 77
imp 6057 77
imp 5921 6058
imp 6059 77
imp 6060 77
imp 5906 6061
imp 6062 77
imp 6063 77
all 6064
imp 6065 77
imp 6066 77
all 6067
imp 6068 77
imp 6069 77
all 6070
imp 6071 77
imp 6072 77
all 6073
imp 6074 77
imp 6075 626
imp 6076 77
imp 6077 77
imp 131 6078
imp 6079 77
imp 6080 77
all 6081
imp 6082 77
imp 6083 77
all 6084
imp 6085 77
imp 5126 6086
all 6087
imp 6088 77
imp 6038 6089
imp 6090 77
imp 6091 77
imp 89 6092
imp 6093 77
imp 6094 77
all 6095
imp 6096 77
imp 6097 77
all 6098
imp 6099 77
+ 409 1
s 781
* 6102 5
s 6103
= 6101 6104
imp 6105 77
all 6106
imp 6107 77
* 1 6104
+ 6109 149
= 17 6110
imp 6111 77
all 6112
imp 6113 77
imp 6114 77
imp 6108 6115
imp 6116 77
= 7 1801
imp 6118 77
all 6119
imp 6120 77
= 940 3087
imp 6122 77
all 6123
imp 6124 77
= 945 1387
imp 6125 6126
+ 3087 1
= 6128 358
imp 6129 77
all 6130
imp 6131 77
imp 6132 191
imp 6133 77
imp 6127 6134
imp 6135 77
* 920 195
s 6137
= 92 6138
imp 6139 77
all 6140
imp 6141 77
* 1 6138
+ 6143 90
= 1394 6144
imp 6145 77
all 6146
imp 6147 77
imp 6148 77
imp 6142 6149
imp 6150 77
s 3087
+ 6152 1
= 6153 358
imp 6154 77
all 6155
imp 6156 77
imp 6157 977
= 979 2650
= 116 2443
imp 6160 77
all 6161
imp 6162 77
imp 6163 250
all 6164
all 6165
* 3843 5
s 6167
= 255 6168
imp 6169 77
all 6170
imp 6171 77
* 1 6168
+ 6173 110
= 17 6174
imp 6175 77
all 6176
imp 6177 77
imp 6178 77
imp 6172 6179
imp 6180 77
imp 6181 77
imp 6166 6182
imp 6183 77
imp 6184 77
imp 210 6185
imp 6186 77
imp 6187 77
all 6188
imp 6189 77
imp 6190 77
all 6191
imp 6192 77
imp 6193 1057
imp 6194 77
imp 6195 77
imp 6159 6196
imp 6197 77
imp 6198 77
all 6199
imp 6200 77
imp 6201 77
all 6202
imp 6203 77
imp 6204 77
all 6205
imp 6206 77
imp 6207 77
all 6208
imp 6209 77
imp 6125 6210
imp 6211 77
imp 6158 6212
imp 6213 77
imp 325 1469
all 6215
all 6216
imp 6217 346
imp 6218 77
imp 6219 77
imp 210 6220
imp 6221 77
imp 6222 77
all 6223
imp 6224 77
imp 6225 77
all 6226
imp 6227 77
imp 6228 1110
imp 6229 77
imp 6230 77
imp 6214 6231
imp 6232 77
imp 6233 77
imp 6151 6234
imp 6235 77
imp 6236 77
imp 6136 6237
imp 6238 77
imp 6239 77
all 6240
imp 6241 77
imp 6242 77
all 6243
imp 6244 77
imp 6245 77
all 6246
imp 6247 77
imp 6248 77
all 6249
imp 6250 77
imp 6251 626
imp 6252 77
imp 6253 77
imp 131 6254
imp 6255 77
imp 6256 77
all 6257
imp 6258 77
imp 6259 77
all 6260
imp 6261 77
imp 6121 6262
all 6263
imp 6264 77
imp 6117 6265
imp 6266 77
imp 6267 77
imp 89 6268
imp 6269 77
imp 6270 77
all 6271
imp 6272 77
imp 6273 77
all 6274
imp 6275 77
+ 1761 1
= 6277 6104
imp 6278 77
all 6279
imp 6280 77
+ 6109 1760
= 17 6282
imp 6283 77
all 6284
imp 6285 77
imp 6286 77
imp 6281 6287
imp 6288 77
* 5 2101
s 6290
+ 6291 1
= 6292 236
imp 6293 77
all 6294
imp 6295 77
+ 241 6290
= 93 6297
imp 6298 77
all 6299
imp 6300 77
imp 6301 77
imp 6296 6302
imp 6303 77
imp 230 6304
imp 325 6305
all 6306
all 6307
imp 6308 346
imp 6309 77
imp 6310 77
imp 210 6311
imp 6312 77
imp 6313 77
all 6314
imp 6315 77
imp 6316 77
all 6317
imp 6318 77
imp 6319 1110
imp 6320 77
imp 6321 77
imp 6214 6322
imp 6323 77
imp 6324 77
imp 6151 6325
imp 6326 77
imp 6327 77
imp 6136 6328
imp 6329 77
imp 6330 77
all 6331
imp 6332 77
imp 6333 77
all 6334
imp 6335 77
imp 6336 77
all 6337
imp 6338 77
imp 6339 77
all 6340
imp 6341 77
imp 6342 626
imp 6343 77
imp 6344 77
imp 131 6345
imp 6346 77
imp 6347 77
all 6348
imp 6349 77
imp 6350 77
all 6351
imp 6352 77
imp 6121 6353
all 6354
imp 6355 77
imp 6289 6356
imp 6357 77
imp 6358 77
imp 89 6359
imp 6360 77
imp 6361 77
all 6362
imp 6363 77
imp 6364 77
all 6365
imp 6366 77
= 92 6104
imp 6368 77
all 6369
imp 6370 77
+ 6109 90
= 17 6372
imp 6373 77
all 6374
imp 6375 77
imp 6376 77
imp 6371 6377
imp 6378 77
imp 506 4586
all 6380
all 6381
imp 6382 538
imp 6383 77
imp 6384 77
imp 210 6385
imp 6386 77
imp 6387 77
all 6388
imp 6389 77
imp 6390 77
all 6391
imp 6392 77
imp 6393 3000
imp 6394 77
imp 6395 77
imp 502 6396
imp 6397 77
imp 6398 77
imp 3908 6399
imp 6400 77
imp 6401 77
imp 3842 6402
imp 6403 77
imp 6404 77
all 6405
imp 6406 77
imp 6407 77
all 6408
imp 6409 77
imp 6410 77
all 6411
imp 6412 77
imp 6413 77
all 6414
imp 6415 77
imp 6416 77
all 6417
imp 6418 77
imp 3827 6419
imp 6420 3938
imp 6421 77
imp 6422 626
imp 6423 77
imp 6424 77
imp 131 6425
imp 6426 77
imp 6427 77
all 6428
imp 6429 77
imp 6430 77
all 6431
imp 6432 77
imp 5245 6433
all 6434
imp 6435 77
imp 5241 6436
imp 6437 77
imp 6438 77
imp 89 6439
imp 6440 77
imp 6441 77
all 6442
imp 6443 77
imp 6444 77
all 6445
imp 6446 77
imp 6447 626
imp 6448 77
imp 6449 77
imp 131 6450
imp 6451 77
imp 6452 77
all 6453
imp 6454 77
imp 6455 77
all 6456
imp 6457 77
imp 6121 6458
all 6459
imp 6460 77
imp 6379 6461
imp 6462 77
imp 6463 77
imp 89 6464
imp 6465 77
imp 6466 77
all 6467
imp 6468 77
imp 6469 77
all 6470
imp 6471 77
= 329 395
imp 6472 6473
imp 6367 6474
imp 6276 6475
+ 1262 1
= 6477 2387
imp 6478 77
all 6479
imp 6480 77
+ 2392 170
= 17 6482
imp 6483 77
all 6484
imp 6485 77
imp 6486 77
imp 6481 6487
imp 6488 77
= 940 2413
imp 6490 77
all 6491
imp 6492 77
= 945 3087
imp 6493 6494
+ 2413 1
= 6496 358
imp 6497 77
all 6498
imp 6499 77
imp 6500 191
imp 6501 77
imp 6495 6502
imp 6503 77
* 920 1394
s 6505
= 92 6506
imp 6507 77
all 6508
imp 6509 77
* 1 6506
+ 6511 90
= 2166 6512
imp 6513 77
all 6514
imp 6515 77
imp 6516 77
imp 6510 6517
imp 6518 77
s 2413
+ 6520 1
= 6521 358
imp 6522 77
all 6523
imp 6524 77
imp 6525 977
= 979 257
= 116 2685
imp 6528 77
all 6529
imp 6530 77
imp 6531 250
all 6532
all 6533
* 4724 5
s 6535
= 255 6536
imp 6537 77
all 6538
imp 6539 77
* 1 6536
+ 6541 110
= 17 6542
imp 6543 77
all 6544
imp 6545 77
imp 6546 77
imp 6540 6547
imp 6548 77
imp 6549 77
imp 6534 6550
imp 6551 77
imp 6552 77
imp 210 6553
imp 6554 77
imp 6555 77
all 6556
imp 6557 77
imp 6558 77
all 6559
imp 6560 77
imp 6561 1057
imp 6562 77
imp 6563 77
imp 6527 6564
imp 6565 77
imp 6566 77
all 6567
imp 6568 77
imp 6569 77
all 6570
imp 6571 77
imp 6572 77
all 6573
imp 6574 77
imp 6575 77
all 6576
imp 6577 77
imp 6493 6578
imp 6579 77
imp 6526 6580
imp 6581 77
* 5 2166
s 6583
+ 6584 1
= 6585 236
imp 6586 77
all 6587
imp 6588 77
+ 241 6583
= 93 6590
imp 6591 77
all 6592
imp 6593 77
imp 6594 77
imp 6589 6595
imp 6596 77
imp 230 6597
imp 325 6598
all 6599
all 6600
imp 6601 346
imp 6602 77
imp 6603 77
imp 210 6604
imp 6605 77
imp 6606 77
all 6607
imp 6608 77
imp 6609 77
all 6610
imp 6611 77
imp 6612 1110
imp 6613 77
imp 6614 77
imp 6582 6615
imp 6616 77
imp 6617 77
imp 6519 6618
imp 6619 77
imp 6620 77
imp 6504 6621
imp 6622 77
imp 6623 77
all 6624
imp 6625 77
imp 6626 77
all 6627
imp 6628 77
imp 6629 77
all 6630
imp 6631 77
imp 6632 77
all 6633
imp 6634 77
imp 6635 626
imp 6636 77
imp 6637 77
imp 131 6638
imp 6639 77
imp 6640 77
all 6641
imp 6642 77
imp 6643 77
all 6644
imp 6645 77
imp 2404 6646
all 6647
imp 6648 77
imp 6489 6649
imp 6650 77
imp 6651 77
imp 89 6652
imp 6653 77
imp 6654 77
all 6655
imp 6656 77
imp 6657 77
all 6658
imp 6659 77
= 293 2387
imp 6661 77
all 6662
imp 6663 77
+ 2392 93
= 17 6665
imp 6666 77
all 6667
imp 6668 77
imp 6669 77
imp 6664 6670
imp 6671 77
* 5 2650
s 6673
+ 6674 1
= 6675 236
imp 6676 77
all 6677
imp 6678 77
+ 241 6673
= 93 6680
imp 6681 77
all 6682
imp 6683 77
imp 6684 77
imp 6679 6685
imp 6686 77
imp 230 6687
imp 325 6688
all 6689
all 6690
imp 6691 346
imp 6692 77
imp 6693 77
imp 210 6694
imp 6695 77
imp 6696 77
all 6697
imp 6698 77
imp 6699 77
all 6700
imp 6701 77
imp 6702 1110
imp 6703 77
imp 6704 77
imp 6582 6705
imp 6706 77
imp 6707 77
imp 6519 6708
imp 6709 77
imp 6710 77
imp 6504 6711
imp 6712 77
imp 6713 77
all 6714
imp 6715 77
imp 6716 77
all 6717
imp 6718 77
imp 6719 77
all 6720
imp 6721 77
imp 6722 77
all 6723
imp 6724 77
imp 6725 626
imp 6726 77
imp 6727 77
imp 131 6728
imp 6729 77
imp 6730 77
all 6731
imp 6732 77
imp 6733 77
all 6734
imp 6735 77
imp 2404 6736
all 6737
imp 6738 77
imp 6672 6739
imp 6740 77
imp 6741 77
imp 89 6742
imp 6743 77
imp 6744 77
all 6745
imp 6746 77
imp 6747 77
all 6748
imp 6749 77
* 2094 5
s 6751
= 92 6752
imp 6753 77
all 6754
imp 6755 77
* 1 6752
+ 6757 90
= 17 6758
imp 6759 77
all 6760
imp 6761 77
imp 6762 77
imp 6756 6763
imp 6764 77
= 7 3087
imp 6766 77
all 6767
imp 6768 77
= 157 2101
imp 6770 77
all 6771
imp 6772 77
= 164 2103
imp 6774 77
all 6775
imp 6776 77
= 171 2673
imp 6777 6778
= 4715 163
imp 6780 77
all 6781
imp 6782 77
imp 6783 180
imp 6784 77
imp 6779 6785
imp 6786 77
= 4725 163
imp 6788 77
all 6789
imp 6790 77
imp 6791 191
= 194 2434
imp 4768 367
imp 6794 77
imp 6795 77
imp 6793 6796
imp 6797 77
imp 6798 77
all 6799
imp 6800 77
imp 6801 77
all 6802
imp 6803 77
imp 6804 77
all 6805
imp 6806 77
imp 6807 77
all 6808
imp 6809 77
imp 6777 6810
imp 6811 77
imp 6792 6812
imp 6813 77
imp 506 5343
all 6815
all 6816
imp 6817 538
imp 6818 77
imp 6819 77
imp 210 6820
imp 6821 77
imp 6822 77
all 6823
imp 6824 77
imp 6825 77
all 6826
imp 6827 77
imp 6828 3189
imp 6829 77
imp 6830 77
imp 502 6831
imp 6832 77
imp 6833 77
imp 6814 6834
imp 6835 77
imp 6836 77
imp 6787 6837
imp 6838 77
imp 6839 77
all 6840
imp 6841 77
imp 6842 77
all 6843
imp 6844 77
imp 6845 77
all 6846
imp 6847 77
imp 6848 77
all 6849
imp 6850 77
imp 6851 77
all 6852
imp 6853 77
imp 6773 6854
imp 6773 77
imp 6856 603
imp 6857 77
imp 6855 6858
imp 6859 77
imp 6860 626
imp 6861 77
imp 6862 77
imp 131 6863
imp 6864 77
imp 6865 77
all 6866
imp 6867 77
imp 6868 77
all 6869
imp 6870 77
imp 6769 6871
all 6872
imp 6873 77
imp 6765 6874
imp 6875 77
imp 6876 77
imp 89 6877
imp 6878 77
imp 6879 77
all 6880
imp 6881 77
imp 6882 77
all 6883
imp 6884 77
imp 6885 626
imp 6886 77
imp 6887 77
imp 131 6888
imp 6889 77
imp 6890 77
all 6891
imp 6892 77
imp 6893 77
all 6894
imp 6895 77
imp 2404 6896
all 6897
imp 6898 77
imp 2400 6899
imp 6900 77
imp 6901 77
imp 89 6902
imp 6903 77
imp 6904 77
all 6905
imp 6906 77
imp 6907 77
all 6908
imp 6909 77
+ 1760 1
= 5 6911
imp 6910 6912
imp 6750 6913
imp 6660 6914
all 6915
= 255 2627
imp 6917 77
all 6918
imp 6919 77
+ 2632 110
= 17 6921
imp 6922 77
all 6923
imp 6924 77
imp 6925 77
imp 6920 6926
imp 6927 77
= 940 2101
imp 6929 77
all 6930
imp 6931 77
= 945 2413
imp 6932 6933
= 2416 358
imp 6935 77
all 6936
imp 6937 77
imp 6938 191
imp 6939 77
imp 6934 6940
imp 6941 77
* 920 2166
s 6943
= 92 6944
imp 6945 77
all 6946
imp 6947 77
* 1 6944
+ 6949 90
= 256 6950
imp 6951 77
all 6952
imp 6953 77
imp 6954 77
imp 6948 6955
imp 6956 77
= 2426 358
imp 6958 77
all 6959
imp 6960 77
imp 6961 977
= 979 1405
imp 2471 1057
imp 6964 77
imp 6965 77
imp 6963 6966
imp 6967 77
imp 6968 77
all 6969
imp 6970 77
imp 6971 77
all 6972
imp 6973 77
imp 6974 77
all 6975
imp 6976 77
imp 6977 77
all 6978
imp 6979 77
imp 6932 6980
imp 6981 77
imp 6962 6982
imp 6983 77
imp 325 2508
all 6985
all 6986
imp 6987 346
imp 6988 77
imp 6989 77
imp 210 6990
imp 6991 77
imp 6992 77
all 6993
imp 6994 77
imp 6995 77
all 6996
imp 6997 77
imp 6998 1110
imp 6999 77
imp 7000 77
imp 6984 7001
imp 7002 77
imp 7003 77
imp 6957 7004
imp 7005 77
imp 7006 77
imp 6942 7007
imp 7008 77
imp 7009 77
all 7010
imp 7011 77
imp 7012 77
all 7013
imp 7014 77
imp 7015 77
all 7016
imp 7017 77
imp 7018 77
all 7019
imp 7020 77
imp 7021 626
imp 7022 77
imp 7023 77
imp 131 7024
imp 7025 77
imp 7026 77
all 7027
imp 7028 77
imp 7029 77
all 7030
imp 7031 77
imp 2645 7032
all 7033
imp 7034 77
imp 6928 7035
imp 7036 77
imp 7037 77
imp 89 7038
imp 7039 77
imp 7040 77
all 7041
imp 7042 77
imp 7043 77
all 7044
imp 7045 77
= 293 2627
imp 7047 77
all 7048
imp 7049 77
+ 2632 93
= 17 7051
imp 7052 77
all 7053
imp 7054 77
imp 7055 77
imp 7050 7056
imp 7057 77
* 5 257
s 7059
+ 7060 1
= 7061 236
imp 7062 77
all 7063
imp 7064 77
+ 241 7059
= 93 7066
imp 7067 77
all 7068
imp 7069 77
imp 7070 77
imp 7065 7071
imp 7072 77
imp 230 7073
imp 325 7074
all 7075
all 7076
imp 7077 346
imp 7078 77
imp 7079 77
imp 210 7080
imp 7081 77
imp 7082 77
all 7083
imp 7084 77
imp 7085 77
all 7086
imp 7087 77
imp 7088 1110
imp 7089 77
imp 7090 77
imp 6984 7091
imp 7092 77
imp 7093 77
imp 6957 7094
imp 7095 77
imp 7096 77
imp 6942 7097
imp 7098 77
imp 7099 77
all 7100
imp 7101 77
imp 7102 77
all 7103
imp 7104 77
imp 7105 77
all 7106
imp 7107 77
imp 7108 77
all 7109
imp 7110 77
imp 7111 626
imp 7112 77
imp 7113 77
imp 131 7114
imp 7115 77
imp 7116 77
all 7117
imp 7118 77
imp 7119 77
all 7120
imp 7121 77
imp 2645 7122
all 7123
imp 7124 77
imp 7058 7125
imp 7126 77
imp 7127 77
imp 89 7128
imp 7129 77
imp 7130 77
all 7131
imp 7132 77
imp 7133 77
all 7134
imp 7135 77
* 6152 5
s 7137
= 92 7138
imp 7139 77
all 7140
imp 7141 77
* 1 7138
+ 7143 90
= 17 7144
imp 7145 77
all 7146
imp 7147 77
imp 7148 77
imp 7142 7149
imp 7150 77
= 7 2413
imp 7152 77
all 7153
imp 7154 77
= 157 2650
imp 7156 77
all 7157
imp 7158 77
= 164 2443
imp 7160 77
all 7161
imp 7162 77
= 171 2103
imp 7163 7164
= 5451 163
imp 7166 77
all 7167
imp 7168 77
imp 7169 180
imp 7170 77
imp 7165 7171
imp 7172 77
= 5460 163
imp 7174 77
all 7175
imp 7176 77
imp 7177 191
= 194 2676
imp 5503 367
imp 7180 77
imp 7181 77
imp 7179 7182
imp 7183 77
imp 7184 77
all 7185
imp 7186 77
imp 7187 77
all 7188
imp 7189 77
imp 7190 77
all 7191
imp 7192 77
imp 7193 77
all 7194
imp 7195 77
imp 7163 7196
imp 7197 77
imp 7178 7198
imp 7199 77
* 5 2433
s 7201
+ 7202 1
= 7203 236
imp 7204 77
all 7205
imp 7206 77
+ 241 7201
= 93 7208
imp 7209 77
all 7210
imp 7211 77
imp 7212 77
imp 7207 7213
imp 7214 77
imp 230 7215
imp 506 7216
all 7217
all 7218
imp 7219 538
imp 7220 77
imp 7221 77
imp 210 7222
imp 7223 77
imp 7224 77
all 7225
imp 7226 77
imp 7227 77
all 7228
imp 7229 77
imp 7230 3294
imp 7231 77
imp 7232 77
imp 502 7233
imp 7234 77
imp 7235 77
imp 7200 7236
imp 7237 77
imp 7238 77
imp 7173 7239
imp 7240 77
imp 7241 77
all 7242
imp 7243 77
imp 7244 77
all 7245
imp 7246 77
imp 7247 77
all 7248
imp 7249 77
imp 7250 77
all 7251
imp 7252 77
imp 7253 77
all 7254
imp 7255 77
imp 7159 7256
imp 7159 77
imp 7258 603
imp 7259 77
imp 7257 7260
imp 7261 77
imp 7262 626
imp 7263 77
imp 7264 77
imp 131 7265
imp 7266 77
imp 7267 77
all 7268
imp 7269 77
imp 7270 77
all 7271
imp 7272 77
imp 7155 7273
all 7274
imp 7275 77
imp 7151 7276
imp 7277 77
imp 7278 77
imp 89 7279
imp 7280 77
imp 7281 77
all 7282
imp 7283 77
imp 7284 77
all 7285
imp 7286 77
imp 7287 626
imp 7288 77
imp 7289 77
imp 131 7290
imp 7291 77
imp 7292 77
all 7293
imp 7294 77
imp 7295 77
all 7296
imp 7297 77
imp 2645 7298
all 7299
imp 7300 77
imp 2640 7301
imp 7302 77
imp 7303 77
imp 89 7304
imp 7305 77
imp 7306 77
all 7307
imp 7308 77
imp 7309 77
all 7310
imp 7311 77
imp 7312 1321
imp 7136 7313
imp 7046 7314
all 7315
all 7316
= 255 3611
imp 7318 77
all 7319
imp 7320 77
+ 3616 110
= 17 7322
imp 7323 77
all 7324
imp 7325 77
imp 7326 77
imp 7321 7327
imp 7328 77
= 940 2650
imp 7330 77
all 7331
imp 7332 77
= 945 2101
imp 7333 7334
= 2657 358
imp 7336 77
all 7337
imp 7338 77
imp 7339 191
imp 7340 77
imp 7335 7341
imp 7342 77
* 920 256
s 7344
= 92 7345
imp 7346 77
all 7347
imp 7348 77
* 1 7345
+ 7350 90
= 1404 7351
imp 7352 77
all 7353
imp 7354 77
imp 7355 77
imp 7349 7356
imp 7357 77
= 2667 358
imp 7359 77
all 7360
imp 7361 77
imp 7362 977
= 979 2673
imp 2713 1057
imp 7365 77
imp 7366 77
imp 7364 7367
imp 7368 77
imp 7369 77
all 7370
imp 7371 77
imp 7372 77
all 7373
imp 7374 77
imp 7375 77
all 7376
imp 7377 77
imp 7378 77
all 7379
imp 7380 77
imp 7333 7381
imp 7382 77
imp 7363 7383
imp 7384 77
imp 7385 1113
imp 7386 77
imp 7387 77
imp 7358 7388
imp 7389 77
imp 7390 77
imp 7343 7391
imp 7392 77
imp 7393 77
all 7394
imp 7395 77
imp 7396 77
all 7397
imp 7398 77
imp 7399 77
all 7400
imp 7401 77
imp 7402 77
all 7403
imp 7404 77
imp 7405 626
imp 7406 77
imp 7407 77
imp 131 7408
imp 7409 77
imp 7410 77
all 7411
imp 7412 77
imp 7413 77
all 7414
imp 7415 77
imp 3628 7416
all 7417
imp 7418 77
imp 7329 7419
imp 7420 77
imp 7421 77
imp 89 7422
imp 7423 77
imp 7424 77
all 7425
imp 7426 77
imp 7427 77
all 7428
imp 7429 77
= 293 3611
imp 7431 77
all 7432
imp 7433 77
+ 3616 93
= 17 7435
imp 7436 77
all 7437
imp 7438 77
imp 7439 77
imp 7434 7440
imp 7441 77
imp 7385 1204
imp 7443 77
imp 7444 77
imp 7358 7445
imp 7446 77
imp 7447 77
imp 7343 7448
imp 7449 77
imp 7450 77
all 7451
imp 7452 77
imp 7453 77
all 7454
imp 7455 77
imp 7456 77
all 7457
imp 7458 77
imp 7459 77
all 7460
imp 7461 77
imp 7462 626
imp 7463 77
imp 7464 77
imp 131 7465
imp 7466 77
imp 7467 77
all 7468
imp 7469 77
imp 7470 77
all 7471
imp 7472 77
imp 3628 7473
all 7474
imp 7475 77
imp 7442 7476
imp 7477 77
imp 7478 77
imp 89 7479
imp 7480 77
imp 7481 77
all 7482
imp 7483 77
imp 7484 77
all 7485
imp 7486 77
* 6520 5
s 7488
= 92 7489
imp 7490 77
all 7491
imp 7492 77
* 1 7489
+ 7494 90
= 17 7495
imp 7496 77
all 7497
imp 7498 77
imp 7499 77
imp 7493 7500
imp 7501 77
= 7 2101
imp 7503 77
all 7504
imp 7505 77
= 157 257
imp 7507 77
all 7508
imp 7509 77
= 164 2685
imp 7511 77
all 7512
imp 7513 77
= 171 2443
imp 7514 7515
+ 2685 1
= 7517 163
imp 7518 77
all 7519
imp 7520 77
imp 7521 180
imp 7522 77
imp 7516 7523
imp 7524 77
+ 2686 1
= 7526 163
imp 7527 77
all 7528
imp 7529 77
imp 7530 191
= 194 2896
v n39
s 7533
= 116 7534
imp 7535 77
all 7536
imp 7537 77
imp 7538 250
all 7539
all 7540
s 4733
* 7542 5
s 7543
= 255 7544
imp 7545 77
all 7546
imp 7547 77
* 1 7544
+ 7549 110
= 17 7550
imp 7551 77
all 7552
imp 7553 77
imp 7554 77
imp 7548 7555
imp 7556 77
imp 7557 77
imp 7541 7558
imp 7559 77
imp 7560 77
imp 210 7561
imp 7562 77
imp 7563 77
all 7564
imp 7565 77
imp 7566 77
all 7567
imp 7568 77
imp 7569 367
imp 7570 77
imp 7571 77
imp 7532 7572
imp 7573 77
imp 7574 77
all 7575
imp 7576 77
imp 7577 77
all 7578
imp 7579 77
imp 7580 77
all 7581
imp 7582 77
imp 7583 77
all 7584
imp 7585 77
imp 7514 7586
imp 7587 77
imp 7531 7588
imp 7589 77
* 550 2433
s 7591
= 7 7592
imp 7593 77
all 7594
imp 7595 77
* 1 7592
+ 7597 5
= 2675 7598
imp 7599 77
all 7600
imp 7601 77
imp 7602 77
imp 7596 7603
imp 7604 77
imp 7605 571
imp 7606 77
imp 7607 77
imp 549 7608
imp 7609 77
imp 7610 77
imp 502 7611
imp 7612 77
imp 7613 77
imp 7590 7614
imp 7615 77
imp 7616 77
imp 7525 7617
imp 7618 77
imp 7619 77
all 7620
imp 7621 77
imp 7622 77
all 7623
imp 7624 77
imp 7625 77
all 7626
imp 7627 77
imp 7628 77
all 7629
imp 7630 77
imp 7631 77
all 7632
imp 7633 77
imp 7510 7634
imp 7510 77
imp 7636 603
imp 7637 77
imp 7635 7638
imp 7639 77
imp 7640 626
imp 7641 77
imp 7642 77
imp 131 7643
imp 7644 77
imp 7645 77
all 7646
imp 7647 77
imp 7648 77
all 7649
imp 7650 77
imp 7506 7651
all 7652
imp 7653 77
imp 7502 7654
imp 7655 77
imp 7656 77
imp 89 7657
imp 7658 77
imp 7659 77
all 7660
imp 7661 77
imp 7662 77
all 7663
imp 7664 77
imp 7665 626
imp 7666 77
imp 7667 77
imp 131 7668
imp 7669 77
imp 7670 77
all 7671
imp 7672 77
imp 7673 77
all 7674
imp 7675 77
imp 3628 7676
all 7677
imp 7678 77
imp 3624 7679
imp 7680 77
imp 7681 77
imp 89 7682
imp 7683 77
imp 7684 77
all 7685
imp 7686 77
imp 7687 77
all 7688
imp 7689 77
imp 7690 1321
imp 7487 7691
imp 7430 7692
all 7693
all 7694
all 7695
* 920 1404
s 7697
= 92 7698
imp 7699 77
all 7700
imp 7701 77
* 1 7698
+ 7703 90
= 211 7704
imp 7705 77
all 7706
imp 7707 77
imp 7708 77
imp 7702 7709
imp 7710 77
imp 7711 1116
imp 7712 77
imp 7713 77
imp 956 7714
imp 7715 77
imp 7716 77
all 7717
imp 7718 77
imp 7719 77
all 7720
imp 7721 77
imp 7722 77
all 7723
imp 7724 77
imp 7725 77
all 7726
imp 7727 77
imp 7728 626
imp 7729 77
imp 7730 77
imp 131 7731
imp 7732 77
imp 7733 77
all 7734
imp 7735 77
imp 7736 77
all 7737
imp 7738 77
imp 939 7739
all 7740
imp 7741 77
imp 935 7742
imp 7743 77
imp 7744 77
imp 89 7745
imp 7746 77
imp 7747 77
all 7748
imp 7749 77
imp 7750 77
all 7751
imp 7752 77
imp 7711 1207
imp 7754 77
imp 7755 77
imp 956 7756
imp 7757 77
imp 7758 77
all 7759
imp 7760 77
imp 7761 77
all 7762
imp 7763 77
imp 7764 77
all 7765
imp 7766 77
imp 7767 77
all 7768
imp 7769 77
imp 7770 626
imp 7771 77
imp 7772 77
imp 131 7773
imp 7774 77
imp 7775 77
all 7776
imp 7777 77
imp 7778 77
all 7779
imp 7780 77
imp 939 7781
all 7782
imp 7783 77
imp 1170 7784
imp 7785 77
imp 7786 77
imp 89 7787
imp 7788 77
imp 7789 77
all 7790
imp 7791 77
imp 7792 77
all 7793
imp 7794 77
* 550 2675
s 7796
= 7 7797
imp 7798 77
all 7799
imp 7800 77
* 1 7797
+ 7802 5
= 2895 7803
imp 7804 77
all 7805
imp 7806 77
imp 7807 77
imp 7801 7808
imp 7809 77
imp 7810 571
imp 7811 77
imp 7812 77
imp 549 7813
imp 7814 77
imp 7815 77
imp 502 7816
imp 7817 77
imp 7818 77
imp 388 7819
imp 7820 77
imp 7821 77
imp 184 7822
imp 7823 77
imp 7824 77
all 7825
imp 7826 77
imp 7827 77
all 7828
imp 7829 77
imp 7830 77
all 7831
imp 7832 77
imp 7833 77
all 7834
imp 7835 77
imp 7836 77
all 7837
imp 7838 77
imp 162 7839
imp 7840 605
imp 7841 77
imp 7842 626
imp 7843 77
imp 7844 77
imp 131 7845
imp 7846 77
imp 7847 77
all 7848
imp 7849 77
imp 7850 77
all 7851
imp 7852 77
imp 1281 7853
all 7854
imp 7855 77
imp 1277 7856
imp 7857 77
imp 7858 77
imp 89 7859
imp 7860 77
imp 7861 77
all 7862
imp 7863 77
imp 7864 77
all 7865
imp 7866 77
imp 7867 626
imp 7868 77
imp 7869 77
imp 131 7870
imp 7871 77
imp 7872 77
all 7873
imp 7874 77
imp 7875 77
all 7876
imp 7877 77
imp 939 7878
all 7879
imp 7880 77
imp 1261 7881
imp 7882 77
imp 7883 77
imp 89 7884
imp 7885 77
imp 7886 77
all 7887
imp 7888 77
imp 7889 77
all 7890
imp 7891 77
imp 7892 1321
imp 7795 7893
imp 7753 7894
all 7895
all 7896
all 7897
all 7898
= 1396 964
imp 7900 77
all 7901
imp 7902 77
imp 7903 77
imp 962 7904
imp 7905 77
imp 7906 1116
imp 7907 77
imp 7908 77
imp 956 7909
imp 7910 77
imp 7911 77
all 7912
imp 7913 77
imp 7914 77
all 7915
imp 7916 77
imp 7917 77
all 7918
imp 7919 77
imp 7920 77
all 7921
imp 7922 77
imp 7923 626
imp 7924 77
imp 7925 77
imp 131 7926
imp 7927 77
imp 7928 77
all 7929
imp 7930 77
imp 7931 77
all 7932
imp 7933 77
imp 939 7934
all 7935
imp 7936 77
imp 935 7937
imp 7938 77
imp 7939 77
imp 89 7940
imp 7941 77
imp 7942 77
all 7943
imp 7944 77
imp 7945 77
all 7946
imp 7947 77
imp 7906 1207
imp 7949 77
imp 7950 77
imp 956 7951
imp 7952 77
imp 7953 77
all 7954
imp 7955 77
imp 7956 77
all 7957
imp 7958 77
imp 7959 77
all 7960
imp 7961 77
imp 7962 77
all 7963
imp 7964 77
imp 7965 626
imp 7966 77
imp 7967 77
imp 131 7968
imp 7969 77
imp 7970 77
all 7971
imp 7972 77
imp 7973 77
all 7974
imp 7975 77
imp 939 7976
all 7977
imp 7978 77
imp 1170 7979
imp 7980 77
imp 7981 77
imp 89 7982
imp 7983 77
imp 7984 77
all 7985
imp 7986 77
imp 7987 77
all 7988
imp 7989 77
= 3114 559
imp 7991 77
all 7992
imp 7993 77
imp 7994 77
imp 556 7995
imp 7996 77
imp 7997 571
imp 7998 77
imp 7999 77
imp 549 8000
imp 8001 77
imp 8002 77
imp 502 8003
imp 8004 77
imp 8005 77
imp 388 8006
imp 8007 77
imp 8008 77
imp 184 8009
imp 8010 77
imp 8011 77
all 8012
imp 8013 77
imp 8014 77
all 8015
imp 8016 77
imp 8017 77
all 8018
imp 8019 77
imp 8020 77
all 8021
imp 8022 77
imp 8023 77
all 8024
imp 8025 77
imp 162 8026
imp 8027 605
imp 8028 77
imp 8029 626
imp 8030 77
imp 8031 77
imp 131 8032
imp 8033 77
imp 8034 77
all 8035
imp 8036 77
imp 8037 77
all 8038
imp 8039 77
imp 1281 8040
all 8041
imp 8042 77
imp 1277 8043
imp 8044 77
imp 8045 77
imp 89 8046
imp 8047 77
imp 8048 77
all 8049
imp 8050 77
imp 8051 77
all 8052
imp 8053 77
imp 8054 626
imp 8055 77
imp 8056 77
imp 131 8057
imp 8058 77
imp 8059 77
all 8060
imp 8061 77
imp 8062 77
all 8063
imp 8064 77
imp 939 8065
all 8066
imp 8067 77
imp 1261 8068
imp 8069 77
imp 8070 77
imp 89 8071
imp 8072 77
imp 8073 77
all 8074
imp 8075 77
imp 8076 77
all 8077
imp 8078 77
imp 8079 1321
imp 7990 8080
imp 7948 8081
all 8082
all 8083
all 8084
all 8085
all 8086
mp 1331 3476 3476
spec 1330 163 8088
spec 8087 170 8089
spec 7899 409 8090
spec 7696 1760 8091
spec 7317 358 8092
spec 6916 110 8093
spec 6476 17 8094
mp 6100 8095 3476
mp 6026 8096 3476
mp 5879 8097 3476
refl 110
law 8099
subst 5828 110 5819 8098 8100
refl 5819
law 8102
subst 5827 5819 110 8101 8103
refl 5797
law 8105
subst 5826 110 5819 8104 8106
+ 1 5814
+ 1760 8108
+ 8109 154
+ 155 1760
+ 8111 5814
= 8110 8112
= 1 5
= 1 90
+ 330 1
= 8116 6104
imp 8117 77
all 8118
imp 8119 77
+ 6109 329
= 17 8121
imp 8122 77
all 8123
imp 8124 77
imp 8125 77
imp 8120 8126
imp 8127 77
imp 8128 6461
imp 8129 77
imp 8130 77
imp 89 8131
imp 8132 77
imp 8133 77
all 8134
imp 8135 77
imp 8136 77
all 8137
imp 8138 77
imp 6121 5310
all 8140
imp 8141 77
imp 6379 8142
imp 8143 77
imp 8144 77
imp 89 8145
imp 8146 77
imp 8147 77
all 8148
imp 8149 77
imp 8150 77
all 8151
imp 8152 77
= 90 1
imp 8153 8154
imp 8139 8155
imp 6672 6899
imp 8157 77
imp 8158 77
imp 89 8159
imp 8160 77
imp 8161 77
all 8162
imp 8163 77
imp 8164 77
all 8165
imp 8166 77
imp 6769 5397
all 8168
imp 8169 77
imp 6765 8170
imp 8171 77
imp 8172 77
imp 89 8173
imp 8174 77
imp 8175 77
all 8176
imp 8177 77
imp 8178 77
all 8179
imp 8180 77
imp 8181 626
imp 8182 77
imp 8183 77
imp 131 8184
imp 8185 77
imp 8186 77
all 8187
imp 8188 77
imp 8189 77
all 8190
imp 8191 77
imp 2404 8192
all 8193
imp 8194 77
imp 2400 8195
imp 8196 77
imp 8197 77
imp 89 8198
imp 8199 77
imp 8200 77
all 8201
imp 8202 77
imp 8203 77
all 8204
imp 8205 77
imp 8206 1747
imp 8167 8207
all 8208
imp 1351 7298
all 8210
imp 8211 77
imp 1347 8212
imp 8213 77
imp 8214 77
imp 89 8215
imp 8216 77
imp 8217 77
all 8218
imp 8219 77
imp 8220 77
all 8221
imp 8222 77
imp 777 7216
all 8224
all 8225
imp 8226 797
imp 8227 77
imp 8228 77
imp 210 8229
imp 8230 77
imp 8231 77
all 8232
imp 8233 77
imp 8234 77
all 8235
imp 8236 77
imp 8237 4618
imp 8238 77
imp 8239 77
imp 772 8240
imp 8241 77
imp 8242 77
imp 5524 8243
imp 8244 77
imp 8245 77
imp 5459 8246
imp 8247 77
imp 8248 77
all 8249
imp 8250 77
imp 8251 77
all 8252
imp 8253 77
imp 8254 77
all 8255
imp 8256 77
imp 8257 77
all 8258
imp 8259 77
imp 8260 77
all 8261
imp 8262 77
imp 5444 8263
imp 8264 5554
imp 8265 77
imp 8266 626
imp 8267 77
imp 8268 77
imp 131 8269
imp 8270 77
imp 8271 77
all 8272
imp 8273 77
imp 8274 77
all 8275
imp 8276 77
imp 153 8277
all 8278
imp 8279 77
imp 148 8280
imp 8281 77
imp 8282 77
imp 89 8283
imp 8284 77
imp 8285 77
all 8286
imp 8287 77
imp 8288 77
all 8289
imp 8290 77
imp 8291 626
imp 8292 77
imp 8293 77
imp 131 8294
imp 8295 77
imp 8296 77
all 8297
imp 8298 77
imp 8299 77
all 8300
imp 8301 77
imp 2645 8302
all 8303
imp 8304 77
imp 2640 8305
imp 8306 77
imp 8307 77
imp 89 8308
imp 8309 77
imp 8310 77
all 8311
imp 8312 77
imp 8313 77
all 8314
imp 8315 77
imp 8316 1747
imp 8223 8317
all 8318
all 8319
* 5 2675
s 8321
+ 8322 1
= 8323 236
imp 8324 77
all 8325
imp 8326 77
+ 241 8321
= 93 8328
imp 8329 77
all 8330
imp 8331 77
imp 8332 77
imp 8327 8333
imp 8334 77
imp 230 8335
imp 506 8336
all 8337
all 8338
imp 8339 538
imp 8340 77
imp 8341 77
imp 210 8342
imp 8343 77
imp 8344 77
all 8345
imp 8346 77
imp 8347 77
all 8348
imp 8349 77
imp 8350 7608
imp 8351 77
imp 8352 77
imp 502 8353
imp 8354 77
imp 8355 77
imp 7590 8356
imp 8357 77
imp 8358 77
imp 7525 8359
imp 8360 77
imp 8361 77
all 8362
imp 8363 77
imp 8364 77
all 8365
imp 8366 77
imp 8367 77
all 8368
imp 8369 77
imp 8370 77
all 8371
imp 8372 77
imp 8373 77
all 8374
imp 8375 77
imp 7510 8376
imp 8377 7638
imp 8378 77
imp 8379 626
imp 8380 77
imp 8381 77
imp 131 8382
imp 8383 77
imp 8384 77
all 8385
imp 8386 77
imp 8387 77
all 8388
imp 8389 77
imp 1367 8390
all 8391
imp 8392 77
imp 1363 8393
imp 8394 77
imp 8395 77
imp 89 8396
imp 8397 77
imp 8398 77
all 8399
imp 8400 77
imp 8401 77
all 8402
imp 8403 77
imp 8404 626
imp 8405 77
imp 8406 77
imp 131 8407
imp 8408 77
imp 8409 77
all 8410
imp 8411 77
imp 8412 77
all 8413
imp 8414 77
imp 1351 8415
all 8416
imp 8417 77
imp 1347 8418
imp 8419 77
imp 8420 77
imp 89 8421
imp 8422 77
imp 8423 77
all 8424
imp 8425 77
imp 8426 77
all 8427
imp 8428 77
= 689 257
imp 8430 77
all 8431
imp 8432 77
= 395 2685
imp 8434 77
all 8435
imp 8436 77
= 698 2443
imp 8437 8438
= 7517 154
imp 8440 77
all 8441
imp 8442 77
imp 8443 180
imp 8444 77
imp 8439 8445
imp 8446 77
= 7526 154
imp 8448 77
all 8449
imp 8450 77
imp 8451 191
= 400 2896
imp 7569 717
imp 8454 77
imp 8455 77
imp 8453 8456
imp 8457 77
imp 8458 77
all 8459
imp 8460 77
imp 8461 77
all 8462
imp 8463 77
imp 8464 77
all 8465
imp 8466 77
imp 8467 77
all 8468
imp 8469 77
imp 8437 8470
imp 8471 77
imp 8452 8472
imp 8473 77
imp 777 8336
all 8475
all 8476
imp 8477 797
imp 8478 77
imp 8479 77
imp 210 8480
imp 8481 77
imp 8482 77
all 8483
imp 8484 77
imp 8485 77
all 8486
imp 8487 77
imp 8488 4807
imp 8489 77
imp 8490 77
imp 772 8491
imp 8492 77
imp 8493 77
imp 8474 8494
imp 8495 77
imp 8496 77
imp 8447 8497
imp 8498 77
imp 8499 77
all 8500
imp 8501 77
imp 8502 77
all 8503
imp 8504 77
imp 8505 77
all 8506
imp 8507 77
imp 8508 77
all 8509
imp 8510 77
imp 8511 77
all 8512
imp 8513 77
imp 8433 8514
imp 8433 77
imp 8516 603
imp 8517 77
imp 8515 8518
imp 8519 77
imp 8520 626
imp 8521 77
imp 8522 77
imp 131 8523
imp 8524 77
imp 8525 77
all 8526
imp 8527 77
imp 8528 77
all 8529
imp 8530 77
imp 153 8531
all 8532
imp 8533 77
imp 148 8534
imp 8535 77
imp 8536 77
imp 89 8537
imp 8538 77
imp 8539 77
all 8540
imp 8541 77
imp 8542 77
all 8543
imp 8544 77
imp 8545 626
imp 8546 77
imp 8547 77
imp 131 8548
imp 8549 77
imp 8550 77
all 8551
imp 8552 77
imp 8553 77
all 8554
imp 8555 77
imp 1587 8556
all 8557
imp 8558 77
imp 345 8559
imp 8560 77
imp 8561 77
imp 89 8562
imp 8563 77
imp 8564 77
all 8565
imp 8566 77
imp 8567 77
all 8568
imp 8569 77
imp 8570 1747
imp 8429 8571
all 8572
all 8573
all 8574
= 157 1405
imp 8576 77
all 8577
imp 8578 77
= 164 2434
imp 8580 77
all 8581
imp 8582 77
= 171 2685
imp 8583 8584
+ 2434 1
= 8586 163
imp 8587 77
all 8588
imp 8589 77
imp 8590 180
imp 8591 77
imp 8585 8592
imp 8593 77
+ 2904 1
= 8595 163
imp 8596 77
all 8597
imp 8598 77
imp 8599 191
= 194 3115
v n40
s 8602
= 116 8603
imp 8604 77
all 8605
imp 8606 77
imp 8607 250
all 8608
all 8609
s 5468
* 8611 5
s 8612
= 255 8613
imp 8614 77
all 8615
imp 8616 77
* 1 8613
+ 8618 110
= 17 8619
imp 8620 77
all 8621
imp 8622 77
imp 8623 77
imp 8617 8624
imp 8625 77
imp 8626 77
imp 8610 8627
imp 8628 77
imp 8629 77
imp 210 8630
imp 8631 77
imp 8632 77
all 8633
imp 8634 77
imp 8635 77
all 8636
imp 8637 77
imp 8638 367
imp 8639 77
imp 8640 77
imp 8601 8641
imp 8642 77
imp 8643 77
all 8644
imp 8645 77
imp 8646 77
all 8647
imp 8648 77
imp 8649 77
all 8650
imp 8651 77
imp 8652 77
all 8653
imp 8654 77
imp 8583 8655
imp 8656 77
imp 8600 8657
imp 8658 77
imp 1483 7813
imp 8660 77
imp 8661 77
imp 502 8662
imp 8663 77
imp 8664 77
imp 8659 8665
imp 8666 77
imp 8667 77
imp 8594 8668
imp 8669 77
imp 8670 77
all 8671
imp 8672 77
imp 8673 77
all 8674
imp 8675 77
imp 8676 77
all 8677
imp 8678 77
imp 8679 77
all 8680
imp 8681 77
imp 8682 77
all 8683
imp 8684 77
imp 8579 8685
imp 8579 77
imp 8687 603
imp 8688 77
imp 8686 8689
imp 8690 77
imp 8691 626
imp 8692 77
imp 8693 77
imp 131 8694
imp 8695 77
imp 8696 77
all 8697
imp 8698 77
imp 8699 77
all 8700
imp 8701 77
imp 1367 8702
all 8703
imp 8704 77
imp 1363 8705
imp 8706 77
imp 8707 77
imp 89 8708
imp 8709 77
imp 8710 77
all 8711
imp 8712 77
imp 8713 77
all 8714
imp 8715 77
imp 8716 626
imp 8717 77
imp 8718 77
imp 131 8719
imp 8720 77
imp 8721 77
all 8722
imp 8723 77
imp 8724 77
all 8725
imp 8726 77
imp 1351 8727
all 8728
imp 8729 77
imp 1347 8730
imp 8731 77
imp 8732 77
imp 89 8733
imp 8734 77
imp 8735 77
all 8736
imp 8737 77
imp 8738 77
all 8739
imp 8740 77
= 689 1405
imp 8742 77
all 8743
imp 8744 77
= 395 2434
imp 8746 77
all 8747
imp 8748 77
= 698 2685
imp 8749 8750
= 8586 154
imp 8752 77
all 8753
imp 8754 77
imp 8755 180
imp 8756 77
imp 8751 8757
imp 8758 77
= 8595 154
imp 8760 77
all 8761
imp 8762 77
imp 8763 191
= 400 3115
imp 8638 717
imp 8766 77
imp 8767 77
imp 8765 8768
imp 8769 77
imp 8770 77
all 8771
imp 8772 77
imp 8773 77
all 8774
imp 8775 77
imp 8776 77
all 8777
imp 8778 77
imp 8779 77
all 8780
imp 8781 77
imp 8749 8782
imp 8783 77
imp 8764 8784
imp 8785 77
imp 1646 4912
imp 8787 77
imp 8788 77
imp 772 8789
imp 8790 77
imp 8791 77
imp 8786 8792
imp 8793 77
imp 8794 77
imp 8759 8795
imp 8796 77
imp 8797 77
all 8798
imp 8799 77
imp 8800 77
all 8801
imp 8802 77
imp 8803 77
all 8804
imp 8805 77
imp 8806 77
all 8807
imp 8808 77
imp 8809 77
all 8810
imp 8811 77
imp 8745 8812
imp 8745 77
imp 8814 603
imp 8815 77
imp 8813 8816
imp 8817 77
imp 8818 626
imp 8819 77
imp 8820 77
imp 131 8821
imp 8822 77
imp 8823 77
all 8824
imp 8825 77
imp 8826 77
all 8827
imp 8828 77
imp 153 8829
all 8830
imp 8831 77
imp 148 8832
imp 8833 77
imp 8834 77
imp 89 8835
imp 8836 77
imp 8837 77
all 8838
imp 8839 77
imp 8840 77
all 8841
imp 8842 77
imp 8843 626
imp 8844 77
imp 8845 77
imp 131 8846
imp 8847 77
imp 8848 77
all 8849
imp 8850 77
imp 8851 77
all 8852
imp 8853 77
imp 1587 8854
all 8855
imp 8856 77
imp 345 8857
imp 8858 77
imp 8859 77
imp 89 8860
imp 8861 77
imp 8862 77
all 8863
imp 8864 77
imp 8865 77
all 8866
imp 8867 77
imp 8868 1747
imp 8741 8869
all 8870
all 8871
all 8872
all 8873
* 550 2895
s 8875
= 7 8876
imp 8877 77
all 8878
imp 8879 77
* 1 8876
+ 8881 5
= 3114 8882
imp 8883 77
all 8884
imp 8885 77
imp 8886 77
imp 8880 8887
imp 8888 77
imp 8889 571
imp 8890 77
imp 8891 77
imp 1483 8892
imp 8893 77
imp 8894 77
imp 502 8895
imp 8896 77
imp 8897 77
imp 1453 8898
imp 8899 77
imp 8900 77
imp 1386 8901
imp 8902 77
imp 8903 77
all 8904
imp 8905 77
imp 8906 77
all 8907
imp 8908 77
imp 8909 77
all 8910
imp 8911 77
imp 8912 77
all 8913
imp 8914 77
imp 8915 77
all 8916
imp 8917 77
imp 1371 8918
imp 8919 1531
imp 8920 77
imp 8921 626
imp 8922 77
imp 8923 77
imp 131 8924
imp 8925 77
imp 8926 77
all 8927
imp 8928 77
imp 8929 77
all 8930
imp 8931 77
imp 1367 8932
all 8933
imp 8934 77
imp 1363 8935
imp 8936 77
imp 8937 77
imp 89 8938
imp 8939 77
imp 8940 77
all 8941
imp 8942 77
imp 8943 77
all 8944
imp 8945 77
imp 8946 626
imp 8947 77
imp 8948 77
imp 131 8949
imp 8950 77
imp 8951 77
all 8952
imp 8953 77
imp 8954 77
all 8955
imp 8956 77
imp 1351 8957
all 8958
imp 8959 77
imp 1347 8960
imp 8961 77
imp 8962 77
imp 89 8963
imp 8964 77
imp 8965 77
all 8966
imp 8967 77
imp 8968 77
all 8969
imp 8970 77
* 809 2895
s 8972
= 7 8973
imp 8974 77
all 8975
imp 8976 77
* 1 8973
+ 8978 5
= 3114 8979
imp 8980 77
all 8981
imp 8982 77
imp 8983 77
imp 8977 8984
imp 8985 77
imp 8986 571
imp 8987 77
imp 8988 77
imp 1646 8989
imp 8990 77
imp 8991 77
imp 772 8992
imp 8993 77
imp 8994 77
imp 1632 8995
imp 8996 77
imp 8997 77
imp 1605 8998
imp 8999 77
imp 9000 77
all 9001
imp 9002 77
imp 9003 77
all 9004
imp 9005 77
imp 9006 77
all 9007
imp 9008 77
imp 9009 77
all 9010
imp 9011 77
imp 9012 77
all 9013
imp 9014 77
imp 1591 9015
imp 9016 1694
imp 9017 77
imp 9018 626
imp 9019 77
imp 9020 77
imp 131 9021
imp 9022 77
imp 9023 77
all 9024
imp 9025 77
imp 9026 77
all 9027
imp 9028 77
imp 153 9029
all 9030
imp 9031 77
imp 148 9032
imp 9033 77
imp 9034 77
imp 89 9035
imp 9036 77
imp 9037 77
all 9038
imp 9039 77
imp 9040 77
all 9041
imp 9042 77
imp 9043 626
imp 9044 77
imp 9045 77
imp 131 9046
imp 9047 77
imp 9048 77
all 9049
imp 9050 77
imp 9051 77
all 9052
imp 9053 77
imp 1587 9054
all 9055
imp 9056 77
imp 345 9057
imp 9058 77
imp 9059 77
imp 89 9060
imp 9061 77
imp 9062 77
all 9063
imp 9064 77
imp 9065 77
all 9066
imp 9067 77
imp 9068 1747
imp 8971 9069
all 9070
all 9071
all 9072
all 9073
all 9074
= 3851 1491
imp 9076 77
all 9077
imp 9078 77
imp 9079 77
imp 1489 9080
imp 9081 77
imp 9082 571
imp 9083 77
imp 9084 77
imp 1483 9085
imp 9086 77
imp 9087 77
imp 502 9088
imp 9089 77
imp 9090 77
imp 1453 9091
imp 9092 77
imp 9093 77
imp 1386 9094
imp 9095 77
imp 9096 77
all 9097
imp 9098 77
imp 9099 77
all 9100
imp 9101 77
imp 9102 77
all 9103
imp 9104 77
imp 9105 77
all 9106
imp 9107 77
imp 9108 77
all 9109
imp 9110 77
imp 1371 9111
imp 9112 1531
imp 9113 77
imp 9114 626
imp 9115 77
imp 9116 77
imp 131 9117
imp 9118 77
imp 9119 77
all 9120
imp 9121 77
imp 9122 77
all 9123
imp 9124 77
imp 1367 9125
all 9126
imp 9127 77
imp 1363 9128
imp 9129 77
imp 9130 77
imp 89 9131
imp 9132 77
imp 9133 77
all 9134
imp 9135 77
imp 9136 77
all 9137
imp 9138 77
imp 9139 626
imp 9140 77
imp 9141 77
imp 131 9142
imp 9143 77
imp 9144 77
all 9145
imp 9146 77
imp 9147 77
all 9148
imp 9149 77
imp 1351 9150
all 9151
imp 9152 77
imp 1347 9153
imp 9154 77
imp 9155 77
imp 89 9156
imp 9157 77
imp 9158 77
all 9159
imp 9160 77
imp 9161 77
all 9162
imp 9163 77
= 3851 1654
imp 9165 77
all 9166
imp 9167 77
imp 9168 77
imp 1652 9169
imp 9170 77
imp 9171 571
imp 9172 77
imp 9173 77
imp 1646 9174
imp 9175 77
imp 9176 77
imp 772 9177
imp 9178 77
imp 9179 77
imp 1632 9180
imp 9181 77
imp 9182 77
imp 1605 9183
imp 9184 77
imp 9185 77
all 9186
imp 9187 77
imp 9188 77
all 9189
imp 9190 77
imp 9191 77
all 9192
imp 9193 77
imp 9194 77
all 9195
imp 9196 77
imp 9197 77
all 9198
imp 9199 77
imp 1591 9200
imp 9201 1694
imp 9202 77
imp 9203 626
imp 9204 77
imp 9205 77
imp 131 9206
imp 9207 77
imp 9208 77
all 9209
imp 9210 77
imp 9211 77
all 9212
imp 9213 77
imp 153 9214
all 9215
imp 9216 77
imp 148 9217
imp 9218 77
imp 9219 77
imp 89 9220
imp 9221 77
imp 9222 77
all 9223
imp 9224 77
imp 9225 77
all 9226
imp 9227 77
imp 9228 626
imp 9229 77
imp 9230 77
imp 131 9231
imp 9232 77
imp 9233 77
all 9234
imp 9235 77
imp 9236 77
all 9237
imp 9238 77
imp 1587 9239
all 9240
imp 9241 77
imp 345 9242
imp 9243 77
imp 9244 77
imp 89 9245
imp 9246 77
imp 9247 77
all 9248
imp 9249 77
imp 9250 77
all 9251
imp 9252 77
imp 9253 1747
imp 9164 9254
all 9255
all 9256
all 9257
all 9258
all 9259
all 9260
mp 1757 3476 3476
spec 1756 163 9262
spec 9261 170 9263
spec 9075 409 9264
spec 8874 1760 9265
spec 8575 409 9266
spec 8320 409 9267
spec 8209 17 9268
spec 8156 1 9269
mp 5879 9270 3476
mp 5223 9271 3476
refl 17
law 9273
subst 8115 17 1 9272 9274
refl 1
law 9276
subst 8114 1 17 9275 9277
+ 90 5814
+ 1760 9279
+ 9280 154
= 9281 1
* 93 132
* 132 149
* 93 9284
+ 9285 5799
+ 9283 9286
+ 17 9287
= 1 8112
= 8112 1
+ 17 5799
+ 9283 9285
+ 9291 9292
+ 154 1760
+ 90 9294
* 110 149
* 149 170
* 110 9297
+ 9296 9298
+ 9295 9299
= 9300 1
+ 5799 9292
+ 17 9302
+ 9294 9299
+ 90 9304
= 9305 1759
= 9304 1
+ 9285 154
+ 9283 9308
+ 358 9309
+ 9298 1760
+ 9296 9311
+ 154 9312
= 9313 1
+ 358 9308
+ 9283 9315
+ 154 9311
+ 9296 9317
+ 9296 1
= 9318 9319
+ 9298 1
+ 154 9321
+ 9298 395
= 9322 9323
+ 1760 8
+ 5 6911
= 9325 9326
all 9327
spec 34 358 3476
spec 9328 9285 9329
spec 9324 154 9330
refl 9316
law 9332
subst 9320 9315 9286 9331 9333
+ 154 9319
+ 9296 395
= 9335 9336
spec 9328 9283 9329
spec 9337 9308 9338
subst 9314 9316 9287 9334 9339
+ 154 9292
+ 358 9341
+ 1760 9299
+ 154 9343
= 9344 395
= 9343 1
+ 154 9285
+ 9283 9347
+ 1760 9298
+ 9296 9349
= 9350 9319
= 6911 5822
spec 15 154 3476
spec 9352 9285 9353
refl 9348
law 9355
subst 9351 9347 9308 9354 9356
+ 1760 9319
+ 9296 6911
= 9358 9359
+ 132 8
+ 132 1
+ 5 9362
= 9361 9363
all 9364
spec 34 154 3476
spec 9365 9283 9366
spec 9360 9285 9367
subst 9346 9348 9309 9357 9368
refl 9342
law 9370
subst 9345 9341 9309 9369 9371
+ 9294 1
+ 154 6911
= 9373 9374
+ 1760 5
+ 9376 1
= 9377 9325
all 9378
spec 23 358 3476
spec 9379 154 9380
spec 9375 9292 9381
subst 9307 9342 9310 9372 9382
subst 9307 9310 9287 9340 9383
refl 9303
law 9385
subst 9306 9302 9287 9384 9386
+ 9295 1
+ 90 9373
= 9388 9389
+ 93 5
+ 9391 1
+ 93 8
= 9392 9393
all 9394
spec 23 17 3476
spec 9395 5799 9396
spec 9390 9292 9397
subst 9301 9303 9288 9387 9398
+ 9291 5796
+ 9295 5814
= 9401 9388
= 5814 1
+ 132 9284
* 9404 93
+ 149 9297
* 9406 110
= 9407 1
* 132 93
* 9284 93
+ 9409 9410
* 149 110
* 9297 110
+ 9412 9413
= 9414 1
+ 9283 9410
+ 9296 9413
= 9417 9319
= 9413 1
* 93 149
* 132 9420
* 110 170
* 149 9422
= 9423 1
* 9283 149
* 9296 1
* 149 1
* 110 9427
= 9426 9428
* 329 5
* 9430 1
* 329 44
= 9431 9432
all 9433
spec 71 93 3476
spec 9434 132 9435
spec 9429 149 9436
* 9409 149
* 9412 170
* 1 170
= 9439 9440
* 1 149
= 9427 9442
spec 51 132 3476
spec 9443 93 9444
refl 9438
law 9446
subst 9441 9409 9283 9445 9447
= 1 9439
* 9412 1
* 110 1
* 149 9451
= 9450 9452
* 170 5
* 9454 1
* 170 44
= 9455 9456
all 9457
spec 71 132 3476
spec 9458 93 9459
spec 9453 149 9460
subst 9449 9438 9421 9461 9447
subst 9424 9438 9425 9448 9462
subst 9424 9425 9285 9437 9463
* 149 93
* 132 9465
* 170 110
* 149 9467
= 9468 9427
* 170 1
= 9470 9440
spec 51 149 3476
spec 9471 93 9472
refl 9466
law 9474
subst 9469 9465 9420 9473 9475
* 9297 1
* 149 9470
= 9477 9478
spec 9458 149 9459
spec 9479 93 9480
subst 9419 9466 9421 9476 9481
subst 9419 9421 9285 9464 9482
refl 9416
law 9484
subst 9418 9410 9285 9483 9485
+ 1 9413
= 9414 9487
refl 9411
law 9489
subst 9488 9409 9283 9445 9490
subst 9415 9416 9292 9486 9491
* 9406 1
+ 9427 9477
= 9493 9494
+ 170 5
* 9496 1
+ 9470 44
= 9497 9498
all 9499
spec 65 132 3476
spec 9500 9284 9501
spec 9495 93 9502
subst 9408 9411 9292 9492 9503
* 1 110
= 5814 9505
= 5813 1
+ 39 149
* 9508 132
+ 39 170
* 9510 149
= 9511 1
* 39 132
* 149 132
+ 9513 9514
* 39 149
* 170 149
+ 9516 9517
= 9518 1
+ 132 9514
+ 149 9517
+ 149 1
= 9521 9522
spec 9471 132 9472
refl 9520
law 9525
subst 9523 9514 9284 9524 9526
+ 1 9517
= 9518 9528
spec 41 132 3476
refl 9515
law 9531
subst 9529 9513 132 9530 9532
subst 9519 9520 9404 9527 9533
* 9510 1
+ 40 9470
= 9535 9536
+ 39 5
* 9538 1
+ 40 44
= 9539 9540
all 9541
spec 65 39 3476
spec 9542 149 9543
spec 9537 132 9544
subst 9512 9515 9404 9534 9545
= 5813 9442
= 1262 1
+ 149 39
+ 170 1
+ 1 170
= 9550 9551
spec 15 149 3476
spec 9552 39 9553
+ 170 39
= 1 9555
= 9555 1
+ 149 0
s 9558
+ 170 0
s 9560
s 1
= 9561 9562
add0 149
law 9564
refl 9559
law 9566
subst 9563 9558 149 9565 9567
addS 149 0
law 9569
subst 9557 9559 409 9568 9570
refl 9549
law 9572
subst 9556 9549 409 9571 9573
subst 9548 9549 9508 9554 9574
refl 5795
law 9576
subst 9547 409 9508 9575 9577
subst 9507 9509 9404 9546 9578
refl 5796
law 9580
subst 9506 5795 9404 9579 9581
subst 9403 9405 9292 9504 9582
refl 9400
law 9584
subst 9402 5796 9292 9583 9585
= 8112 8108
= 8111 1
+ 17 358
+ 9589 154
+ 687 1
+ 90 395
= 9591 9592
spec 9395 358 9396
spec 9593 154 9594
= 8111 5822
+ 1 154
= 395 9597
spec 15 358 3476
spec 9598 17 9599
refl 5820
law 9601
subst 9596 5819 9589 9600 9602
subst 9588 9590 9291 9595 9603
refl 5821
law 9605
subst 9587 5820 9291 9604 9606
subst 9290 9400 9293 9586 9607
subst 9290 9293 9288 9399 9608
subst 9289 5821 9288 9609 9606
+ 17 9309
+ 9611 358
+ 90 9312
+ 9613 154
= 9614 1
+ 9309 358
+ 17 9616
+ 9312 154
+ 90 9618
= 9619 1759
= 9618 1
+ 9308 358
+ 9283 9622
+ 9311 154
+ 9296 9624
= 9625 9319
= 9624 1
+ 154 358
+ 9285 9628
+ 1760 154
+ 9298 9630
= 9631 9321
spec 9352 358 9353
refl 9629
law 9634
subst 9632 9628 5799 9633 9635
+ 9311 1
+ 9298 6911
= 9637 9638
* 170 163
* 329 9640
+ 9641 5
+ 9642 1
+ 9641 8
= 9643 9644
all 9645
spec 23 9285 3476
spec 9646 154 9647
spec 9639 358 9648
subst 9627 9629 9286 9636 9649
refl 9623
law 9651
subst 9626 9622 9286 9650 9652
+ 9312 1
+ 9296 9637
= 9654 9655
* 329 170
+ 9657 5
+ 9658 1
+ 9657 8
= 9659 9660
all 9661
spec 23 9283 3476
spec 9662 9308 9663
spec 9656 358 9664
subst 9621 9623 9287 9653 9665
refl 9617
law 9667
subst 9620 9616 9287 9666 9668
+ 9613 1
+ 90 9654
= 9670 9671
spec 9395 9309 9396
spec 9672 358 9673
subst 9615 9617 9288 9669 9674
= 9281 9597
+ 17 5796
+ 154 9677
= 9280 1
+ 17 9292
+ 154 9680
+ 90 9299
+ 1760 9682
= 9683 1
+ 17 9341
+ 90 9343
= 9686 1759
refl 9685
law 9688
subst 9687 9341 9309 9369 9689
+ 1760 1759
+ 90 6911
= 9691 9692
spec 9365 17 9366
spec 9693 9292 9694
subst 9684 9685 9611 9690 9695
= 9280 6911
= 9279 1759
refl 9677
law 9699
subst 9698 5796 9292 9583 9700
refl 9678
law 9702
subst 9697 9677 9680 9701 9703
subst 9679 9681 9611 9696 9704
+ 9678 358
refl 9706
law 9707
subst 9676 9678 9611 9705 9708
subst 9282 9612 9288 9675 9709
subst 9282 9288 5821 9610 9710
subst 8113 17 1 9278 9711
subst 5818 5821 5797 8107 9712
+ 6911 154
= 9714 5817
= 1 17
= 293 5109
imp 9717 77
all 9718
imp 9719 77
+ 5114 93
= 17 9721
imp 9722 77
all 9723
imp 9724 77
imp 9725 77
imp 9720 9726
imp 9727 77
imp 5126 4508
all 9729
imp 9730 77
imp 9728 9731
imp 9732 77
imp 9733 77
imp 89 9734
imp 9735 77
imp 9736 77
all 9737
imp 9738 77
imp 9739 77
all 9740
imp 9741 77
* 5 445
s 9743
+ 9744 1
= 9745 236
imp 9746 77
all 9747
imp 9748 77
+ 241 9743
= 93 9750
imp 9751 77
all 9752
imp 9753 77
imp 9754 77
imp 9749 9755
imp 9756 77
imp 230 9757
imp 440 9758
all 9759
all 9760
+ 920 1
= 9762 447
imp 9763 77
all 9764
imp 9765 77
+ 452 358
= 17 9767
imp 9768 77
all 9769
imp 9770 77
imp 9771 77
imp 9766 9772
imp 9773 77
imp 9774 77
imp 9761 9775
imp 9776 77
imp 9777 77
imp 210 9778
imp 9779 77
imp 9780 77
all 9781
imp 9782 77
imp 9783 77
all 9784
imp 9785 77
= 1759 781
imp 9787 77
all 9788
imp 9789 77
* 254 2166
s 9791
= 116 9792
imp 9793 77
all 9794
imp 9795 77
* 1 9792
+ 9797 17
= 256 9798
imp 9799 77
all 9800
imp 9801 77
imp 9802 77
imp 9796 9803
imp 9804 77
imp 9805 1887
imp 9806 77
imp 9807 77
all 9808
imp 9809 77
imp 9810 77
all 9811
imp 9812 77
imp 9813 626
imp 9814 77
imp 9815 77
imp 131 9816
imp 9817 77
imp 9818 77
all 9819
imp 9820 77
imp 9821 77
all 9822
imp 9823 77
imp 1351 9824
all 9825
imp 9826 77
imp 1347 9827
imp 9828 77
imp 9829 77
imp 89 9830
imp 9831 77
imp 9832 77
all 9833
imp 9834 77
imp 9835 77
all 9836
imp 9837 77
* 254 195
s 9839
= 116 9840
imp 9841 77
all 9842
imp 9843 77
* 1 9840
+ 9845 17
= 1394 9846
imp 9847 77
all 9848
imp 9849 77
imp 9850 77
imp 9844 9851
imp 9852 77
imp 9853 1887
imp 9854 77
imp 9855 77
all 9856
imp 9857 77
imp 9858 77
all 9859
imp 9860 77
imp 9861 626
imp 9862 77
imp 9863 77
imp 131 9864
imp 9865 77
imp 9866 77
all 9867
imp 9868 77
imp 9869 77
all 9870
imp 9871 77
imp 1351 9872
all 9873
imp 9874 77
imp 1932 9875
imp 9876 77
imp 9877 77
imp 89 9878
imp 9879 77
imp 9880 77
all 9881
imp 9882 77
imp 9883 77
all 9884
imp 9885 77
* 17 163
+ 1 9887
= 5 9888
imp 9886 9889
imp 9838 9890
imp 9790 9891
all 9892
all 9893
all 9894
= 1759 1801
imp 9896 77
all 9897
imp 9898 77
* 254 256
s 9900
= 116 9901
imp 9902 77
all 9903
imp 9904 77
* 1 9901
+ 9906 17
= 1404 9907
imp 9908 77
all 9909
imp 9910 77
imp 9911 77
imp 9905 9912
imp 9913 77
imp 9914 1887
imp 9915 77
imp 9916 77
all 9917
imp 9918 77
imp 9919 77
all 9920
imp 9921 77
imp 9922 626
imp 9923 77
imp 9924 77
imp 131 9925
imp 9926 77
imp 9927 77
all 9928
imp 9929 77
imp 9930 77
all 9931
imp 9932 77
imp 1351 9933
all 9934
imp 9935 77
imp 1347 9936
imp 9937 77
imp 9938 77
imp 89 9939
imp 9940 77
imp 9941 77
all 9942
imp 9943 77
imp 9944 77
all 9945
imp 9946 77
* 254 1394
s 9948
= 116 9949
imp 9950 77
all 9951
imp 9952 77
* 1 9949
+ 9954 17
= 2166 9955
imp 9956 77
all 9957
imp 9958 77
imp 9959 77
imp 9953 9960
imp 9961 77
imp 9962 1887
imp 9963 77
imp 9964 77
all 9965
imp 9966 77
imp 9967 77
all 9968
imp 9969 77
imp 9970 626
imp 9971 77
imp 9972 77
imp 131 9973
imp 9974 77
imp 9975 77
all 9976
imp 9977 77
imp 9978 77
all 9979
imp 9980 77
imp 1351 9981
all 9982
imp 9983 77
imp 1932 9984
imp 9985 77
imp 9986 77
imp 89 9987
imp 9988 77
imp 9989 77
all 9990
imp 9991 77
imp 9992 77
all 9993
imp 9994 77
* 17 444
+ 1 9996
= 5 9997
imp 9995 9998
imp 9947 9999
imp 9899 10000
all 10001
all 10002
all 10003
* 5 781
s 10005
+ 10006 1
= 10007 236
imp 10008 77
all 10009
imp 10010 77
+ 241 10005
= 93 10012
imp 10013 77
all 10014
imp 10015 77
imp 10016 77
imp 10011 10017
imp 10018 77
imp 230 10019
imp 777 10020
all 10021
all 10022
= 5880 783
imp 10024 77
all 10025
imp 10026 77
+ 788 154
= 17 10028
imp 10029 77
all 10030
imp 10031 77
imp 10032 77
imp 10027 10033
imp 10034 77
imp 10035 77
imp 10023 10036
imp 10037 77
imp 10038 77
imp 210 10039
imp 10040 77
imp 10041 77
all 10042
imp 10043 77
imp 10044 77
all 10045
imp 10046 77
= 255 6104
imp 10048 77
all 10049
imp 10050 77
+ 6109 110
= 17 10052
imp 10053 77
all 10054
imp 10055 77
imp 10056 77
imp 10051 10057
imp 10058 77
imp 5245 4661
all 10060
imp 10061 77
imp 5241 10062
imp 10063 77
imp 10064 77
imp 89 10065
imp 10066 77
imp 10067 77
all 10068
imp 10069 77
imp 10070 77
all 10071
imp 10072 77
imp 10073 626
imp 10074 77
imp 10075 77
imp 131 10076
imp 10077 77
imp 10078 77
all 10079
imp 10080 77
imp 10081 77
all 10082
imp 10083 77
imp 6121 10084
all 10085
imp 10086 77
imp 10059 10087
imp 10088 77
imp 10089 77
imp 89 10090
imp 10091 77
imp 10092 77
all 10093
imp 10094 77
imp 10095 77
all 10096
imp 10097 77
= 17 8108
imp 8153 10099
imp 10098 10100
imp 10047 10101
imp 10004 10102
= 1759 1171
imp 10104 77
all 10105
imp 10106 77
* 254 1404
s 10108
= 116 10109
imp 10110 77
all 10111
imp 10112 77
* 1 10109
+ 10114 17
= 211 10115
imp 10116 77
all 10117
imp 10118 77
imp 10119 77
imp 10113 10120
imp 10121 77
imp 10122 1887
imp 10123 77
imp 10124 77
all 10125
imp 10126 77
imp 10127 77
all 10128
imp 10129 77
imp 10130 626
imp 10131 77
imp 10132 77
imp 131 10133
imp 10134 77
imp 10135 77
all 10136
imp 10137 77
imp 10138 77
all 10139
imp 10140 77
imp 1351 10141
all 10142
imp 10143 77
imp 1347 10144
imp 10145 77
imp 10146 77
imp 89 10147
imp 10148 77
imp 10149 77
all 10150
imp 10151 77
imp 10152 77
all 10153
imp 10154 77
imp 1932 9827
imp 10156 77
imp 10157 77
imp 89 10158
imp 10159 77
imp 10160 77
all 10161
imp 10162 77
imp 10163 77
all 10164
imp 10165 77
* 17 158
+ 1 10167
= 5 10168
imp 10166 10169
imp 10155 10170
imp 10107 10171
all 10172
all 10173
all 10174
* 5 1801
s 10176
+ 10177 1
= 10178 236
imp 10179 77
all 10180
imp 10181 77
+ 241 10176
= 93 10183
imp 10184 77
all 10185
imp 10186 77
imp 10187 77
imp 10182 10188
imp 10189 77
imp 230 10190
imp 1797 10191
all 10192
all 10193
= 6277 1803
imp 10195 77
all 10196
imp 10197 77
+ 1808 1760
= 17 10199
imp 10200 77
all 10201
imp 10202 77
imp 10203 77
imp 10198 10204
imp 10205 77
imp 10206 77
imp 10194 10207
imp 10208 77
imp 10209 77
imp 210 10210
imp 10211 77
imp 10212 77
all 10213
imp 10214 77
imp 10215 77
all 10216
imp 10217 77
imp 5357 4807
imp 10219 77
imp 10220 77
imp 772 10221
imp 10222 77
imp 10223 77
imp 4789 10224
imp 10225 77
imp 10226 77
imp 4723 10227
imp 10228 77
imp 10229 77
all 10230
imp 10231 77
imp 10232 77
all 10233
imp 10234 77
imp 10235 77
all 10236
imp 10237 77
imp 10238 77
all 10239
imp 10240 77
imp 10241 77
all 10242
imp 10243 77
imp 4708 10244
imp 10245 4837
imp 10246 77
imp 10247 626
imp 10248 77
imp 10249 77
imp 131 10250
imp 10251 77
imp 10252 77
all 10253
imp 10254 77
imp 10255 77
all 10256
imp 10257 77
imp 6769 10258
all 10259
imp 10260 77
imp 6765 10261
imp 10262 77
imp 10263 77
imp 89 10264
imp 10265 77
imp 10266 77
all 10267
imp 10268 77
imp 10269 77
all 10270
imp 10271 77
imp 10272 626
imp 10273 77
imp 10274 77
imp 131 10275
imp 10276 77
imp 10277 77
all 10278
imp 10279 77
imp 10280 77
all 10281
imp 10282 77
imp 2404 10283
all 10284
imp 10285 77
imp 6672 10286
imp 10287 77
imp 10288 77
imp 89 10289
imp 10290 77
imp 10291 77
all 10292
imp 10293 77
imp 10294 77
all 10295
imp 10296 77
* 550 170
* 10298 329
+ 1 10299
= 5 10300
imp 8206 10301
imp 10297 10302
imp 10218 10303
imp 10175 10304
all 10305
= 1759 2641
imp 10307 77
all 10308
imp 10309 77
* 254 211
s 10311
= 116 10312
imp 10313 77
all 10314
imp 10315 77
* 1 10312
+ 10317 17
= 1396 10318
imp 10319 77
all 10320
imp 10321 77
imp 10322 77
imp 10316 10323
imp 10324 77
imp 10325 1887
imp 10326 77
imp 10327 77
all 10328
imp 10329 77
imp 10330 77
all 10331
imp 10332 77
imp 10333 626
imp 10334 77
imp 10335 77
imp 131 10336
imp 10337 77
imp 10338 77
all 10339
imp 10340 77
imp 10341 77
all 10342
imp 10343 77
imp 1351 10344
all 10345
imp 10346 77
imp 1347 10347
imp 10348 77
imp 10349 77
imp 89 10350
imp 10351 77
imp 10352 77
all 10353
imp 10354 77
imp 10355 77
all 10356
imp 10357 77
imp 1932 9936
imp 10359 77
imp 10360 77
imp 89 10361
imp 10362 77
imp 10363 77
all 10364
imp 10365 77
imp 10366 77
all 10367
imp 10368 77
* 17 193
+ 1 10370
= 5 10371
imp 10369 10372
imp 10358 10373
imp 10310 10374
all 10375
all 10376
all 10377
= 116 172
imp 10379 77
all 10380
imp 10381 77
imp 10382 1187
all 10383
all 10384
* 1171 5
s 10386
= 255 10387
imp 10388 77
all 10389
imp 10390 77
* 1 10387
+ 10392 110
= 17 10393
imp 10394 77
all 10395
imp 10396 77
imp 10397 77
imp 10391 10398
imp 10399 77
imp 10400 77
imp 10385 10401
imp 10402 77
imp 10403 77
imp 210 10404
imp 10405 77
imp 10406 77
all 10407
imp 10408 77
imp 10409 77
all 10410
imp 10411 77
imp 8237 4912
imp 10413 77
imp 10414 77
imp 772 10415
imp 10416 77
imp 10417 77
imp 5524 10418
imp 10419 77
imp 10420 77
imp 5459 10421
imp 10422 77
imp 10423 77
all 10424
imp 10425 77
imp 10426 77
all 10427
imp 10428 77
imp 10429 77
all 10430
imp 10431 77
imp 10432 77
all 10433
imp 10434 77
imp 10435 77
all 10436
imp 10437 77
imp 5444 10438
imp 10439 5554
imp 10440 77
imp 10441 626
imp 10442 77
imp 10443 77
imp 131 10444
imp 10445 77
imp 10446 77
all 10447
imp 10448 77
imp 10449 77
all 10450
imp 10451 77
imp 7155 10452
all 10453
imp 10454 77
imp 7151 10455
imp 10456 77
imp 10457 77
imp 89 10458
imp 10459 77
imp 10460 77
all 10461
imp 10462 77
imp 10463 77
all 10464
imp 10465 77
imp 10466 626
imp 10467 77
imp 10468 77
imp 131 10469
imp 10470 77
imp 10471 77
all 10472
imp 10473 77
imp 10474 77
all 10475
imp 10476 77
imp 2645 10477
all 10478
imp 10479 77
imp 7058 10480
imp 10481 77
imp 10482 77
imp 89 10483
imp 10484 77
imp 10485 77
all 10486
imp 10487 77
imp 10488 77
all 10489
imp 10490 77
imp 7155 8277
all 10492
imp 10493 77
imp 7151 10494
imp 10495 77
imp 10496 77
imp 89 10497
imp 10498 77
imp 10499 77
all 10500
imp 10501 77
imp 10502 77
all 10503
imp 10504 77
imp 10505 626
imp 10506 77
imp 10507 77
imp 131 10508
imp 10509 77
imp 10510 77
all 10511
imp 10512 77
imp 10513 77
all 10514
imp 10515 77
imp 2645 10516
all 10517
imp 10518 77
imp 2640 10519
imp 10520 77
imp 10521 77
imp 89 10522
imp 10523 77
imp 10524 77
all 10525
imp 10526 77
imp 10527 77
all 10528
imp 10529 77
* 445 163
* 10531 17
+ 1 10532
= 5 10533
imp 10530 10534
imp 10491 10535
imp 10412 10536
imp 10378 10537
all 10538
all 10539
= 1759 294
imp 10541 77
all 10542
imp 10543 77
* 254 1396
s 10545
= 116 10546
imp 10547 77
all 10548
imp 10549 77
* 1 10546
+ 10551 17
= 2442 10552
imp 10553 77
all 10554
imp 10555 77
imp 10556 77
imp 10550 10557
imp 10558 77
imp 10559 1887
imp 10560 77
imp 10561 77
all 10562
imp 10563 77
imp 10564 77
all 10565
imp 10566 77
imp 10567 626
imp 10568 77
imp 10569 77
imp 131 10570
imp 10571 77
imp 10572 77
all 10573
imp 10574 77
imp 10575 77
all 10576
imp 10577 77
imp 1351 10578
all 10579
imp 10580 77
imp 1347 10581
imp 10582 77
imp 10583 77
imp 89 10584
imp 10585 77
imp 10586 77
all 10587
imp 10588 77
imp 10589 77
all 10590
imp 10591 77
imp 1932 10144
imp 10593 77
imp 10594 77
imp 89 10595
imp 10596 77
imp 10597 77
all 10598
imp 10599 77
imp 10600 77
all 10601
imp 10602 77
imp 10603 1983
imp 10592 10604
imp 10544 10605
all 10606
all 10607
all 10608
= 116 165
imp 10610 77
all 10611
imp 10612 77
* 5 2641
s 10614
+ 10615 1
= 10616 236
imp 10617 77
all 10618
imp 10619 77
+ 241 10614
= 93 10621
imp 10622 77
all 10623
imp 10624 77
imp 10625 77
imp 10620 10626
imp 10627 77
imp 230 10628
imp 10613 10629
all 10630
all 10631
* 2641 5
s 10633
= 255 10634
imp 10635 77
all 10636
imp 10637 77
* 1 10634
+ 10639 110
= 17 10640
imp 10641 77
all 10642
imp 10643 77
imp 10644 77
imp 10638 10645
imp 10646 77
imp 10647 77
imp 10632 10648
imp 10649 77
imp 10650 77
imp 210 10651
imp 10652 77
imp 10653 77
all 10654
imp 10655 77
imp 10656 77
all 10657
imp 10658 77
imp 8488 8989
imp 10660 77
imp 10661 77
imp 772 10662
imp 10663 77
imp 10664 77
imp 8474 10665
imp 10666 77
imp 10667 77
imp 8447 10668
imp 10669 77
imp 10670 77
all 10671
imp 10672 77
imp 10673 77
all 10674
imp 10675 77
imp 10676 77
all 10677
imp 10678 77
imp 10679 77
all 10680
imp 10681 77
imp 10682 77
all 10683
imp 10684 77
imp 8433 10685
imp 10686 8518
imp 10687 77
imp 10688 626
imp 10689 77
imp 10690 77
imp 131 10691
imp 10692 77
imp 10693 77
all 10694
imp 10695 77
imp 10696 77
all 10697
imp 10698 77
imp 7506 10699
all 10700
imp 10701 77
imp 7502 10702
imp 10703 77
imp 10704 77
imp 89 10705
imp 10706 77
imp 10707 77
all 10708
imp 10709 77
imp 10710 77
all 10711
imp 10712 77
imp 10713 626
imp 10714 77
imp 10715 77
imp 131 10716
imp 10717 77
imp 10718 77
all 10719
imp 10720 77
imp 10721 77
all 10722
imp 10723 77
imp 3628 10724
all 10725
imp 10726 77
imp 7442 10727
imp 10728 77
imp 10729 77
imp 89 10730
imp 10731 77
imp 10732 77
all 10733
imp 10734 77
imp 10735 77
all 10736
imp 10737 77
imp 7506 8531
all 10739
imp 10740 77
imp 7502 10741
imp 10742 77
imp 10743 77
imp 89 10744
imp 10745 77
imp 10746 77
all 10747
imp 10748 77
imp 10749 77
all 10750
imp 10751 77
imp 10752 626
imp 10753 77
imp 10754 77
imp 131 10755
imp 10756 77
imp 10757 77
all 10758
imp 10759 77
imp 10760 77
all 10761
imp 10762 77
imp 3628 10763
all 10764
imp 10765 77
imp 3624 10766
imp 10767 77
imp 10768 77
imp 89 10769
imp 10770 77
imp 10771 77
all 10772
imp 10773 77
imp 10774 77
all 10775
imp 10776 77
* 781 90
* 10778 17
+ 1 10779
= 5 10780
imp 10777 10781
imp 10738 10782
imp 10659 10783
imp 10609 10784
all 10785
all 10786
all 10787
= 1759 185
imp 10789 77
all 10790
imp 10791 77
* 254 2442
s 10793
= 116 10794
imp 10795 77
all 10796
imp 10797 77
* 1 10794
+ 10799 17
= 2684 10800
imp 10801 77
all 10802
imp 10803 77
imp 10804 77
imp 10798 10805
imp 10806 77
imp 10807 1887
imp 10808 77
imp 10809 77
all 10810
imp 10811 77
imp 10812 77
all 10813
imp 10814 77
imp 10815 626
imp 10816 77
imp 10817 77
imp 131 10818
imp 10819 77
imp 10820 77
all 10821
imp 10822 77
imp 10823 77
all 10824
imp 10825 77
imp 1351 10826
all 10827
imp 10828 77
imp 1347 10829
imp 10830 77
imp 10831 77
imp 89 10832
imp 10833 77
imp 10834 77
all 10835
imp 10836 77
imp 10837 77
all 10838
imp 10839 77
imp 1932 10347
imp 10841 77
imp 10842 77
imp 89 10843
imp 10844 77
imp 10845 77
all 10846
imp 10847 77
imp 10848 77
all 10849
imp 10850 77
imp 10851 1983
imp 10840 10852
imp 10792 10853
all 10854
all 10855
all 10856
imp 289 2009
all 10858
all 10859
= 255 296
imp 10861 77
all 10862
imp 10863 77
+ 301 110
= 17 10865
imp 10866 77
all 10867
imp 10868 77
imp 10869 77
imp 10864 10870
imp 10871 77
imp 10872 77
imp 10860 10873
imp 10874 77
imp 10875 77
imp 210 10876
imp 10877 77
imp 10878 77
all 10879
imp 10880 77
imp 10881 77
all 10882
imp 10883 77
= 293 4346
imp 10885 77
all 10886
imp 10887 77
+ 4351 93
= 17 10889
imp 10890 77
all 10891
imp 10892 77
imp 10893 77
imp 10888 10894
imp 10895 77
* 2425 5
s 10897
= 92 10898
imp 10899 77
all 10900
imp 10901 77
* 1 10898
+ 10903 90
= 17 10904
imp 10905 77
all 10906
imp 10907 77
imp 10908 77
imp 10902 10909
imp 10910 77
= 7 2650
imp 10912 77
all 10913
imp 10914 77
* 809 3114
s 10916
= 7 10917
imp 10918 77
all 10919
imp 10920 77
* 1 10917
+ 10922 5
= 3851 10923
imp 10924 77
all 10925
imp 10926 77
imp 10927 77
imp 10921 10928
imp 10929 77
imp 10930 571
imp 10931 77
imp 10932 77
imp 1646 10933
imp 10934 77
imp 10935 77
imp 772 10936
imp 10937 77
imp 10938 77
imp 8786 10939
imp 10940 77
imp 10941 77
imp 8759 10942
imp 10943 77
imp 10944 77
all 10945
imp 10946 77
imp 10947 77
all 10948
imp 10949 77
imp 10950 77
all 10951
imp 10952 77
imp 10953 77
all 10954
imp 10955 77
imp 10956 77
all 10957
imp 10958 77
imp 8745 10959
imp 10960 8816
imp 10961 77
imp 10962 626
imp 10963 77
imp 10964 77
imp 131 10965
imp 10966 77
imp 10967 77
all 10968
imp 10969 77
imp 10970 77
all 10971
imp 10972 77
imp 10915 10973
all 10974
imp 10975 77
imp 10911 10976
imp 10977 77
imp 10978 77
imp 89 10979
imp 10980 77
imp 10981 77
all 10982
imp 10983 77
imp 10984 77
all 10985
imp 10986 77
imp 10987 626
imp 10988 77
imp 10989 77
imp 131 10990
imp 10991 77
imp 10992 77
all 10993
imp 10994 77
imp 10995 77
all 10996
imp 10997 77
imp 4363 10998
all 10999
imp 11000 77
imp 10896 11001
imp 11002 77
imp 11003 77
imp 89 11004
imp 11005 77
imp 11006 77
all 11007
imp 11008 77
imp 11009 77
all 11010
imp 11011 77
imp 10915 8829
all 11013
imp 11014 77
imp 10911 11015
imp 11016 77
imp 11017 77
imp 89 11018
imp 11019 77
imp 11020 77
all 11021
imp 11022 77
imp 11023 77
all 11024
imp 11025 77
imp 11026 626
imp 11027 77
imp 11028 77
imp 131 11029
imp 11030 77
imp 11031 77
all 11032
imp 11033 77
imp 11034 77
all 11035
imp 11036 77
imp 4363 11037
all 11038
imp 11039 77
imp 4359 11040
imp 11041 77
imp 11042 77
imp 89 11043
imp 11044 77
imp 11045 77
all 11046
imp 11047 77
imp 11048 77
all 11049
imp 11050 77
* 1801 90
* 11052 17
+ 1 11053
= 5 11054
imp 11051 11055
imp 11012 11056
imp 10884 11057
imp 10857 11058
all 11059
all 11060
all 11061
all 11062
* 254 2684
s 11064
= 116 11065
imp 11066 77
all 11067
imp 11068 77
* 1 11065
+ 11070 17
= 2433 11071
imp 11072 77
all 11073
imp 11074 77
imp 11075 77
imp 11069 11076
imp 11077 77
imp 11078 1887
imp 11079 77
imp 11080 77
all 11081
imp 11082 77
imp 11083 77
all 11084
imp 11085 77
imp 11086 626
imp 11087 77
imp 11088 77
imp 131 11089
imp 11090 77
imp 11091 77
all 11092
imp 11093 77
imp 11094 77
all 11095
imp 11096 77
imp 1351 11097
all 11098
imp 11099 77
imp 1347 11100
imp 11101 77
imp 11102 77
imp 89 11103
imp 11104 77
imp 11105 77
all 11106
imp 11107 77
imp 11108 77
all 11109
imp 11110 77
imp 1932 10581
imp 11112 77
imp 11113 77
imp 89 11114
imp 11115 77
imp 11116 77
all 11117
imp 11118 77
imp 11119 77
all 11120
imp 11121 77
imp 11122 1983
imp 11111 11123
imp 1765 11124
all 11125
all 11126
all 11127
* 809 3851
s 11129
= 7 11130
imp 11131 77
all 11132
imp 11133 77
* 1 11130
+ 11135 5
= 4732 11136
imp 11137 77
all 11138
imp 11139 77
imp 11140 77
imp 11134 11141
imp 11142 77
imp 11143 571
imp 11144 77
imp 11145 77
imp 1646 11146
imp 11147 77
imp 11148 77
imp 772 11149
imp 11150 77
imp 11151 77
imp 2159 11152
imp 11153 77
imp 11154 77
imp 2093 11155
imp 11156 77
imp 11157 77
all 11158
imp 11159 77
imp 11160 77
all 11161
imp 11162 77
imp 11163 77
all 11164
imp 11165 77
imp 11166 77
all 11167
imp 11168 77
imp 11169 77
all 11170
imp 11171 77
imp 2083 11172
imp 11173 2208
imp 11174 77
imp 11175 626
imp 11176 77
imp 11177 77
imp 131 11178
imp 11179 77
imp 11180 77
all 11181
imp 11182 77
imp 11183 77
all 11184
imp 11185 77
imp 2079 11186
all 11187
imp 11188 77
imp 2075 11189
imp 11190 77
imp 11191 77
imp 89 11192
imp 11193 77
imp 11194 77
all 11195
imp 11196 77
imp 11197 77
all 11198
imp 11199 77
imp 11200 626
imp 11201 77
imp 11202 77
imp 131 11203
imp 11204 77
imp 11205 77
all 11206
imp 11207 77
imp 11208 77
all 11209
imp 11210 77
imp 2059 11211
all 11212
imp 11213 77
imp 2055 11214
imp 11215 77
imp 11216 77
imp 89 11217
imp 11218 77
imp 11219 77
all 11220
imp 11221 77
imp 11222 77
all 11223
imp 11224 77
imp 2159 8995
imp 11226 77
imp 11227 77
imp 2093 11228
imp 11229 77
imp 11230 77
all 11231
imp 11232 77
imp 11233 77
all 11234
imp 11235 77
imp 11236 77
all 11237
imp 11238 77
imp 11239 77
all 11240
imp 11241 77
imp 11242 77
all 11243
imp 11244 77
imp 2083 11245
imp 11246 2208
imp 11247 77
imp 11248 626
imp 11249 77
imp 11250 77
imp 131 11251
imp 11252 77
imp 11253 77
all 11254
imp 11255 77
imp 11256 77
all 11257
imp 11258 77
imp 2079 11259
all 11260
imp 11261 77
imp 2075 11262
imp 11263 77
imp 11264 77
imp 89 11265
imp 11266 77
imp 11267 77
all 11268
imp 11269 77
imp 11270 77
all 11271
imp 11272 77
imp 11273 626
imp 11274 77
imp 11275 77
imp 131 11276
imp 11277 77
imp 11278 77
all 11279
imp 11280 77
imp 11281 77
all 11282
imp 11283 77
imp 2059 11284
all 11285
imp 11286 77
imp 2272 11287
imp 11288 77
imp 11289 77
imp 89 11290
imp 11291 77
imp 11292 77
all 11293
imp 11294 77
imp 11295 77
all 11296
imp 11297 77
imp 11298 2349
imp 11225 11299
imp 2039 11300
imp 11128 11301
all 11302
all 11303
all 11304
all 11305
all 11306
* 254 2433
s 11308
= 116 11309
imp 11310 77
all 11311
imp 11312 77
* 1 11309
+ 11314 17
= 2675 11315
imp 11316 77
all 11317
imp 11318 77
imp 11319 77
imp 11313 11320
imp 11321 77
imp 11322 1887
imp 11323 77
imp 11324 77
all 11325
imp 11326 77
imp 11327 77
all 11328
imp 11329 77
imp 11330 626
imp 11331 77
imp 11332 77
imp 131 11333
imp 11334 77
imp 11335 77
all 11336
imp 11337 77
imp 11338 77
all 11339
imp 11340 77
imp 1351 11341
all 11342
imp 11343 77
imp 1347 11344
imp 11345 77
imp 11346 77
imp 89 11347
imp 11348 77
imp 11349 77
all 11350
imp 11351 77
imp 11352 77
all 11353
imp 11354 77
= 2684 1940
imp 11356 77
all 11357
imp 11358 77
imp 11359 77
imp 1938 11360
imp 11361 77
imp 11362 1887
imp 11363 77
imp 11364 77
all 11365
imp 11366 77
imp 11367 77
all 11368
imp 11369 77
imp 11370 626
imp 11371 77
imp 11372 77
imp 131 11373
imp 11374 77
imp 11375 77
all 11376
imp 11377 77
imp 11378 77
all 11379
imp 11380 77
imp 1351 11381
all 11382
imp 11383 77
imp 1932 11384
imp 11385 77
imp 11386 77
imp 89 11387
imp 11388 77
imp 11389 77
all 11390
imp 11391 77
imp 11392 77
all 11393
imp 11394 77
imp 11395 1983
imp 11355 11396
imp 1765 11397
all 11398
all 11399
all 11400
* 809 4732
s 11402
= 7 11403
imp 11404 77
all 11405
imp 11406 77
* 1 11403
+ 11408 5
= 5467 11409
imp 11410 77
all 11411
imp 11412 77
imp 11413 77
imp 11407 11414
imp 11415 77
imp 11416 571
imp 11417 77
imp 11418 77
imp 1646 11419
imp 11420 77
imp 11421 77
imp 772 11422
imp 11423 77
imp 11424 77
imp 2159 11425
imp 11426 77
imp 11427 77
imp 2093 11428
imp 11429 77
imp 11430 77
all 11431
imp 11432 77
imp 11433 77
all 11434
imp 11435 77
imp 11436 77
all 11437
imp 11438 77
imp 11439 77
all 11440
imp 11441 77
imp 11442 77
all 11443
imp 11444 77
imp 2083 11445
imp 11446 2208
imp 11447 77
imp 11448 626
imp 11449 77
imp 11450 77
imp 131 11451
imp 11452 77
imp 11453 77
all 11454
imp 11455 77
imp 11456 77
all 11457
imp 11458 77
imp 2079 11459
all 11460
imp 11461 77
imp 2075 11462
imp 11463 77
imp 11464 77
imp 89 11465
imp 11466 77
imp 11467 77
all 11468
imp 11469 77
imp 11470 77
all 11471
imp 11472 77
imp 11473 626
imp 11474 77
imp 11475 77
imp 131 11476
imp 11477 77
imp 11478 77
all 11479
imp 11480 77
imp 11481 77
all 11482
imp 11483 77
imp 2059 11484
all 11485
imp 11486 77
imp 2055 11487
imp 11488 77
imp 11489 77
imp 89 11490
imp 11491 77
imp 11492 77
all 11493
imp 11494 77
imp 11495 77
all 11496
imp 11497 77
imp 2159 9180
imp 11499 77
imp 11500 77
imp 2093 11501
imp 11502 77
imp 11503 77
all 11504
imp 11505 77
imp 11506 77
all 11507
imp 11508 77
imp 11509 77
all 11510
imp 11511 77
imp 11512 77
all 11513
imp 11514 77
imp 11515 77
all 11516
imp 11517 77
imp 2083 11518
imp 11519 2208
imp 11520 77
imp 11521 626
imp 11522 77
imp 11523 77
imp 131 11524
imp 11525 77
imp 11526 77
all 11527
imp 11528 77
imp 11529 77
all 11530
imp 11531 77
imp 2079 11532
all 11533
imp 11534 77
imp 2075 11535
imp 11536 77
imp 11537 77
imp 89 11538
imp 11539 77
imp 11540 77
all 11541
imp 11542 77
imp 11543 77
all 11544
imp 11545 77
imp 11546 626
imp 11547 77
imp 11548 77
imp 131 11549
imp 11550 77
imp 11551 77
all 11552
imp 11553 77
imp 11554 77
all 11555
imp 11556 77
imp 2059 11557
all 11558
imp 11559 77
imp 2272 11560
imp 11561 77
imp 11562 77
imp 89 11563
imp 11564 77
imp 11565 77
all 11566
imp 11567 77
imp 11568 77
all 11569
imp 11570 77
imp 11571 2349
imp 11498 11572
imp 2039 11573
imp 11401 11574
all 11575
all 11576
all 11577
all 11578
all 11579
all 11580
* 254 2675
s 11582
= 116 11583
imp 11584 77
all 11585
imp 11586 77
* 1 11583
+ 11588 17
= 2895 11589
imp 11590 77
all 11591
imp 11592 77
imp 11593 77
imp 11587 11594
imp 11595 77
imp 11596 1887
imp 11597 77
imp 11598 77
all 11599
imp 11600 77
imp 11601 77
all 11602
imp 11603 77
imp 11604 626
imp 11605 77
imp 11606 77
imp 131 11607
imp 11608 77
imp 11609 77
all 11610
imp 11611 77
imp 11612 77
all 11613
imp 11614 77
imp 1351 11615
all 11616
imp 11617 77
imp 1347 11618
imp 11619 77
imp 11620 77
imp 89 11621
imp 11622 77
imp 11623 77
all 11624
imp 11625 77
imp 11626 77
all 11627
imp 11628 77
imp 11629 1984
imp 1765 11630
all 11631
all 11632
all 11633
* 809 5467
s 11635
= 7 11636
imp 11637 77
all 11638
imp 11639 77
* 1 11636
+ 11641 5
= 7533 11642
imp 11643 77
all 11644
imp 11645 77
imp 11646 77
imp 11640 11647
imp 11648 77
imp 11649 571
imp 11650 77
imp 11651 77
imp 1646 11652
imp 11653 77
imp 11654 77
imp 772 11655
imp 11656 77
imp 11657 77
imp 2159 11658
imp 11659 77
imp 11660 77
imp 2093 11661
imp 11662 77
imp 11663 77
all 11664
imp 11665 77
imp 11666 77
all 11667
imp 11668 77
imp 11669 77
all 11670
imp 11671 77
imp 11672 77
all 11673
imp 11674 77
imp 11675 77
all 11676
imp 11677 77
imp 2083 11678
imp 11679 2208
imp 11680 77
imp 11681 626
imp 11682 77
imp 11683 77
imp 131 11684
imp 11685 77
imp 11686 77
all 11687
imp 11688 77
imp 11689 77
all 11690
imp 11691 77
imp 2079 11692
all 11693
imp 11694 77
imp 2075 11695
imp 11696 77
imp 11697 77
imp 89 11698
imp 11699 77
imp 11700 77
all 11701
imp 11702 77
imp 11703 77
all 11704
imp 11705 77
imp 11706 626
imp 11707 77
imp 11708 77
imp 131 11709
imp 11710 77
imp 11711 77
all 11712
imp 11713 77
imp 11714 77
all 11715
imp 11716 77
imp 2059 11717
all 11718
imp 11719 77
imp 2055 11720
imp 11721 77
imp 11722 77
imp 89 11723
imp 11724 77
imp 11725 77
all 11726
imp 11727 77
imp 11728 77
all 11729
imp 11730 77
imp 11731 2350
imp 2039 11732
imp 11634 11733
all 11734
all 11735
all 11736
all 11737
all 11738
all 11739
all 11740
= 3114 1773
imp 11742 77
all 11743
imp 11744 77
imp 11745 77
imp 1771 11746
imp 11747 77
imp 11748 1887
imp 11749 77
imp 11750 77
all 11751
imp 11752 77
imp 11753 77
all 11754
imp 11755 77
imp 11756 626
imp 11757 77
imp 11758 77
imp 131 11759
imp 11760 77
imp 11761 77
all 11762
imp 11763 77
imp 11764 77
all 11765
imp 11766 77
imp 1351 11767
all 11768
imp 11769 77
imp 1347 11770
imp 11771 77
imp 11772 77
imp 89 11773
imp 11774 77
imp 11775 77
all 11776
imp 11777 77
imp 11778 77
all 11779
imp 11780 77
imp 11781 1984
imp 1765 11782
all 11783
all 11784
all 11785
= 8602 2168
imp 11787 77
all 11788
imp 11789 77
imp 11790 77
imp 2165 11791
imp 11792 77
imp 11793 571
imp 11794 77
imp 11795 77
imp 1646 11796
imp 11797 77
imp 11798 77
imp 772 11799
imp 11800 77
imp 11801 77
imp 2159 11802
imp 11803 77
imp 11804 77
imp 2093 11805
imp 11806 77
imp 11807 77
all 11808
imp 11809 77
imp 11810 77
all 11811
imp 11812 77
imp 11813 77
all 11814
imp 11815 77
imp 11816 77
all 11817
imp 11818 77
imp 11819 77
all 11820
imp 11821 77
imp 2083 11822
imp 11823 2208
imp 11824 77
imp 11825 626
imp 11826 77
imp 11827 77
imp 131 11828
imp 11829 77
imp 11830 77
all 11831
imp 11832 77
imp 11833 77
all 11834
imp 11835 77
imp 2079 11836
all 11837
imp 11838 77
imp 2075 11839
imp 11840 77
imp 11841 77
imp 89 11842
imp 11843 77
imp 11844 77
all 11845
imp 11846 77
imp 11847 77
all 11848
imp 11849 77
imp 11850 626
imp 11851 77
imp 11852 77
imp 131 11853
imp 11854 77
imp 11855 77
all 11856
imp 11857 77
imp 11858 77
all 11859
imp 11860 77
imp 2059 11861
all 11862
imp 11863 77
imp 2055 11864
imp 11865 77
imp 11866 77
imp 89 11867
imp 11868 77
imp 11869 77
all 11870
imp 11871 77
imp 11872 77
all 11873
imp 11874 77
imp 11875 2350
imp 2039 11876
imp 11786 11877
all 11878
all 11879
all 11880
all 11881
all 11882
all 11883
all 11884
all 11885
mp 2363 3476 3476
spec 2362 158 11887
spec 11886 444 11888
spec 11741 163 11889
spec 11581 170 11890
spec 11307 149 11891
spec 11063 1760 11892
spec 10788 132 11893
spec 10540 93 11894
spec 10306 5 11895
spec 10103 1 11896
mp 9895 11897 3476
mp 9786 11898 3476
mp 9742 11899 3476
mp 5223 11900 3476
refl 5
law 11902
subst 9716 5 5810 11901 11903
refl 5812
law 11905
subst 9715 5810 5 11904 11906
subst 5809 5812 5797 9713 11907
= 9714 5808
= 1 93
= 8116 5109
imp 11911 77
all 11912
imp 11913 77
+ 5114 329
= 17 11915
imp 11916 77
all 11917
imp 11918 77
imp 11919 77
imp 11914 11920
imp 11921 77
imp 3740 3189
imp 11923 77
imp 11924 77
imp 502 11925
imp 11926 77
imp 11927 77
imp 3171 11928
imp 11929 77
imp 11930 77
imp 3106 11931
imp 11932 77
imp 11933 77
all 11934
imp 11935 77
imp 11936 77
all 11937
imp 11938 77
imp 11939 77
all 11940
imp 11941 77
imp 11942 77
all 11943
imp 11944 77
imp 11945 77
all 11946
imp 11947 77
imp 3091 11948
imp 11949 3219
imp 11950 77
imp 11951 626
imp 11952 77
imp 11953 77
imp 131 11954
imp 11955 77
imp 11956 77
all 11957
imp 11958 77
imp 11959 77
all 11960
imp 11961 77
imp 4363 11962
all 11963
imp 11964 77
imp 4359 11965
imp 11966 77
imp 11967 77
imp 89 11968
imp 11969 77
imp 11970 77
all 11971
imp 11972 77
imp 11973 77
all 11974
imp 11975 77
imp 11976 626
imp 11977 77
imp 11978 77
imp 131 11979
imp 11980 77
imp 11981 77
all 11982
imp 11983 77
imp 11984 77
all 11985
imp 11986 77
imp 5126 11987
all 11988
imp 11989 77
imp 11922 11990
imp 11991 77
imp 11992 77
imp 89 11993
imp 11994 77
imp 11995 77
all 11996
imp 11997 77
imp 11998 77
all 11999
imp 12000 77
= 9762 6104
imp 12002 77
all 12003
imp 12004 77
+ 6109 358
= 17 12006
imp 12007 77
all 12008
imp 12009 77
imp 12010 77
imp 12005 12011
imp 12012 77
imp 6393 3294
imp 12014 77
imp 12015 77
imp 502 12016
imp 12017 77
imp 12018 77
imp 3908 12019
imp 12020 77
imp 12021 77
imp 3842 12022
imp 12023 77
imp 12024 77
all 12025
imp 12026 77
imp 12027 77
all 12028
imp 12029 77
imp 12030 77
all 12031
imp 12032 77
imp 12033 77
all 12034
imp 12035 77
imp 12036 77
all 12037
imp 12038 77
imp 3827 12039
imp 12040 3938
imp 12041 77
imp 12042 626
imp 12043 77
imp 12044 77
imp 131 12045
imp 12046 77
imp 12047 77
all 12048
imp 12049 77
imp 12050 77
all 12051
imp 12052 77
imp 5245 12053
all 12054
imp 12055 77
imp 5241 12056
imp 12057 77
imp 12058 77
imp 89 12059
imp 12060 77
imp 12061 77
all 12062
imp 12063 77
imp 12064 77
all 12065
imp 12066 77
imp 12067 626
imp 12068 77
imp 12069 77
imp 131 12070
imp 12071 77
imp 12072 77
all 12073
imp 12074 77
imp 12075 77
all 12076
imp 12077 77
imp 6121 12078
all 12079
imp 12080 77
imp 12013 12081
imp 12082 77
imp 12083 77
imp 89 12084
imp 12085 77
imp 12086 77
all 12087
imp 12088 77
imp 12089 77
all 12090
imp 12091 77
imp 6379 10087
imp 12093 77
imp 12094 77
imp 89 12095
imp 12096 77
imp 12097 77
all 12098
imp 12099 77
imp 12100 77
all 12101
imp 12102 77
= 93 1
imp 12103 12104
imp 12092 12105
imp 6828 7608
imp 12107 77
imp 12108 77
imp 502 12109
imp 12110 77
imp 12111 77
imp 6814 12112
imp 12113 77
imp 12114 77
imp 6787 12115
imp 12116 77
imp 12117 77
all 12118
imp 12119 77
imp 12120 77
all 12121
imp 12122 77
imp 12123 77
all 12124
imp 12125 77
imp 12126 77
all 12127
imp 12128 77
imp 12129 77
all 12130
imp 12131 77
imp 6773 12132
imp 12133 6858
imp 12134 77
imp 12135 626
imp 12136 77
imp 12137 77
imp 131 12138
imp 12139 77
imp 12140 77
all 12141
imp 12142 77
imp 12143 77
all 12144
imp 12145 77
imp 6769 12146
all 12147
imp 12148 77
imp 6765 12149
imp 12150 77
imp 12151 77
imp 89 12152
imp 12153 77
imp 12154 77
all 12155
imp 12156 77
imp 12157 77
all 12158
imp 12159 77
imp 12160 626
imp 12161 77
imp 12162 77
imp 131 12163
imp 12164 77
imp 12165 77
all 12166
imp 12167 77
imp 12168 77
all 12169
imp 12170 77
imp 2404 12171
all 12172
imp 12173 77
imp 6672 12174
imp 12175 77
imp 12176 77
imp 89 12177
imp 12178 77
imp 12179 77
all 12180
imp 12181 77
imp 12182 77
all 12183
imp 12184 77
imp 2400 10286
imp 12186 77
imp 12187 77
imp 89 12188
imp 12189 77
imp 12190 77
all 12191
imp 12192 77
imp 12193 77
all 12194
imp 12195 77
imp 12196 1747
imp 12185 12197
all 12198
imp 7230 7813
imp 12200 77
imp 12201 77
imp 502 12202
imp 12203 77
imp 12204 77
imp 7200 12205
imp 12206 77
imp 12207 77
imp 7173 12208
imp 12209 77
imp 12210 77
all 12211
imp 12212 77
imp 12213 77
all 12214
imp 12215 77
imp 12216 77
all 12217
imp 12218 77
imp 12219 77
all 12220
imp 12221 77
imp 12222 77
all 12223
imp 12224 77
imp 7159 12225
imp 12226 7260
imp 12227 77
imp 12228 626
imp 12229 77
imp 12230 77
imp 131 12231
imp 12232 77
imp 12233 77
all 12234
imp 12235 77
imp 12236 77
all 12237
imp 12238 77
imp 7155 12239
all 12240
imp 12241 77
imp 7151 12242
imp 12243 77
imp 12244 77
imp 89 12245
imp 12246 77
imp 12247 77
all 12248
imp 12249 77
imp 12250 77
all 12251
imp 12252 77
imp 12253 626
imp 12254 77
imp 12255 77
imp 131 12256
imp 12257 77
imp 12258 77
all 12259
imp 12260 77
imp 12261 77
all 12262
imp 12263 77
imp 1351 12264
all 12265
imp 12266 77
imp 1347 12267
imp 12268 77
imp 12269 77
imp 89 12270
imp 12271 77
imp 12272 77
all 12273
imp 12274 77
imp 12275 77
all 12276
imp 12277 77
imp 153 10452
all 12279
imp 12280 77
imp 148 12281
imp 12282 77
imp 12283 77
imp 89 12284
imp 12285 77
imp 12286 77
all 12287
imp 12288 77
imp 12289 77
all 12290
imp 12291 77
imp 12292 626
imp 12293 77
imp 12294 77
imp 131 12295
imp 12296 77
imp 12297 77
all 12298
imp 12299 77
imp 12300 77
all 12301
imp 12302 77
imp 2645 12303
all 12304
imp 12305 77
imp 2640 12306
imp 12307 77
imp 12308 77
imp 89 12309
imp 12310 77
imp 12311 77
all 12312
imp 12313 77
imp 12314 77
all 12315
imp 12316 77
imp 12317 1747
imp 12278 12318
all 12319
all 12320
imp 8350 8892
imp 12322 77
imp 12323 77
imp 502 12324
imp 12325 77
imp 12326 77
imp 7590 12327
imp 12328 77
imp 12329 77
imp 7525 12330
imp 12331 77
imp 12332 77
all 12333
imp 12334 77
imp 12335 77
all 12336
imp 12337 77
imp 12338 77
all 12339
imp 12340 77
imp 12341 77
all 12342
imp 12343 77
imp 12344 77
all 12345
imp 12346 77
imp 7510 12347
imp 12348 7638
imp 12349 77
imp 12350 626
imp 12351 77
imp 12352 77
imp 131 12353
imp 12354 77
imp 12355 77
all 12356
imp 12357 77
imp 12358 77
all 12359
imp 12360 77
imp 1367 12361
all 12362
imp 12363 77
imp 1363 12364
imp 12365 77
imp 12366 77
imp 89 12367
imp 12368 77
imp 12369 77
all 12370
imp 12371 77
imp 12372 77
all 12373
imp 12374 77
imp 12375 626
imp 12376 77
imp 12377 77
imp 131 12378
imp 12379 77
imp 12380 77
all 12381
imp 12382 77
imp 12383 77
all 12384
imp 12385 77
imp 1351 12386
all 12387
imp 12388 77
imp 1347 12389
imp 12390 77
imp 12391 77
imp 89 12392
imp 12393 77
imp 12394 77
all 12395
imp 12396 77
imp 12397 77
all 12398
imp 12399 77
imp 153 10699
all 12401
imp 12402 77
imp 148 12403
imp 12404 77
imp 12405 77
imp 89 12406
imp 12407 77
imp 12408 77
all 12409
imp 12410 77
imp 12411 77
all 12412
imp 12413 77
imp 12414 626
imp 12415 77
imp 12416 77
imp 131 12417
imp 12418 77
imp 12419 77
all 12420
imp 12421 77
imp 12422 77
all 12423
imp 12424 77
imp 1587 12425
all 12426
imp 12427 77
imp 345 12428
imp 12429 77
imp 12430 77
imp 89 12431
imp 12432 77
imp 12433 77
all 12434
imp 12435 77
imp 12436 77
all 12437
imp 12438 77
imp 12439 1747
imp 12400 12440
all 12441
all 12442
all 12443
* 550 3114
s 12445
= 7 12446
imp 12447 77
all 12448
imp 12449 77
* 1 12446
+ 12451 5
= 3851 12452
imp 12453 77
all 12454
imp 12455 77
imp 12456 77
imp 12450 12457
imp 12458 77
imp 12459 571
imp 12460 77
imp 12461 77
imp 1483 12462
imp 12463 77
imp 12464 77
imp 502 12465
imp 12466 77
imp 12467 77
imp 8659 12468
imp 12469 77
imp 12470 77
imp 8594 12471
imp 12472 77
imp 12473 77
all 12474
imp 12475 77
imp 12476 77
all 12477
imp 12478 77
imp 12479 77
all 12480
imp 12481 77
imp 12482 77
all 12483
imp 12484 77
imp 12485 77
all 12486
imp 12487 77
imp 8579 12488
imp 12489 8689
imp 12490 77
imp 12491 626
imp 12492 77
imp 12493 77
imp 131 12494
imp 12495 77
imp 12496 77
all 12497
imp 12498 77
imp 12499 77
all 12500
imp 12501 77
imp 1367 12502
all 12503
imp 12504 77
imp 1363 12505
imp 12506 77
imp 12507 77
imp 89 12508
imp 12509 77
imp 12510 77
all 12511
imp 12512 77
imp 12513 77
all 12514
imp 12515 77
imp 12516 626
imp 12517 77
imp 12518 77
imp 131 12519
imp 12520 77
imp 12521 77
all 12522
imp 12523 77
imp 12524 77
all 12525
imp 12526 77
imp 1351 12527
all 12528
imp 12529 77
imp 1347 12530
imp 12531 77
imp 12532 77
imp 89 12533
imp 12534 77
imp 12535 77
all 12536
imp 12537 77
imp 12538 77
all 12539
imp 12540 77
imp 153 10973
all 12542
imp 12543 77
imp 148 12544
imp 12545 77
imp 12546 77
imp 89 12547
imp 12548 77
imp 12549 77
all 12550
imp 12551 77
imp 12552 77
all 12553
imp 12554 77
imp 12555 626
imp 12556 77
imp 12557 77
imp 131 12558
imp 12559 77
imp 12560 77
all 12561
imp 12562 77
imp 12563 77
all 12564
imp 12565 77
imp 1587 12566
all 12567
imp 12568 77
imp 345 12569
imp 12570 77
imp 12571 77
imp 89 12572
imp 12573 77
imp 12574 77
all 12575
imp 12576 77
imp 12577 77
all 12578
imp 12579 77
imp 12580 1747
imp 12541 12581
all 12582
all 12583
all 12584
all 12585
* 550 3851
s 12587
= 7 12588
imp 12589 77
all 12590
imp 12591 77
* 1 12588
+ 12593 5
= 4732 12594
imp 12595 77
all 12596
imp 12597 77
imp 12598 77
imp 12592 12599
imp 12600 77
imp 12601 571
imp 12602 77
imp 12603 77
imp 1483 12604
imp 12605 77
imp 12606 77
imp 502 12607
imp 12608 77
imp 12609 77
imp 1453 12610
imp 12611 77
imp 12612 77
imp 1386 12613
imp 12614 77
imp 12615 77
all 12616
imp 12617 77
imp 12618 77
all 12619
imp 12620 77
imp 12621 77
all 12622
imp 12623 77
imp 12624 77
all 12625
imp 12626 77
imp 12627 77
all 12628
imp 12629 77
imp 1371 12630
imp 12631 1531
imp 12632 77
imp 12633 626
imp 12634 77
imp 12635 77
imp 131 12636
imp 12637 77
imp 12638 77
all 12639
imp 12640 77
imp 12641 77
all 12642
imp 12643 77
imp 1367 12644
all 12645
imp 12646 77
imp 1363 12647
imp 12648 77
imp 12649 77
imp 89 12650
imp 12651 77
imp 12652 77
all 12653
imp 12654 77
imp 12655 77
all 12656
imp 12657 77
imp 12658 626
imp 12659 77
imp 12660 77
imp 131 12661
imp 12662 77
imp 12663 77
all 12664
imp 12665 77
imp 12666 77
all 12667
imp 12668 77
imp 1351 12669
all 12670
imp 12671 77
imp 1347 12672
imp 12673 77
imp 12674 77
imp 89 12675
imp 12676 77
imp 12677 77
all 12678
imp 12679 77
imp 12680 77
all 12681
imp 12682 77
imp 1632 11152
imp 12684 77
imp 12685 77
imp 1605 12686
imp 12687 77
imp 12688 77
all 12689
imp 12690 77
imp 12691 77
all 12692
imp 12693 77
imp 12694 77
all 12695
imp 12696 77
imp 12697 77
all 12698
imp 12699 77
imp 12700 77
all 12701
imp 12702 77
imp 1591 12703
imp 12704 1694
imp 12705 77
imp 12706 626
imp 12707 77
imp 12708 77
imp 131 12709
imp 12710 77
imp 12711 77
all 12712
imp 12713 77
imp 12714 77
all 12715
imp 12716 77
imp 153 12717
all 12718
imp 12719 77
imp 148 12720
imp 12721 77
imp 12722 77
imp 89 12723
imp 12724 77
imp 12725 77
all 12726
imp 12727 77
imp 12728 77
all 12729
imp 12730 77
imp 12731 626
imp 12732 77
imp 12733 77
imp 131 12734
imp 12735 77
imp 12736 77
all 12737
imp 12738 77
imp 12739 77
all 12740
imp 12741 77
imp 1587 12742
all 12743
imp 12744 77
imp 345 12745
imp 12746 77
imp 12747 77
imp 89 12748
imp 12749 77
imp 12750 77
all 12751
imp 12752 77
imp 12753 77
all 12754
imp 12755 77
imp 12756 1747
imp 12683 12757
all 12758
all 12759
all 12760
all 12761
all 12762
= 5467 1491
imp 12764 77
all 12765
imp 12766 77
imp 12767 77
imp 1489 12768
imp 12769 77
imp 12770 571
imp 12771 77
imp 12772 77
imp 1483 12773
imp 12774 77
imp 12775 77
imp 502 12776
imp 12777 77
imp 12778 77
imp 1453 12779
imp 12780 77
imp 12781 77
imp 1386 12782
imp 12783 77
imp 12784 77
all 12785
imp 12786 77
imp 12787 77
all 12788
imp 12789 77
imp 12790 77
all 12791
imp 12792 77
imp 12793 77
all 12794
imp 12795 77
imp 12796 77
all 12797
imp 12798 77
imp 1371 12799
imp 12800 1531
imp 12801 77
imp 12802 626
imp 12803 77
imp 12804 77
imp 131 12805
imp 12806 77
imp 12807 77
all 12808
imp 12809 77
imp 12810 77
all 12811
imp 12812 77
imp 1367 12813
all 12814
imp 12815 77
imp 1363 12816
imp 12817 77
imp 12818 77
imp 89 12819
imp 12820 77
imp 12821 77
all 12822
imp 12823 77
imp 12824 77
all 12825
imp 12826 77
imp 12827 626
imp 12828 77
imp 12829 77
imp 131 12830
imp 12831 77
imp 12832 77
all 12833
imp 12834 77
imp 12835 77
all 12836
imp 12837 77
imp 1351 12838
all 12839
imp 12840 77
imp 1347 12841
imp 12842 77
imp 12843 77
imp 89 12844
imp 12845 77
imp 12846 77
all 12847
imp 12848 77
imp 12849 77
all 12850
imp 12851 77
= 5467 1654
imp 12853 77
all 12854
imp 12855 77
imp 12856 77
imp 1652 12857
imp 12858 77
imp 12859 571
imp 12860 77
imp 12861 77
imp 1646 12862
imp 12863 77
imp 12864 77
imp 772 12865
imp 12866 77
imp 12867 77
imp 1632 12868
imp 12869 77
imp 12870 77
imp 1605 12871
imp 12872 77
imp 12873 77
all 12874
imp 12875 77
imp 12876 77
all 12877
imp 12878 77
imp 12879 77
all 12880
imp 12881 77
imp 12882 77
all 12883
imp 12884 77
imp 12885 77
all 12886
imp 12887 77
imp 1591 12888
imp 12889 1694
imp 12890 77
imp 12891 626
imp 12892 77
imp 12893 77
imp 131 12894
imp 12895 77
imp 12896 77
all 12897
imp 12898 77
imp 12899 77
all 12900
imp 12901 77
imp 153 12902
all 12903
imp 12904 77
imp 148 12905
imp 12906 77
imp 12907 77
imp 89 12908
imp 12909 77
imp 12910 77
all 12911
imp 12912 77
imp 12913 77
all 12914
imp 12915 77
imp 12916 626
imp 12917 77
imp 12918 77
imp 131 12919
imp 12920 77
imp 12921 77
all 12922
imp 12923 77
imp 12924 77
all 12925
imp 12926 77
imp 1587 12927
all 12928
imp 12929 77
imp 345 12930
imp 12931 77
imp 12932 77
imp 89 12933
imp 12934 77
imp 12935 77
all 12936
imp 12937 77
imp 12938 77
all 12939
imp 12940 77
imp 12941 1747
imp 12852 12942
all 12943
all 12944
all 12945
all 12946
all 12947
all 12948
spec 1756 158 9262
spec 12949 444 12950
spec 12763 409 12951
spec 12586 1760 12952
spec 12444 409 12953
spec 12321 409 12954
spec 12199 90 12955
spec 12106 5 12956
mp 12001 12957 3476
mp 9742 12958 3476
refl 90
law 12960
subst 11910 90 5 12959 12961
refl 5806
law 12963
subst 11909 5 90 12962 12964
subst 5804 5806 5797 11908 12965
= 9597 5803
= 1 358
= 6277 5109
imp 12969 77
all 12970
imp 12971 77
+ 5114 1760
= 17 12973
imp 12974 77
all 12975
imp 12976 77
imp 12977 77
imp 12972 12978
imp 12979 77
imp 6519 5984
imp 12981 77
imp 12982 77
imp 5906 12983
imp 12984 77
imp 12985 77
all 12986
imp 12987 77
imp 12988 77
all 12989
imp 12990 77
imp 12991 77
all 12992
imp 12993 77
imp 12994 77
all 12995
imp 12996 77
imp 12997 626
imp 12998 77
imp 12999 77
imp 131 13000
imp 13001 77
imp 13002 77
all 13003
imp 13004 77
imp 13005 77
all 13006
imp 13007 77
imp 5126 13008
all 13009
imp 13010 77
imp 12980 13011
imp 13012 77
imp 13013 77
imp 89 13014
imp 13015 77
imp 13016 77
all 13017
imp 13018 77
imp 13019 77
all 13020
imp 13021 77
= 6101 5109
imp 13023 77
all 13024
imp 13025 77
+ 5114 149
= 17 13027
imp 13028 77
all 13029
imp 13030 77
imp 13031 77
imp 13026 13032
imp 13033 77
imp 6519 6058
imp 13035 77
imp 13036 77
imp 5906 13037
imp 13038 77
imp 13039 77
all 13040
imp 13041 77
imp 13042 77
all 13043
imp 13044 77
imp 13045 77
all 13046
imp 13047 77
imp 13048 77
all 13049
imp 13050 77
imp 13051 626
imp 13052 77
imp 13053 77
imp 131 13054
imp 13055 77
imp 13056 77
all 13057
imp 13058 77
imp 13059 77
all 13060
imp 13061 77
imp 5126 13062
all 13063
imp 13064 77
imp 13034 13065
imp 13066 77
imp 13067 77
imp 89 13068
imp 13069 77
imp 13070 77
all 13071
imp 13072 77
imp 13073 77
all 13074
imp 13075 77
= 6477 6104
imp 13077 77
all 13078
imp 13079 77
+ 6109 170
= 17 13081
imp 13082 77
all 13083
imp 13084 77
imp 13085 77
imp 13080 13086
imp 13087 77
imp 6957 6234
imp 13089 77
imp 13090 77
imp 6136 13091
imp 13092 77
imp 13093 77
all 13094
imp 13095 77
imp 13096 77
all 13097
imp 13098 77
imp 13099 77
all 13100
imp 13101 77
imp 13102 77
all 13103
imp 13104 77
imp 13105 626
imp 13106 77
imp 13107 77
imp 131 13108
imp 13109 77
imp 13110 77
all 13111
imp 13112 77
imp 13113 77
all 13114
imp 13115 77
imp 6121 13116
all 13117
imp 13118 77
imp 13088 13119
imp 13120 77
imp 13121 77
imp 89 13122
imp 13123 77
imp 13124 77
all 13125
imp 13126 77
imp 13127 77
all 13128
imp 13129 77
= 1781 6104
imp 13131 77
all 13132
imp 13133 77
+ 6109 132
= 17 13135
imp 13136 77
all 13137
imp 13138 77
imp 13139 77
imp 13134 13140
imp 13141 77
imp 6957 6325
imp 13143 77
imp 13144 77
imp 6136 13145
imp 13146 77
imp 13147 77
all 13148
imp 13149 77
imp 13150 77
all 13151
imp 13152 77
imp 13153 77
all 13154
imp 13155 77
imp 13156 77
all 13157
imp 13158 77
imp 13159 626
imp 13160 77
imp 13161 77
imp 131 13162
imp 13163 77
imp 13164 77
all 13165
imp 13166 77
imp 13167 77
all 13168
imp 13169 77
imp 6121 13170
all 13171
imp 13172 77
imp 13142 13173
imp 13174 77
imp 13175 77
imp 89 13176
imp 13177 77
imp 13178 77
all 13179
imp 13180 77
imp 13181 77
all 13182
imp 13183 77
imp 6379 12081
imp 13185 77
imp 13186 77
imp 89 13187
imp 13188 77
imp 13189 77
all 13190
imp 13191 77
imp 13192 77
all 13193
imp 13194 77
= 358 6911
imp 13195 13196
imp 13184 13197
imp 13130 13198
+ 550 1
= 13200 2387
imp 13201 77
all 13202
imp 13203 77
+ 2392 163
= 17 13205
imp 13206 77
all 13207
imp 13208 77
imp 13209 77
imp 13204 13210
imp 13211 77
imp 7358 6618
imp 13213 77
imp 13214 77
imp 6504 13215
imp 13216 77
imp 13217 77
all 13218
imp 13219 77
imp 13220 77
all 13221
imp 13222 77
imp 13223 77
all 13224
imp 13225 77
imp 13226 77
all 13227
imp 13228 77
imp 13229 626
imp 13230 77
imp 13231 77
imp 131 13232
imp 13233 77
imp 13234 77
all 13235
imp 13236 77
imp 13237 77
all 13238
imp 13239 77
imp 2404 13240
all 13241
imp 13242 77
imp 13212 13243
imp 13244 77
imp 13245 77
imp 89 13246
imp 13247 77
imp 13248 77
all 13249
imp 13250 77
imp 13251 77
all 13252
imp 13253 77
imp 7358 6708
imp 13255 77
imp 13256 77
imp 6504 13257
imp 13258 77
imp 13259 77
all 13260
imp 13261 77
imp 13262 77
all 13263
imp 13264 77
imp 13265 77
all 13266
imp 13267 77
imp 13268 77
all 13269
imp 13270 77
imp 13271 626
imp 13272 77
imp 13273 77
imp 131 13274
imp 13275 77
imp 13276 77
all 13277
imp 13278 77
imp 13279 77
all 13280
imp 13281 77
imp 2404 13282
all 13283
imp 13284 77
imp 6672 13285
imp 13286 77
imp 13287 77
imp 89 13288
imp 13289 77
imp 13290 77
all 13291
imp 13292 77
imp 13293 77
all 13294
imp 13295 77
imp 2400 12174
imp 13297 77
imp 13298 77
imp 89 13299
imp 13300 77
imp 13301 77
all 13302
imp 13303 77
imp 13304 77
all 13305
imp 13306 77
= 5 9362
imp 13307 13308
imp 13296 13309
imp 13254 13310
all 13311
imp 7711 7004
imp 13313 77
imp 13314 77
imp 6942 13315
imp 13316 77
imp 13317 77
all 13318
imp 13319 77
imp 13320 77
all 13321
imp 13322 77
imp 13323 77
all 13324
imp 13325 77
imp 13326 77
all 13327
imp 13328 77
imp 13329 626
imp 13330 77
imp 13331 77
imp 131 13332
imp 13333 77
imp 13334 77
all 13335
imp 13336 77
imp 13337 77
all 13338
imp 13339 77
imp 2645 13340
all 13341
imp 13342 77
imp 6928 13343
imp 13344 77
imp 13345 77
imp 89 13346
imp 13347 77
imp 13348 77
all 13349
imp 13350 77
imp 13351 77
all 13352
imp 13353 77
imp 7711 7094
imp 13355 77
imp 13356 77
imp 6942 13357
imp 13358 77
imp 13359 77
all 13360
imp 13361 77
imp 13362 77
all 13363
imp 13364 77
imp 13365 77
all 13366
imp 13367 77
imp 13368 77
all 13369
imp 13370 77
imp 13371 626
imp 13372 77
imp 13373 77
imp 131 13374
imp 13375 77
imp 13376 77
all 13377
imp 13378 77
imp 13379 77
all 13380
imp 13381 77
imp 2645 13382
all 13383
imp 13384 77
imp 7058 13385
imp 13386 77
imp 13387 77
imp 89 13388
imp 13389 77
imp 13390 77
all 13391
imp 13392 77
imp 13393 77
all 13394
imp 13395 77
imp 2645 12264
all 13397
imp 13398 77
imp 2640 13399
imp 13400 77
imp 13401 77
imp 89 13402
imp 13403 77
imp 13404 77
all 13405
imp 13406 77
imp 13407 77
all 13408
imp 13409 77
imp 13410 1321
imp 13396 13411
imp 13354 13412
all 13413
all 13414
* 920 211
s 13416
= 92 13417
imp 13418 77
all 13419
imp 13420 77
* 1 13417
+ 13422 90
= 1396 13423
imp 13424 77
all 13425
imp 13426 77
imp 13427 77
imp 13421 13428
imp 13429 77
imp 13430 7388
imp 13431 77
imp 13432 77
imp 7343 13433
imp 13434 77
imp 13435 77
all 13436
imp 13437 77
imp 13438 77
all 13439
imp 13440 77
imp 13441 77
all 13442
imp 13443 77
imp 13444 77
all 13445
imp 13446 77
imp 13447 626
imp 13448 77
imp 13449 77
imp 131 13450
imp 13451 77
imp 13452 77
all 13453
imp 13454 77
imp 13455 77
all 13456
imp 13457 77
imp 3628 13458
all 13459
imp 13460 77
imp 7329 13461
imp 13462 77
imp 13463 77
imp 89 13464
imp 13465 77
imp 13466 77
all 13467
imp 13468 77
imp 13469 77
all 13470
imp 13471 77
imp 13430 7445
imp 13473 77
imp 13474 77
imp 7343 13475
imp 13476 77
imp 13477 77
all 13478
imp 13479 77
imp 13480 77
all 13481
imp 13482 77
imp 13483 77
all 13484
imp 13485 77
imp 13486 77
all 13487
imp 13488 77
imp 13489 626
imp 13490 77
imp 13491 77
imp 131 13492
imp 13493 77
imp 13494 77
all 13495
imp 13496 77
imp 13497 77
all 13498
imp 13499 77
imp 3628 13500
all 13501
imp 13502 77
imp 7442 13503
imp 13504 77
imp 13505 77
imp 89 13506
imp 13507 77
imp 13508 77
all 13509
imp 13510 77
imp 13511 77
all 13512
imp 13513 77
imp 549 8892
imp 13515 77
imp 13516 77
imp 502 13517
imp 13518 77
imp 13519 77
imp 7590 13520
imp 13521 77
imp 13522 77
imp 7525 13523
imp 13524 77
imp 13525 77
all 13526
imp 13527 77
imp 13528 77
all 13529
imp 13530 77
imp 13531 77
all 13532
imp 13533 77
imp 13534 77
all 13535
imp 13536 77
imp 13537 77
all 13538
imp 13539 77
imp 7510 13540
imp 13541 7638
imp 13542 77
imp 13543 626
imp 13544 77
imp 13545 77
imp 131 13546
imp 13547 77
imp 13548 77
all 13549
imp 13550 77
imp 13551 77
all 13552
imp 13553 77
imp 7506 13554
all 13555
imp 13556 77
imp 7502 13557
imp 13558 77
imp 13559 77
imp 89 13560
imp 13561 77
imp 13562 77
all 13563
imp 13564 77
imp 13565 77
all 13566
imp 13567 77
imp 13568 626
imp 13569 77
imp 13570 77
imp 131 13571
imp 13572 77
imp 13573 77
all 13574
imp 13575 77
imp 13576 77
all 13577
imp 13578 77
imp 3628 13579
all 13580
imp 13581 77
imp 3624 13582
imp 13583 77
imp 13584 77
imp 89 13585
imp 13586 77
imp 13587 77
all 13588
imp 13589 77
imp 13590 77
all 13591
imp 13592 77
imp 13593 1321
imp 13514 13594
imp 13472 13595
all 13596
all 13597
all 13598
* 920 1396
s 13600
= 92 13601
imp 13602 77
all 13603
imp 13604 77
* 1 13601
+ 13606 90
= 2442 13607
imp 13608 77
all 13609
imp 13610 77
imp 13611 77
imp 13605 13612
imp 13613 77
imp 13614 1116
imp 13615 77
imp 13616 77
imp 956 13617
imp 13618 77
imp 13619 77
all 13620
imp 13621 77
imp 13622 77
all 13623
imp 13624 77
imp 13625 77
all 13626
imp 13627 77
imp 13628 77
all 13629
imp 13630 77
imp 13631 626
imp 13632 77
imp 13633 77
imp 131 13634
imp 13635 77
imp 13636 77
all 13637
imp 13638 77
imp 13639 77
all 13640
imp 13641 77
imp 939 13642
all 13643
imp 13644 77
imp 935 13645
imp 13646 77
imp 13647 77
imp 89 13648
imp 13649 77
imp 13650 77
all 13651
imp 13652 77
imp 13653 77
all 13654
imp 13655 77
imp 13614 1207
imp 13657 77
imp 13658 77
imp 956 13659
imp 13660 77
imp 13661 77
all 13662
imp 13663 77
imp 13664 77
all 13665
imp 13666 77
imp 13667 77
all 13668
imp 13669 77
imp 13670 77
all 13671
imp 13672 77
imp 13673 626
imp 13674 77
imp 13675 77
imp 131 13676
imp 13677 77
imp 13678 77
all 13679
imp 13680 77
imp 13681 77
all 13682
imp 13683 77
imp 939 13684
all 13685
imp 13686 77
imp 1170 13687
imp 13688 77
imp 13689 77
imp 89 13690
imp 13691 77
imp 13692 77
all 13693
imp 13694 77
imp 13695 77
all 13696
imp 13697 77
imp 549 12462
imp 13699 77
imp 13700 77
imp 502 13701
imp 13702 77
imp 13703 77
imp 388 13704
imp 13705 77
imp 13706 77
imp 184 13707
imp 13708 77
imp 13709 77
all 13710
imp 13711 77
imp 13712 77
all 13713
imp 13714 77
imp 13715 77
all 13716
imp 13717 77
imp 13718 77
all 13719
imp 13720 77
imp 13721 77
all 13722
imp 13723 77
imp 162 13724
imp 13725 605
imp 13726 77
imp 13727 626
imp 13728 77
imp 13729 77
imp 131 13730
imp 13731 77
imp 13732 77
all 13733
imp 13734 77
imp 13735 77
all 13736
imp 13737 77
imp 1281 13738
all 13739
imp 13740 77
imp 1277 13741
imp 13742 77
imp 13743 77
imp 89 13744
imp 13745 77
imp 13746 77
all 13747
imp 13748 77
imp 13749 77
all 13750
imp 13751 77
imp 13752 626
imp 13753 77
imp 13754 77
imp 131 13755
imp 13756 77
imp 13757 77
all 13758
imp 13759 77
imp 13760 77
all 13761
imp 13762 77
imp 939 13763
all 13764
imp 13765 77
imp 1261 13766
imp 13767 77
imp 13768 77
imp 89 13769
imp 13770 77
imp 13771 77
all 13772
imp 13773 77
imp 13774 77
all 13775
imp 13776 77
imp 13777 1321
imp 13698 13778
imp 13656 13779
all 13780
all 13781
all 13782
all 13783
= 2684 964
imp 13785 77
all 13786
imp 13787 77
imp 13788 77
imp 962 13789
imp 13790 77
imp 13791 1116
imp 13792 77
imp 13793 77
imp 956 13794
imp 13795 77
imp 13796 77
all 13797
imp 13798 77
imp 13799 77
all 13800
imp 13801 77
imp 13802 77
all 13803
imp 13804 77
imp 13805 77
all 13806
imp 13807 77
imp 13808 626
imp 13809 77
imp 13810 77
imp 131 13811
imp 13812 77
imp 13813 77
all 13814
imp 13815 77
imp 13816 77
all 13817
imp 13818 77
imp 939 13819
all 13820
imp 13821 77
imp 935 13822
imp 13823 77
imp 13824 77
imp 89 13825
imp 13826 77
imp 13827 77
all 13828
imp 13829 77
imp 13830 77
all 13831
imp 13832 77
imp 13791 1207
imp 13834 77
imp 13835 77
imp 956 13836
imp 13837 77
imp 13838 77
all 13839
imp 13840 77
imp 13841 77
all 13842
imp 13843 77
imp 13844 77
all 13845
imp 13846 77
imp 13847 77
all 13848
imp 13849 77
imp 13850 626
imp 13851 77
imp 13852 77
imp 131 13853
imp 13854 77
imp 13855 77
all 13856
imp 13857 77
imp 13858 77
all 13859
imp 13860 77
imp 939 13861
all 13862
imp 13863 77
imp 1170 13864
imp 13865 77
imp 13866 77
imp 89 13867
imp 13868 77
imp 13869 77
all 13870
imp 13871 77
imp 13872 77
all 13873
imp 13874 77
= 4732 559
imp 13876 77
all 13877
imp 13878 77
imp 13879 77
imp 556 13880
imp 13881 77
imp 13882 571
imp 13883 77
imp 13884 77
imp 549 13885
imp 13886 77
imp 13887 77
imp 502 13888
imp 13889 77
imp 13890 77
imp 388 13891
imp 13892 77
imp 13893 77
imp 184 13894
imp 13895 77
imp 13896 77
all 13897
imp 13898 77
imp 13899 77
all 13900
imp 13901 77
imp 13902 77
all 13903
imp 13904 77
imp 13905 77
all 13906
imp 13907 77
imp 13908 77
all 13909
imp 13910 77
imp 162 13911
imp 13912 605
imp 13913 77
imp 13914 626
imp 13915 77
imp 13916 77
imp 131 13917
imp 13918 77
imp 13919 77
all 13920
imp 13921 77
imp 13922 77
all 13923
imp 13924 77
imp 1281 13925
all 13926
imp 13927 77
imp 1277 13928
imp 13929 77
imp 13930 77
imp 89 13931
imp 13932 77
imp 13933 77
all 13934
imp 13935 77
imp 13936 77
all 13937
imp 13938 77
imp 13939 626
imp 13940 77
imp 13941 77
imp 131 13942
imp 13943 77
imp 13944 77
all 13945
imp 13946 77
imp 13947 77
all 13948
imp 13949 77
imp 939 13950
all 13951
imp 13952 77
imp 1261 13953
imp 13954 77
imp 13955 77
imp 89 13956
imp 13957 77
imp 13958 77
all 13959
imp 13960 77
imp 13961 77
all 13962
imp 13963 77
imp 13964 1321
imp 13875 13965
imp 13833 13966
all 13967
all 13968
all 13969
all 13970
all 13971
spec 1330 158 8088
spec 13972 444 13973
spec 13784 409 13974
spec 13599 1760 13975
spec 13415 154 13976
spec 13312 329 13977
spec 13199 90 13978
mp 13076 13979 3476
mp 13022 13980 3476
mp 12001 13981 3476
refl 329
law 13983
subst 12968 329 155 13982 13984
refl 5801
law 13986
subst 12967 155 329 13985 13987
subst 5800 5801 5797 12966 13988
mp 5798 3476 13989
intro 13990
gen 13991
mp 5225 5792 13992
intro 13993
dne 13994
mp 5106 3476 13995
intro 13996
gen 13997
mp 4343 5100 13998
intro 13999
dne 14000
mp 4182 3476 14001
intro 14002
gen 14003
mp 3608 4176 14004
intro 14005
dne 14006
mp 3489 3476 14007
intro 14008
gen 14009
mp 2624 3483 14010
intro 14011
dne 14012
intro 14013
intro 14014
intro 14015
intro 14016
intro 14017
gen 14018
gen 14019
gen 14020
gen 14021
gen 14022
gen 14023
intro 14024
gen 14025
gen 14026
gen 14027
gen 14028
gen 14029
gen 14030
intro 14031
intro 14032
intro 14033
intro 14034
intro 14035
intro 14036
intro 3476
mp 2364 14037 14038
intro 14039
mp 1758 14040 14038
intro 14041
mp 1332 14042 14038
intro 14043
mp 919 14044 14038
intro 14045
mp 686 14046 14038
intro 14047
* 54 9562
* 5 9562
* 17 14050
= 14049 14051
imp 69 14052
all 14053
* 44 0
* 1 0
* 5 14056
= 14055 14057
ind 69
* 54 0
= 14060 1
= 0 1
* 5 0
* 17 0
= 14064 55
= 1 14063
mul0 1
law 14067
refl 14056
law 14069
subst 14066 14056 0 14068 14070
refl 14063
law 14072
subst 14065 0 14056 14071 14073
= 1 14064
mul0 5
law 14076
subst 14075 14063 0 14077 14073
subst 14062 14063 14057 14074 14078
mul0 44
law 14080
subst 14061 0 14057 14079 14081
mp 14058 14059 14082
* 567 6
= 14084 1
+ 67 54
+ 568 567
= 14087 1
+ 68 54
* 90 54
+ 14090 567
= 14091 1
+ 44 5
* 17 14093
+ 54 17
* 90 14095
* 90 1
= 14096 14097
* 17 6
= 1 14099
mulS 5 1
law 14101
refl 14050
law 14103
subst 14100 14050 14093 14102 14104
refl 14094
law 14106
subst 14098 14093 14050 14105 14107
= 1 14096
+ 54 1
* 90 14110
+ 14090 14097
= 14111 14112
* 93 8
* 93 5
* 93 1
+ 14115 14116
= 14114 14117
all 14118
spec 59 17 3476
spec 14119 44 14120
spec 14113 5 14121
subst 14109 14094 14089 14122 14107
subst 14092 14094 14051 14108 14123
+ 1 567
= 14087 14125
refl 14086
law 14127
subst 14126 67 68 3476 14128
subst 14088 14089 14051 14124 14129
mulS 54 1
law 14131
subst 14085 14086 14051 14130 14132
intro 14133
gen 14134
mp 14054 14083 14135
gen 14136
gen 14137
mp 72 14048 14138
intro 14139
+ 90 17
* 14141 5
= 14142 1
* 1 18
* 5 14141
= 14145 1
* 1 17
+ 14147 49
* 5 90
* 5 17
+ 14149 14150
= 14151 1
+ 55 49
* 90 5
+ 14154 14150
+ 14154 1
= 14155 14156
spec 51 1 3476
spec 50 5 14158
refl 14153
law 14160
subst 14157 49 44 14159 14161
+ 1 14150
= 14151 14163
spec 50 17 14158
refl 14148
law 14166
subst 14164 14147 55 14165 14167
subst 14152 14153 62 14162 14168
* 5 1759
+ 14149 44
= 14170 14171
spec 59 1 3476
spec 58 17 14173
spec 14172 5 14174
subst 14146 14148 62 14169 14175
* 14141 1
* 1 14141
= 14177 14178
spec 51 18 3476
spec 14179 1 14180
subst 14143 14144 62 14176 14181
gen 14182
gen 14183
gen 14184
mp 66 14140 14185
intro 14186
+ 5 9562
* 17 14188
* 17 9562
+ 54 14190
= 14189 14191
imp 57 14192
all 14193
+ 1 0
* 5 14195
+ 44 14063
= 14196 14197
ind 57
+ 5 0
* 17 14200
= 14201 1
= 54 1
+ 44 0
+ 54 0
= 14205 14110
refl 14204
law 14207
subst 14206 0 14063 14078 14208
= 1 14205
add0 44
law 14211
subst 14210 14204 44 14212 14208
subst 14203 14204 14197 14209 14213
= 14201 55
add0 1
law 14216
refl 14196
law 14218
subst 14215 14195 1 14217 14219
subst 14202 44 14197 14214 14220
mp 14198 14199 14221
+ 17 6
* 90 14223
= 14224 1
* 17 9
* 90 608
= 14227 1
+ 53 17
* 90 18
+ 14230 90
= 14231 1
+ 56 17
+ 567 14154
+ 14234 90
= 14235 1
+ 55 17
+ 54 14237
+ 14154 90
+ 567 14239
+ 567 1
= 14240 14241
* 90 6
= 1 14243
mulS 17 1
law 14245
refl 14190
law 14247
subst 14244 14190 14237 14246 14248
refl 14238
law 14250
subst 14242 14237 14190 14249 14251
+ 14234 1
+ 567 14156
= 14253 14254
* 93 90
+ 14256 5
+ 14257 1
+ 14256 8
= 14258 14259
all 14260
spec 23 54 3476
spec 14261 55 14262
spec 14255 17 14263
subst 14236 14238 14191 14252 14264
+ 1 90
= 14231 14266
refl 14229
law 14268
subst 14267 53 56 3476 14269
subst 14232 14233 14191 14265 14270
mulS 17 8
law 14272
subst 14228 14229 14191 14271 14273
= 14224 14097
addS 5 1
law 14276
refl 14189
law 14278
subst 14275 14188 9 14277 14279
subst 14225 14226 14191 14274 14280
intro 14281
gen 14282
mp 14194 14222 14283
gen 14284
gen 14285
mp 60 14187 14286
intro 14287
* 9562 5
= 14050 14289
imp 50 14290
all 14291
= 14056 36
ind 50
= 14063 1
* 0 5
= 1 14296
spec 37 1 3476
refl 36
law 14299
subst 14297 36 0 14298 14300
subst 14295 0 36 14301 14068
mp 14293 14294 14302
= 14099 1
= 14095 1
+ 49 5
* 6 17
= 1 14307
spec 47 1 3476
spec 46 5 14309
refl 14289
law 14311
subst 14308 14289 14306 14310 14312
+ 1 17
= 14095 14314
refl 14093
law 14316
subst 14315 44 49 3476 14317
subst 14305 14306 14289 14313 14318
subst 14304 14093 14289 14319 14102
intro 14320
gen 14321
mp 14292 14303 14322
gen 14323
mp 52 14288 14324
intro 14325
* 6 9562
+ 14050 9562
= 14327 14328
imp 46 14329
all 14330
* 9562 0
+ 14056 0
= 14332 14333
ind 46
* 6 0
= 14336 1
+ 14063 0
= 1 14338
add0 14056
law 14340
refl 14333
law 14342
subst 14339 14333 14056 14341 14343
subst 14062 14056 14333 14344 14071
mul0 9562
law 14346
subst 14337 0 14333 14345 14347
mp 14334 14335 14348
* 115 6
= 14350 1
+ 43 6
+ 231 115
= 14353 1
+ 45 6
+ 54 5
+ 14356 115
= 14357 1
+ 45 5
s 14359
+ 14356 17
s 14361
= 14362 1
+ 14093 1
s 14364
+ 14095 5
s 14366
= 14367 1
+ 14093 9562
+ 14095 6
+ 1 6
= 14370 14371
refl 14369
law 14373
subst 14372 14093 14050 14105 14374
= 1 14370
addS 14093 1
law 14377
subst 14376 14369 14365 14378 14374
subst 14368 14369 14328 14375 14379
= 14362 9562
+ 14356 1
+ 14110 5
= 14382 14383
+ 567 5
+ 14385 1
+ 14241 5
= 14386 14387
all 14388
spec 29 44 3476
spec 14389 1 14390
spec 14384 5 14391
refl 14360
law 14393
subst 14381 14359 14364 14392 14394
subst 14363 14365 14328 14380 14395
addS 45 5
law 14397
subst 14358 14360 14328 14396 14398
+ 1 115
= 14353 14400
refl 14352
law 14402
subst 14401 43 45 3476 14403
subst 14354 14355 14328 14399 14404
mulS 6 1
law 14406
subst 14351 14352 14328 14405 14407
intro 14408
gen 14409
mp 14331 14349 14410
gen 14411
mp 48 14326 14412
intro 14413
* 39 9562
= 14415 9562
imp 41 14416
all 14417
* 39 0
= 14419 0
ind 41
mul0 39
law 14422
mp 14420 14421 14423
* 39 6
= 14425 1
+ 40 39
+ 74 39
= 14428 1
+ 40 0
s 14430
+ 74 0
s 14432
= 14433 1
s 40
= 75 9562
refl 14435
law 14437
subst 14436 40 1 3476 14438
= 14433 9562
add0 40
law 14441
refl 14431
law 14443
subst 14440 14430 40 14442 14444
subst 14434 14435 9562 14439 14445
addS 40 0
law 14447
subst 14429 14431 9562 14446 14448
mulS 39 1
law 14450
subst 14426 14427 9562 14449 14451
intro 14452
gen 14453
mp 14418 14424 14454
mp 42 14414 14455
intro 14456
* 0 9562
= 14458 0
imp 37 14459
all 14460
* 0 0
= 14462 0
ind 37
mul0 0
law 14465
mp 14463 14464 14466
* 0 6
= 14468 1
+ 36 0
+ 14296 0
= 14471 1
add0 36
law 14473
subst 14472 36 0 3476 14474
mulS 0 1
law 14476
subst 14469 14470 0 14475 14477
intro 14478
gen 14479
mp 14461 14467 14480
mp 38 14457 14481
intro 14482
+ 90 18
= 14484 1
+ 14141 5
= 14486 1
+ 5 17
+ 14488 1
+ 17 90
+ 14490 1
+ 17 1759
= 14491 14492
+ 90 5
+ 14494 1
+ 90 8
= 14495 14496
all 14497
spec 23 5 3476
spec 14498 17 14499
spec 14493 1 14500
= 14486 13
= 1759 14266
spec 15 17 3476
spec 14503 5 14504
refl 19
law 14506
subst 14502 18 14488 14505 14507
subst 14487 14489 31 14501 14508
= 1 14486
+ 14141 1
+ 90 25
= 14511 14512
spec 9395 5 9396
spec 14513 1 14514
subst 14510 19 20 14515 14507
subst 14485 19 31 14509 14516
gen 14517
gen 14518
gen 14519
mp 35 14483 14520
intro 14521
+ 17 13
+ 14494 17
= 1 14524
spec 9395 1 9396
spec 14497 5 14526
refl 26
law 14528
subst 14525 26 14523 14527 14529
= 14484 1759
= 25 14314
spec 15 5 3476
spec 14532 1 14533
refl 20
law 14535
subst 14531 8 13 14534 14536
subst 14485 14523 26 14530 14537
subst 14487 20 26 14538 14515
gen 14539
gen 14540
gen 14541
mp 30 14522 14542
intro 14543
+ 18 9562
+ 17 14188
= 14545 14546
imp 21 14547
all 14548
+ 8 0
+ 5 14195
= 14550 14551
ind 21
+ 18 0
= 14554 1
= 18 25
= 1 14200
refl 14195
law 14558
subst 14557 14195 1 14217 14559
refl 8
law 14561
subst 14556 1 14195 14560 14562
add0 8
law 14564
subst 14555 8 14551 14563 14565
mp 14552 14553 14566
+ 14141 6
= 14568 1
s 19
s 14486
= 14571 1
s 20
s 14484
= 14574 1
+ 17 9
+ 90 608
= 14577 1759
= 1 14223
refl 14188
law 14580
subst 14579 14188 9 14277 14581
refl 14576
law 14583
subst 14578 9 14188 14582 14584
= 1 14577
addS 17 8
law 14587
subst 14586 14576 14573 14588 14584
subst 14575 14576 14546 14585 14589
= 14571 9562
refl 14570
law 14592
subst 14591 19 20 3476 14593
subst 14572 14573 14546 14590 14594
addS 18 1
law 14596
subst 14569 14570 14546 14595 14597
intro 14598
gen 14599
mp 14549 14567 14600
gen 14601
gen 14602
mp 24 14544 14603
intro 14604
+ 9562 5
= 14188 14606
imp 14 14607
all 14608
= 14195 2
ind 14
= 14200 1
+ 0 5
= 1 14613
spec 3 1 3476
refl 2
law 14616
subst 14614 2 1 14615 14617
subst 14612 1 2 14618 14217
mp 14610 14611 14619
= 14223 1
= 608 1
s 13
+ 6 17
= 1 14624
spec 11 1 3476
spec 10 5 14626
refl 14606
law 14628
subst 14625 14606 14623 14627 14629
= 608 9562
refl 9
law 14632
subst 14631 8 13 3476 14633
subst 14622 14623 14606 14630 14634
subst 14621 9 14606 14635 14277
intro 14636
gen 14637
mp 14609 14620 14638
gen 14639
mp 16 14605 14640
intro 14641
+ 6 9562
s 14188
= 14643 14644
imp 10 14645
all 14646
+ 9562 0
s 14195
= 14648 14649
ind 10
+ 6 0
= 14652 1
= 6 9562
refl 9562
law 14655
subst 14654 1 14195 14560 14656
add0 9562
law 14658
subst 14653 9562 14649 14657 14659
mp 14650 14651 14660
+ 115 6
= 14662 1
s 7
+ 115 5
s 14665
= 14666 1
s 9
s 608
= 14669 9562
refl 14668
law 14671
subst 14670 9 14188 14582 14672
= 14666 9562
refl 14664
law 14675
subst 14674 7 9 3476 14676
subst 14667 14668 14644 14673 14677
addS 6 1
law 14679
subst 14663 14664 14644 14678 14680
intro 14681
gen 14682
mp 14647 14661 14683
gen 14684
mp 12 14642 14685
intro 14686
+ 0 9562
= 14688 9562
imp 3 14689
all 14690
+ 0 0
= 14692 0
ind 3
add0 0
law 14695
mp 14693 14694 14696
+ 0 6
= 14698 1
s 2
s 14613
= 14701 9562
refl 14700
law 14703
subst 14702 2 1 3476 14704
addS 0 1
law 14706
subst 14699 14700 9562 14705 14707
intro 14708
gen 14709
mp 14691 14697 14710
mp 4 14687 14711"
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
