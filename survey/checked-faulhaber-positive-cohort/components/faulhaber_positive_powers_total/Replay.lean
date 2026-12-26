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
s 1
+ 66 2
= 67 6
imp 68 8
all 69
imp 70 8
+ 13 1
= 12 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 71 77
imp 78 8
v n12
= 50 80
imp 81 8
all 82
imp 83 8
* 49 22
s 85
= 43 86
imp 87 8
all 88
imp 89 8
* 2 86
+ 91 4
= 25 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 90 97
imp 98 8
v n7
s 100
* 4 101
s 102
+ 103 2
s 49
* 105 22
s 106
= 104 107
imp 108 8
all 109
imp 110 8
* 2 107
+ 112 102
= 25 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 111 118
imp 119 8
imp 99 120
imp 84 121
all 122
all 123
v n10
s 125
* 126 4
s 127
= 24 128
imp 129 8
all 130
imp 131 8
* 2 128
+ 133 22
= 12 134
imp 135 8
all 136
imp 137 8
imp 138 8
imp 132 139
imp 140 8
imp 141 8
imp 124 142
imp 143 8
imp 144 8
imp 79 145
imp 146 8
imp 147 8
all 148
imp 149 8
imp 150 8
all 151
imp 152 8
+ 12 4
s 154
+ 155 2
s 23
* 157 25
s 158
= 156 159
imp 160 8
all 161
imp 162 8
* 2 159
+ 164 154
= 44 165
imp 166 8
all 167
imp 168 8
imp 169 8
imp 163 170
imp 171 8
imp 172 8
imp 153 173
imp 174 8
imp 175 8
imp 65 176
imp 177 8
imp 178 8
all 179
imp 180 8
imp 181 8
all 182
imp 183 8
imp 48 184
all 185
imp 186 8
imp 41 187
imp 188 8
imp 189 8
imp 21 190
imp 191 8
imp 192 8
all 193
imp 194 8
imp 195 8
all 196
imp 197 8
imp 198 8
all 199
imp 200 8
all 201
all 202"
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
s 51
+ 258 1
= 259 223
imp 260 89
all 261
imp 262 89
+ 228 51
= 17 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
v n10
= 169 272
imp 273 89
all 274
imp 275 89
* 168 112
s 277
= 7 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 5
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
v n7
s 292
* 5 293
s 294
+ 295 1
s 168
* 297 112
s 298
= 296 299
imp 300 89
all 301
imp 302 89
* 1 299
+ 304 294
= 127 305
imp 306 89
all 307
imp 308 89
imp 309 89
imp 303 310
imp 311 89
imp 291 312
imp 276 313
all 314
all 315
+ 241 1
v n8
s 318
* 319 5
s 320
= 317 321
imp 322 89
all 323
imp 324 89
* 1 321
+ 326 112
= 17 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
imp 334 89
imp 316 335
imp 336 89
imp 337 89
imp 271 338
imp 339 89
imp 340 89
all 341
imp 342 89
imp 343 89
all 344
imp 345 89
s 18
+ 347 1
s 241
* 349 127
s 350
= 348 351
imp 352 89
all 353
imp 354 89
* 1 351
+ 356 18
= 248 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 355 362
imp 363 89
imp 364 89
imp 346 365
imp 366 89
imp 367 89
imp 257 368
imp 369 89
imp 370 89
all 371
imp 372 89
imp 373 89
all 374
imp 375 89
imp 240 376
all 377
imp 378 89
imp 236 379
imp 380 89
imp 381 89
imp 236 382
imp 383 89
imp 384 89
all 385
imp 386 89
imp 387 89
all 388
imp 389 89
all 390
= 169 0
imp 392 89
all 393
imp 394 89
* 5 248
s 396
+ 397 1
= 398 299
imp 399 89
all 400
imp 401 89
+ 304 396
= 127 403
imp 404 89
all 405
imp 406 89
imp 407 89
imp 402 408
imp 409 89
imp 291 410
imp 395 411
all 412
all 413
imp 271 89
imp 414 415
imp 416 89
imp 417 89
imp 271 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
all 426
= 216 17
imp 428 89
all 429
imp 430 89
= 216 5
imp 432 89
all 433
imp 434 89
= 216 69
imp 436 89
all 437
imp 438 89
imp 435 439
imp 431 440
all 441
all 442
* 112 1
= 444 17
imp 445 89
all 446
imp 447 89
= 444 69
imp 449 89
all 450
imp 451 89
imp 448 452
all 453
all 454
all 455
imp 173 108
all 457
all 458
= 25 69
imp 460 89
all 461
imp 462 89
imp 435 463
all 464
all 465
= 8 112
imp 467 89
all 468
imp 469 89
= 59 17
imp 471 89
all 472
imp 473 89
imp 470 474
imp 435 475
all 476
imp 121 89
imp 477 478
imp 479 89
imp 480 89
imp 435 481
imp 482 89
imp 483 89
all 484
imp 485 89
all 486
all 487
= 7 241
imp 489 89
all 490
imp 491 89
* 241 1
+ 493 5
= 494 17
imp 495 89
all 496
imp 497 89
imp 498 89
imp 492 499
imp 500 89
imp 501 89
all 502
imp 503 89
all 504
all 505
* 278 1
+ 507 5
= 508 127
imp 509 89
all 510
imp 511 89
imp 512 89
imp 282 513
imp 514 89
imp 515 291
all 516
all 517
all 518
all 519
imp 291 89
all 521
imp 522 89
all 523
all 524
all 525
imp 435 197
all 527
* 5 5
* 5 529
s 530
= 58 531
imp 532 89
all 533
imp 534 89
imp 435 535
all 536
* 112 17
* 538 59
* 148 70
= 539 540
all 541
all 542
all 543
all 544
= 216 127
imp 546 89
all 547
imp 548 89
= 8 127
imp 550 89
all 551
imp 552 89
= 59 248
imp 554 89
all 555
imp 556 89
imp 553 557
imp 435 558
all 559
= 25 112
imp 561 89
all 562
imp 563 89
= 7 17
imp 565 89
all 566
imp 567 89
* 168 248
s 569
* 570 5
* 241 248
s 572
* 573 1
s 574
= 571 575
imp 576 89
all 577
imp 578 89
imp 579 89
all 580
imp 581 89
imp 568 582
imp 564 583
imp 560 584
imp 549 585
all 586
all 587
all 588
all 589
s 70
* 5 591
+ 592 1
* 17 593
s 594
s 69
* 596 591
= 595 597
all 598
all 599
all 600
= 59 112
imp 602 89
all 603
imp 604 89
imp 204 605
imp 435 606
all 607
= 7 112
imp 609 89
all 610
imp 611 89
* 6 127
s 613
* 614 1
* 243 17
s 616
= 615 617
imp 618 89
all 619
imp 620 89
imp 612 621
all 622
imp 623 89
all 624
imp 625 89
imp 608 626
imp 431 627
all 628
all 629
s 493
+ 538 5
* 631 632
+ 17 633
* 1 632
+ 635 17
* 636 241
+ 637 5
= 634 638
all 639
all 640
all 641
all 642
* 243 1
= 644 5
imp 645 89
all 646
imp 647 89
+ 248 5
= 649 250
imp 650 89
all 651
imp 652 89
imp 653 89
imp 247 654
imp 655 89
imp 648 656
imp 257 657
all 658
all 659
all 660
all 661
all 662
= 216 112
imp 664 89
all 665
imp 666 89
= 59 127
imp 668 89
all 669
imp 670 89
imp 470 671
imp 435 672
all 673
= 5 250
imp 675 89
all 676
imp 677 89
imp 678 89
imp 247 679
imp 680 89
= 169 248
imp 682 89
all 683
imp 684 89
v n6
* 168 686
s 687
= 7 688
imp 689 89
all 690
imp 691 89
* 1 688
+ 693 5
= 292 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 692 699
imp 700 89
= 112 694
imp 702 89
all 703
imp 704 89
imp 705 89
imp 692 706
imp 707 89
imp 701 708
imp 685 709
all 710
all 711
imp 712 89
imp 681 713
imp 714 89
imp 715 89
all 716
imp 717 89
imp 470 718
imp 674 719
imp 667 720
all 721
all 722
all 723
all 724
imp 291 553
all 726
all 727
all 728
all 729
imp 200 568
all 731
all 732
s 127
+ 734 1
s 248
= 735 736
imp 737 89
all 738
imp 739 89
* 734 5
+ 741 112
= 742 248
* 734 1
+ 744 17
= 745 248
imp 746 204
imp 743 747
imp 740 748
all 749
all 750
all 751
all 752
all 753
all 754
= 169 241
imp 756 89
all 757
imp 758 89
+ 493 17
= 760 127
imp 761 89
all 762
imp 763 89
imp 764 89
imp 759 765
imp 766 89
= 494 127
imp 768 89
all 769
imp 770 89
imp 771 89
imp 492 772
imp 773 89
imp 774 104
imp 767 775
all 776
all 777
all 778
all 779
imp 291 515
all 781
all 782
all 783
all 784
= 7 243
imp 786 89
all 787
imp 788 89
+ 249 5
= 248 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 789 795
imp 796 89
imp 797 104
imp 257 798
all 799
all 800
all 801
all 802
all 803
= 128 5
imp 805 89
all 806
imp 807 89
* 168 127
s 809
= 7 810
imp 811 89
all 812
imp 813 89
* 1 810
+ 815 5
= 112 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 814 821
imp 822 89
imp 701 823
imp 685 824
all 825
all 826
imp 827 89
all 828
imp 829 89
imp 808 830
imp 477 831
imp 435 832
all 833
all 834
all 835
all 836
s 741
= 317 838
imp 839 89
all 840
imp 841 89
* 1 838
+ 843 112
= 17 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 842 849
imp 850 89
= 169 686
imp 852 89
all 853
imp 854 89
* 168 292
s 856
= 7 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 5
= 318 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 291
imp 855 871
all 872
all 873
imp 874 89
imp 851 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
all 883
all 884
all 885
all 886
* 168 318
s 888
= 7 889
imp 890 89
all 891
imp 892 89
v n9
* 1 889
+ 895 5
= 894 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 893 901
imp 902 89
imp 903 701
imp 685 904
all 905
all 906
= 169 112
imp 908 89
all 909
imp 910 89
= 248 816
imp 912 89
all 913
imp 914 89
imp 915 89
imp 814 916
imp 917 89
imp 918 701
imp 911 919
imp 907 920
all 921
all 922
all 923
all 924
all 925
all 926
all 927
* 5 292
s 929
+ 930 1
= 931 299
imp 932 89
all 933
imp 934 89
+ 304 929
= 127 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 935 941
imp 942 89
imp 291 943
imp 855 944
all 945
all 946
imp 851 89
imp 947 948
imp 949 89
imp 950 89
imp 271 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
s 686
= 169 960
imp 961 89
all 962
imp 963 89
imp 964 944
all 965
all 966
* 112 248
s 968
+ 969 1
s 734
* 971 5
s 972
= 970 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 968
= 17 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 986 89
imp 967 987
imp 988 89
imp 989 89
imp 271 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 959 998
all 999
all 1000
all 1001
imp 959 89
all 1003
imp 1004 89
all 1005
all 1006
* 736 5
s 1008
= 735 1009
imp 1010 89
all 1011
imp 1012 89
* 1 1009
+ 1014 127
= 17 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1013 1020
imp 1021 89
= 7 686
imp 1023 89
all 1024
imp 1025 89
v n13
= 169 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 313
all 1032
all 1033
v n11
s 1035
* 1036 5
s 1037
= 317 1038
imp 1039 89
all 1040
imp 1041 89
* 1 1038
+ 1043 112
= 17 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1042 1049
imp 1050 89
imp 1051 89
imp 1034 1052
imp 1053 89
imp 1054 89
imp 271 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 365
imp 1064 89
imp 1065 89
imp 257 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1026 1074
all 1075
imp 1076 89
imp 1022 1077
imp 1078 89
imp 1079 89
imp 236 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
= 169 318
imp 1089 89
all 1090
imp 1091 89
imp 1092 313
all 1093
all 1094
* 960 5
s 1096
= 317 1097
imp 1098 89
all 1099
imp 1100 89
* 1 1097
+ 1102 112
= 17 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1101 1108
imp 1109 89
imp 1110 89
imp 1095 1111
imp 1112 89
imp 1113 89
imp 271 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
+ 127 112
s 1123
+ 1124 1
s 736
* 1126 5
s 1127
= 1125 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 1123
= 17 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
= 7 960
imp 1142 89
all 1143
imp 1144 89
imp 1145 1074
all 1146
imp 1147 89
imp 1141 1148
imp 1149 89
imp 1150 89
imp 236 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1122 1159
imp 1088 1160
all 1161
all 1162
all 1163
all 1164
= 7 248
imp 1166 89
all 1167
imp 1168 89
v n12
= 169 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 313
all 1175
all 1176
s 272
* 1178 5
s 1179
= 317 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 112
= 17 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 89
imp 1177 1194
imp 1195 89
imp 1196 89
imp 271 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 365
imp 1206 89
imp 1207 89
imp 257 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1169 1216
all 1217
imp 1218 89
imp 851 1219
imp 1220 89
imp 1221 89
imp 236 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
= 317 973
imp 1234 89
all 1235
imp 1236 89
+ 978 112
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1237 1243
imp 1244 89
= 7 736
imp 1246 89
all 1247
imp 1248 89
imp 1249 1216
all 1250
imp 1251 89
imp 1245 1252
imp 1253 89
imp 1254 89
imp 236 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1233 1266
all 1267
= 317 223
imp 1269 89
all 1270
imp 1271 89
+ 228 112
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
= 169 1035
imp 1281 89
all 1282
imp 1283 89
imp 1284 313
all 1285
all 1286
s 894
* 1288 5
s 1289
= 317 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 112
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
imp 1303 89
imp 1287 1304
imp 1305 89
imp 1306 89
imp 271 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 365
imp 1316 89
imp 1317 89
imp 257 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 240 1326
all 1327
imp 1328 89
imp 1280 1329
imp 1330 89
imp 1331 89
imp 236 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
ind 1233
hyp
spec 1341 0 1345
spec 390 1 1345
mp 390 1346 1347
intro 1348
mp 1343 1344 1349
= 317 1128
imp 1351 89
all 1352
imp 1353 89
+ 1133 112
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1354 1360
imp 1361 89
imp 1362 1148
imp 1363 89
imp 1364 89
imp 236 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1122 89
all 1377
* 5 319
s 1379
+ 1380 1
= 1381 299
imp 1382 89
all 1383
imp 1384 89
+ 304 1379
= 127 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1385 1391
imp 1392 89
imp 291 1393
imp 855 1394
all 1395
all 1396
imp 1397 948
imp 1398 89
imp 1399 89
imp 271 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
spec 1006 6 1345
spec 1411 17 1412
= 169 894
imp 1414 89
all 1415
imp 1416 89
imp 1417 1394
all 1418
all 1419
* 293 5
s 1421
= 317 1422
imp 1423 89
all 1424
imp 1425 89
* 1 1422
+ 1427 112
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1426 1433
imp 1434 89
imp 1435 89
imp 1420 1436
imp 1437 89
imp 1438 89
imp 271 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
spec 1448 1 1345
mp 1122 1451 1345
intro 1452
mp 1450 1345 1453
intro 1454
gen 1455
mp 1378 1413 1456
intro 1457
dne 1458
s 960
* 1460 5
s 1461
= 317 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 112
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1466 1473
imp 1474 89
= 7 293
imp 1476 89
all 1477
imp 1478 89
v n14
= 169 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 313
all 1485
all 1486
s 1170
* 1488 5
s 1489
= 317 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 112
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1487 1504
imp 1505 89
imp 1506 89
imp 271 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 365
imp 1516 89
imp 1517 89
imp 257 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1479 1526
all 1527
imp 1528 89
imp 1475 1529
imp 1530 89
imp 1531 89
imp 236 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
spec 1541 8 1345
+ 736 1
= 1545 1097
imp 1546 89
all 1547
imp 1548 89
+ 1102 248
= 17 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
= 7 292
imp 1558 89
all 1559
imp 1560 89
imp 1561 1526
all 1562
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 89
imp 236 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
+ 248 112
s 1576
+ 1577 1
= 1578 1462
imp 1579 89
all 1580
imp 1581 89
+ 1467 1576
= 17 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1582 1588
imp 1589 89
imp 1590 1529
imp 1591 89
imp 1592 89
imp 236 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1447 1601
imp 1575 1602
= 735 1422
imp 1604 89
all 1605
imp 1606 89
+ 1427 127
= 17 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1607 1613
imp 1614 89
= 7 318
imp 1616 89
all 1617
imp 1618 89
v n15
= 169 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 313
all 1625
all 1626
s 1027
* 1628 5
s 1629
= 317 1630
imp 1631 89
all 1632
imp 1633 89
* 1 1630
+ 1635 112
= 17 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1634 1641
imp 1642 89
imp 1643 89
imp 1627 1644
imp 1645 89
imp 1646 89
imp 271 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 365
imp 1656 89
imp 1657 89
imp 257 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1619 1666
all 1667
imp 1668 89
imp 1615 1669
imp 1670 89
imp 1671 89
imp 236 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
* 5 1288
s 1681
+ 1682 1
= 1683 299
imp 1684 89
all 1685
imp 1686 89
+ 304 1681
= 127 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1694 89
imp 291 1695
imp 276 1696
all 1697
all 1698
imp 1699 335
imp 1700 89
imp 1701 89
imp 271 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
s 293
* 1711 5
s 1712
= 1125 1713
imp 1714 89
all 1715
imp 1716 89
* 1 1713
+ 1718 1123
= 17 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1717 1724
imp 1725 89
= 7 319
imp 1727 89
all 1728
imp 1729 89
imp 1730 1666
all 1731
imp 1732 89
imp 1726 1733
imp 1734 89
imp 1735 89
imp 236 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1710 1744
imp 1680 1745
all 1746
v n16
= 169 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 313
all 1753
all 1754
s 1480
* 1756 5
s 1757
= 317 1758
imp 1759 89
all 1760
imp 1761 89
* 1 1758
+ 1763 112
= 17 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
imp 1771 89
imp 1755 1772
imp 1773 89
imp 1774 89
imp 271 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 365
imp 1784 89
imp 1785 89
imp 257 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1026 1794
all 1795
imp 1796 89
imp 1022 1797
imp 1798 89
imp 1799 89
imp 236 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1145 1794
all 1809
imp 1810 89
imp 1141 1811
imp 1812 89
imp 1813 89
imp 236 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1315 1822
imp 1808 1823
all 1824
all 1825
spec 1164 112 1345
spec 1826 17 1827
spec 1747 5 1828
spec 1603 1 1829
mp 1088 1830 1345
mp 1122 1831 1345
mp 1159 1544 1832
intro 1833
mp 1543 1345 1834
intro 1835
gen 1836
mp 1378 1459 1837
intro 1838
dne 1839
mp 1376 1345 1840
intro 1841
gen 1842
mp 1232 1345 1843
intro 1844
dne 1845
intro 1846
gen 1847
mp 1268 1350 1848
gen 1849
intro 1850
+ 248 127
s 1852
+ 1853 1
= 1854 1462
imp 1855 89
all 1856
imp 1857 89
+ 1467 1852
= 17 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1858 1864
imp 1865 89
imp 1866 1529
imp 1867 89
imp 1868 89
imp 236 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
+ 686 248
s 1878
+ 1879 1
= 1880 1713
imp 1881 89
all 1882
imp 1883 89
+ 1718 1878
= 17 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
imp 1892 1733
imp 1893 89
imp 1894 89
imp 236 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
= 169 1288
imp 1904 89
all 1905
imp 1906 89
= 7 570
imp 1908 89
all 1909
imp 1910 89
* 1 570
+ 1912 5
= 686 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1911 1918
imp 1919 89
imp 1920 291
imp 1907 1921
all 1922
all 1923
imp 1924 89
imp 1892 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
s 319
* 1933 5
s 1934
= 317 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 112
= 17 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1939 1946
imp 1947 89
= 169 1178
imp 1949 89
all 1950
imp 1951 89
imp 701 291
imp 1952 1953
all 1954
all 1955
imp 1956 89
imp 1948 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
+ 112 17
= 894 863
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 861 1971
imp 1972 89
imp 1973 291
imp 855 1974
all 1975
all 1976
imp 1977 89
imp 851 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
all 1986
all 1987
spec 886 5 1345
spec 1988 1 1989
spec 884 734 1990
spec 1965 1966 1991
+ 292 686
s 1993
+ 1994 1
= 1995 1935
imp 1996 89
all 1997
imp 1998 89
+ 1940 1993
= 17 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1999 2005
imp 2006 89
= 7 1288
imp 2008 89
all 2009
imp 2010 89
imp 2011 1794
all 2012
imp 2013 89
imp 2007 2014
imp 2015 89
imp 2016 89
imp 236 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
+ 318 292
s 2026
+ 2027 1
s 1288
* 2029 5
s 2030
= 2028 2031
imp 2032 89
all 2033
imp 2034 89
* 1 2031
+ 2036 2026
= 17 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2035 2042
imp 2043 89
= 7 1178
imp 2045 89
all 2046
imp 2047 89
v n17
= 169 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 313
all 2054
all 2055
s 1620
* 2057 5
s 2058
= 317 2059
imp 2060 89
all 2061
imp 2062 89
* 1 2059
+ 2064 112
= 17 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2063 2070
imp 2071 89
imp 2072 89
imp 2056 2073
imp 2074 89
imp 2075 89
imp 271 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 365
imp 2085 89
imp 2086 89
imp 257 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2048 2095
all 2096
imp 2097 89
imp 2044 2098
imp 2099 89
imp 2100 89
imp 236 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
= 112 229
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 227 2114
imp 2115 89
= 112 2000
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 1999 2121
imp 2122 89
= 686 250
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 247 2128
imp 2129 89
= 686 357
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 355 2135
imp 2136 89
imp 2137 89
imp 1783 2138
imp 2139 89
imp 2140 89
imp 2130 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2011 2149
all 2150
imp 2151 89
imp 2123 2152
imp 2153 89
imp 2154 89
imp 2116 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
spec 2107 5 1345
spec 2158 1 1345
* 51 112
s 2163
= 216 2164
imp 2165 89
all 2166
imp 2167 89
* 1 2164
+ 2169 0
= 127 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2168 2175
imp 2176 89
= 216 293
imp 2178 89
all 2179
imp 2180 89
= 216 319
imp 2182 89
all 2183
imp 2184 89
* 51 127
s 2186
= 7 2187
imp 2188 89
all 2189
imp 2190 89
* 1 2187
+ 2192 5
= 248 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2191 2198
imp 2199 89
* 51 17
s 2201
= 7 2202
imp 2203 89
all 2204
imp 2205 89
* 1 2202
+ 2207 5
= 112 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
imp 2206 2213
imp 2214 89
imp 2200 2215
imp 2185 2216
spec 1923 0 1345
spec 2217 0 2218
spec 220 686 1345
mp 2181 2219 2220
mp 2177 2221 1345
mp 236 1345 2222
mp 1892 1345 1345
= 1 292
imp 2225 89
* 241 686
s 2227
= 169 2228
imp 2229 89
all 2230
imp 2231 89
* 1 2228
+ 2233 17
= 292 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
* 349 686
s 2242
= 348 2243
imp 2244 89
all 2245
imp 2246 89
* 1 2243
+ 2248 18
= 292 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2247 2254
imp 2255 89
imp 2256 89
imp 1655 2257
imp 2258 89
imp 2259 89
imp 2241 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
= 7 894
imp 2268 89
all 2269
imp 2270 89
* 241 292
s 2272
= 169 2273
imp 2274 89
all 2275
imp 2276 89
* 1 2273
+ 2278 17
= 318 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2277 2284
imp 2285 89
* 349 292
s 2287
= 348 2288
imp 2289 89
all 2290
imp 2291 89
* 1 2288
+ 2293 18
= 318 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2292 2299
imp 2300 89
imp 2301 89
imp 1783 2302
imp 2303 89
imp 2304 89
imp 2286 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2271 2313
spec 2314 1 1345
mp 1619 2315 1345
* 734 248
s 2317
= 169 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 17
= 686 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
imp 1752 1394
all 2332
all 2333
imp 2334 1772
imp 2335 89
imp 2336 89
imp 271 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
* 971 248
s 2346
= 348 2347
imp 2348 89
all 2349
imp 2350 89
* 1 2347
+ 2352 18
= 686 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2351 2358
imp 2359 89
imp 2360 89
imp 2345 2361
imp 2362 89
imp 2363 89
imp 2331 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
* 736 686
s 2373
= 169 2374
imp 2375 89
all 2376
imp 2377 89
* 1 2374
+ 2379 17
= 292 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2378 2385
imp 2386 89
imp 2053 1696
all 2388
all 2389
imp 2390 2073
imp 2391 89
imp 2392 89
imp 271 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
* 1126 686
s 2402
= 348 2403
imp 2404 89
all 2405
imp 2406 89
* 1 2403
+ 2408 18
= 292 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2407 2414
imp 2415 89
imp 2416 89
imp 2401 2417
imp 2418 89
imp 2419 89
imp 2387 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
= 317 2318
imp 2429 89
all 2430
imp 2431 89
+ 2323 112
= 686 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2432 2438
imp 2439 89
s 135
+ 2441 1
= 2442 2347
imp 2443 89
all 2444
imp 2445 89
+ 2352 135
= 686 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 2454 89
imp 2345 2455
imp 2456 89
imp 2457 89
imp 2440 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
spec 2426 5 1345
spec 2461 1 1345
= 317 1178
imp 2466 89
all 2467
imp 2468 89
= 735 1036
imp 2470 89
all 2471
imp 2472 89
* 734 292
s 2474
= 7 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 5
= 318 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
= 7 2318
imp 2489 89
all 2490
imp 2491 89
+ 2323 5
= 686 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
imp 2488 2500
imp 2473 2501
= 169 1488
imp 2503 89
all 2504
imp 2505 89
imp 2506 904
all 2507
spec 2508 17 1345
spec 2502 5 2509
mp 2469 2510 1345
mp 2241 2511 1345
mp 257 1345 2512
mp 1655 1345 1345
+ 349 1
= 2515 1178
imp 2516 89
all 2517
imp 2518 89
+ 971 1
= 2520 1036
imp 2521 89
all 2522
imp 2523 89
* 971 292
s 2525
= 7 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 5
= 318 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
= 7 2347
imp 2540 89
all 2541
imp 2542 89
+ 2352 5
= 686 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2543 2549
imp 2550 89
imp 2539 2551
imp 2524 2552
spec 2508 168 1345
spec 2553 8 2554
= 317 272
imp 2556 89
all 2557
imp 2558 89
= 735 5
imp 2560 89
all 2561
imp 2562 89
= 2520 6
imp 2564 89
all 2565
imp 2566 89
imp 2563 2567
spec 175 168 1345
spec 2568 894 2569
mp 2559 2570 1345
mp 2519 2555 2571
mp 2256 2572 1345
mp 364 2514 2573
intro 2574
mp 1657 2513 2575
intro 2576
mp 1660 2465 2577
intro 2578
mp 2463 2464 2579
intro 2580
intro 2581
mp 2256 1345 1345
intro 2583
intro 2584
mp 2258 1345 2585
intro 2586
dne 2587
mp 2256 2582 2588
intro 2589
intro 2514
intro 2591
mp 2258 1345 2592
intro 2593
dne 2594
mp 1655 2590 2595
intro 2596
mp 2259 1345 1345
intro 2598
intro 2599
mp 2261 1345 2600
intro 2601
dne 2602
mp 2259 2597 2603
intro 2604
mp 2241 1345 1345
intro 2606
intro 2607
mp 2261 1345 2608
intro 2609
dne 2610
mp 2241 2605 2611
intro 2612
mp 2262 2613 1345
mp 2428 1345 2614
intro 2615
gen 2616
mp 2264 1345 2617
intro 2618
dne 2619
mp 2372 1345 2620
intro 2621
gen 2622
mp 2267 2316 2623
intro 2624
dne 2625
intro 2626
= 8 318
imp 2628 89
all 2629
imp 2630 89
spec 210 1 1345
spec 209 292 2632
spec 458 1 1345
spec 457 292 2634
mp 1730 2635 1345
mp 2631 2633 2636
mp 2226 2637 1345
mp 1619 2627 2638
mp 1666 1345 2639
intro 2640
= 169 573
imp 2642 89
all 2643
imp 2644 89
* 1 573
+ 2646 17
= 686 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2645 2652
imp 2653 89
* 349 248
s 2655
= 348 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 18
= 686 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
imp 1783 2670
imp 2671 89
imp 2672 89
imp 2654 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
= 1 5
refl 1
law 2683
subst 2682 1 292 1345 2684
+ 319 1
* 1288 112
s 2687
= 2686 2688
imp 2689 89
all 2690
imp 2691 89
* 1 2688
+ 2693 318
= 127 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 2692 2699
imp 2700 89
* 5 1628
s 2702
+ 2703 1
= 2704 299
imp 2705 89
all 2706
imp 2707 89
+ 304 2702
= 127 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2708 2714
imp 2715 89
imp 291 2716
imp 1484 2717
all 2718
all 2719
imp 2720 1504
imp 2721 89
imp 2722 89
imp 271 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
+ 318 5
s 2732
+ 2733 1
* 2029 112
s 2735
= 2734 2736
imp 2737 89
all 2738
imp 2739 89
* 1 2736
+ 2741 2732
= 127 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2740 2747
imp 2748 89
imp 2749 89
imp 2731 2750
imp 2751 89
imp 2752 89
imp 2701 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
* 1178 127
s 2759
= 169 2760
imp 2761 89
all 2762
imp 2763 89
* 1 2760
+ 2765 17
= 248 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2764 2771
imp 2772 89
* 5 1756
s 2774
+ 2775 1
= 2776 299
imp 2777 89
all 2778
imp 2779 89
+ 304 2774
= 127 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2787 89
imp 291 2788
imp 1624 2789
all 2790
all 2791
imp 2792 1644
imp 2793 89
imp 2794 89
imp 271 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
s 1178
* 2804 127
s 2805
= 348 2806
imp 2807 89
all 2808
imp 2809 89
* 1 2806
+ 2811 18
= 248 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2810 2817
imp 2818 89
imp 2819 89
imp 2803 2820
imp 2821 89
imp 2822 89
imp 2773 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
spec 2829 686 1345
+ 293 1
* 319 17
s 2832
= 2831 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 292
= 112 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
* 5 1488
s 2847
+ 2848 1
= 2849 299
imp 2850 89
all 2851
imp 2852 89
+ 304 2847
= 127 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2853 2859
imp 2860 89
imp 291 2861
imp 1031 2862
all 2863
all 2864
= 2686 1038
imp 2866 89
all 2867
imp 2868 89
+ 1043 318
= 17 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2869 2875
imp 2876 89
imp 2877 89
imp 2865 2878
imp 2879 89
imp 2880 89
imp 271 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
* 1933 17
s 2890
= 1995 2891
imp 2892 89
all 2893
imp 2894 89
* 1 2891
+ 2896 1993
= 112 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2895 2902
imp 2903 89
imp 2904 89
imp 2889 2905
imp 2906 89
imp 2907 89
imp 2846 2908
imp 2909 89
spec 2756 248 1345
* 319 127
s 2912
= 2831 2913
imp 2914 89
all 2915
imp 2916 89
* 1 2913
+ 2918 292
= 248 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2917 2924
imp 2925 89
= 2686 319
imp 2927 89
all 2928
imp 2929 89
+ 1288 1
= 2931 1288
imp 2932 89
all 2933
imp 2934 89
* 1288 248
s 2936
= 7 2937
imp 2938 89
all 2939
imp 2940 89
* 1 2937
+ 2942 5
= 686 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2941 2948
imp 2949 89
= 7 2688
imp 2951 89
all 2952
imp 2953 89
+ 2693 5
= 127 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
imp 2950 2962
imp 2935 2963
imp 701 918
imp 1952 2965
all 2966
spec 2967 292 1345
spec 2964 686 2968
spec 92 293 1345
mp 2930 2969 2970
mp 2926 2971 1345
mp 2846 1345 2972
mp 2889 1345 1345
mp 2904 2974 1345
intro 2975
mp 2907 2973 2976
intro 2977
mp 2910 2911 2978
intro 2979
mp 2758 2830 2980
intro 2981
subst 2681 292 1 2685 2982
mp 1666 1345 2983
intro 2984
mp 2226 2641 2985
intro 2986
dne 2987
intro 2988
gen 2989
mp 1732 2224 2990
intro 2991
mp 1894 2223 2992
intro 2993
mp 1897 2162 2994
intro 2995
mp 2160 2161 2996
intro 2997
intro 2998
mp 1924 1345 1345
intro 3000
intro 3001
mp 1926 1345 3002
intro 3003
dne 3004
mp 1924 2999 3005
intro 3006
intro 2224
intro 3008
mp 1926 1345 3009
intro 3010
dne 3011
mp 1892 3007 3012
intro 3013
mp 1927 3014 1345
mp 2109 1345 3015
intro 3016
gen 3017
mp 1929 1345 3018
intro 3019
dne 3020
mp 2025 1345 3021
intro 3022
gen 3023
mp 1932 1992 3024
intro 3025
dne 3026
intro 3027
mp 1076 1345 1345
intro 3029
intro 3030
mp 1078 1345 3031
intro 3032
dne 3033
mp 1076 3028 3034
intro 3035
mp 1022 1345 1345
intro 3037
intro 3038
mp 1078 1345 3039
intro 3040
dne 3041
mp 1022 3036 3042
intro 3043
mp 1079 1345 1345
intro 3045
intro 3046
mp 1081 1345 3047
intro 3048
dne 3049
mp 1079 3044 3050
intro 3051
mp 236 1345 1345
intro 3053
intro 3054
mp 1081 1345 3055
intro 3056
dne 3057
mp 236 3052 3058
intro 3059
mp 1082 3060 1345
mp 1903 1345 3061
intro 3062
gen 3063
mp 1084 1345 3064
intro 3065
dne 3066
mp 1877 1345 3067
intro 3068
gen 3069
mp 1087 1345 3070
intro 3071
dne 3072
intro 3073
intro 3074
gen 3075
gen 3076
gen 3077
gen 3078
mp 1165 1851 3079
intro 3080
imp 1245 89
imp 967 3082
imp 3083 89
imp 3084 89
imp 271 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 1005 3096
all 3097
* 5 686
s 3099
+ 3100 1
= 3101 299
imp 3102 89
all 3103
imp 3104 89
+ 304 3099
= 127 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3105 3111
imp 3112 89
imp 291 3113
imp 395 3114
all 3115
all 3116
imp 1280 89
imp 3117 3118
imp 3119 89
imp 3120 89
imp 271 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
ind 1005
spec 3130 51 1345
spec 426 1 1345
mp 426 3134 3135
intro 3136
mp 3132 3133 3137
= 169 293
imp 3139 89
all 3140
imp 3141 89
* 5 318
s 3143
+ 3144 1
= 3145 299
imp 3146 89
all 3147
imp 3148 89
+ 304 3143
= 127 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3149 3155
imp 3156 89
imp 291 3157
imp 3142 3158
all 3159
all 3160
imp 1362 89
imp 3161 3162
imp 3163 89
imp 3164 89
imp 271 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
* 1 17
spec 3174 3177 1345
= 169 292
imp 3179 89
all 3180
imp 3181 89
imp 3182 3158
all 3183
all 3184
= 317 1009
imp 3186 89
all 3187
imp 3188 89
+ 1014 112
= 17 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3189 3195
imp 3196 89
imp 3197 89
imp 3185 3198
imp 3199 89
imp 3200 89
imp 271 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
* 112 686
s 3210
+ 3211 1
= 3212 1128
imp 3213 89
all 3214
imp 3215 89
+ 1133 3210
= 17 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3216 3222
imp 3223 89
imp 3224 89
imp 3161 3225
imp 3226 89
imp 3227 89
imp 271 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3209 3236
* 5 894
s 3238
+ 3239 1
= 3240 299
imp 3241 89
all 3242
imp 3243 89
+ 304 3238
= 127 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
imp 291 3252
imp 855 3253
all 3254
all 3255
imp 3256 948
imp 3257 89
imp 3258 89
imp 271 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 964 3253
all 3268
all 3269
* 112 292
s 3271
+ 3272 1
= 3273 973
imp 3274 89
all 3275
imp 3276 89
+ 978 3271
= 17 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3277 3283
imp 3284 89
imp 3285 89
imp 3270 3286
imp 3287 89
imp 3288 89
imp 271 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3267 3297
all 3298
spec 1001 17 1345
spec 3299 5 3300
spec 3237 1 3301
mp 959 3302 1345
mp 998 3178 3303
intro 3304
mp 3176 1345 3305
intro 3306
gen 3307
mp 1004 1345 3308
intro 3309
dne 3310
intro 3311
gen 3312
mp 3098 3138 3313
gen 3314
mp 1007 3081 3315
intro 3316
* 127 686
s 3318
+ 3319 1
= 3320 1128
imp 3321 89
all 3322
imp 3323 89
+ 1133 3318
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 89
imp 3161 3333
imp 3334 89
imp 3335 89
imp 271 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
= 169 319
imp 3345 89
all 3346
imp 3347 89
imp 3348 3253
all 3349
all 3350
* 248 292
s 3352
+ 3353 1
= 3354 1462
imp 3355 89
all 3356
imp 3357 89
+ 1467 3352
= 17 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3358 3364
imp 3365 89
imp 3366 89
imp 3351 3367
imp 3368 89
imp 3369 89
imp 271 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3348 1921
all 3379
all 3380
imp 3381 89
imp 3366 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
= 317 1713
imp 3390 89
all 3391
imp 3392 89
+ 1718 112
= 17 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3393 3399
imp 3400 89
imp 1907 1953
all 3402
all 3403
imp 3404 89
imp 3401 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
* 17 127
spec 884 241 1990
spec 3413 3414 3415
* 5 272
s 3417
+ 3418 1
= 3419 299
imp 3420 89
all 3421
imp 3422 89
+ 304 3417
= 127 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3423 3429
imp 3430 89
imp 291 3431
imp 1907 3432
all 3433
all 3434
* 686 318
s 3436
+ 3437 1
= 3438 1713
imp 3439 89
all 3440
imp 3441 89
+ 1718 3436
= 17 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3442 3448
imp 3449 89
imp 3450 89
imp 3435 3451
imp 3452 89
imp 3453 89
imp 271 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
* 5 1035
s 3463
+ 3464 1
= 3465 299
imp 3466 89
all 3467
imp 3468 89
+ 304 3463
= 127 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3469 3475
imp 3476 89
imp 291 3477
imp 1952 3478
all 3479
all 3480
* 292 894
s 3482
+ 3483 1
= 3484 1935
imp 3485 89
all 3486
imp 3487 89
+ 1940 3482
= 17 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 3488 3494
imp 3495 89
imp 3496 89
imp 3481 3497
imp 3498 89
imp 3499 89
imp 271 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
= 112 264
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 263 3513
imp 3514 89
= 248 284
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 282 3520
imp 3521 89
= 248 3424
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3423 3527
imp 3528 89
imp 3522 3529
imp 1907 3530
all 3531
all 3532
= 112 3443
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3442 3538
imp 3539 89
imp 3540 89
imp 3533 3541
imp 3542 89
imp 3543 89
imp 3515 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
spec 3506 5 1345
spec 3547 1 1345
= 259 2164
imp 3552 89
all 3553
imp 3554 89
+ 2169 51
= 127 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3555 3561
imp 3562 89
= 216 960
imp 3564 89
all 3565
imp 3566 89
imp 2181 2216
spec 3380 0 1345
spec 3568 51 3569
spec 220 248 1345
mp 3567 3570 3571
mp 3563 3572 1345
mp 271 1345 3573
= 5 292
imp 3575 89
* 297 248
s 3577
= 3240 3578
imp 3579 89
all 3580
imp 3581 89
* 1 3578
+ 3583 3238
= 686 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3582 3589
imp 3590 89
+ 297 1
= 3592 319
imp 3593 89
all 3594
imp 3595 89
= 2515 1288
imp 3597 89
all 3598
imp 3599 89
= 7 2243
imp 3601 89
all 3602
imp 3603 89
+ 2248 5
= 292 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
= 7 351
imp 3613 89
all 3614
imp 3615 89
+ 356 5
= 248 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3616 3622
imp 3623 89
imp 3612 3624
imp 3600 3625
* 1 318
imp 870 1920
imp 1952 3628
all 3629
spec 3630 6 1345
spec 3626 3627 3631
= 317 5
imp 3633 89
all 3634
imp 3635 89
= 2515 6
imp 3637 89
all 3638
imp 3639 89
imp 3636 3640
spec 175 6 1345
spec 3641 292 3642
mp 1092 3643 1345
mp 3596 3632 3644
= 317 894
imp 3646 89
all 3647
imp 3648 89
= 7 2228
imp 3650 89
all 3651
imp 3652 89
+ 2233 5
= 292 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3653 3659
imp 3660 89
= 3419 2243
imp 3662 89
all 3663
imp 3664 89
+ 2248 3417
= 292 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3665 3671
imp 3672 89
imp 3661 3673
imp 3649 3674
* 297 292
s 3676
= 3465 3677
imp 3678 89
all 3679
imp 3680 89
* 1 3677
+ 3682 3463
= 318 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3681 3688
imp 3689 89
imp 870 3690
imp 276 3691
all 3692
spec 3693 5 1345
spec 3675 1 3694
mp 1092 3695 1345
all 3630
= 169 1036
imp 3698 89
all 3699
imp 3700 89
imp 3701 904
all 3702
all 3703
= 317 1288
imp 3705 89
all 3706
imp 3707 89
imp 797 3661
imp 3708 3709
imp 3704 3710
* 168 894
s 3712
= 7 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 5
= 272 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
imp 3726 870
imp 2506 3727
all 3728
all 3729
imp 1920 870
imp 1952 3731
imp 3730 3732
all 3733
* 168 272
s 3735
= 7 3736
imp 3737 89
all 3738
imp 3739 89
* 1 3736
+ 3741 5
= 1035 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3740 3747
imp 3748 89
imp 3749 903
imp 685 3750
all 3751
all 3752
imp 701 903
imp 911 3754
imp 3753 3755
all 3756
all 3757
* 168 1035
s 3759
= 7 3760
imp 3761 89
all 3762
imp 3763 89
* 1 3760
+ 3765 5
= 1170 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3764 3771
imp 3772 89
= 272 694
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 692 3778
imp 3779 89
imp 3773 3780
imp 685 3781
all 3782
all 3783
= 318 816
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 814 3789
imp 3790 89
imp 3791 3726
imp 911 3792
imp 3784 3793
all 3794
all 3795
all 3796
* 168 1170
s 3798
= 7 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 5
= 1027 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
imp 3812 701
imp 685 3813
all 3814
all 3815
imp 918 3749
imp 911 3817
imp 3816 3818
all 3819
all 3820
all 3821
all 3822
= 1480 896
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 893 3828
imp 3829 89
imp 3830 701
imp 685 3831
all 3832
all 3833
= 1170 694
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 692 3839
imp 3840 89
imp 918 3841
imp 911 3842
imp 3834 3843
all 3844
all 3845
all 3846
all 3847
all 3848
spec 927 248 1345
spec 3849 127 3850
spec 3823 112 3851
spec 3797 17 3852
spec 3758 293 3853
spec 3734 5 3854
spec 3711 1 3855
mp 3697 3856 1345
mp 3348 3857 1345
mp 291 3858 1345
mp 1920 3696 3859
mp 3591 3645 3860
intro 3861
= 25 318
imp 3863 89
all 3864
imp 3865 89
= 17 1
imp 3867 89
imp 3868 3636
imp 121 3869
spec 210 5 1345
spec 3870 292 3871
= 317 6
imp 3873 89
all 3874
imp 3875 89
imp 3876 121
spec 458 5 1345
spec 3877 292 3878
mp 3348 3879 1345
mp 3866 3872 3880
mp 3576 3881 1345
mp 1092 3862 3882
mp 3252 1345 3883
intro 3884
* 17 272
s 3886
+ 3887 1
s 6
* 3889 127
s 3890
= 3888 3891
imp 3892 89
all 3893
imp 3894 89
* 1 3891
+ 3896 3886
= 248 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3895 3902
imp 3903 89
= 1 17
refl 5
law 3906
subst 3905 5 292 1345 3907
* 2029 127
s 3909
= 3419 3910
imp 3911 89
all 3912
imp 3913 89
* 1 3910
+ 3915 3417
= 248 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3914 3921
imp 3922 89
* 319 112
s 3924
= 7 3925
imp 3926 89
all 3927
imp 3928 89
* 1 3925
+ 3930 5
= 127 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3929 3936
imp 3937 89
= 2831 3925
imp 3939 89
all 3940
imp 3941 89
+ 3930 292
= 127 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3942 3948
imp 3949 89
* 1288 127
s 3951
= 2686 3952
imp 3953 89
all 3954
imp 3955 89
* 1 3952
+ 3957 318
= 248 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3956 3963
imp 3964 89
= 7 3952
imp 3966 89
all 3967
imp 3968 89
+ 3957 5
= 248 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3969 3975
imp 3976 89
= 292 1
imp 3977 3978
imp 3965 3979
* 1178 248
s 3981
= 169 3982
imp 3983 89
all 3984
imp 3985 89
* 1 3982
+ 3987 17
= 686 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3986 3993
imp 3994 89
= 7 3982
imp 3996 89
all 3997
imp 3998 89
+ 3987 5
= 686 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3999 4005
imp 4006 89
imp 4007 104
imp 3995 4008
all 4009
imp 3661 104
imp 2241 4011
all 4012
all 4013
= 318 250
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 247 4019
imp 4020 89
= 318 790
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 789 4026
imp 4027 89
imp 4028 104
imp 4021 4029
all 4030
all 4031
all 4032
spec 803 112 1345
spec 4033 17 4034
spec 4014 292 4035
spec 4010 686 4036
spec 3980 1 4037
* 319 248
s 4039
= 2831 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 292
= 686 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
* 1288 686
s 4054
= 7 4055
imp 4056 89
all 4057
imp 4058 89
* 1 4055
+ 4060 5
= 292 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4059 4066
imp 4067 89
imp 4068 3977
imp 2935 4069
spec 3630 292 1345
spec 4070 686 4071
mp 2930 4072 2970
mp 4053 4073 1345
mp 3950 4038 4074
= 169 614
imp 4076 89
all 4077
imp 4078 89
* 1 614
+ 4080 17
= 248 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
subst 4088 5 292 1345 1345
mp 3938 4075 4089
subst 3923 686 1 4090 1345
subst 3904 292 5 3908 4091
mp 3252 1345 4092
intro 4093
mp 3576 3885 4094
intro 4095
dne 4096
intro 4097
intro 4098
gen 4099
gen 4100
mp 3351 1345 4101
mp 3366 4102 1345
intro 4103
mp 3369 3574 4104
intro 4105
mp 3372 3551 4106
intro 4107
mp 3549 3550 4108
intro 4109
intro 4110
mp 3381 1345 1345
intro 4112
intro 4113
mp 3383 1345 4114
intro 4115
dne 4116
mp 3381 4111 4117
intro 4118
mp 3366 1345 1345
intro 4120
intro 4121
mp 3383 1345 4122
intro 4123
dne 4124
mp 3366 4119 4125
intro 4126
mp 3384 4127 1345
mp 3508 1345 4128
intro 4129
gen 4130
mp 3386 1345 4131
intro 4132
dne 4133
mp 3462 1345 4134
intro 4135
gen 4136
mp 3389 3416 4137
intro 4138
dne 4139
intro 4140
mp 851 1345 1345
intro 4142
intro 4143
mp 949 1345 4144
intro 4145
dne 4146
mp 851 4141 4147
intro 4148
mp 947 1345 1345
intro 4150
intro 4151
mp 949 1345 4152
intro 4153
dne 4154
mp 947 4149 4155
intro 4156
mp 950 1345 1345
intro 4158
intro 4159
mp 952 1345 4160
intro 4161
dne 4162
mp 950 4157 4163
intro 4164
mp 271 1345 1345
intro 4166
intro 4167
mp 952 1345 4168
intro 4169
dne 4170
mp 271 4165 4171
intro 4172
mp 953 4173 1345
mp 3378 1345 4174
intro 4175
gen 4176
mp 955 1345 4177
intro 4178
dne 4179
mp 3344 1345 4180
intro 4181
gen 4182
mp 958 1345 4183
intro 4184
dne 4185
intro 4186
gen 4187
gen 4188
gen 4189
mp 1002 3317 4190
intro 4191
= 7 2273
imp 4193 89
all 4194
imp 4195 89
+ 2278 5
= 318 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 4204 89
all 4205
imp 903 89
all 4207
imp 4208 89
= 272 284
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 282 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
all 4219
spec 525 686 1345
spec 4220 248 4221
spec 4209 5 4222
* 734 318
s 4224
= 7 4225
imp 4226 89
all 4227
imp 4228 89
* 1 4225
+ 4230 5
= 894 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4229 4236
imp 4237 89
= 7 573
imp 4239 89
all 4240
imp 4241 89
+ 2646 5
= 686 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4242 4248
imp 4249 89
* 734 686
s 4251
= 169 4252
imp 4253 89
all 4254
imp 4255 89
* 1 4252
+ 4257 17
= 292 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4256 4263
imp 4264 89
= 7 4252
imp 4266 89
all 4267
imp 4268 89
+ 4257 5
= 292 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4269 4275
imp 4276 89
imp 4277 104
imp 4265 4278
* 736 292
s 4280
= 169 4281
imp 4282 89
all 4283
imp 4284 89
* 1 4281
+ 4286 17
= 318 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4285 4292
imp 4293 89
= 7 4281
imp 4295 89
all 4296
imp 4297 89
+ 4286 5
= 318 4299
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 4298 4304
imp 4305 89
imp 4306 104
imp 4294 4307
all 4308
* 241 318
s 4310
= 169 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 17
= 894 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
= 7 4311
imp 4325 89
all 4326
imp 4327 89
+ 4316 5
= 894 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4328 4334
imp 4335 89
imp 4336 104
imp 4324 4337
all 4338
all 4339
= 272 250
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 247 4345
imp 4346 89
= 272 790
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 789 4352
imp 4353 89
imp 4354 104
imp 4347 4355
all 4356
all 4357
all 4358
spec 803 248 1345
spec 4359 127 4360
spec 4340 17 4361
spec 4309 1 4362
spec 4279 5 4363
= 317 127
imp 4365 89
all 4366
imp 4367 89
= 735 248
imp 4369 89
all 4370
imp 4371 89
imp 4238 4277
imp 4372 4373
imp 855 3727
all 4375
spec 4376 17 1345
spec 4374 1 4377
mp 4368 4378 1345
mp 4204 4379 1345
mp 4250 4364 4380
mp 2654 4381 1345
subst 4238 1 5 4382 1345
mp 2286 1345 4383
intro 4384
gen 4385
mp 4206 4223 4386
intro 4387
dne 4388
intro 4389
intro 4390
intro 4391
gen 4392
gen 4393
gen 4394
gen 4395
gen 4396
gen 4397
gen 4398
mp 928 4192 4399
intro 4400
imp 553 474
imp 435 4402
all 4403
+ 248 17
+ 4405 1
= 4406 5
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4404 4411
imp 4412 89
imp 4413 89
imp 435 4414
imp 4415 89
imp 4416 89
all 4417
+ 686 112
+ 4419 1
= 4420 5
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 477 4425
imp 4426 89
imp 4427 89
imp 435 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
spec 487 113 1345
spec 4433 5 4434
imp 903 291
imp 3182 4436
all 4437
all 4438
imp 4439 89
imp 1022 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 870 823
imp 855 4449
all 4450
all 4451
imp 4452 89
all 4453
+ 248 1
= 4455 5
imp 4456 89
all 4457
imp 4458 89
= 8 248
imp 4460 89
all 4461
imp 4462 89
imp 4463 474
imp 435 4464
all 4465
+ 686 1
= 4467 5
imp 4468 89
all 4469
imp 4470 89
imp 903 823
imp 3182 4472
all 4473
all 4474
imp 4475 89
all 4476
imp 4477 89
imp 4471 4478
imp 4466 4479
imp 435 4480
+ 292 1
= 4482 5
imp 4483 89
all 4484
imp 4485 89
imp 3726 823
imp 685 4487
all 4488
all 4489
imp 4490 89
all 4491
imp 4492 89
imp 4486 4493
imp 477 4494
imp 435 4495
all 4496
+ 318 1
= 4498 5
imp 4499 89
all 4500
imp 4501 89
= 1035 694
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 692 4507
imp 4508 89
imp 4509 823
imp 685 4510
all 4511
all 4512
imp 4513 89
all 4514
imp 4515 89
imp 4502 4516
imp 477 4517
imp 435 4518
all 4519
all 4520
spec 836 127 1345
spec 4521 112 4522
spec 4497 17 4523
spec 4481 1 4524
mp 435 4525 1345
mp 4404 4526 1345
= 4455 4405
imp 4528 89
all 4529
imp 4530 89
= 4467 4419
imp 4532 89
all 4533
imp 4534 89
imp 4424 4471
imp 4535 4536
= 4482 17
imp 4538 89
all 4539
imp 4540 89
imp 108 4486
imp 4541 4542
all 4543
+ 127 5
spec 125 127 1345
spec 4544 4545 4546
spec 4537 1 4547
= 4545 4545
spec 4529 5 1345
refl 4545
law 4551
mp 4549 4550 4552
intro 4553
mp 4531 4548 4554
mp 4410 4555 1345
mp 4459 4527 4556
imp 3726 291
imp 1092 4558
all 4559
all 4560
imp 4561 89
imp 1557 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
* 736 112
s 4571
= 735 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 127
= 5 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
= 127 1913
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 1911 4590
imp 4591 89
= 112 1913
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 1911 4597
imp 4598 89
imp 4592 4599
imp 3182 4600
all 4601
all 4602
imp 4603 89
imp 4585 4604
imp 4605 89
imp 4606 89
all 4607
imp 4463 605
imp 435 4609
all 4610
= 8 686
imp 4612 89
all 4613
imp 4614 89
imp 4615 671
imp 435 4616
all 4617
* 960 127
s 4619
= 169 4620
imp 4621 89
all 4622
imp 4623 89
* 1 4620
+ 4625 17
= 5 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4624 4631
imp 4632 89
= 248 694
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 692 4638
imp 4639 89
imp 4640 708
imp 1092 4641
all 4642
all 4643
imp 4644 89
imp 4633 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 470 4650
imp 4618 4651
imp 667 4652
imp 470 557
imp 435 4654
all 4655
= 5 2647
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 2645 4661
imp 4662 89
= 686 863
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 861 4668
imp 4669 89
= 112 863
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 861 4675
imp 4676 89
imp 4670 4677
imp 685 4678
all 4679
all 4680
imp 4681 89
imp 4663 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 553 4687
imp 4656 4688
imp 549 4689
all 4690
spec 724 1 1345
spec 723 5 4692
spec 4691 112 4693
spec 4653 17 4694
mp 431 4695 1345
mp 4611 4696 1345
= 4420 17
imp 4698 89
all 4699
imp 4700 89
= 113 4419
imp 4702 89
all 4703
imp 4704 89
+ 292 127
= 128 4706
imp 4707 89
all 4708
imp 4709 89
+ 4706 1
= 4711 5
imp 4712 89
all 4713
imp 4714 89
imp 4715 808
imp 4710 4716
= 4455 17
imp 4718 89
all 4719
imp 4720 89
imp 108 4459
imp 4721 4722
all 4723
spec 125 17 1345
spec 4724 4405 4725
spec 4717 5 4726
+ 17 248
= 4728 4405
spec 4703 248 1345
+ 1 112
= 113 4731
spec 15 17 1345
spec 4732 248 4733
mp 4729 4730 4734
intro 4735
mp 4705 4727 4736
mp 4701 4737 1345
mp 117 4697 4738
+ 960 1
= 4740 1422
imp 4741 89
all 4742
imp 4743 89
+ 1427 686
= 17 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
imp 3749 291
imp 1417 4753
all 4754
all 4755
imp 4756 89
imp 4752 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
spec 4763 1 1345
imp 903 4599
imp 3182 4767
all 4768
all 4769
imp 4770 89
imp 4585 4771
imp 4772 89
spec 4565 17 1345
mp 4585 1345 1345
= 317 318
imp 4776 89
all 4777
imp 4778 89
= 248 3654
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 3653 4784
imp 4785 89
= 127 3654
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 3653 4791
imp 4792 89
imp 4786 4793
imp 4779 4794
= 248 863
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 861 4800
imp 4801 89
imp 4670 4802
imp 1417 4803
all 4804
spec 4805 5 1345
spec 4795 1 4806
mp 3182 4807 1345
* 241 894
s 4809
= 7 4810
imp 4811 89
all 4812
imp 4813 89
* 1 4810
+ 4815 5
= 272 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4814 4821
imp 4822 89
imp 4823 4786
imp 4779 4824
imp 3749 4670
imp 1417 4826
all 4827
spec 4828 5 1345
spec 4825 1 4829
mp 3182 4830 1345
mp 903 4831 1345
mp 4592 4808 4832
intro 4833
intro 4834
gen 4835
gen 4836
mp 4770 4775 4837
intro 4838
mp 4773 4774 4839
intro 4840
mp 4567 4766 4841
intro 4842
intro 4843
mp 4603 1345 1345
intro 4845
intro 4846
mp 4605 1345 4847
intro 4848
dne 4849
mp 4603 4844 4850
intro 4851
intro 4775
intro 4853
mp 4605 1345 4854
intro 4855
dne 4856
mp 4585 4852 4857
intro 4858
mp 4606 4859 1345
mp 4765 1345 4860
intro 4861
gen 4862
mp 4608 4739 4863
intro 4864
dne 4865
mp 4570 1345 4866
intro 4867
gen 4868
mp 4454 4557 4869
intro 4870
dne 4871
intro 4872
mp 4410 1345 1345
intro 4874
intro 4875
mp 4412 1345 4876
intro 4877
dne 4878
mp 4410 4873 4879
intro 4880
mp 4404 1345 1345
intro 4882
intro 4883
mp 4412 1345 4884
intro 4885
dne 4886
mp 4404 4881 4887
intro 4888
mp 4413 1345 1345
intro 4890
intro 4891
mp 4415 1345 4892
intro 4893
dne 4894
mp 4413 4889 4895
intro 4896
mp 435 1345 1345
intro 4898
intro 4899
mp 4415 1345 4900
intro 4901
dne 4902
mp 435 4897 4903
intro 4904
mp 4416 4905 1345
mp 4448 1345 4906
intro 4907
gen 4908
mp 4418 4435 4909
intro 4910
dne 4911
gen 4912
gen 4913
gen 4914
gen 4915
mp 887 4401 4916
intro 4917
= 169 127
imp 4919 89
all 4920
imp 4921 89
imp 870 4599
imp 4922 4923
all 4924
all 4925
imp 4926 89
all 4927
imp 4928 89
imp 470 4929
all 4930
= 25 17
imp 4932 89
all 4933
imp 4934 89
spec 4930 5 1345
spec 92 5 1345
mp 4935 4936 4937
intro 4938
= 169 734
imp 4940 89
all 4941
imp 4942 89
imp 4943 4923
all 4944
all 4945
imp 4946 89
all 4947
imp 4948 89
imp 612 4949
imp 4930 4950
all 4951
= 2 17
imp 4953 89
all 4954
imp 4955 89
imp 395 824
all 4957
all 4958
imp 4959 89
all 4960
imp 4961 89
imp 4956 4962
ind 4930
= 0 284
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 282 4969
imp 4970 89
imp 1920 4971
imp 395 4972
all 4973
all 4974
spec 4960 0 1345
= 169 17
imp 4977 89
all 4978
imp 4979 89
spec 181 5 1345
= 317 0
imp 4982 89
all 4983
imp 4984 89
imp 97 3636
imp 4985 4986
= 735 17
imp 4988 89
all 4989
imp 4990 89
imp 108 2563
imp 4991 4992
all 4993
spec 125 6 1345
spec 4994 0 4995
spec 4987 5 4996
mp 395 4997 1345
spec 97 5 1345
mp 4956 4998 4999
mp 4980 4981 5000
intro 5001
dne 5002
intro 5003
intro 5004
gen 5005
gen 5006
mp 4975 4976 5007
intro 5008
intro 5009
mp 4963 4964 5010
mp 470 1345 1345
= 169 736
imp 5013 89
all 5014
imp 5015 89
imp 903 708
imp 5016 5017
all 5018
all 5019
imp 5020 89
all 5021
imp 5022 89
imp 3661 89
all 5024
imp 870 89
all 5026
imp 5027 89
= 894 284
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 282 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
all 5038
spec 525 248 1345
spec 5039 127 5040
spec 5028 5 5041
imp 3726 4677
imp 964 5043
all 5044
all 5045
imp 5046 89
all 5047
imp 5048 89
= 5 2324
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 2322 5054
imp 5055 89
imp 4802 4677
imp 855 5057
all 5058
all 5059
imp 5060 89
imp 5056 5061
imp 5062 89
imp 5063 89
all 5064
= 216 248
imp 5066 89
all 5067
imp 5068 89
= 59 686
imp 5070 89
all 5071
imp 5072 89
imp 4463 5073
imp 435 5074
all 5075
= 5 2380
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 2378 5081
imp 5082 89
= 686 896
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 893 5088
imp 5089 89
= 112 896
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 893 5095
imp 5096 89
imp 5090 5097
imp 3182 5098
all 5099
all 5100
imp 5101 89
imp 5083 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 4463 5107
imp 5076 5108
imp 5069 5109
= 216 686
imp 5111 89
all 5112
imp 5113 89
= 59 292
imp 5115 89
all 5116
imp 5117 89
imp 470 5118
imp 435 5119
all 5120
= 5 2279
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 2277 5126
imp 5127 89
= 292 3719
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 3717 5133
imp 5134 89
= 112 3719
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 3717 5140
imp 5141 89
imp 5135 5142
imp 685 5143
all 5144
all 5145
imp 5146 89
imp 5128 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 4615 5152
imp 5121 5153
imp 5114 5154
all 5155
= 318 694
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 692 5161
imp 5162 89
imp 5163 708
imp 685 5164
all 5165
all 5166
imp 5167 89
imp 681 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 470 5173
imp 674 5174
imp 667 5175
all 5176
all 5177
spec 724 5 1345
spec 5178 112 5179
spec 5156 17 5180
spec 5110 1 5181
mp 549 5182 1345
= 8 292
imp 5184 89
all 5185
imp 5186 89
imp 5187 5073
imp 435 5188
spec 5189 1 1345
mp 435 5190 1345
= 128 686
imp 5192 89
all 5193
imp 5194 89
= 25 248
imp 5196 89
all 5197
imp 5198 89
imp 4459 108
imp 5199 5200
spec 125 1 1345
spec 124 112 5202
spec 5201 248 5203
mp 553 5204 1345
mp 5195 5205 1345
mp 4615 5191 5206
intro 5207
intro 5208
gen 5209
mp 560 5183 5210
= 4482 127
imp 5212 89
all 5213
imp 5214 89
imp 4502 108
imp 3866 5216
spec 124 686 5202
spec 5217 112 5218
imp 2488 2631
= 8 894
imp 5221 89
all 5222
imp 5223 89
imp 903 5224
all 5225
= 8 272
imp 5227 89
all 5228
imp 5229 89
imp 4216 5230
all 5231
all 5232
spec 729 686 1345
spec 5233 248 5234
spec 5226 17 5235
spec 5220 1 5236
mp 3661 5237 1345
mp 5187 5219 5238
mp 5215 5239 1345
mp 553 5211 5240
imp 3749 5097
imp 3142 5242
all 5243
all 5244
imp 5245 89
all 5246
imp 5247 89
spec 5246 1 1345
= 5 248
imp 5250 89
= 317 292
imp 5252 89
all 5253
imp 5254 89
= 686 4329
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 4328 5260
imp 5261 89
= 127 4329
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 4328 5267
imp 5268 89
imp 5262 5269
imp 5255 5270
= 248 3719
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 3717 5276
imp 5277 89
imp 5135 5278
imp 1092 5279
all 5280
spec 5281 5 1345
spec 5271 1 5282
mp 855 5283 1345
* 241 272
s 5285
= 7 5286
imp 5287 89
all 5288
imp 5289 89
* 1 5286
+ 5291 5
= 1035 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5290 5297
imp 5298 89
imp 5299 5262
imp 5255 5300
imp 3773 5135
imp 1092 5302
all 5303
spec 5304 5 1345
spec 5301 1 5305
mp 855 5306 1345
mp 3726 5307 1345
mp 4802 5284 5308
intro 5309
= 25 686
imp 5311 89
all 5312
imp 5313 89
spec 3870 248 3871
spec 3877 248 3878
mp 964 5316 1345
mp 5314 5315 5317
mp 5251 5318 1345
mp 855 5310 5319
mp 4677 1345 5320
intro 5321
* 6 318
s 5323
= 169 5324
imp 5325 89
all 5326
imp 5327 89
* 1 5324
+ 5329 17
= 127 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5328 5335
imp 5336 89
subst 3905 5 248 1345 3907
* 960 894
s 5339
= 7 5340
imp 5341 89
all 5342
imp 5343 89
* 1 5340
+ 5345 5
= 272 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 5344 5351
imp 5352 89
* 293 318
s 5354
= 7 5355
imp 5356 89
all 5357
imp 5358 89
* 1 5355
+ 5360 5
= 127 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5359 5366
imp 5367 89
= 735 5340
imp 5369 89
all 5370
imp 5371 89
+ 5345 127
= 272 5373
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 5372 5378
imp 5379 89
* 293 272
s 5381
= 1545 5382
imp 5383 89
all 5384
imp 5385 89
* 1 5382
+ 5387 248
= 1035 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5386 5393
imp 5394 89
= 7 5382
imp 5396 89
all 5397
imp 5398 89
+ 5387 5
= 1035 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 5399 5405
imp 5406 89
= 127 1
imp 5407 5408
imp 5395 5409
* 319 1035
s 5411
= 169 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 17
= 1170 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
= 7 5412
imp 5426 89
all 5427
imp 5428 89
+ 5417 5
= 1170 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 5437 104
imp 5425 5438
all 5439
* 241 1170
s 5441
= 169 5442
imp 5443 89
all 5444
imp 5445 89
* 1 5442
+ 5447 17
= 1027 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5446 5453
imp 5454 89
= 7 5442
imp 5456 89
all 5457
imp 5458 89
+ 5447 5
= 1027 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5459 5465
imp 5466 89
imp 5467 104
imp 5455 5468
all 5469
all 5470
= 1480 250
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 247 5476
imp 5477 89
= 1480 790
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 789 5483
imp 5484 89
imp 5485 104
imp 5478 5486
all 5487
all 5488
all 5489
spec 803 894 1345
spec 5490 318 5491
spec 5471 248 5492
spec 5440 112 5493
spec 5410 1 5494
mp 5380 5495 1345
mp 5353 5496 1345
subst 5368 112 1 5497 1345
intro 5498
* 6 272
s 5500
= 169 5501
imp 5502 89
all 5503
imp 5504 89
* 1 5501
+ 5506 17
= 1035 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5505 5512
imp 5513 89
= 1 686
refl 248
law 5516
subst 5515 248 5 5338 5517
subst 5514 5 248 5518 1345
mp 5353 5499 5519
subst 5337 248 5 5338 5520
mp 4677 1345 5521
intro 5522
mp 5251 5322 5523
intro 5524
dne 5525
intro 5526
intro 5527
gen 5528
gen 5529
mp 5046 5249 5530
intro 5531
intro 5532
mp 5060 1345 1345
intro 5534
intro 5535
mp 5062 1345 5536
intro 5537
dne 5538
mp 5060 5533 5539
intro 5540
mp 5056 1345 1345
intro 5542
intro 5543
mp 5062 1345 5544
intro 5545
dne 5546
mp 5056 5541 5547
intro 5548
mp 5063 5549 1345
mp 5248 1345 5550
intro 5551
gen 5552
mp 5065 5241 5553
intro 5554
dne 5555
mp 5049 1345 5556
intro 5557
gen 5558
mp 5025 5042 5559
intro 5560
dne 5561
mp 5023 1345 5562
intro 5563
gen 5564
mp 4928 5012 5565
intro 5566
dne 5567
intro 5568
= 25 168
imp 5570 89
all 5571
imp 5572 89
imp 186 108
imp 5573 5574
spec 124 193 5202
spec 5575 17 5576
spec 102 1 1345
mp 102 5577 5578
mp 612 5579 1345
mp 470 5569 5580
intro 5581
intro 5582
gen 5583
mp 4952 5011 5584
mp 4931 4939 5585
intro 5586
intro 5587
intro 5588
gen 5589
gen 5590
gen 5591
gen 5592
mp 837 4918 5593
intro 5594
+ 644 5
= 5596 248
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 789 5601
imp 5602 89
+ 644 17
= 5604 248
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 247 5609
imp 5610 89
* 2318 1
+ 5612 112
= 5613 686
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 2432 5618
imp 5619 89
+ 5612 5
= 5621 686
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 2492 5626
imp 5627 89
imp 5628 3867
imp 5620 5629
* 2374 1
+ 5631 17
= 5632 292
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 2378 5637
imp 5638 89
= 7 2374
imp 5640 89
all 5641
imp 5642 89
+ 5631 5
= 5644 292
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 5643 5649
imp 5650 89
imp 5651 104
imp 5639 5652
all 5653
= 760 318
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 759 5659
imp 5660 89
= 494 318
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 492 5666
imp 5667 89
imp 5668 104
imp 5661 5669
all 5670
all 5671
spec 779 127 1345
spec 5672 277 5673
spec 5654 5 5674
spec 5630 1 5675
imp 2500 5628
* 688 1
+ 5678 5
= 5679 292
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 692 5684
imp 5685 89
imp 701 5686
all 5687
= 318 284
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 282 5693
imp 5694 89
= 508 318
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
imp 282 5700
imp 5701 89
imp 5695 5702
all 5703
all 5704
spec 784 127 1345
spec 5705 112 5706
spec 5688 17 5707
spec 5677 5 5708
mp 257 5709 1345
mp 5611 5676 5710
spec 5677 1 5708
mp 797 5712 1345
mp 5603 5711 5713
intro 5714
intro 5715
gen 5716
gen 5717
gen 5718
gen 5719
gen 5720
mp 804 5595 5721
intro 5722
mp 282 1345 1345
intro 5724
intro 5725
mp 290 1345 5726
intro 5727
dne 5728
mp 282 1345 5729
mp 288 1345 1345
intro 5731
intro 5732
mp 290 1345 5733
intro 5734
dne 5735
spec 5606 1 1345
* 243 5
+ 5738 17
= 5739 1
= 1 248
refl 127
law 5742
subst 5741 127 284 1345 5743
= 5739 42
= 644 249
spec 66 278 1345
spec 5746 1 5747
refl 508
law 5749
subst 5745 507 283 5748 5750
subst 5740 284 127 5744 5751
mp 509 5737 5752
intro 5753
mp 5608 1345 5754
intro 5755
gen 5756
mp 287 5736 5757
intro 5758
dne 5759
mp 512 5730 5760
intro 5761
intro 5762
gen 5763
gen 5764
gen 5765
gen 5766
mp 785 5723 5767
intro 5768
imp 746 89
all 5770
= 112 17
+ 741 17
= 742 5773
+ 1 127
= 5775 4731
= 127 112
imp 5776 5777
+ 1 248
= 5779 13
= 248 5
imp 5780 5781
all 5782
spec 46 112 1345
spec 5783 17 5784
spec 5778 741 5785
* 736 17
+ 5787 127
= 5788 1
= 686 1
* 736 1
+ 5791 112
+ 5787 112
= 5792 5793
imp 470 3867
imp 121 5795
spec 214 5 1345
spec 5796 1 5797
= 317 736
imp 5799 89
all 5800
imp 5801 89
= 735 960
imp 5803 89
all 5804
imp 5805 89
+ 1008 112
= 5807 686
+ 5791 127
= 5809 686
imp 5810 204
imp 5808 5811
imp 5806 5812
= 1545 293
imp 5814 89
all 5815
imp 5816 89
+ 1096 127
= 5818 292
* 960 1
+ 5820 248
= 5821 292
imp 5822 204
imp 5819 5823
imp 5817 5824
all 5825
= 4740 319
imp 5827 89
all 5828
imp 5829 89
+ 1421 248
= 5831 318
* 293 1
+ 5833 17
= 5834 318
imp 5835 204
imp 5832 5836
imp 5830 5837
all 5838
all 5839
= 735 1288
imp 5841 89
all 5842
imp 5843 89
+ 320 112
= 5845 894
* 319 1
+ 5847 17
= 5848 894
imp 5849 204
imp 5846 5850
imp 5844 5851
all 5852
all 5853
all 5854
= 742 272
= 745 272
imp 5857 204
imp 5856 5858
imp 740 5859
all 5860
all 5861
all 5862
all 5863
spec 754 248 1345
spec 5864 127 5865
spec 5855 17 5866
spec 5840 112 5867
spec 5826 1 5868
spec 5813 5 5869
mp 5802 5870 1345
mp 746 5871 1345
mp 743 5872 1345
mp 108 5798 5873
= 1545 960
imp 5875 89
all 5876
imp 5877 89
= 5788 686
= 5792 686
imp 5880 470
imp 5879 5881
imp 5878 5882
= 4740 293
imp 5884 89
all 5885
imp 5886 89
+ 1096 248
= 5888 292
+ 5820 127
= 5890 292
imp 5891 204
imp 5889 5892
imp 5887 5893
all 5894
= 2831 319
imp 5896 89
all 5897
imp 5898 89
+ 1421 686
= 5900 318
imp 5901 5836
imp 5899 5902
all 5903
all 5904
spec 5855 112 5866
spec 5905 17 5906
spec 5895 5 5907
spec 5883 1 5908
mp 740 5909 1345
mp 743 5910 1345
mp 746 5911 1345
mp 204 5874 5912
subst 3905 5 1 5913 3907
subst 2682 1 5 5914 2684
refl 5773
law 5916
subst 5794 5 1 5915 5917
= 1 5807
refl 745
law 5920
subst 5919 745 248 1345 5921
subst 5790 745 5773 5918 5922
subst 5789 248 5773 5923 1345
mp 5774 5786 5924
mp 5772 1345 5925
intro 5926
gen 5927
mp 5771 1345 5928
intro 5929
dne 5930
mp 37 1345 5931
intro 5932
gen 5933
mp 763 1345 5934
intro 5935
dne 5936
intro 5937
mp 771 1345 1345
intro 5939
intro 5940
mp 773 1345 5941
intro 5942
dne 5943
mp 771 5938 5944
intro 5945
mp 492 1345 1345
intro 5947
intro 5948
mp 773 1345 5949
intro 5950
dne 5951
mp 492 5946 5952
intro 5953
mp 774 5954 1345
intro 5955
mp 764 1345 1345
intro 5957
intro 5958
mp 766 1345 5959
intro 5960
dne 5961
mp 764 5956 5962
intro 5963
mp 759 1345 1345
intro 5965
intro 5966
mp 766 1345 5967
intro 5968
dne 5969
mp 759 5964 5970
intro 5971
mp 767 5972 1345
intro 5973
intro 5974
gen 5975
gen 5976
gen 5977
gen 5978
mp 780 5769 5979
intro 5980
s 5788
+ 5982 1
= 5983 5788
imp 5984 89
all 5985
imp 5986 89
spec 181 742 1345
+ 5807 1
= 5989 5788
imp 5990 89
all 5991
imp 5992 89
= 5983 5807
imp 5994 89
all 5995
imp 5996 89
* 960 112
+ 5998 248
s 5999
+ 6000 1
* 960 17
+ 6002 127
= 6001 6003
imp 6004 89
all 6005
imp 6006 89
+ 6003 1
= 6008 5
imp 6009 89
all 6010
imp 6011 89
= 6001 5
imp 6013 89
all 6014
imp 6015 89
imp 6012 6016
imp 6007 6017
* 293 127
+ 6019 686
s 6020
+ 6021 1
= 6022 17
imp 6023 89
all 6024
imp 6025 89
= 6022 5
imp 6027 89
all 6028
imp 6029 89
imp 108 6030
imp 6026 6031
all 6032
s 742
spec 125 6034 1345
spec 6033 745 6035
spec 6018 742 6036
+ 5787 736
+ 6038 1
= 6039 5807
imp 6040 89
all 6041
imp 6042 89
= 5983 6038
imp 6044 89
all 6045
imp 6046 89
+ 5998 960
= 6001 6048
imp 6049 89
all 6050
imp 6051 89
+ 6048 1
= 6053 5
imp 6054 89
all 6055
imp 6056 89
imp 6057 6016
imp 6052 6058
+ 741 734
spec 6033 6060 6035
spec 6059 745 6061
+ 5787 734
+ 6063 1
= 6064 6038
imp 6065 89
all 6066
imp 6067 89
= 5983 6063
imp 6069 89
all 6070
imp 6071 89
+ 5998 736
= 6001 6073
imp 6074 89
all 6075
imp 6076 89
+ 6073 1
= 6078 5
imp 6079 89
all 6080
imp 6081 89
imp 6082 6016
imp 6077 6083
+ 741 241
spec 6033 6085 6035
spec 6084 6060 6086
= 6034 6085
= 5982 1
imp 6089 6016
spec 110 6034 1345
spec 6090 6085 6091
= 1 6063
addS 741 112
law 6094
refl 6085
law 6096
subst 6093 6085 6034 6095 6097
mp 6088 6092 6098
mp 6072 6087 6099
+ 5787 1
= 6101 5787
imp 6102 89
all 6103
imp 6104 89
+ 5998 1
= 6106 5998
imp 6107 89
all 6108
imp 6109 89
= 1545 5
imp 6111 89
all 6112
imp 6113 89
+ 5998 5
= 6078 6115
imp 6116 89
all 6117
imp 6118 89
imp 6114 6119
imp 6110 6120
+ 6019 1
= 6122 6019
imp 6123 89
all 6124
imp 6125 89
+ 6019 17
+ 6127 1
+ 6019 5
= 6128 6129
imp 6130 89
all 6131
imp 6132 89
imp 108 6133
imp 6126 6134
all 6135
+ 4039 1
= 6137 112
imp 6138 89
all 6139
imp 6140 89
+ 4039 17
+ 6142 1
= 6143 135
imp 6144 89
all 6145
imp 6146 89
imp 108 6147
imp 6141 6148
all 6149
all 6150
spec 144 741 1345
spec 6151 741 6152
spec 6136 241 6153
spec 6121 734 6154
spec 92 741 1345
mp 6105 6155 6156
mp 740 6157 1345
mp 6068 6100 6158
mp 6047 6062 6159
+ 1008 1
= 6161 5807
imp 6162 89
all 6163
imp 6164 89
= 6039 1008
imp 6166 89
all 6167
imp 6168 89
= 6053 6002
imp 6170 89
all 6171
imp 6172 89
+ 6002 1
= 6174 5
imp 6175 89
all 6176
imp 6177 89
imp 6178 6057
imp 6173 6179
+ 6019 293
+ 6181 1
= 6182 17
imp 6183 89
all 6184
imp 6185 89
= 6182 5
imp 6187 89
all 6188
imp 6189 89
imp 108 6190
imp 6186 6191
all 6192
spec 125 6060 1345
spec 6193 744 6194
spec 6180 745 6195
* 736 168
+ 6197 1
= 6198 1008
imp 6199 89
all 6200
imp 6201 89
= 6039 6197
imp 6203 89
all 6204
imp 6205 89
* 960 241
= 6053 6207
imp 6208 89
all 6209
imp 6210 89
+ 6207 1
= 6212 5
imp 6213 89
all 6214
imp 6215 89
imp 6216 6057
imp 6211 6217
* 734 6
spec 6193 6219 6194
spec 6218 744 6220
= 6060 6219
= 6038 1
imp 6223 6057
spec 110 6060 1345
spec 6224 6219 6225
= 1 6197
mulS 734 5
law 6228
refl 6219
law 6230
subst 6227 6219 6060 6229 6231
mp 6222 6226 6232
mp 6206 6221 6233
= 1545 736
imp 6235 89
all 6236
imp 6237 89
= 4740 960
imp 6239 89
all 6240
imp 6241 89
= 6212 1096
imp 6243 89
all 6244
imp 6245 89
imp 3636 6246
imp 6242 6247
= 2831 293
imp 6249 89
all 6250
imp 6251 89
* 293 17
+ 6253 1
= 6254 1421
imp 6255 89
all 6256
imp 6257 89
imp 108 6258
imp 6252 6259
all 6260
= 2686 112
imp 6262 89
all 6263
imp 6264 89
+ 2832 1
= 6266 148
imp 6267 89
all 6268
imp 6269 89
imp 108 6270
imp 6265 6271
all 6272
all 6273
spec 157 734 1345
spec 6274 734 6275
spec 6261 6 6276
spec 6248 1 6277
spec 92 734 1345
mp 6238 6278 6279
mp 186 6280 1345
mp 6202 6234 6281
mp 6169 6196 6282
= 745 745
spec 6163 17 1345
mp 6284 6285 5921
intro 6286
mp 6165 6283 6287
mp 6043 6160 6288
mp 5997 6037 6289
= 745 742
= 5807 1
imp 6292 6012
spec 110 745 1345
spec 6293 742 6294
= 1 5788
refl 742
law 6297
subst 6296 742 248 1345 6298
subst 6292 248 742 6299 1345
mp 6291 6295 6300
mp 5993 6290 6301
mp 5987 5988 6302
intro 6303
imp 204 89
spec 732 1 1345
spec 731 5 6306
mp 6305 6307 1345
mp 186 6304 6308
intro 6309
dne 6310
intro 6311
intro 6312
intro 6313
gen 6314
gen 6315
gen 6316
gen 6317
gen 6318
gen 6319
mp 755 5981 6320
intro 6321
imp 2682 89
spec 209 5 2632
imp 478 470
spec 206 5 1345
spec 6325 1 6326
mp 200 6327 1345
mp 204 6324 6328
imp 3867 121
spec 110 5 1345
spec 6330 1 6331
subst 2682 1 5 1345 2684
mp 104 6332 6333
mp 108 1345 6334
intro 6335
mp 6323 6329 6336
intro 6337
gen 6338
gen 6339
mp 733 6322 6340
intro 6341
+ 5 283
= 6343 127
spec 5197 283 1345
* 5 243
+ 17 6346
= 6347 1
= 25 42
spec 15 5 1345
spec 6349 283 6350
subst 6348 284 127 5744 6351
mp 6344 6345 6352
intro 6353
mp 5199 1345 6354
intro 6355
gen 6356
mp 287 5736 6357
intro 6358
dne 6359
intro 6360
gen 6361
gen 6362
gen 6363
gen 6364
mp 730 6342 6365
intro 6366
= 7 127
imp 6368 89
all 6369
imp 6370 89
* 6 248
s 6372
* 6373 1
* 2318 17
s 6375
= 6374 6376
imp 6377 89
all 6378
imp 6379 89
imp 6371 6380
all 6381
imp 6382 89
all 6383
imp 204 557
imp 435 6385
all 6386
* 6 686
s 6388
* 6389 1
* 2228 17
s 6391
= 6390 6392
imp 6393 89
all 6394
imp 6395 89
imp 612 6396
all 6397
imp 6398 89
all 6399
imp 6400 89
imp 6387 6401
imp 549 6402
spec 629 17 1345
spec 6403 5 6404
mp 667 6405 1345
mp 674 6406 1345
= 5 2433
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 2432 6412
imp 6413 89
imp 870 4677
imp 855 6415
all 6416
all 6417
imp 6418 89
imp 6414 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
s 5738
* 242 248
+ 6426 17
* 6425 6427
+ 248 6428
= 6429 250
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 247 6434
imp 6435 89
* 2374 112
s 6437
* 2373 292
+ 6439 127
* 6438 6440
+ 292 6441
= 6442 694
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 692 6447
imp 6448 89
imp 701 6449
imp 685 6450
all 6451
all 6452
imp 6453 89
imp 6436 6454
imp 6455 89
s 507
* 277 127
+ 6458 5
* 6457 6459
+ 127 6460
spec 6422 6461 1345
= 25 242
imp 6463 89
all 6464
imp 6465 89
imp 121 3876
spec 175 5 1345
spec 6467 277 6468
= 128 242
imp 6470 89
all 6471
imp 6472 89
= 25 127
imp 6474 89
all 6475
imp 6476 89
= 113 248
imp 6478 89
all 6479
imp 6480 89
imp 4459 121
imp 6481 6482
= 128 17
imp 6484 89
all 6485
imp 6486 89
imp 108 808
imp 6487 6488
all 6489
spec 125 5 1345
spec 6490 112 6491
spec 6483 277 6492
mp 6477 6493 1345
+ 2186 1
= 6495 242
imp 6496 89
all 6497
imp 6498 89
= 128 2186
imp 6500 89
all 6501
imp 6502 89
* 51 248
= 4455 6504
imp 6505 89
all 6506
imp 6507 89
+ 6504 1
= 6509 5
imp 6510 89
all 6511
imp 6512 89
imp 6513 4459
imp 6508 6514
= 4467 17
imp 6516 89
all 6517
imp 6518 89
imp 108 4471
imp 6519 6520
all 6521
spec 125 112 1345
spec 6522 2163 6523
spec 6515 277 6524
= 112 2163
imp 5408 4459
spec 110 112 1345
spec 6527 2163 6528
= 1 2186
spec 56 112 1345
refl 2163
law 6532
subst 6530 2163 112 6531 6533
mp 6526 6529 6534
mp 6503 6525 6535
= 128 127
imp 6537 89
all 6538
imp 6539 89
= 216 241
imp 6541 89
all 6542
imp 6543 89
= 216 734
imp 6545 89
all 6546
imp 6547 89
= 6509 741
imp 6549 89
all 6550
imp 6551 89
imp 4459 6552
imp 6548 6553
= 216 736
imp 6555 89
all 6556
imp 6557 89
+ 2201 1
= 6559 1008
imp 6560 89
all 6561
imp 6562 89
imp 108 6563
imp 6558 6564
all 6565
= 6559 148
imp 6567 89
all 6568
imp 6569 89
imp 108 6570
imp 667 6571
all 6572
all 6573
spec 157 51 1345
spec 6574 168 6575
spec 6566 112 6576
spec 6554 112 6577
spec 220 17 1345
mp 6544 6578 6579
spec 92 112 1345
mp 6540 6580 6581
mp 6499 6536 6582
mp 6473 6494 6583
mp 6466 6469 6584
mp 247 1345 6585
* 1 6459
+ 6587 127
* 6588 278
+ 6589 5
= 6461 6590
spec 6431 6588 1345
s 644
* 6593 6427
+ 248 6594
* 1 6427
+ 6596 248
* 6597 243
+ 6598 17
= 6595 6599
s 5612
* 2317 686
+ 6602 5
* 6601 6603
+ 686 6604
* 1 6603
+ 6606 686
* 6607 2318
+ 6608 5
= 6605 6609
all 6610
s 5631
* 2373 17
+ 6613 5
* 6612 6614
+ 17 6615
* 1 6614
+ 6617 17
* 6618 2374
+ 6619 5
= 6616 6620
all 6621
all 6622
spec 642 277 1345
spec 6623 127 6624
spec 6611 5 6625
spec 6600 1 6626
mp 6591 6592 6627
intro 6628
mp 6433 6586 6629
intro 6630
mp 6436 1345 6631
= 5678 6441
imp 6633 89
all 6634
imp 6635 89
* 2273 1
= 6637 5
imp 6638 89
all 6639
imp 6640 89
= 2732 2279
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 2277 6646
imp 6647 89
imp 6641 6648
imp 2286 6649
+ 6602 112
* 6376 6651
= 169 4225
imp 6653 89
all 6654
imp 6655 89
+ 4230 17
= 894 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6656 6662
imp 6663 89
* 4225 1
= 6665 5
imp 6666 89
all 6667
imp 6668 89
+ 894 5
= 6670 6657
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6656 6675
imp 6676 89
imp 6669 6677
imp 6664 6678
all 6679
= 169 4810
imp 6681 89
all 6682
imp 6683 89
+ 4815 17
= 272 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
* 4810 1
= 6693 5
imp 6694 89
all 6695
imp 6696 89
+ 272 5
= 6698 6685
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6684 6703
imp 6704 89
imp 6697 6705
imp 6692 6706
all 6707
all 6708
= 1035 250
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 247 6714
imp 6715 89
+ 1035 5
= 6717 250
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 247 6722
imp 6723 89
imp 648 6724
imp 6716 6725
all 6726
all 6727
all 6728
spec 662 686 1345
spec 6729 248 6730
spec 6709 5 6731
spec 6680 1 6732
spec 6650 6652 6733
mp 701 6734 1345
= 5678 6438
imp 6736 89
all 6737
imp 6738 89
* 960 292
s 6740
* 6741 127
s 6742
= 6637 6743
imp 6744 89
all 6745
imp 6746 89
* 6743 5
= 6637 6748
imp 6749 89
all 6750
imp 6751 89
imp 6747 6752
= 6665 17
imp 6754 89
all 6755
imp 6756 89
= 6665 69
imp 6758 89
all 6759
imp 6760 89
imp 6757 6761
all 6762
spec 455 6373 1345
spec 6763 6376 6764
spec 6753 6651 6765
* 6 292
s 6767
* 6768 1
= 6769 6743
imp 6770 89
all 6771
imp 6772 89
imp 1026 6773
spec 6774 5 1345
mp 685 6775 1345
mp 6739 6766 6776
mp 6636 6735 6777
intro 6778
intro 6779
gen 6780
gen 6781
mp 6453 6632 6782
intro 6783
mp 6456 6462 6784
intro 6785
mp 6424 1345 6786
intro 6787
gen 6788
mp 6384 6407 6789
intro 6790
dne 6791
intro 6792
intro 6793
intro 6794
gen 6795
gen 6796
gen 6797
gen 6798
mp 725 6367 6799
intro 6800
mp 247 1345 1345
intro 6802
intro 6803
mp 256 1345 6804
intro 6805
dne 6806
mp 247 1345 6807
mp 254 1345 1345
intro 6809
intro 6810
mp 256 1345 6811
intro 6812
dne 6813
+ 686 17
= 6815 2433
imp 6816 89
all 6817
imp 6818 89
= 5612 17
imp 6820 89
all 6821
+ 292 112
+ 2379 127
= 6823 6824
imp 6825 89
all 6826
imp 6827 89
* 8 2318
+ 6829 112
= 6815 6830
spec 6826 8 1345
* 18 2374
+ 6833 127
= 4731 6834
* 5 2318
+ 6836 112
refl 686
law 6838
subst 2225 686 6837 1345 6839
* 17 2374
+ 6841 127
+ 6842 1
= 6843 6834
= 1 112
* 2374 5
= 1 6846
refl 5612
law 6848
subst 6847 5612 17 1345 6849
refl 17
law 6851
subst 6845 17 5612 6850 6852
+ 6842 6846
= 6854 1
* 127 248
* 1 6856
* 1 248
* 5 6856
+ 396 112
+ 6859 6860
+ 5 6861
+ 6858 6862
+ 6857 6863
+ 1 6864
= 1 6834
= 6834 1
+ 6859 396
+ 5 6868
+ 6858 6869
+ 6857 6870
+ 1 6871
+ 6872 112
* 248 686
* 5 6874
* 17 6874
* 17 686
+ 6876 6877
+ 17 6878
+ 3099 6879
+ 6875 6880
+ 5 6881
+ 6882 127
= 6883 1
+ 6871 112
+ 1 6885
+ 6881 127
+ 5 6887
= 6888 8
= 6887 1
+ 6870 112
+ 6857 6891
+ 6880 127
+ 6875 6893
+ 6875 1
= 6894 6895
= 6893 1
+ 6869 112
+ 6858 6898
+ 6879 127
+ 3099 6900
+ 3099 1
= 6901 6902
= 6900 1
+ 6868 112
+ 5 6905
+ 6878 127
+ 17 6907
= 6908 25
+ 6878 1
+ 6877 1
+ 6876 6911
= 6910 6912
* 686 292
* 112 6914
+ 6915 5
+ 6916 1
+ 6915 8
= 6917 6918
all 6919
spec 23 6859 1345
spec 6920 396 6921
spec 6913 112 6922
refl 6906
law 6924
subst 6909 6905 6861 6923 6925
+ 6879 1
+ 17 6910
= 6927 6928
+ 112 8
= 159 6930
all 6931
spec 23 5 1345
spec 6932 6868 6933
spec 6929 112 6934
subst 6904 6906 6862 6926 6935
refl 6899
law 6937
subst 6903 6898 6862 6936 6938
+ 6880 1
+ 3099 6927
= 6940 6941
* 17 292
+ 6943 5
+ 6944 1
+ 6943 8
= 6945 6946
all 6947
spec 23 6858 1345
spec 6948 6869 6949
spec 6942 112 6950
subst 6897 6899 6863 6939 6951
refl 6892
law 6953
subst 6896 6891 6863 6952 6954
+ 6881 1
+ 6875 6940
= 6956 6957
* 17 6914
+ 6959 5
+ 6960 1
+ 6959 8
= 6961 6962
all 6963
spec 23 6857 1345
spec 6964 6870 6965
spec 6958 112 6966
subst 6890 6892 6864 6955 6967
refl 6886
law 6969
subst 6889 6885 6864 6968 6970
+ 6882 1
+ 5 6956
= 6972 6973
spec 23 1 1345
spec 22 6871 6975
spec 6974 112 6976
subst 6884 6886 6865 6971 6977
= 6834 5775
= 6833 1
+ 6856 248
+ 51 6981
* 13 6982
+ 5 17
+ 6874 686
+ 51 6985
* 6984 6986
= 6987 1
+ 6857 6858
+ 1 6989
+ 6990 6869
+ 6875 3099
+ 5 6992
+ 6993 6879
= 6994 1
+ 6989 6869
+ 1 6996
+ 6992 6879
+ 5 6998
= 6999 8
+ 6992 1
+ 6875 6902
= 7001 7002
spec 6964 6858 6965
spec 7003 6869 7004
refl 6997
law 7006
subst 7000 6996 6871 7005 7007
+ 6993 1
+ 5 7001
= 7009 7010
spec 22 6989 6975
spec 7011 6869 7012
subst 6995 6997 6872 7008 7013
* 1 6982
* 5 6982
+ 7015 7016
* 5 6986
* 17 6986
+ 7018 7019
= 7020 1
+ 6990 7016
+ 6993 7019
= 7023 7009
= 7019 1
* 5 51
* 5 6981
+ 7026 7027
* 17 51
* 17 6985
+ 7029 7030
= 7031 1
+ 5 7027
+ 17 7030
= 7034 25
+ 6874 1
* 17 7036
+ 6876 70
= 7037 7038
* 112 8
+ 148 444
= 7040 7041
all 7042
spec 74 5 1345
spec 7043 6856 7044
spec 7039 248 7045
refl 7033
law 7047
subst 7035 7027 6868 7046 7048
+ 1 7030
= 7031 7050
spec 53 5 1345
refl 7028
law 7053
subst 7051 7026 5 7052 7054
subst 7032 7033 6869 7049 7055
* 17 216
+ 7029 70
= 7057 7058
spec 7043 51 7044
spec 7059 6981 7060
subst 7025 7028 6869 7056 7061
refl 7022
law 7063
subst 7024 7016 6869 7062 7064
+ 1 7019
= 7020 7066
= 7018 1
* 1 6981
+ 52 7069
* 5 6985
+ 7026 7071
= 7072 1
+ 1 7069
+ 5 7071
= 7075 8
* 5 7036
+ 6875 59
= 7077 7078
spec 74 1 1345
spec 73 6856 7080
spec 7079 248 7081
refl 7074
law 7083
subst 7076 7069 6989 7082 7084
+ 1 7071
= 7072 7086
spec 53 1 1345
refl 7070
law 7089
subst 7087 52 1 7088 7090
subst 7073 7074 6990 7085 7091
* 5 216
+ 7026 59
= 7093 7094
spec 73 51 7080
spec 7095 6981 7096
subst 7068 7070 6990 7092 7097
refl 7017
law 7099
subst 7067 7015 6990 7098 7100
subst 7021 7022 6991 7065 7101
* 6984 1
+ 59 70
= 7103 7104
spec 80 1 1345
spec 79 5 7106
spec 7105 6982 7107
subst 6988 7017 6991 7102 7108
subst 6988 6991 6872 7014 7109
* 13 2318
* 6984 2374
= 7112 7103
= 2374 1
+ 6981 51
+ 6985 51
= 7116 1
+ 51 248
+ 6856 7118
+ 6874 216
+ 51 7036
= 7120 7121
+ 6914 8
+ 6914 1
+ 5 7124
= 7123 7125
all 7126
spec 34 6856 1345
spec 7127 51 7128
spec 7122 248 7129
+ 248 51
+ 6856 7131
+ 686 51
+ 6874 7133
= 7134 7036
+ 1 686
= 4467 7136
spec 15 248 1345
spec 7137 51 7138
refl 7132
law 7140
subst 7135 7131 7118 7139 7141
+ 6985 1
+ 6874 4467
= 7143 7144
+ 6914 5
+ 7146 1
= 7147 7123
all 7148
spec 23 6856 1345
spec 7149 248 7150
spec 7145 51 7151
subst 7117 7132 7119 7142 7152
subst 7117 7119 6982 7130 7153
s 6981
= 1 7116
+ 6981 0
s 7157
+ 6985 0
s 7159
= 7160 193
add0 6981
law 7162
refl 7158
law 7164
subst 7161 7157 6981 7163 7165
addS 6981 0
law 7167
subst 7117 7158 7155 7166 7168
refl 7115
law 7170
subst 7156 7115 7155 7169 7171
= 2374 193
= 2373 1
+ 51 127
* 7175 248
* 7118 686
= 7177 1
+ 248 6856
spec 7137 6856 7138
+ 6504 6856
* 51 686
+ 7182 6874
+ 1 6874
= 7183 7184
spec 56 248 1345
refl 7181
law 7187
subst 7185 6504 248 7186 7188
* 7118 1
* 248 1
+ 55 7191
= 7190 7192
+ 51 5
* 7194 1
+ 55 59
= 7195 7196
all 7197
spec 80 51 1345
spec 7198 127 7199
spec 7193 248 7200
subst 7178 7181 7179 7189 7201
subst 7178 7179 6981 7180 7202
* 1 686
= 2373 7204
= 736 1
+ 127 51
= 4455 5779
spec 15 127 1345
spec 7208 51 7209
= 1 7131
= 7131 1
+ 127 0
s 7213
+ 248 0
s 7215
= 7216 193
add0 127
law 7218
refl 7214
law 7220
subst 7217 7213 127 7219 7221
addS 127 0
law 7223
subst 7212 7214 734 7222 7224
refl 7207
law 7226
subst 7211 7207 734 7225 7227
subst 7206 7207 7175 7210 7228
refl 2317
law 7230
subst 7205 734 7175 7229 7231
subst 7174 7176 6981 7203 7232
refl 2318
law 7234
subst 7173 2317 6981 7233 7235
subst 7114 7155 7115 7172 7236
subst 7114 7115 6982 7154 7237
refl 7111
law 7239
subst 7113 2318 6982 7238 7240
= 6833 2379
spec 6349 1 6350
refl 6829
law 7244
subst 7242 8 13 7243 7245
subst 6980 7111 6983 7241 7246
subst 6980 6983 6872 7110 7247
refl 6830
law 7249
subst 6979 6829 6872 7248 7250
subst 6867 6873 6865 6978 7251
subst 6866 6830 6865 7252 7250
+ 6862 6990
+ 6877 127
+ 6876 7255
+ 17 7256
+ 7257 6993
= 7258 1
+ 6858 6861
+ 6857 7260
+ 1 7261
+ 5 7262
+ 3099 7256
+ 6875 7264
+ 5 7265
+ 17 7266
= 7267 1
+ 5 7261
+ 1 7269
+ 17 7265
+ 5 7271
= 7272 8
= 7271 1
+ 5 7260
+ 6857 7275
+ 17 7264
+ 6875 7277
= 7278 6895
+ 17 6902
+ 3099 25
= 7280 7281
+ 5 113
= 6930 7283
all 7284
spec 34 5 1345
spec 7285 6858 7286
spec 7282 6861 7287
refl 7276
law 7289
subst 7279 7275 6863 7288 7290
+ 17 6895
+ 6875 25
= 7292 7293
spec 7285 6857 7286
spec 7294 7260 7295
subst 7274 7276 6864 7291 7296
refl 7270
law 7298
subst 7273 7269 6864 7297 7299
spec 7285 1 7286
spec 32 7261 7301
subst 7268 7270 6865 7300 7302
+ 6861 6990
+ 5 7304
+ 7256 6993
+ 17 7306
= 7307 25
= 7306 1
+ 6858 6860
+ 6857 7310
+ 1 7311
+ 6859 7312
+ 3099 7255
+ 6875 7314
+ 5 7315
+ 6876 7316
= 7317 1
+ 6859 7311
+ 1 7319
+ 6876 7315
+ 5 7321
= 7322 8
= 7321 1
+ 6859 7310
+ 6857 7325
+ 6876 7314
+ 6875 7327
= 7328 6895
+ 6876 6902
+ 6876 1
+ 3099 7331
= 7330 7332
+ 6915 1
+ 5 7334
= 6918 7335
all 7336
spec 34 6859 1345
spec 7337 6858 7338
spec 7333 6860 7339
refl 7326
law 7341
subst 7329 7325 7260 7340 7342
+ 6876 6895
+ 6875 7331
= 7344 7345
spec 7337 6857 7338
spec 7346 7310 7347
subst 7324 7326 7261 7343 7348
refl 7320
law 7350
subst 7323 7319 7261 7349 7351
+ 6876 8
+ 5 7331
= 7353 7354
spec 7337 1 7338
spec 7355 7311 7356
subst 7318 7320 7262 7352 7357
+ 6860 6990
+ 6859 7359
+ 7255 6993
+ 6876 7361
= 7362 7331
= 7361 1
+ 6858 112
+ 6857 7365
+ 1 7366
+ 396 7367
+ 3099 127
+ 6875 7369
+ 5 7370
+ 6877 7371
= 7372 1
+ 396 7366
+ 1 7374
+ 6877 7370
+ 5 7376
= 7377 8
= 7376 1
+ 396 7365
+ 6857 7380
+ 6877 7369
+ 6875 7382
= 7383 6895
+ 6877 6902
+ 3099 6911
= 7385 7386
+ 3271 8
+ 3271 1
+ 5 7389
= 7388 7390
all 7391
spec 34 396 1345
spec 7392 6858 7393
spec 7387 112 7394
refl 7381
law 7396
subst 7384 7380 7310 7395 7397
+ 6877 6895
+ 6875 6911
= 7399 7400
spec 7392 6857 7393
spec 7401 7365 7402
subst 7379 7381 7311 7398 7403
refl 7375
law 7405
subst 7378 7374 7311 7404 7406
+ 6877 8
+ 5 6911
= 7408 7409
spec 7392 1 7393
spec 7410 7366 7411
subst 7373 7375 7312 7407 7412
+ 112 6990
+ 396 7414
+ 127 6993
+ 6877 7416
= 7417 6911
= 7416 1
+ 112 6989
+ 1 7420
+ 127 6992
+ 5 7422
= 7423 8
= 7422 1
+ 112 6858
+ 6857 7426
+ 127 3099
+ 6875 7428
= 7429 6895
= 128 5775
spec 15 112 1345
spec 7431 6858 7432
refl 7427
law 7434
subst 7430 7426 7365 7433 7435
+ 127 6895
+ 6875 128
= 7437 7438
+ 248 8
+ 5 4455
= 7440 7441
all 7442
spec 34 112 1345
spec 7443 6857 7444
spec 7439 6858 7445
subst 7425 7427 7366 7436 7446
refl 7421
law 7448
subst 7424 7420 7366 7447 7449
+ 127 8
+ 5 128
= 7451 7452
spec 7443 1 7444
spec 7453 6989 7454
subst 7419 7421 7367 7450 7455
refl 7415
law 7457
subst 7418 7414 7367 7456 7458
+ 7255 1
+ 6877 128
= 7460 7461
+ 3271 5
+ 7463 1
= 7464 7388
all 7465
spec 23 396 1345
spec 7466 112 7467
spec 7462 6990 7468
subst 7364 7415 7368 7459 7469
subst 7364 7368 7312 7413 7470
refl 7360
law 7472
subst 7363 7359 7312 7471 7473
+ 7256 1
+ 6876 7460
= 7475 7476
spec 6920 6860 6921
spec 7477 6990 7478
subst 7309 7360 7313 7474 7479
subst 7309 7313 7262 7358 7480
refl 7305
law 7482
subst 7308 7304 7262 7481 7483
+ 7257 1
+ 17 7475
= 7485 7486
spec 6932 6861 6933
spec 7487 6990 7488
subst 7259 7305 7263 7484 7489
subst 7259 7263 6865 7303 7490
+ 6862 5612
+ 7257 6846
= 7493 7485
= 6846 1
* 6982 1
* 6986 5
= 7497 1
* 6981 1
+ 55 7499
* 6985 5
+ 222 7501
= 7502 1
+ 1 7499
+ 5 7501
= 7505 8
= 7501 1
* 6856 1
+ 7508 7191
* 6874 5
* 686 5
+ 7510 7511
= 7512 1
+ 6857 7191
+ 6875 7511
= 7515 6895
* 686 1
= 7517 7204
spec 66 248 1345
spec 7518 1 7519
refl 7514
law 7521
subst 7516 7191 6858 7520 7522
+ 1 7511
= 7512 7524
= 7510 1
* 127 6858
* 248 3099
= 7528 1
* 1 127
* 7530 248
* 396 1
* 5 7191
= 7532 7533
spec 86 1 1345
spec 85 127 7535
spec 7534 248 7536
* 127 1
* 7538 248
* 248 5
* 7540 686
= 7541 7204
= 7191 6858
spec 66 127 1345
spec 7543 1 7544
refl 7539
law 7546
subst 7542 7538 7530 7545 7547
= 1 7541
* 7540 1
* 248 59
= 7550 7551
* 7511 1
* 686 59
= 7553 7554
all 7555
spec 86 127 1345
spec 7556 1 7557
spec 7552 248 7558
subst 7549 7539 7527 7559 7547
subst 7529 7539 7531 7548 7560
subst 7529 7531 6857 7537 7561
* 127 7191
* 248 7511
= 7564 7191
refl 7563
law 7566
subst 7565 7191 6858 7520 7567
* 6874 1
* 248 7517
= 7569 7570
spec 7556 248 7557
spec 7571 1 7572
subst 7526 7563 7527 7568 7573
subst 7526 7527 6857 7562 7574
refl 7509
law 7576
subst 7525 7508 6857 7575 7577
subst 7513 7514 6989 7523 7578
* 6985 1
+ 7569 7517
= 7580 7581
* 7146 1
* 6914 1
+ 7584 59
= 7583 7585
all 7586
spec 80 6856 1345
spec 7587 248 7588
spec 7582 1 7589
subst 7507 7509 6989 7579 7590
refl 7504
law 7592
subst 7506 7499 6989 7591 7593
+ 1 7501
= 7502 7595
spec 56 1 1345
refl 7500
law 7598
subst 7596 55 1 7597 7599
subst 7503 7504 6990 7594 7600
* 6986 1
+ 55 7580
= 7602 7603
spec 7198 6981 7199
spec 7604 1 7605
subst 7498 7500 6990 7601 7606
= 6846 64
subst 7608 2318 6982 7238 6849
subst 7495 7496 6990 7607 7609
refl 7492
law 7611
subst 7494 5612 6990 7610 7612
+ 1 6846
= 6854 7614
= 6842 1
= 6842 5775
= 6841 1
= 6841 70
refl 6836
law 7620
subst 7619 2318 6982 7238 7621
subst 7618 7016 6869 7062 7622
refl 6837
law 7624
subst 7617 6836 6869 7623 7625
subst 7616 6898 6862 6936 7626
+ 6837 5612
refl 7628
law 7629
subst 7615 6837 6862 7627 7630
subst 6855 7492 7254 7613 7631
subst 6855 7254 6865 7491 7632
subst 6855 6865 6830 7253 7633
subst 6844 5612 17 6853 7634
subst 6835 6837 686 6840 7635
mp 6831 6832 7636
intro 7637
mp 6828 1345 7638
intro 7639
gen 7640
mp 6822 1345 7641
intro 7642
dne 7643
mp 6819 1345 7644
intro 7645
gen 7646
mp 253 6814 7647
intro 7648
dne 7649
mp 653 6808 7650
intro 7651
intro 7652
intro 7653
gen 7654
gen 7655
gen 7656
gen 7657
gen 7658
mp 663 6801 7659
intro 7660
* 127 112
+ 7662 17
* 838 7663
+ 112 7664
= 7665 1
* 5 112
* 1 7667
* 17 112
* 1 7669
* 112 112
* 17 7671
* 1 7672
+ 17 7669
+ 5 7674
+ 7673 7675
+ 7670 7676
+ 7668 7677
+ 64 7678
* 5 7663
+ 7680 112
* 7681 734
+ 7682 17
= 1 7683
= 7683 1
+ 7673 7674
+ 7670 7686
+ 7668 7687
+ 64 7688
+ 7689 5
* 5 17
* 5 3414
* 112 127
* 5 7693
* 127 127
* 112 7695
* 5 7696
+ 112 7693
+ 7697 7698
+ 7694 7699
+ 7692 7700
+ 7691 7701
+ 7702 17
= 7703 1
+ 7688 5
+ 64 7705
+ 7701 17
+ 7691 7707
+ 7691 1
= 7708 7709
= 7707 1
+ 7687 5
+ 7668 7712
+ 7700 17
+ 7692 7714
+ 7692 1
= 7715 7716
= 7714 1
+ 7686 5
+ 7670 7719
+ 7699 17
+ 7694 7721
+ 7694 1
= 7722 7723
= 7721 1
+ 7674 5
+ 7673 7726
+ 7698 17
+ 7697 7728
+ 7697 1
= 7729 7730
= 7728 1
+ 5 7669
+ 17 7733
+ 112 25
+ 17 113
= 7735 7736
all 7453
spec 34 17 1345
spec 7738 5 7739
spec 7737 7669 7740
+ 7669 5
+ 17 7742
+ 7693 17
+ 112 7744
= 7745 113
+ 7693 1
+ 1 7693
= 7747 7748
spec 15 7669 1345
spec 7749 5 7750
refl 7743
law 7752
subst 7746 7742 7733 7751 7753
+ 7698 1
+ 112 7747
= 7755 7756
+ 4545 1
= 7758 7451
all 7759
spec 23 17 1345
spec 7760 7669 7761
spec 7757 5 7762
subst 7732 7743 7734 7754 7763
subst 7732 7734 7675 7741 7764
refl 7727
law 7766
subst 7731 7726 7675 7765 7767
+ 7699 1
+ 7697 7755
= 7769 7770
* 248 248
* 127 7772
* 17 7773
+ 7774 5
+ 7775 1
+ 7774 8
= 7776 7777
all 7778
spec 23 7673 1345
spec 7779 7674 7780
spec 7771 5 7781
subst 7725 7727 7676 7768 7782
refl 7720
law 7784
subst 7724 7719 7676 7783 7785
+ 7700 1
+ 7694 7769
= 7787 7788
* 17 6856
+ 7790 5
+ 7791 1
+ 7790 8
= 7792 7793
all 7794
spec 23 7670 1345
spec 7795 7686 7796
spec 7789 5 7797
subst 7718 7720 7677 7786 7798
refl 7713
law 7800
subst 7717 7712 7677 7799 7801
+ 7701 1
+ 7692 7787
= 7803 7804
* 17 968
+ 7806 5
+ 7807 1
+ 7806 8
= 7808 7809
all 7810
spec 23 7668 1345
spec 7811 7687 7812
spec 7805 5 7813
subst 7711 7713 7678 7802 7814
refl 7706
law 7816
subst 7710 7705 7678 7815 7817
+ 7702 1
+ 7691 7803
= 7819 7820
+ 7742 1
+ 7669 8
= 7822 7823
all 7824
spec 23 64 1345
spec 7825 7688 7826
spec 7821 5 7827
subst 7704 7706 7679 7818 7828
= 7683 42
= 7682 1
+ 7670 17
+ 64 7832
+ 51 112
* 7833 7834
+ 7694 112
+ 7691 7836
* 7837 7175
= 7838 1
+ 64 7668
+ 7840 7687
+ 7691 7692
+ 7842 1
+ 7691 7716
= 7843 7844
spec 7825 7668 7826
spec 7845 7687 7846
* 64 7834
* 7832 7834
+ 7848 7849
* 7691 7175
* 7836 7175
+ 7851 7852
= 7853 1
+ 7840 7849
+ 7842 7852
= 7856 7843
= 7852 1
+ 7670 7673
+ 7859 7674
+ 7694 7697
+ 7861 1
+ 7694 7730
= 7862 7863
spec 7795 7673 7796
spec 7864 7674 7865
* 7670 7834
* 17 7834
+ 7867 7868
* 7694 7175
* 112 7175
+ 7870 7871
= 7872 1
+ 7859 7868
+ 7861 7871
= 7875 7862
= 7871 1
+ 7029 7669
* 112 51
+ 7879 7693
= 7880 7748
spec 53 17 1345
refl 7878
law 7883
subst 7881 7029 17 7882 7884
* 112 216
+ 7879 444
= 7886 7887
* 127 8
* 127 5
+ 7890 7538
= 7889 7891
all 7892
spec 74 17 1345
spec 7893 51 7894
spec 7888 112 7895
subst 7877 7878 7674 7885 7896
refl 7874
law 7898
subst 7876 7868 7674 7897 7899
+ 1 7871
= 7872 7901
= 7870 1
* 7670 51
* 7670 112
+ 7904 7905
* 7694 51
* 7694 127
+ 7907 7908
= 7909 1
+ 7670 7905
+ 7694 7908
= 7912 7723
= 7908 1
* 7669 112
* 1 7915
* 7693 127
* 5 7917
= 7918 59
* 7693 1
* 112 7538
= 7920 7921
* 7890 1
* 127 59
= 7923 7924
all 7925
spec 86 17 1345
spec 7926 112 7927
spec 7922 112 7928
refl 7916
law 7930
subst 7919 7915 7672 7929 7931
* 7694 1
* 5 7920
= 7933 7934
spec 85 7669 7535
spec 7935 112 7936
subst 7914 7916 7673 7932 7937
refl 7911
law 7939
subst 7913 7905 7673 7938 7940
+ 1 7908
= 7909 7942
spec 53 7670 1345
refl 7906
law 7945
subst 7943 7904 7670 7944 7946
subst 7910 7911 7859 7941 7947
* 7694 216
+ 7907 7933
= 7949 7950
* 7790 8
* 7790 5
* 7790 1
+ 7953 7954
= 7952 7955
all 7956
spec 74 7670 1345
spec 7957 51 7958
spec 7951 112 7959
subst 7903 7906 7859 7948 7960
refl 7869
law 7962
subst 7902 7867 7859 7961 7963
subst 7873 7874 7860 7900 7964
* 7836 1
+ 7933 444
= 7966 7967
* 7791 1
+ 7954 59
= 7969 7970
all 7971
spec 80 7670 1345
spec 7972 17 7973
spec 7968 7834 7974
subst 7858 7869 7860 7965 7975
subst 7858 7860 7687 7866 7976
refl 7855
law 7978
subst 7857 7849 7687 7977 7979
+ 1 7852
= 7853 7981
= 7851 1
* 64 51
* 64 112
+ 7984 7985
* 7691 51
* 7691 127
+ 7987 7988
= 7989 1
+ 64 7985
+ 7691 7988
= 7992 7709
* 7691 1
* 5 70
= 7994 7995
spec 85 5 7535
spec 7996 112 7997
refl 7991
law 7999
subst 7993 7985 7668 7998 8000
+ 1 7988
= 7989 8002
spec 53 64 1345
refl 7986
law 8005
subst 8003 7984 64 8004 8006
subst 7990 7991 7840 8001 8007
* 7691 216
+ 7987 7994
= 8009 8010
* 7669 8
* 7669 5
* 7669 1
+ 8013 8014
= 8012 8015
all 8016
spec 74 64 1345
spec 8017 51 8018
spec 8011 112 8019
subst 7983 7986 7840 8008 8020
refl 7850
law 8022
subst 7982 7848 7840 8021 8023
subst 7854 7855 7841 7980 8024
* 7837 1
+ 7994 7966
= 8026 8027
* 7742 1
+ 8014 59
= 8029 8030
all 8031
spec 80 64 1345
spec 8032 7832 8033
spec 8028 7834 8034
subst 7839 7850 7841 8025 8035
subst 7839 7841 7689 7847 8036
* 7833 241
* 7837 734
= 8039 8026
= 734 1
+ 112 51
spec 7431 51 7432
= 1 7207
= 7207 1
+ 112 0
s 8046
= 7214 193
add0 112
law 8049
refl 8047
law 8051
subst 8048 8046 112 8050 8052
addS 112 0
law 8054
subst 8045 8047 241 8053 8055
refl 8042
law 8057
subst 8044 8042 241 8056 8058
subst 8041 8042 7834 8043 8059
refl 8038
law 8061
subst 8040 241 7834 8060 8062
* 1 734
= 7682 8064
= 7681 1
+ 64 7670
+ 8067 17
+ 7691 7694
+ 8069 1
+ 7691 7723
= 8070 8071
spec 7825 7670 7826
spec 8072 17 8073
= 7681 4731
= 7680 1
* 1 7733
* 5 25
+ 7691 59
= 8078 8079
spec 73 5 7080
spec 8080 7669 8081
= 7680 59
= 7663 1
= 7663 42
= 7538 7530
spec 66 112 1345
spec 8086 17 8087
refl 632
law 8089
subst 8085 538 7669 8088 8090
subst 8084 7742 7733 7751 8091
refl 635
law 8093
subst 8083 632 7733 8092 8094
subst 8076 8077 8067 8082 8095
refl 636
law 8097
subst 8075 635 8067 8096 8098
subst 8066 8068 7833 8074 8099
refl 637
law 8101
subst 8065 636 7833 8100 8102
subst 7831 8038 7835 8063 8103
subst 7831 7835 7689 8037 8104
refl 638
law 8106
subst 7830 637 7689 8105 8107
subst 7685 7690 7679 7829 8108
subst 7684 638 7679 8109 8107
+ 7673 7733
+ 7670 8111
+ 7668 8112
+ 64 8113
+ 17 8114
+ 17 7693
+ 7697 8116
+ 7694 8117
+ 7692 8118
+ 7691 8119
+ 112 8120
= 8121 1
+ 17 8113
+ 64 8123
+ 112 8119
+ 7691 8125
= 8126 7709
= 8125 1
+ 17 8112
+ 7668 8129
+ 112 8118
+ 7692 8131
= 8132 7716
= 8131 1
+ 17 8111
+ 7670 8135
+ 112 8117
+ 7694 8137
= 8138 7723
= 8137 1
+ 7673 7734
+ 112 8116
+ 7697 8142
= 8143 7730
refl 8141
law 8145
subst 8144 7734 7675 7741 8146
+ 112 7730
+ 7697 113
= 8148 8149
spec 7738 7673 7739
spec 8150 7733 8151
subst 8140 8141 7676 8147 8152
refl 8136
law 8154
subst 8139 8135 7676 8153 8155
+ 112 7723
+ 7694 113
= 8157 8158
spec 7738 7670 7739
spec 8159 8111 8160
subst 8134 8136 7677 8156 8161
refl 8130
law 8163
subst 8133 8129 7677 8162 8164
+ 112 7716
+ 7692 113
= 8166 8167
spec 7738 7668 7739
spec 8168 8112 8169
subst 8128 8130 7678 8165 8170
refl 8124
law 8172
subst 8127 8123 7678 8171 8173
+ 112 7709
+ 7691 113
= 8175 8176
spec 7738 64 7739
spec 8177 8113 8178
subst 8122 8124 7679 8174 8179
= 7665 113
= 7664 1
* 1 112
+ 1 8183
+ 51 8184
* 8185 7733
* 5 127
+ 5 8187
+ 51 8188
* 8189 8116
= 8190 1
+ 7668 7859
+ 64 8192
+ 7733 8193
+ 7692 7861
+ 7691 8195
+ 8116 8196
= 8197 1
+ 7673 7669
+ 7670 8199
+ 7668 8200
+ 64 8201
+ 5 8202
+ 7697 7693
+ 7694 8204
+ 7692 8205
+ 7691 8206
+ 17 8207
= 8208 1
+ 5 8201
+ 64 8210
+ 17 8206
+ 7691 8212
= 8213 7709
= 8212 1
+ 5 8200
+ 7668 8216
+ 17 8205
+ 7692 8218
= 8219 7716
= 8218 1
+ 5 8199
+ 7670 8222
+ 17 8204
+ 7694 8224
= 8225 7723
+ 17 7730
+ 7697 25
= 8227 8228
spec 7285 7673 7286
spec 8229 7669 8230
refl 8223
law 8232
subst 8226 8222 8111 8231 8233
+ 17 7723
+ 7694 25
= 8235 8236
spec 7285 7670 7286
spec 8237 8199 8238
subst 8221 8223 8112 8234 8239
refl 8217
law 8241
subst 8220 8216 8112 8240 8242
+ 17 7716
+ 7692 25
= 8244 8245
spec 7285 7668 7286
spec 8246 8200 8247
subst 8215 8217 8113 8243 8248
refl 8211
law 8250
subst 8214 8210 8113 8249 8251
+ 17 7709
+ 7691 25
= 8253 8254
spec 7285 64 7286
spec 8255 8201 8256
subst 8209 8211 8114 8252 8257
+ 7669 8193
+ 5 8259
+ 7693 8196
+ 17 8261
= 8262 25
= 8261 1
+ 7669 8192
+ 64 8265
+ 7693 8195
+ 7691 8267
= 8268 7709
= 8267 1
+ 7669 7859
+ 7668 8271
+ 7693 7861
+ 7692 8273
= 8274 7716
= 8273 1
+ 7669 7673
+ 7670 8277
+ 7693 7697
+ 7694 8279
= 8280 7723
spec 7749 7673 7750
refl 8278
law 8283
subst 8281 8277 8199 8282 8284
+ 7693 7723
+ 7694 7747
= 8286 8287
+ 6856 8
+ 6856 1
+ 5 8290
= 8289 8291
all 8292
spec 34 7669 1345
spec 8293 7670 8294
spec 8288 7673 8295
subst 8276 8278 8200 8285 8296
refl 8272
law 8298
subst 8275 8271 8200 8297 8299
+ 7693 7716
+ 7692 7747
= 8301 8302
spec 8293 7668 8294
spec 8303 7859 8304
subst 8270 8272 8201 8300 8305
refl 8266
law 8307
subst 8269 8265 8201 8306 8308
+ 7693 7709
+ 7691 7747
= 8310 8311
spec 8293 64 8294
spec 8312 8192 8313
subst 8264 8266 8202 8309 8314
refl 8260
law 8316
subst 8263 8259 8202 8315 8317
+ 8116 1
+ 17 7747
= 8319 8320
spec 6932 7669 6933
spec 8321 8193 8322
subst 8198 8260 8203 8318 8323
subst 8198 8203 8114 8258 8324
* 51 7733
* 8184 7733
+ 8326 8327
* 51 8116
* 8188 8116
+ 8329 8330
= 8331 1
+ 7733 8327
+ 8116 8330
= 8334 8319
= 8330 1
+ 7668 7673
+ 8067 8337
+ 7692 7697
+ 8069 8339
= 8340 1
+ 7670 8337
+ 64 8342
+ 7694 8339
+ 7691 8344
= 8345 7709
+ 7694 7716
+ 7692 7723
= 8347 8348
+ 7790 1
+ 5 8350
= 7793 8351
all 8352
spec 34 7670 1345
spec 8353 7668 8354
spec 8349 7673 8355
refl 8343
law 8357
subst 8346 8342 8192 8356 8358
spec 8072 8337 8073
subst 8341 8343 8193 8359 8360
* 8183 7733
+ 8077 8362
* 5 8116
* 8187 8116
+ 8364 8365
= 8366 1
+ 8067 8362
+ 8069 8365
= 8369 8070
= 8365 1
* 8183 5
* 8183 7669
+ 8372 8373
* 8187 17
* 8187 7693
+ 8375 8376
= 8377 1
+ 7668 8373
+ 7692 8376
= 8380 7716
= 8376 1
* 112 7669
* 1 8383
* 127 7693
* 5 8385
= 8386 59
= 8385 1
* 538 112
* 7662 127
= 8390 7530
refl 8389
law 8392
subst 8391 538 7669 8088 8393
= 1 8390
* 7662 1
* 127 444
= 8396 8397
all 7552
spec 86 112 1345
spec 8399 17 8400
spec 8398 112 8401
subst 8395 8389 8383 8402 8393
subst 8388 8389 7915 8394 8403
subst 8388 7915 7672 7929 8404
refl 8384
law 8406
subst 8387 8383 7672 8405 8407
* 8187 1
* 5 7538
= 8409 8410
spec 85 112 7535
spec 8411 7669 8412
subst 8382 8384 7673 8408 8413
refl 8379
law 8415
subst 8381 8373 7673 8414 8416
+ 1 8376
= 8377 8418
= 8375 1
* 1 148
* 5 146
= 8422 59
spec 8086 5 8087
refl 8421
law 8425
subst 8423 148 7667 8424 8426
spec 8411 5 8412
subst 8420 8421 7668 8427 8428
refl 8374
law 8430
subst 8419 8372 7668 8429 8431
subst 8378 8379 8337 8417 8432
* 8187 25
+ 8375 8409
= 8434 8435
* 17 248
* 8437 8
* 8437 5
* 8437 1
+ 8439 8440
= 8438 8441
all 8442
spec 74 8183 1345
spec 8443 5 8444
spec 8436 7669 8445
subst 8371 8374 8337 8433 8446
refl 8368
law 8448
subst 8370 8362 8337 8447 8449
+ 1 8365
= 8366 8451
refl 8363
law 8453
subst 8452 8077 8067 8082 8454
subst 8367 8368 8338 8450 8455
* 8188 1
+ 59 8409
= 8457 8458
spec 79 8183 7106
spec 8459 7733 8460
subst 8336 8363 8338 8456 8461
subst 8336 8338 8193 8361 8462
refl 8333
law 8464
subst 8335 8327 8193 8463 8465
+ 1 8330
= 8331 8467
= 8329 1
* 51 7669
+ 222 8470
* 51 7693
+ 2201 8472
= 8473 1
+ 5 8470
+ 17 8472
= 8476 25
spec 56 7669 1345
refl 8475
law 8479
subst 8477 8470 7669 8478 8480
+ 1 8472
= 8473 8482
spec 56 5 1345
refl 8471
law 8485
subst 8483 222 5 8484 8486
subst 8474 8475 7733 8481 8487
* 51 25
+ 2201 55
= 8489 8490
* 51 8
+ 222 55
= 8492 8493
all 8494
spec 74 51 1345
spec 8495 5 8496
spec 8491 7669 8497
subst 8469 8471 7733 8488 8498
refl 8328
law 8500
subst 8468 8326 7733 8499 8501
subst 8332 8333 8194 8466 8502
* 8189 1
+ 55 8457
= 8504 8505
spec 7198 8184 7199
spec 8506 7733 8507
subst 8191 8328 8194 8503 8508
subst 8191 8194 8114 8325 8509
* 8185 632
* 8189 7663
= 8512 8504
refl 8511
law 8514
subst 8513 632 7733 8092 8515
* 1 7663
= 7664 8517
= 838 1
+ 8184 51
+ 8188 51
= 8521 1
+ 51 8183
+ 1 8523
+ 5 216
+ 51 8
= 8525 8526
spec 34 1 1345
spec 33 51 8528
spec 8527 8183 8529
+ 8183 51
+ 1 8531
+ 8187 51
+ 5 8533
= 8534 8
+ 8187 1
+ 1 8187
= 8536 8537
spec 15 8183 1345
spec 8538 51 8539
refl 8532
law 8541
subst 8535 8531 8523 8540 8542
+ 8188 1
+ 5 8536
= 8544 8545
spec 22 8183 6975
spec 8546 51 8547
subst 8522 8532 8524 8543 8548
subst 8522 8524 8185 8530 8549
s 8184
= 1 8521
+ 8184 0
s 8553
+ 8188 0
s 8555
= 8556 193
add0 8184
law 8558
refl 8554
law 8560
subst 8557 8553 8184 8559 8561
addS 8184 0
law 8563
subst 8522 8554 8551 8562 8564
refl 8520
law 8566
subst 8552 8520 8551 8565 8567
= 838 193
= 741 1
* 7834 1
* 7175 5
= 8572 1
+ 55 444
+ 222 7890
= 8575 1
+ 1 444
+ 5 7890
= 8578 8
spec 8086 1 8087
refl 8577
law 8581
subst 8579 444 8183 8580 8582
+ 1 7890
= 8575 8584
refl 8574
law 8586
subst 8585 55 1 7597 8587
subst 8576 8577 8184 8583 8588
* 7175 1
+ 55 7538
= 8590 8591
spec 7198 112 7199
spec 8592 1 8593
subst 8573 8574 8184 8589 8594
= 741 64
refl 493
law 8597
subst 8596 241 7834 8060 8598
subst 8570 8571 8184 8595 8599
refl 631
law 8601
subst 8569 493 8184 8600 8602
subst 8519 8551 8520 8568 8603
subst 8519 8520 8185 8550 8604
refl 633
law 8606
subst 8518 631 8185 8605 8607
subst 8182 8511 8186 8516 8608
subst 8182 8186 8114 8510 8609
refl 634
law 8611
subst 8181 633 8114 8610 8612
subst 7666 8115 7679 8180 8613
subst 7666 7679 638 8110 8614
gen 8615
gen 8616
gen 8617
gen 8618
mp 643 7661 8619
intro 8620
imp 612 6380
all 8622
imp 8623 89
all 8624
imp 8625 89
imp 204 8626
all 8627
spec 8627 1 1345
spec 92 1 1345
mp 92 8629 8630
intro 8631
imp 492 6380
all 8633
imp 8634 89
all 8635
imp 8636 89
imp 568 8637
imp 8627 8638
all 8639
imp 240 621
all 8641
imp 8642 89
all 8643
imp 8644 89
imp 97 8645
ind 8627
* 6 112
s 8648
* 8649 1
* 278 0
s 8651
= 8650 8652
imp 8653 89
all 8654
imp 8655 89
imp 240 8656
all 8657
spec 8643 0 1345
spec 181 1 1345
imp 97 186
imp 395 8661
= 317 17
imp 8663 89
all 8664
imp 8665 89
imp 108 3636
imp 8666 8667
all 8668
spec 125 193 1345
spec 8669 0 8670
spec 8662 1 8671
mp 240 8672 1345
spec 97 1 1345
mp 97 8673 8674
mp 180 8660 8675
intro 8676
dne 8677
intro 8678
gen 8679
mp 8658 8659 8680
intro 8681
intro 8682
mp 8646 8647 8683
spec 5575 5 5576
mp 102 8685 5578
mp 568 8686 1345
mp 204 1345 8687
= 7 734
imp 8689 89
all 8690
imp 8691 89
* 2374 17
s 8693
= 6390 8694
imp 8695 89
all 8696
imp 8697 89
imp 8692 8698
all 8699
imp 8700 89
all 8701
imp 8702 89
* 573 5
= 8704 6601
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
= 113 112
imp 8711 89
all 8712
imp 8713 89
* 688 5
= 8715 6612
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 6371 8722
imp 6540 8723
imp 5076 8724
imp 5069 8725
imp 4615 5118
imp 435 8727
all 8728
* 857 5
s 6637
= 8730 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 568 8738
imp 5199 8739
imp 8729 8740
imp 5114 8741
all 8742
= 216 292
imp 8744 89
all 8745
imp 8746 89
= 59 318
imp 8748 89
all 8749
imp 8750 89
imp 553 8751
imp 435 8752
all 8753
* 889 5
* 4311 1
s 8756
= 8755 8757
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 568 8764
imp 564 8765
imp 8754 8766
imp 8747 8767
all 8768
all 8769
spec 589 112 1345
spec 8770 17 8771
spec 8743 17 8772
spec 8726 5 8773
mp 549 8774 1345
mp 560 8775 1345
spec 92 17 1345
mp 8714 8776 8777
mp 911 8778 1345
* 6741 17
s 8780
= 6769 8781
imp 8782 89
all 8783
imp 8784 89
imp 1249 8785
all 8786
imp 8787 89
all 8788
imp 8789 89
* 5324 1
* 5355 17
s 8792
= 8791 8793
imp 8794 89
all 8795
imp 8796 89
imp 1145 8797
all 8798
imp 8799 89
all 8800
imp 8801 89
* 127 8781
+ 8803 17
* 6741 8804
s 8805
= 6769 8806
imp 8807 89
all 8808
imp 8809 89
imp 1249 8810
all 8811
* 17 6601
+ 8813 1
spec 8800 8814 1345
* 889 1
= 8816 5
imp 8817 89
all 8818
imp 8819 89
s 6846
* 6438 8821
* 112 8821
+ 8823 5
* 2374 8824
s 8825
= 1 8806
* 6741 1
s 8828
* 127 8829
+ 8830 1
* 6741 8831
s 8832
* 6743 8829
= 8833 8834
* 5355 1
s 8836
* 5 8837
+ 8838 1
* 5355 8839
s 8840
* 5355 5
s 8842
* 8843 8837
= 8841 8844
all 8845
spec 600 2374 1345
spec 8846 112 8847
spec 8835 5 8848
refl 8826
law 8850
subst 8827 8826 8822 8849 8851
= 1 127
imp 8853 89
* 6743 8781
= 6769 8855
imp 8856 89
all 8857
imp 8858 89
* 5355 248
s 8860
= 8816 8861
imp 8862 89
all 8863
imp 8864 89
* 8861 5
= 8816 8866
imp 8867 89
all 8868
imp 8869 89
imp 8865 8870
= 6693 17
imp 8872 89
all 8873
imp 8874 89
= 6693 69
imp 8876 89
all 8877
imp 8878 89
imp 8875 8879
all 8880
* 193 686
s 8882
spec 455 8883 1345
spec 8881 6438 8884
spec 8871 8821 8885
= 8791 8861
imp 8887 89
all 8888
imp 8889 89
imp 1026 8890
spec 8891 1 1345
spec 209 127 2632
spec 457 127 2634
mp 1249 8894 1345
mp 4463 8893 8895
mp 8854 8896 1345
mp 1169 8892 8897
mp 6773 8886 8898
mp 8859 1345 8899
intro 8900
* 5355 112
s 8902
* 8861 8903
= 8791 8904
imp 8905 89
all 8906
imp 8907 89
subst 2682 1 127 1345 2684
* 960 318
s 8910
* 8911 1
= 8912 5
imp 8913 89
all 8914
imp 8915 89
* 8821 6438
= 1 8855
* 6743 1
* 1 6743
= 8919 8920
spec 66 6438 1345
spec 8921 8821 8922
refl 8822
law 8924
subst 8918 8822 8917 8923 8925
* 4281 1
= 8927 8781
imp 8928 89
all 8929
imp 8930 89
= 8912 8903
imp 8932 89
all 8933
imp 8934 89
* 8903 5
= 8912 8936
imp 8937 89
all 8938
imp 8939 89
imp 8935 8940
* 293 894
s 8942
* 8943 1
= 8944 17
imp 8945 89
all 8946
imp 8947 89
= 8944 69
imp 8949 89
all 8950
imp 8951 89
imp 8948 8952
all 8953
spec 455 4252 1345
spec 8954 8821 8955
spec 8941 6438 8956
* 4252 17
= 8958 8821
spec 8929 17 1345
mp 8959 8960 1345
intro 8961
mp 8931 8957 8962
subst 8916 8917 8822 8926 8963
subst 8908 127 1 8909 8964
mp 8859 1345 8965
intro 8966
mp 8854 8901 8967
intro 8968
dne 8969
subst 8820 8822 8826 8852 8970
intro 8971
gen 8972
mp 8812 8815 8973
intro 8974
mp 8802 1345 8975
intro 8976
gen 8977
mp 8707 1345 8978
intro 8979
dne 8980
mp 8790 1345 8981
intro 8982
gen 8983
mp 8710 8779 8984
intro 8985
dne 8986
mp 8703 1345 8987
intro 8988
gen 8989
mp 8625 8688 8990
intro 8991
dne 8992
intro 8993
intro 8994
gen 8995
mp 8640 8684 8996
mp 8628 8632 8997
intro 8998
intro 8999
gen 9000
gen 9001
mp 630 8621 9002
intro 9003
s 148
* 17 9005
+ 9006 5
* 112 9007
s 9008
= 9009 1
* 17 17
* 5 9011
* 1 9012
+ 3177 7691
+ 9013 9014
+ 51 9015
s 538
* 9017 9005
= 1 9018
= 9018 1
+ 51 7691
+ 51 3177
* 9021 9022
+ 51 7669
+ 51 7667
* 9024 9025
= 9026 1
+ 9013 7691
+ 9022 9028
* 5 7672
+ 9030 7669
+ 9025 9031
= 9032 1
+ 3177 9028
+ 51 9034
+ 7667 9031
+ 51 9036
= 9037 216
+ 9030 1
+ 7667 9039
+ 7667 1
+ 9030 9041
= 9040 9042
+ 3414 8
+ 3414 1
+ 5 9045
= 9044 9046
all 9047
spec 34 3177 1345
spec 9048 9013 9049
spec 9043 7691 9050
refl 9035
law 9052
subst 9038 9034 9015 9051 9053
+ 9025 1
+ 51 9041
= 9055 9056
+ 7194 1
= 9058 8526
all 9059
spec 23 51 1345
spec 9060 3177 9061
spec 9057 9028 9062
subst 9033 9035 9016 9054 9063
* 51 9022
* 7691 9022
+ 9065 9066
* 51 9025
* 7669 9025
+ 9068 9069
= 9070 1
+ 9022 9066
+ 9025 9069
= 9073 9055
= 9069 1
+ 7691 9013
+ 7669 1
+ 1 7669
= 9077 9078
spec 15 7691 1345
spec 9079 9013 9080
* 7691 3177
+ 7987 9082
* 7669 51
* 7669 7667
+ 9084 9085
= 9086 1
+ 7691 9082
+ 7669 9085
= 9089 9077
= 9085 1
* 1 9011
* 5 9092
* 5 7671
* 17 9094
= 9095 1
* 64 9011
spec 7996 9011 7997
* 59 9011
* 69 7671
* 1 7671
= 9100 9101
= 70 3177
spec 66 5 1345
spec 9103 1 9104
refl 9099
law 9106
subst 9102 59 64 9105 9107
= 1 9100
* 148 1
* 112 59
= 9110 9111
all 9112
spec 86 5 1345
spec 9113 1 9114
spec 84 9011 9115
subst 9109 9099 9093 9116 9107
subst 9096 9099 9097 9108 9117
subst 9096 9097 9013 9098 9118
* 17 3177
* 5 9120
* 112 7667
* 17 9122
= 9123 70
= 9122 1
* 3177 17
* 7667 1
* 5 444
= 9127 9128
spec 85 17 7535
spec 9129 17 9130
* 70 17
* 148 112
= 9133 8183
= 444 8183
spec 66 17 1345
spec 9135 1 9136
refl 9132
law 9138
subst 9134 70 3177 9137 9139
= 1 9133
spec 7926 1 7927
spec 9112 17 9142
subst 9141 9132 9120 9143 9139
subst 9125 9132 9126 9140 9144
subst 9125 9126 9092 9131 9145
refl 9121
law 9147
subst 9124 9120 9092 9146 9148
* 17 444
= 8014 9150
spec 9113 17 9114
spec 9151 3177 9152
subst 9091 9121 9093 9149 9153
subst 9091 9093 9013 9119 9154
refl 9088
law 9156
subst 9090 9082 9013 9155 9157
+ 1 9085
= 9086 9159
spec 53 7691 1345
refl 9083
law 9162
subst 9160 7987 7691 9161 9163
subst 9087 9088 9076 9158 9164
* 7669 216
+ 9084 8014
= 9166 9167
* 7693 8
* 7693 5
+ 9170 7920
= 9169 9171
all 9172
spec 74 7691 1345
spec 9173 51 9174
spec 9168 3177 9175
subst 9075 9083 9076 9165 9176
subst 9075 9076 9028 9081 9177
refl 9072
law 9179
subst 9074 9066 9028 9178 9180
+ 1 9069
= 9070 9182
= 9068 1
* 51 51
* 51 3177
+ 9185 9186
* 51 7667
+ 9185 9188
= 9189 1
+ 51 9186
+ 51 9188
= 9192 216
spec 56 3177 1345
refl 9191
law 9195
subst 9193 9186 3177 9194 9196
+ 1 9188
= 9189 9198
spec 56 51 1345
refl 9187
law 9201
subst 9199 9185 51 9200 9202
subst 9190 9191 9022 9197 9203
* 51 216
+ 9185 55
= 9205 9206
spec 8495 51 8496
spec 9207 3177 9208
subst 9184 9187 9022 9204 9209
refl 9067
law 9211
subst 9183 9065 9022 9210 9212
subst 9071 9072 9029 9181 9213
* 9024 1
+ 55 8014
= 9215 9216
spec 7198 7691 7199
spec 9217 9022 9218
subst 9027 9067 9029 9214 9219
subst 9027 9029 9016 9064 9220
* 9021 591
* 9024 9005
= 9223 9215
= 9005 1
+ 3177 51
+ 1 7667
= 9041 9227
spec 15 3177 1345
spec 9228 51 9229
s 3177
+ 7667 51
= 1 9232
= 9232 1
+ 3177 0
s 9235
+ 7667 0
s 9237
= 9238 193
add0 3177
law 9240
refl 9236
law 9242
subst 9239 9235 3177 9241 9243
addS 3177 0
law 9245
subst 9234 9236 9231 9244 9246
refl 9226
law 9248
subst 9233 9226 9231 9247 9249
= 9005 193
refl 591
law 9252
subst 9251 70 3177 9137 9253
subst 9225 9231 9226 9250 9254
subst 9225 9226 9022 9230 9255
refl 9222
law 9257
subst 9224 591 9022 9256 9258
* 1 9005
= 9018 9260
= 9017 1
+ 7691 51
spec 9079 51 9080
s 7691
+ 7669 51
= 1 9266
= 9266 1
+ 7691 0
s 9269
+ 7669 0
s 9271
= 9272 193
add0 7691
law 9274
refl 9270
law 9276
subst 9273 9269 7691 9275 9277
addS 7691 0
law 9279
subst 9268 9270 9265 9278 9280
refl 9263
law 9282
subst 9267 9263 9265 9281 9283
= 9017 193
spec 9135 5 9136
refl 596
law 9287
subst 9285 69 7691 9286 9288
subst 9262 9265 9263 9284 9289
subst 9262 9263 9021 9264 9290
refl 597
law 9292
subst 9261 596 9021 9291 9293
subst 9020 9222 9023 9259 9294
subst 9020 9023 9016 9221 9295
subst 9019 597 9016 9296 9293
+ 9015 51
+ 7667 7669
+ 9030 9299
+ 9300 51
= 9301 1
+ 51 9014
+ 9013 9303
+ 9030 216
+ 51 9039
= 9305 9306
* 17 7696
+ 9308 8
+ 9308 1
+ 5 9310
= 9309 9311
all 9312
spec 34 9013 1345
spec 9313 51 9314
spec 9307 9014 9315
+ 9014 51
+ 9013 9317
+ 9299 51
+ 9030 9319
= 9320 9039
= 9319 1
+ 3177 9021
+ 7667 216
= 9324 9056
spec 9048 51 9049
spec 9325 7691 9326
+ 3177 9263
+ 7667 9266
= 9329 9041
refl 9328
law 9331
subst 9330 9263 9021 9264 9332
+ 9299 1
+ 7667 9077
= 9334 9335
+ 3414 5
+ 9337 1
= 9338 9044
all 9339
spec 23 3177 1345
spec 9340 7691 9341
spec 9336 51 9342
subst 9322 9328 9323 9333 9343
subst 9322 9323 9303 9327 9344
refl 9318
law 9346
subst 9321 9317 9303 9345 9347
+ 9300 1
+ 9030 9334
= 9349 9350
+ 9308 5
+ 9352 1
= 9353 9309
all 9354
spec 23 9013 1345
spec 9355 9014 9356
spec 9351 51 9357
subst 9302 9318 9304 9348 9358
subst 9302 9304 9016 9316 9359
s 9015
= 1 9301
+ 9015 0
s 9363
+ 9300 0
s 9365
= 9366 193
add0 9015
law 9368
refl 9364
law 9370
subst 9367 9363 9015 9369 9371
addS 9015 0
law 9373
subst 9302 9364 9361 9372 9374
refl 9298
law 9376
subst 9362 9298 9361 9375 9377
= 9009 193
= 9008 1
* 1 7691
+ 9381 5
+ 1 9382
* 17 9383
* 5 7669
+ 9385 17
+ 5 9386
* 112 9387
= 9388 1
* 17 9382
+ 70 9390
* 112 9386
+ 148 9392
= 9393 1
+ 3177 9390
+ 7667 9392
= 9396 9041
= 9392 1
* 17 9381
+ 9399 69
* 112 9385
+ 9401 538
= 9402 1
+ 9013 69
+ 9030 538
= 9405 9039
refl 9404
law 9407
subst 9406 69 7691 9286 9408
+ 1 538
= 9402 9410
= 9401 1
* 17 7691
* 1 9413
* 5 8383
= 9415 59
= 8383 1
* 7691 17
spec 9151 17 9152
* 69 17
= 8389 8183
refl 9420
law 9422
subst 9421 69 7691 9286 9423
= 1 8389
* 538 1
* 112 70
= 9426 9427
spec 7926 5 7927
spec 9428 17 9429
subst 9425 9420 9413 9430 9423
subst 9417 9420 9418 9424 9431
subst 9417 9418 9012 9419 9432
refl 9414
law 9434
subst 9416 9413 9012 9433 9435
* 3177 7691
spec 9129 7691 9130
* 70 7691
* 148 7669
= 9440 7670
refl 9439
law 9442
subst 9441 70 3177 9137 9443
= 1 9440
spec 9112 7691 9142
subst 9445 9439 9399 9446 9443
subst 9412 9439 9437 9444 9447
subst 9412 9437 9414 9438 9448
subst 9412 9414 9013 9436 9449
refl 9400
law 9451
subst 9411 9399 9013 9450 9452
subst 9403 9404 9028 9409 9453
+ 9385 1
* 112 9455
+ 9401 444
= 9456 9457
spec 7893 9381 7894
spec 9458 5 9459
subst 9398 9400 9028 9454 9460
refl 9395
law 9462
subst 9397 9390 9028 9461 9463
+ 1 9392
= 9393 9465
refl 9391
law 9467
subst 9466 70 3177 9137 9468
subst 9394 9395 9034 9464 9469
spec 7893 1 7894
spec 7042 9382 9471
subst 9389 9391 9034 9470 9472
subst 9389 9034 9015 9051 9473
= 9008 444
= 9007 1
+ 9382 1
+ 9386 5
= 9478 1
+ 9381 13
+ 9385 8
+ 5 9455
= 9481 9482
* 17 7693
+ 9484 8
+ 9484 1
+ 5 9486
= 9485 9487
all 9488
spec 34 9381 1345
spec 9489 1 9490
spec 9483 5 9491
+ 9381 8
+ 9385 18
= 9494 9455
refl 9493
law 9496
subst 9495 8 13 7243 9497
+ 9386 1
+ 9385 25
= 9499 9500
+ 9484 5
+ 9502 1
= 9503 9485
all 9504
spec 23 9381 1345
spec 9505 5 9506
spec 9501 1 9507
subst 9479 9493 9480 9498 9508
subst 9479 9480 9383 9492 9509
= 9007 13
= 9006 1
* 5 9022
* 17 9025
= 9514 1
+ 5 9381
spec 6349 9381 6350
* 5 3177
+ 7026 9518
* 17 7667
+ 7029 9520
= 9521 1
+ 5 9518
+ 17 9520
= 9524 25
= 9520 1
* 64 17
spec 7996 17 7997
* 59 17
* 69 112
= 9530 8183
refl 9529
law 9532
subst 9531 59 64 9105 9533
= 1 9530
spec 84 17 9115
subst 9535 9529 9518 9536 9533
subst 9526 9529 9527 9534 9537
subst 9526 9527 9381 9528 9538
refl 9523
law 9540
subst 9525 9518 9381 9539 9541
+ 1 9520
= 9521 9543
refl 9519
law 9545
subst 9544 7026 5 7052 9546
subst 9522 9523 9516 9542 9547
spec 7059 3177 7060
subst 9515 9519 9516 9548 9549
subst 9515 9516 9382 9517 9550
= 9006 70
refl 592
law 9553
subst 9552 591 9022 9256 9554
subst 9512 9513 9382 9551 9555
refl 593
law 9557
subst 9511 592 9382 9556 9558
subst 9476 9477 9383 9510 9559
refl 594
law 9561
subst 9475 593 9383 9560 9562
subst 9380 9384 9015 9474 9563
refl 595
law 9565
subst 9379 594 9015 9564 9566
subst 9010 9361 9298 9378 9567
subst 9010 9298 9016 9360 9568
subst 9010 9016 597 9297 9569
gen 9570
gen 9571
gen 9572
mp 601 9004 9573
intro 9574
* 2228 5
* 4252 1
s 9577
= 9576 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
= 58 248
imp 9586 89
all 9587
spec 5075 193 1345
spec 220 1 1345
mp 220 9589 9590
= 113 127
imp 9592 89
all 9593
imp 9594 89
imp 808 186
imp 4922 9596
spec 8669 17 8670
spec 9597 112 9598
+ 193 5
= 9600 17
spec 610 5 1345
+ 6 17
= 9603 1
+ 51 13
+ 168 5
= 1 9606
= 9606 1
+ 51 17
+ 9609 5
= 9610 1
+ 51 18
= 9612 216
refl 8526
law 9614
subst 9613 8 13 7243 9615
+ 9609 1
+ 51 25
= 9617 9618
spec 9060 5 9061
spec 9619 1 9620
subst 9611 8526 9605 9616 9621
= 9606 13
= 168 1
+ 5 51
spec 6349 51 6350
+ 17 51
= 1 9627
= 9627 1
+ 5 0
s 9630
+ 17 0
s 9632
= 9633 193
add0 5
law 9635
refl 9631
law 9637
subst 9634 9630 5 9636 9638
addS 5 0
law 9640
subst 9629 9631 6 9639 9641
refl 9625
law 9643
subst 9628 9625 6 9642 9644
subst 9624 9625 7194 9626 9645
refl 7
law 9647
subst 9623 6 7194 9646 9648
subst 9608 9058 9605 9622 9649
subst 9607 7 9605 9650 9648
+ 216 5
spec 9060 1 9061
spec 9059 5 9653
= 9603 42
= 6 1
+ 1 51
spec 15 1 1345
spec 14 51 9658
= 1 9625
= 9625 1
+ 1 0
s 9662
= 9631 193
add0 1
law 9665
refl 9663
law 9667
subst 9664 9662 1 9666 9668
addS 1 0
law 9670
subst 9661 9663 193 9669 9671
refl 9657
law 9673
subst 9660 9657 193 9672 9674
subst 9656 9657 216 9659 9675
refl 9600
law 9677
subst 9655 193 216 9676 9678
subst 9604 9652 9605 9654 9679
subst 9604 9605 7 9651 9680
subst 9604 7 17 1345 9681
mp 9601 9602 9682
intro 9683
mp 612 9599 9684
mp 9595 9685 1345
mp 6371 9591 9686
* 2475 5
s 8927
= 9688 9689
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
* 2228 1
* 2227 2227
* 2227 9698
s 9699
= 9697 9700
imp 9701 89
all 9702
= 216 2227
imp 9704 89
all 9705
imp 9706 89
spec 536 569 1345
= 216 741
imp 9709 89
all 9710
imp 9711 89
imp 435 9712
imp 6548 9713
spec 442 168 1345
spec 9714 248 9715
mp 6544 9716 6579
mp 5114 9717 1345
mp 9707 9708 9718
* 736 318
s 9720
* 9721 5
s 8912
= 9722 9723
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
* 734 17
* 734 2474
* 9731 9732
+ 9733 5
* 2475 9734
= 9735 9689
imp 9736 89
all 9737
imp 9738 89
* 241 5
* 241 2227
* 9740 9741
+ 9742 1
spec 9728 9743 1345
* 2228 9743
* 4252 9742
s 9746
= 9745 9747
spec 9737 9742 1345
= 9735 1
* 2228 9742
+ 9751 9697
* 2475 9733
+ 9753 9688
= 9754 1
+ 9751 9700
* 2474 2474
* 2474 9757
s 9758
+ 9753 9759
= 9760 1
* 687 9742
s 9762
+ 9751 9763
* 2272 9733
s 9765
+ 9753 9766
= 9767 1
+ 2228 687
* 9769 9742
s 9770
+ 2475 2272
* 9772 9733
s 9773
* 1 9733
s 9775
= 9774 9776
= 1 4281
= 4281 1
+ 241 168
* 9780 686
s 9781
+ 734 241
* 9783 292
s 9784
= 9785 1
+ 2227 687
s 9787
= 1 9772
+ 2475 1
+ 2474 1
s 9791
= 9790 9792
spec 11 2227 1345
spec 9793 687 9794
refl 9769
law 9796
subst 9789 9769 9788 9795 9797
= 9785 193
* 9783 1
+ 744 493
= 9800 9801
+ 736 5
* 9803 1
+ 5791 59
= 9804 9805
all 9806
spec 80 241 1345
spec 9807 168 9808
spec 9802 686 9809
refl 9782
law 9811
subst 9799 9781 9787 9810 9812
subst 9786 9788 9769 9798 9813
* 1 292
s 9815
= 4281 9816
+ 241 17
s 9818
= 1 9783
addS 241 17
law 9821
refl 9780
law 9823
subst 9820 9780 9819 9822 9824
= 736 193
+ 734 112
= 1 9827
refl 9818
law 9829
subst 9828 9818 127 1345 9830
refl 734
law 9832
subst 9826 127 9818 9831 9833
subst 7206 9819 9780 9825 9834
refl 4252
law 9836
subst 9817 734 9780 9835 9837
subst 9779 9782 9769 9814 9838
subst 9778 4252 9769 9839 9837
refl 9771
law 9841
subst 9777 9769 4252 9840 9842
+ 9751 9762
s 9844
+ 9753 9765
s 9846
= 9847 193
= 1 9773
* 9772 1
* 2475 1
* 2272 1
+ 9851 9852
= 9850 9853
+ 9721 5
* 9855 1
* 9721 1
+ 9857 59
= 9856 9858
all 9859
spec 80 2228 1345
spec 9860 687 9861
spec 9854 9742 9862
refl 9770
law 9864
subst 9849 9770 9844 9863 9865
refl 9845
law 9867
subst 9848 9844 9770 9866 9868
addS 9751 9762
law 9870
subst 9768 9845 9771 9869 9871
subst 9768 9771 9747 9843 9872
+ 9753 193
= 9760 9874
= 1 9765
= 9765 1
* 168 9740
* 686 9741
* 9878 9879
* 292 9732
* 1 9881
= 9882 9758
* 241 9731
= 1 9884
= 9884 1
* 168 5
* 241 9887
* 241 17
* 734 9889
= 9890 744
refl 9888
law 9892
subst 9891 9887 686 1345 9893
+ 9385 7667
+ 7691 9895
+ 5 9896
= 1 9890
= 9890 1
+ 5 7691
* 7834 9900
* 7175 7674
= 9902 1
+ 9900 9895
+ 7674 1
+ 17 9077
= 9905 9906
spec 6932 7691 6933
spec 9907 9895 9908
* 51 9900
* 112 9900
+ 9910 9911
* 51 7674
* 127 7674
+ 9913 9914
= 9915 1
+ 9900 9911
+ 7674 9914
= 9918 9905
= 9914 1
+ 7667 9385
+ 1 3414
= 9045 9922
spec 15 7667 1345
spec 9923 9385 9924
* 112 7691
+ 148 9926
* 127 7669
+ 146 9928
= 9929 1
+ 7667 9926
+ 3414 9928
= 9932 9045
= 9928 1
* 5 538
* 17 7662
= 9936 70
refl 9935
law 9938
subst 9937 538 7669 8088 9939
* 7667 17
* 3414 1
* 17 7538
= 9942 9943
spec 9113 112 9114
spec 9944 17 9945
* 148 17
* 146 112
= 9948 8183
refl 9947
law 9950
subst 9949 148 7667 8424 9951
= 1 9948
* 146 1
* 127 70
= 9954 9955
spec 8399 5 8400
spec 9956 17 9957
subst 9953 9947 9926 9958 9951
subst 9934 9947 9941 9952 9959
subst 9934 9941 9935 9946 9960
subst 9934 9935 9385 9940 9961
refl 9931
law 9963
subst 9933 9926 9385 9962 9964
+ 1 9928
= 9929 9966
refl 9927
law 9968
subst 9967 148 7667 8424 9969
subst 9930 9931 9921 9965 9970
* 127 25
+ 146 7538
= 9972 9973
* 248 8
+ 7540 7191
= 9975 9976
all 9977
spec 74 112 1345
spec 9978 5 9979
spec 9974 7691 9980
subst 9920 9927 9921 9971 9981
subst 9920 9921 9895 9925 9982
refl 9917
law 9984
subst 9919 9911 9895 9983 9985
+ 1 9914
= 9915 9987
= 9913 1
* 51 7691
+ 222 9990
+ 2201 8470
= 9992 1
+ 5 9990
+ 17 8470
= 9995 25
spec 56 7691 1345
refl 9994
law 9998
subst 9996 9990 7691 9997 9999
+ 1 8470
= 9992 10001
refl 9991
law 10003
subst 10002 222 5 8484 10004
subst 9993 9994 9900 10000 10005
spec 8491 7691 8497
subst 9989 9991 9900 10006 10007
refl 9912
law 10009
subst 9988 9910 9900 10008 10010
subst 9916 9917 9904 9986 10011
spec 8592 9900 8593
subst 9903 9912 9904 10012 10013
subst 9903 9904 9897 9909 10014
* 7834 9887
* 7175 9889
= 10017 8590
= 9889 1
* 9609 5
* 7834 17
= 10021 1
+ 222 69
+ 2201 538
= 10024 1
+ 5 69
+ 17 538
= 10027 25
refl 10026
law 10029
subst 10028 69 7691 9286 10030
= 10024 9410
refl 10023
law 10033
subst 10032 222 5 8484 10034
subst 10025 10026 9900 10031 10035
= 8571 8574
spec 7198 17 7199
spec 10037 5 10038
subst 10022 10023 9900 10036 10039
= 9889 3177
= 241 1
spec 4732 51 4733
= 1 8042
= 8042 1
= 8047 193
add0 17
law 10047
refl 9633
law 10049
subst 10046 9632 17 10048 10050
addS 17 0
law 10052
subst 10045 9633 168 10051 10053
refl 9627
law 10055
subst 10044 9627 168 10054 10056
subst 10042 9627 9609 10043 10057
refl 9887
law 10059
subst 10041 168 9609 10058 10060
subst 10019 10020 9900 10040 10061
refl 10016
law 10063
subst 10018 9887 9900 10062 10064
* 1 9889
= 9890 10066
subst 10067 241 7834 8060 9893
subst 9899 10016 9901 10065 10068
subst 9899 9901 9897 10015 10069
subst 9898 9888 9897 10070 9893
+ 5 7667
* 9609 10072
+ 17 3414
* 7834 10074
= 10075 1
+ 7691 9385
+ 10072 10077
+ 7669 9484
+ 10074 10079
= 10080 1
+ 7667 10077
+ 5 10082
+ 3414 10079
+ 17 10084
= 10085 25
= 10084 1
+ 7691 9921
+ 3414 9484
+ 7669 10089
= 10090 9077
refl 10088
law 10092
subst 10091 9921 9895 9925 10093
+ 3414 9077
+ 7669 9045
= 10095 10096
+ 968 8
+ 968 1
+ 5 10099
= 10098 10100
all 10101
spec 34 7667 1345
spec 10102 7691 10103
spec 10097 9385 10104
subst 10087 10088 9896 10094 10105
refl 10083
law 10107
subst 10086 10082 9896 10106 10108
+ 10074 1
+ 17 9045
= 10110 10111
spec 6932 7667 6933
spec 10112 10077 10113
subst 10081 10083 9897 10109 10114
* 51 10072
* 17 10072
+ 10116 10117
* 51 10074
* 112 10074
+ 10119 10120
= 10121 1
+ 10072 10117
+ 10074 10120
= 10124 10110
= 10120 1
+ 69 9520
* 112 3414
+ 538 10128
= 10129 1
+ 7691 9520
+ 7669 10128
= 10132 9077
= 10128 1
* 7691 112
spec 9151 112 9152
* 538 127
= 10137 7530
refl 9530
law 10139
subst 10138 69 7691 9286 10140
= 1 10137
spec 9428 112 9429
subst 10142 9530 9520 10143 10140
subst 10134 9530 10135 10141 10144
subst 10134 10135 9385 10136 10145
refl 10131
law 10147
subst 10133 9520 9385 10146 10148
+ 1 10128
= 10129 10150
refl 10127
law 10152
subst 10151 69 7691 9286 10153
subst 10130 10131 10077 10149 10154
* 112 25
+ 538 444
= 10156 10157
spec 7893 5 7894
spec 10158 7667 10159
subst 10126 10127 10077 10155 10160
refl 10123
law 10162
subst 10125 10117 10077 10161 10163
+ 1 10120
= 10121 10165
= 10119 1
+ 222 9188
* 51 3414
+ 2201 10169
= 10170 1
+ 5 9188
+ 17 10169
= 10173 25
spec 56 7667 1345
refl 10172
law 10176
subst 10174 9188 7667 10175 10177
+ 1 10169
= 10170 10179
refl 10168
law 10181
subst 10180 222 5 8484 10182
subst 10171 10172 10072 10178 10183
spec 8491 7667 8497
subst 10167 10168 10072 10184 10185
refl 10118
law 10187
subst 10166 10116 10072 10186 10188
subst 10122 10123 10078 10164 10189
spec 10037 10072 10038
subst 10076 10118 10078 10190 10191
subst 10076 10078 9897 10115 10192
* 9609 9740
* 7834 9731
= 10195 8571
= 9731 1
* 7834 5
* 7175 17
= 10199 1
+ 222 148
+ 2201 146
= 10202 1
+ 5 148
+ 17 146
= 10205 25
refl 10204
law 10207
subst 10206 148 7667 8424 10208
+ 1 146
= 10202 10210
refl 10201
law 10212
subst 10211 222 5 8484 10213
subst 10203 10204 10072 10209 10214
spec 8592 5 8593
subst 10200 10201 10072 10215 10216
= 9731 3177
refl 9740
law 10219
subst 10218 241 7834 8060 10220
subst 10197 10198 10072 10217 10221
refl 10194
law 10223
subst 10196 9740 10072 10222 10224
* 1 9731
= 9884 10226
refl 9878
law 10228
subst 10227 168 9609 10058 10229
subst 9886 10194 10073 10225 10230
subst 9886 10073 9897 10193 10231
subst 9886 9897 9888 10071 10232
subst 9886 9888 2227 9894 10233
subst 9885 9878 2227 10234 10229
* 2474 1
= 10236 9758
= 1 9881
= 9881 1
* 686 241
* 10240 2227
* 292 734
* 10242 2474
* 1 2474
= 10243 10244
* 292 1
= 10246 9815
spec 66 686 1345
spec 10247 241 10248
refl 10241
law 10250
subst 10245 10240 2227 10249 10251
= 1 10243
* 10242 1
* 292 744
= 10254 10255
* 318 5
* 10257 1
* 318 59
= 10258 10259
all 10260
spec 86 686 1345
spec 10261 241 10262
spec 10256 2227 10263
subst 10253 10241 9879 10264 10251
subst 10239 10241 9698 10252 10265
refl 9879
law 10267
subst 10238 9879 9698 10266 10268
refl 9699
law 10270
subst 10237 9698 9879 10269 10271
subst 9883 2227 9878 10235 10272
* 9731 1
* 2272 10274
* 9884 10246
= 10275 10276
* 4224 59
* 318 1
* 741 10279
= 10278 10280
all 10281
* 5787 59
* 1008 70
= 10283 10284
all 10285
all 10286
spec 544 168 1345
spec 10287 686 10288
spec 10282 9740 10289
spec 10277 9741 10290
subst 9877 9880 9699 10273 10291
refl 9762
law 10293
subst 9876 9762 9699 10292 10294
refl 9756
law 10296
subst 9875 9699 9762 10295 10297
subst 9761 9764 9747 9873 10298
+ 9753 1
= 9754 10300
refl 9752
law 10302
subst 10301 9697 9700 1345 10303
subst 9755 9756 9747 10299 10304
+ 9733 1
* 2475 10306
+ 9753 9851
= 10307 10308
* 9721 8
+ 9722 9857
= 10310 10311
all 10312
spec 74 2228 1345
spec 10313 9742 10314
spec 10309 1 10315
subst 9750 9752 9747 10305 10316
mp 9748 9749 10317
intro 10318
mp 9739 9744 10319
intro 10320
mp 9730 1345 10321
intro 10322
gen 10323
mp 9703 9719 10324
intro 10325
dne 10326
mp 9696 1345 10327
intro 10328
gen 10329
mp 9588 9687 10330
intro 10331
dne 10332
mp 9585 1345 10333
intro 10334
gen 10335
mp 567 1345 10336
intro 10337
dne 10338
intro 10339
intro 10340
intro 10341
intro 10342
gen 10343
gen 10344
gen 10345
gen 10346
mp 590 9575 10347
intro 10348
* 7662 69
= 10350 1
* 112 83
* 112 69
* 127 10353
= 10354 1
* 112 7995
* 146 148
= 1 10357
spec 9956 70 9957
refl 540
law 10360
subst 10358 540 10356 10359 10361
= 10354 7538
= 10353 1
* 17 148
= 1 10365
= 10365 1
= 10365 70
refl 7995
law 10369
subst 10368 70 3177 9137 10370
subst 10367 9518 9381 9539 10371
subst 10366 7995 9381 10372 10370
* 17 64
= 9926 1
* 1 69
= 9935 59
refl 10376
law 10378
subst 10377 69 7691 9286 10379
* 3177 5
spec 9129 5 9130
* 70 5
= 9947 3177
refl 10383
law 10385
subst 10384 70 3177 9137 10386
= 1 9947
spec 9112 5 9142
subst 10388 10383 10374 10389 10386
subst 10375 10383 10381 10387 10390
subst 10375 10381 10376 10382 10391
subst 10375 10376 9381 10380 10392
= 10353 444
refl 83
law 10395
subst 10394 59 64 9105 10396
subst 10364 10374 9381 10393 10397
subst 10364 9381 7995 10373 10398
refl 10352
law 10400
subst 10363 83 7995 10399 10401
subst 10355 10356 540 10362 10402
spec 8398 59 8401
subst 10351 10352 540 10403 10404
gen 10405
gen 10406
gen 10407
gen 10408
mp 545 10349 10409
intro 10410
spec 527 1 1345
mp 435 10412 1345
* 168 1
* 17 9011
s 10415
= 10414 10416
imp 10417 89
all 10418
imp 10419 89
s 59
* 6 10421
= 10422 531
spec 10418 10421 1345
s 64
* 193 10425
* 1 1
* 1 10427
s 10428
= 10426 10429
subst 3905 5 193 1345 3907
* 6 5
s 10432
* 3889 10433
= 10434 1
+ 10427 10428
+ 10427 10436
+ 10427 10437
+ 1 10438
+ 1 10439
+ 1 10440
+ 51 10441
+ 51 10442
* 193 193
* 193 10444
s 10445
* 6 6
* 6 10447
s 10448
= 1 10449
= 10449 1
+ 10442 51
+ 529 530
+ 529 10453
+ 529 10454
+ 5 10455
+ 5 10456
+ 5 10457
+ 51 10458
+ 10459 51
= 10460 1
+ 10441 51
+ 51 10462
+ 10458 51
+ 51 10464
= 10465 216
= 10464 1
+ 51 10440
+ 1 10468
spec 8527 10440 8529
+ 10440 51
+ 1 10471
+ 10457 51
+ 5 10473
= 10474 8
= 10473 1
+ 51 10439
+ 1 10477
spec 8527 10439 8529
+ 10439 51
+ 1 10480
+ 10456 51
+ 5 10482
= 10483 8
= 10482 1
+ 51 10438
+ 1 10486
spec 8527 10438 8529
+ 10438 51
+ 1 10489
+ 10455 51
+ 5 10491
= 10492 8
= 10491 1
+ 51 10437
+ 10427 10495
+ 529 216
+ 529 1
+ 51 10498
= 10497 10499
+ 9011 8
+ 9011 1
+ 5 10502
= 10501 10503
all 10504
spec 34 10427 1345
spec 10505 51 10506
spec 10500 10437 10507
+ 10437 51
+ 10427 10509
+ 10454 51
+ 529 10511
= 10512 10498
= 10511 1
+ 51 10436
+ 10427 10515
spec 10500 10436 10507
+ 10436 51
+ 10427 10518
+ 10453 51
+ 529 10520
= 10521 10498
= 10520 1
+ 51 10428
+ 10427 10524
spec 10500 10428 10507
+ 10428 51
+ 10427 10527
+ 530 51
+ 529 10529
= 10530 10498
+ 530 1
+ 1 530
= 10532 10533
spec 15 10428 1345
spec 10534 51 10535
refl 10528
law 10537
subst 10531 10527 10524 10536 10538
+ 10453 1
+ 529 10532
= 10540 10541
+ 9011 5
+ 10543 1
= 10544 10501
all 10545
spec 23 10427 1345
spec 10546 10428 10547
spec 10542 51 10548
subst 10523 10528 10525 10539 10549
subst 10523 10525 10515 10526 10550
refl 10519
law 10552
subst 10522 10518 10515 10551 10553
+ 10454 1
+ 529 10540
= 10555 10556
spec 10546 10436 10547
spec 10557 51 10558
subst 10514 10519 10516 10554 10559
subst 10514 10516 10495 10517 10560
refl 10510
law 10562
subst 10513 10509 10495 10561 10563
+ 10455 1
+ 529 10555
= 10565 10566
spec 10546 10437 10547
spec 10567 51 10568
subst 10494 10510 10496 10564 10569
subst 10494 10496 10486 10508 10570
refl 10490
law 10572
subst 10493 10489 10486 10571 10573
+ 10456 1
+ 5 10565
= 10575 10576
spec 22 10438 6975
spec 10577 51 10578
subst 10485 10490 10487 10574 10579
subst 10485 10487 10477 10488 10580
refl 10481
law 10582
subst 10484 10480 10477 10581 10583
+ 10457 1
+ 5 10575
= 10585 10586
spec 22 10439 6975
spec 10587 51 10588
subst 10476 10481 10478 10584 10589
subst 10476 10478 10468 10479 10590
refl 10472
law 10592
subst 10475 10471 10468 10591 10593
+ 10458 1
+ 5 10585
= 10595 10596
spec 22 10440 6975
spec 10597 51 10598
subst 10467 10472 10469 10594 10599
subst 10467 10469 10442 10470 10600
refl 10463
law 10602
subst 10466 10462 10442 10601 10603
+ 10459 1
+ 51 10595
= 10605 10606
spec 9060 10441 9061
spec 10607 51 10608
subst 10461 10463 10443 10604 10609
s 10442
= 1 10460
+ 10442 0
s 10613
+ 10459 0
s 10615
= 10616 193
add0 10442
law 10618
refl 10614
law 10620
subst 10617 10613 10442 10619 10621
addS 10442 0
law 10623
subst 10461 10614 10611 10622 10624
refl 10452
law 10626
subst 10612 10452 10611 10625 10627
= 10449 193
= 10448 1
+ 1 10427
+ 1 10631
+ 51 10632
* 216 10633
+ 5 529
+ 5 10635
+ 51 10636
* 7194 10637
= 10638 1
+ 1 10437
+ 10633 10640
+ 5 10454
+ 10637 10642
= 10643 1
+ 10632 10640
+ 51 10645
+ 10636 10642
+ 51 10647
= 10648 216
= 10647 1
+ 10631 10640
+ 1 10651
+ 10635 10642
+ 5 10653
= 10654 8
= 10653 1
+ 10427 10640
+ 1 10657
+ 529 10642
+ 5 10659
= 10660 8
+ 529 8
+ 5 10498
= 10662 10663
spec 10505 1 10506
spec 10664 10437 10665
refl 10658
law 10667
subst 10661 10657 10439 10666 10668
+ 10635 1
= 10670 10663
spec 22 10427 6975
spec 10671 10640 10672
subst 10656 10658 10440 10669 10673
refl 10652
law 10675
subst 10655 10651 10440 10674 10676
+ 10636 1
+ 5 10670
= 10678 10679
spec 22 10631 6975
spec 10680 10640 10681
subst 10650 10652 10441 10677 10682
refl 10646
law 10684
subst 10649 10645 10441 10683 10685
+ 10637 1
+ 51 10678
= 10687 10688
spec 9060 10632 9061
spec 10689 10640 10690
subst 10644 10646 10442 10686 10691
* 51 10633
* 1 10633
+ 10693 10694
* 51 10637
* 5 10637
+ 10696 10697
= 10698 1
+ 10633 10694
+ 10637 10697
= 10701 10687
= 10697 1
* 1 10632
+ 52 10704
* 5 10636
+ 7026 10706
= 10707 1
+ 1 10704
+ 5 10706
= 10710 8
= 10706 1
* 1 10631
+ 10427 10713
* 5 10635
+ 529 10715
= 10716 10498
* 5 8
+ 529 59
= 10718 10719
spec 73 1 7080
spec 10720 10427 10721
refl 10714
law 10723
subst 10717 10713 10436 10722 10724
spec 10720 10631 10721
subst 10712 10714 10437 10725 10726
refl 10709
law 10728
subst 10711 10704 10437 10727 10729
+ 1 10706
= 10707 10731
refl 10705
law 10733
subst 10732 52 1 7088 10734
subst 10708 10709 10640 10730 10735
spec 7095 10632 7096
subst 10703 10705 10640 10736 10737
refl 10700
law 10739
subst 10702 10694 10640 10738 10740
+ 1 10697
= 10698 10742
= 10696 1
* 51 10632
+ 9185 10745
* 51 10636
+ 9185 10747
= 10748 1
+ 51 10745
+ 51 10747
= 10751 216
= 10747 1
* 51 10631
+ 55 10754
* 51 10635
+ 222 10756
= 10757 1
+ 1 10754
+ 5 10756
= 10760 8
= 10756 1
* 51 10427
+ 55 10763
* 51 529
+ 222 10765
= 10766 1
+ 1 10763
+ 5 10765
= 10769 8
spec 56 10427 1345
refl 10768
law 10772
subst 10770 10763 10427 10771 10773
+ 1 10765
= 10766 10775
refl 10764
law 10777
subst 10776 55 1 7597 10778
subst 10767 10768 10631 10774 10779
spec 8495 1 8496
spec 8494 10427 10781
subst 10762 10764 10631 10780 10782
refl 10759
law 10784
subst 10761 10754 10631 10783 10785
+ 1 10756
= 10757 10787
refl 10755
law 10789
subst 10788 55 1 7597 10790
subst 10758 10759 10632 10786 10791
spec 8494 10631 10781
subst 10753 10755 10632 10792 10793
refl 10750
law 10795
subst 10752 10745 10632 10794 10796
+ 1 10747
= 10748 10798
refl 10746
law 10800
subst 10799 9185 51 9200 10801
subst 10749 10750 10633 10797 10802
spec 9207 10632 9208
subst 10744 10746 10633 10803 10804
refl 10695
law 10806
subst 10743 10693 10633 10805 10807
subst 10699 10700 10641 10741 10808
spec 7198 1 7199
spec 7197 10633 10810
subst 10639 10695 10641 10809 10811
subst 10639 10641 10442 10692 10812
* 216 10444
* 7194 10447
= 10815 7195
= 10447 1
* 216 216
* 7194 7194
= 10819 1
+ 216 10631
spec 9059 10631 9653
* 1 216
+ 9205 10823
* 51 7194
* 5 7194
+ 10825 10826
= 10827 1
+ 216 10823
+ 7194 10826
= 10830 9058
= 10826 1
+ 52 10427
+ 7026 529
+ 1 529
= 10834 10835
refl 10833
law 10837
subst 10836 52 1 7088 10838
spec 7095 1 7096
subst 10832 10833 10631 10839 10840
refl 10829
law 10842
subst 10831 10823 10631 10841 10843
+ 1 10826
= 10827 10845
= 10825 1
+ 9185 222
= 10848 1
+ 51 55
+ 51 222
= 10851 216
refl 10850
law 10853
subst 10852 55 1 7597 10854
+ 1 222
= 10848 10856
refl 9206
law 10858
subst 10857 9185 51 9200 10859
subst 10849 10850 216 10855 10860
spec 9207 1 9208
subst 10847 9206 216 10861 10862
refl 10824
law 10864
subst 10846 9205 216 10863 10865
subst 10828 10829 10821 10844 10866
spec 7197 216 10810
subst 10820 10824 10821 10867 10868
subst 10820 10821 10633 10822 10869
* 216 193
* 7194 6
= 10872 7195
refl 10871
law 10874
subst 10873 193 216 9676 10875
* 1 6
= 10447 10877
refl 10444
law 10879
subst 10878 193 216 9676 10880
subst 10817 10871 10818 10876 10881
subst 10817 10818 10633 10870 10882
refl 10814
law 10884
subst 10816 10444 10633 10883 10885
* 1 10447
= 10448 10887
refl 10445
law 10889
subst 10888 193 216 9676 10890
subst 10630 10814 10634 10886 10891
subst 10630 10634 10442 10813 10892
refl 10446
law 10894
subst 10629 10445 10442 10893 10895
subst 10451 10611 10452 10628 10896
subst 10451 10452 10443 10610 10897
subst 10450 10446 10443 10898 10895
+ 51 216
+ 51 10631
* 10900 10901
+ 51 7194
+ 51 10635
* 10903 10904
= 10905 1
+ 1 10640
+ 51 10907
+ 10901 10908
+ 5 10642
+ 51 10910
+ 10904 10911
= 10912 1
+ 10631 10908
+ 51 10914
+ 10635 10911
+ 51 10916
= 10917 216
= 10916 1
+ 10427 10908
+ 1 10920
+ 529 10911
+ 5 10922
= 10923 8
= 10922 1
+ 10427 10907
+ 51 10926
+ 529 10910
+ 51 10928
= 10929 216
= 10928 1
spec 10664 10640 10665
subst 10931 10658 10440 10669 10932
refl 10927
law 10934
subst 10930 10926 10440 10933 10935
spec 10500 10907 10507
subst 10925 10927 10468 10936 10937
refl 10921
law 10939
subst 10924 10920 10468 10938 10940
spec 10671 10908 10672
subst 10919 10921 10469 10941 10942
subst 10919 10469 10442 10470 10943
refl 10915
law 10945
subst 10918 10914 10442 10944 10946
+ 10904 1
+ 51 10670
= 10948 10949
spec 9060 10631 9061
spec 10950 10908 10951
subst 10913 10915 10443 10947 10952
* 51 10901
* 216 10901
+ 10954 10955
* 51 10904
* 7194 10904
+ 10957 10958
= 10959 1
+ 10901 10955
+ 10904 10958
= 10962 10948
= 10958 1
+ 1 10436
+ 10901 10965
+ 5 10453
+ 10904 10967
= 10968 1
+ 10631 10965
+ 51 10970
+ 10635 10967
+ 51 10972
= 10973 216
= 10972 1
+ 10427 10965
+ 1 10976
+ 529 10967
+ 5 10978
= 10979 8
spec 10664 10436 10665
refl 10977
law 10982
subst 10980 10976 10640 10981 10983
spec 10671 10965 10672
subst 10975 10977 10907 10984 10985
refl 10971
law 10987
subst 10974 10970 10907 10986 10988
spec 10950 10965 10951
subst 10969 10971 10908 10989 10990
* 1 10901
+ 10954 10992
* 5 10904
+ 10957 10994
= 10995 1
+ 10901 10992
+ 10904 10994
= 10998 10948
= 10994 1
+ 52 10713
+ 7026 10715
= 11002 1
+ 1 10713
+ 5 10715
= 11005 8
refl 11004
law 11007
subst 11006 10713 10436 10722 11008
+ 1 10715
= 11002 11010
refl 11001
law 11012
subst 11011 52 1 7088 11013
subst 11003 11004 10965 11009 11014
spec 7095 10631 7096
subst 11000 11001 10965 11015 11016
refl 10997
law 11018
subst 10999 10992 10965 11017 11019
+ 1 10994
= 10995 11021
= 10957 1
+ 9185 10754
+ 9185 10756
= 11025 1
+ 51 10754
+ 51 10756
= 11028 216
refl 11027
law 11030
subst 11029 10754 10631 10783 11031
= 11025 10787
refl 11024
law 11034
subst 11033 9185 51 9200 11035
subst 11026 11027 10901 11032 11036
spec 9207 10631 9208
subst 11023 11024 10901 11037 11038
refl 10993
law 11040
subst 11022 10954 10901 11039 11041
subst 10996 10997 10966 11020 11042
spec 7197 10901 10810
subst 10964 10993 10966 11043 11044
subst 10964 10966 10908 10991 11045
refl 10961
law 11047
subst 10963 10955 10908 11046 11048
+ 1 10958
= 10959 11050
refl 10956
law 11052
subst 11051 10954 10901 11039 11053
subst 10960 10961 10909 11049 11054
* 10903 1
+ 55 7195
= 11056 11057
spec 7198 216 7199
spec 11058 10901 11059
subst 10906 10956 10909 11055 11060
subst 10906 10909 10443 10953 11061
* 193 1
s 11063
* 10900 11064
* 10903 10433
= 11066 11056
= 10433 1
+ 10631 51
+ 10635 51
= 11070 1
+ 51 10427
+ 1 11072
spec 8527 10427 8529
+ 10427 51
+ 1 11075
+ 529 51
+ 5 11077
= 11078 8
= 10498 10835
spec 15 10427 1345
spec 11080 51 11081
refl 11076
law 11083
subst 11079 11075 11072 11082 11084
spec 10671 51 10672
subst 11071 11076 11073 11085 11086
subst 11071 11073 10901 11074 11087
s 10631
= 1 11070
+ 10631 0
s 11091
+ 10635 0
s 11093
= 11094 193
add0 10631
law 11096
refl 11092
law 11098
subst 11095 11091 10631 11097 11099
addS 10631 0
law 11101
subst 11071 11092 11089 11100 11102
refl 11069
law 11104
subst 11090 11069 11089 11103 11105
= 10433 193
= 10432 1
* 216 1
* 7194 5
= 11110 1
+ 55 10427
+ 222 529
= 11113 10835
refl 11112
law 11115
subst 11114 55 1 7597 11116
spec 7197 1 10810
subst 11111 11112 10631 11117 11118
= 10432 64
refl 11063
law 11121
subst 11120 193 216 9676 11122
subst 11108 11109 10631 11119 11123
refl 11064
law 11125
subst 11107 11063 10631 11124 11126
subst 11068 11089 11069 11106 11127
subst 11068 11069 10901 11088 11128
refl 11065
law 11130
subst 11067 11064 10901 11129 11131
* 1 10433
= 10434 11133
s 193
= 3889 1
+ 216 51
+ 7194 51
= 11138 1
+ 51 9657
+ 51 9625
= 11141 216
refl 11140
law 11143
subst 11142 9657 216 9659 11144
spec 9059 51 9653
subst 11139 11140 10900 11145 11146
s 216
= 1 11138
+ 216 0
s 11150
+ 7194 0
s 11152
= 11153 193
add0 216
law 11155
refl 11151
law 11157
subst 11154 11150 216 11156 11158
addS 216 0
law 11160
subst 11139 11151 11148 11159 11161
refl 11137
law 11163
subst 11149 11137 11148 11162 11164
= 3889 193
refl 11135
law 11167
subst 11166 193 216 9676 11168
subst 11136 11148 11137 11165 11169
subst 11136 11137 10900 11147 11170
* 11135 11064
refl 11172
law 11173
subst 11134 11135 10900 11171 11174
subst 10435 11065 10902 11132 11175
subst 10435 10902 10443 11062 11176
subst 10435 10443 10446 10899 11177
subst 10430 193 5 10431 11178
mp 10423 10424 11179
intro 11180
mp 10420 1345 11181
intro 11182
gen 11183
mp 196 10413 11184
intro 11185
dne 11186
intro 11187
gen 11188
mp 537 10411 11189
intro 11190
spec 198 1 1345
= 0 1
imp 11193 89
imp 435 11194
spec 189 0 1345
spec 11195 1 11196
mp 435 11197 1345
subst 2682 1 0 1345 2684
mp 11193 11198 11199
intro 11200
mp 192 11192 11201
intro 11202
gen 11203
mp 528 11191 11204
intro 11205
imp 515 89
all 11207
= 5596 17
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 789 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
* 193 5
spec 505 11219 1345
spec 11218 17 11220
imp 797 89
all 11222
imp 11223 89
spec 11222 1 1345
imp 5603 797
* 570 1
+ 11227 5
= 11228 686
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 1911 11233
imp 11234 89
imp 11235 1920
all 11236
= 508 292
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 282 11242
imp 11243 89
= 292 284
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 282 11249
imp 11250 89
imp 11244 11251
all 11252
all 11253
spec 519 112 1345
spec 11254 17 11255
spec 11237 5 11256
spec 11226 1 11257
mp 515 11258 1345
mp 291 11225 11259
intro 11260
mp 11224 1345 11261
intro 11262
gen 11263
mp 11208 11221 11264
intro 11265
dne 11266
gen 11267
gen 11268
gen 11269
mp 526 11206 11270
intro 11271
mp 514 1345 5726
intro 11273
dne 11274
mp 282 1345 11275
mp 512 1345 1345
intro 11277
intro 11278
mp 514 1345 11279
intro 11280
dne 11281
spec 252 1 1345
= 248 1
= 1 5739
subst 11285 508 127 1345 5750
subst 11284 508 284 5751 11286
mp 285 11283 11287
intro 11288
mp 254 1345 11289
intro 11290
gen 11291
mp 511 11282 11292
intro 11293
dne 11294
mp 288 11276 11295
intro 11296
intro 11297
gen 11298
gen 11299
gen 11300
gen 11301
mp 520 11272 11302
intro 11303
= 494 168
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 492 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 504 11314
all 11315
= 7 168
imp 11317 89
all 11318
imp 11319 89
+ 10414 5
= 11321 0
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
imp 11320 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
ind 504
+ 58 0
= 11333 0
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 220 11338
imp 11339 89
spec 11329 0 1345
mp 220 1345 9590
* 193 0
+ 11343 0
= 11344 0
spec 11335 0 1345
* 6 0
+ 11347 0
= 11348 1
mul0 193
law 11350
add0 11343
law 11352
subst 11349 11343 0 11351 11353
mp 11345 11346 11354
intro 11355
mp 11337 11342 11356
intro 11357
mp 11340 11341 11358
intro 11359
mp 11331 11332 11360
+ 744 5
= 11362 241
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
imp 8692 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
mp 498 1345 1345
intro 11373
intro 11374
mp 500 1345 11375
intro 11376
dne 11377
+ 5791 5
= 11379 734
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
imp 1249 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
= 6 241
imp 11390 89
= 3592 734
imp 11392 89
all 11393
imp 11394 89
+ 744 168
= 11396 241
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 11395 11401
imp 11402 89
spec 11387 6 1345
imp 9624 89
= 2515 5
imp 11406 89
all 11407
imp 11408 89
imp 11405 11409
imp 3636 11410
spec 210 6 1345
spec 11411 241 11412
mp 4943 11413 1345
mp 11391 11414 1345
mp 11395 1345 11415
+ 493 6
= 11417 168
spec 11398 1 1345
+ 741 168
= 11420 1
s 494
s 5773
= 11423 193
refl 11422
law 11425
subst 11424 494 17 1345 11426
addS 493 5
law 11428
subst 11421 11422 168 11427 11429
mp 11418 11419 11430
intro 11431
mp 11400 11416 11432
intro 11433
mp 11403 11404 11434
intro 11435
mp 11389 1345 11436
intro 11437
+ 744 0
= 11439 241
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 6548 11444
imp 11445 89
spec 11387 0 1345
spec 220 112 1345
mp 6548 1345 11448
* 241 193
+ 11450 0
= 11451 168
spec 11441 193 1345
+ 6219 0
= 11454 1
+ 493 241
= 6060 1
+ 64 1
+ 64 168
= 11458 11459
= 1 734
= 1 168
refl 6
law 11463
subst 11462 6 241 1345 11464
refl 241
law 11466
subst 11461 241 6 11465 11467
+ 58 6
refl 11469
law 11470
subst 11460 6 241 11468 11471
subst 11457 11417 168 11430 11472
mulS 241 1
law 11474
add0 11450
law 11476
subst 11455 11450 11456 11475 11477
subst 11455 11456 168 11473 11478
mp 11452 11453 11479
intro 11480
mp 11443 11449 11481
intro 11482
mp 11446 11447 11483
intro 11484
mp 11389 1345 11485
intro 11486
mp 11391 11438 11487
intro 11488
dne 11489
mp 11389 1345 11490
intro 11491
gen 11492
mp 497 11378 11493
intro 11494
dne 11495
intro 11496
mp 500 1345 5949
intro 11498
dne 11499
mp 492 11497 11500
mp 11372 1345 11501
intro 11502
gen 11503
mp 503 1345 11504
intro 11505
dne 11506
intro 11507
gen 11508
mp 11316 11361 11509
gen 11510
mp 506 11304 11511
intro 11512
= 8 241
imp 11514 89
all 11515
imp 11516 89
imp 11517 474
imp 435 11518
all 11519
imp 11520 478
imp 11521 89
imp 11522 89
imp 435 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 486 11528
all 11529
= 8 0
imp 11531 89
all 11532
imp 11533 89
imp 11534 474
imp 435 11535
all 11536
imp 11537 200
imp 11538 89
imp 11539 89
imp 435 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
ind 486
= 59 168
imp 11547 89
all 11548
imp 11549 89
imp 11534 11550
imp 435 11551
all 11552
imp 102 89
imp 11553 11554
imp 11555 89
imp 11556 89
imp 220 11557
imp 11558 89
spec 11543 193 1345
= 216 0
imp 11561 89
all 11562
imp 11563 89
spec 181 0 1345
imp 108 435
imp 431 11566
all 11567
spec 125 51 1345
spec 11568 1 11569
spec 11567 0 11570
mp 435 11571 1345
mp 11534 11572 1345
mp 11564 11565 11573
intro 11574
dne 11575
intro 11576
intro 11577
gen 11578
mp 11553 1345 11579
mp 102 11580 5578
intro 11581
mp 11556 11342 11582
intro 11583
mp 11559 11560 11584
intro 11585
mp 11545 11546 11586
= 8 734
imp 11588 89
all 11589
imp 11590 89
imp 11591 474
imp 435 11592
all 11593
imp 808 89
imp 11594 11595
imp 11596 89
imp 11597 89
imp 435 11598
imp 11599 89
imp 11600 89
all 11601
imp 11602 89
* 5 168
= 216 11604
imp 11605 89
all 11606
imp 11607 89
* 17 241
= 59 11609
imp 11610 89
all 11611
imp 11612 89
imp 11517 11613
imp 435 11614
all 11615
= 113 11604
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 11616 11621
imp 11622 89
imp 11623 89
imp 11608 11624
imp 11625 89
spec 11601 10877 1345
= 216 168
imp 11628 89
all 11629
imp 11630 89
spec 442 1 1345
spec 441 6 11632
mp 435 11633 1345
spec 220 5 1345
mp 11631 11634 11635
mp 11608 1345 11636
imp 11462 89
= 70 112
imp 11639 89
all 11640
imp 11641 89
= 70 148
imp 11643 89
all 11644
imp 11645 89
imp 11642 11646
spec 455 1 1345
spec 454 5 11648
spec 11647 168 11649
imp 553 605
imp 435 11651
spec 11652 1 1345
mp 435 11653 1345
spec 457 17 2634
spec 209 168 2632
mp 11517 11656 1345
mp 11638 11657 1345
mp 492 11655 11658
mp 470 11654 11659
mp 474 11650 11660
mp 11613 1345 11661
intro 11662
= 64 11604
spec 11611 5 1345
= 3177 11609
subst 2682 1 168 1345 2684
* 1 241
= 493 11668
spec 66 168 1345
spec 11669 5 11670
subst 11666 168 1 11667 11671
mp 11664 11665 11672
intro 11673
mp 11613 1345 11674
intro 11675
mp 11638 11663 11676
intro 11677
dne 11678
intro 11679
intro 11680
gen 11681
mp 11616 1345 11682
= 8 11604
imp 11684 89
all 11685
imp 11686 89
spec 4724 1 4725
spec 6489 10877 11688
mp 121 11689 1345
spec 465 1 1345
spec 464 6 11691
mp 11631 11692 11635
mp 11687 11690 11693
mp 11620 11683 11694
intro 11695
mp 11623 11637 11696
intro 11697
mp 11626 11627 11698
intro 11699
intro 11700
mp 121 1345 1345
intro 11702
intro 11703
mp 479 1345 11704
intro 11705
dne 11706
mp 121 11701 11707
intro 11708
mp 477 1345 1345
intro 11710
intro 11711
mp 479 1345 11712
intro 11713
dne 11714
mp 477 11709 11715
intro 11716
mp 480 1345 1345
intro 11718
intro 11719
mp 482 1345 11720
intro 11721
dne 11722
mp 480 11717 11723
intro 11724
mp 482 1345 4900
intro 11726
dne 11727
mp 435 11725 11728
intro 11729
mp 483 11730 1345
mp 11603 1345 11731
intro 11732
gen 11733
mp 485 1345 11734
intro 11735
dne 11736
intro 11737
gen 11738
mp 11530 11587 11739
gen 11740
mp 488 11513 11741
intro 11742
+ 7029 1
= 11744 69
imp 11745 89
all 11746
imp 11747 89
= 25 7029
imp 11749 89
all 11750
imp 11751 89
= 113 7879
imp 11753 89
all 11754
imp 11755 89
+ 7879 1
= 11757 5
imp 11758 89
all 11759
imp 11760 89
imp 11761 121
imp 11756 11762
spec 6490 7026 6491
spec 11763 59 11764
= 5 7026
spec 6330 7026 6331
= 1 7029
refl 7026
law 11769
subst 11768 7026 5 7052 11770
mp 11766 11767 11771
mp 11752 11765 11772
= 11757 148
imp 11774 89
all 11775
imp 11776 89
imp 435 11777
imp 8714 11778
= 147 7890
imp 11780 89
all 11781
imp 11782 89
imp 108 11783
imp 6540 11784
all 11785
= 4455 112
imp 11787 89
all 11788
imp 11789 89
* 248 17
+ 11791 1
= 11792 148
imp 11793 89
all 11794
imp 11795 89
imp 108 11796
imp 11790 11797
all 11798
all 11799
spec 157 5 1345
spec 11800 5 11801
spec 11786 51 11802
spec 11779 1 11803
mp 4935 11804 4937
mp 435 11805 1345
mp 11748 11773 11806
intro 11807
gen 11808
gen 11809
mp 466 11743 11810
intro 11811
+ 9627 1
= 11813 9625
imp 11814 89
all 11815
imp 11816 89
= 7758 18
imp 11818 89
all 11819
imp 11820 89
imp 11821 6487
all 11822
spec 166 5 1345
spec 11823 1 11824
spec 164 51 11825
= 169 9625
imp 11827 89
all 11828
imp 11829 89
= 11813 168
imp 11831 89
all 11832
imp 11833 89
+ 8042 1
= 11835 241
imp 11836 89
all 11837
imp 11838 89
= 11835 5
imp 11840 89
all 11841
imp 11842 89
imp 3636 11843
imp 11839 11844
+ 7207 1
= 11846 17
imp 11847 89
all 11848
imp 11849 89
= 11846 5
imp 11851 89
all 11852
imp 11853 89
imp 108 11854
imp 11850 11855
all 11856
spec 125 9625 1345
spec 11857 6 11858
spec 11845 9657 11859
= 9625 6
imp 9629 11843
spec 110 9625 1345
spec 11862 6 11863
subst 11462 6 7194 9646 11464
subst 9629 7194 6 11865 9626
mp 11861 11864 11866
mp 11834 11860 11867
= 7 9625
imp 11869 89
all 11870
imp 11871 89
= 317 168
imp 11873 89
all 11874
imp 11875 89
imp 186 3636
imp 11876 11877
spec 4994 193 4995
spec 11878 9657 11879
mp 173 11880 1345
= 193 9657
imp 9656 186
spec 110 193 1345
spec 11883 9657 11884
subst 9660 9657 216 9659 9674
subst 9656 216 9657 11886 9676
mp 11882 11885 11887
mp 11872 11881 11888
mp 11830 11868 11889
mp 11817 11826 11890
intro 11891
gen 11892
gen 11893
mp 459 11812 11894
intro 11895
= 7538 538
imp 11897 89
all 11898
imp 11899 89
* 112 64
= 11901 69
spec 11898 64 1345
* 127 7691
= 11904 1
* 444 5
* 7890 17
= 11907 3177
refl 11906
law 11909
subst 11908 444 17 1345 11910
= 1 11907
spec 8399 1 8400
spec 7925 5 11913
subst 11912 11906 11901 11914 11910
subst 11905 11906 69 11911 11915
mp 11902 11903 11916
intro 11917
mp 11900 1345 11918
intro 11919
gen 11920
mp 447 1345 11921
intro 11922
dne 11923
intro 11924
gen 11925
gen 11926
gen 11927
mp 456 11896 11928
intro 11929
+ 9185 1
= 11931 69
imp 11932 89
all 11933
imp 11934 89
= 216 9185
imp 11936 89
all 11937
imp 11938 89
= 11931 5
imp 11940 89
all 11941
imp 11942 89
imp 11943 435
imp 11939 11944
spec 11568 9185 11569
spec 11945 59 11946
= 51 9185
= 51 1
imp 11949 435
spec 110 51 1345
spec 11950 9185 11951
= 1 9185
refl 9185
law 11954
subst 11953 9185 51 9200 11955
mp 11948 11952 11956
mp 11939 11947 11957
= 11931 148
imp 11959 89
all 11960
imp 11961 89
imp 435 11962
imp 667 11963
= 6559 7890
imp 11965 89
all 11966
imp 11967 89
imp 108 11968
imp 549 11969
all 11970
spec 6574 5 6575
spec 11971 51 11972
spec 11964 1 11973
mp 431 11974 1345
mp 435 11975 1345
mp 11935 11958 11976
intro 11977
intro 11978
gen 11979
gen 11980
mp 443 11930 11981
intro 11982
= 51 264
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 263 11988
imp 11989 89
= 51 284
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 282 11995
imp 11996 89
s 8187
+ 11998 1
= 11999 299
imp 12000 89
all 12001
imp 12002 89
+ 304 8187
= 51 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 12003 12009
imp 12010 89
imp 11997 12011
imp 395 12012
all 12013
all 12014
imp 11990 89
imp 12015 12016
imp 12017 89
imp 12018 89
imp 11990 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
spec 424 51 1345
s 9185
= 259 12026
imp 12027 89
all 12028
imp 12029 89
* 1 12026
+ 12031 51
= 51 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 12030 12037
imp 12038 89
* 168 51
s 12040
= 7 12041
imp 12042 89
all 12043
imp 12044 89
* 1 12041
+ 12046 5
= 51 12047
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 12045 12052
imp 12053 89
s 7667
+ 12055 1
* 297 51
s 12057
= 12056 12058
imp 12059 89
all 12060
imp 12061 89
* 1 12058
+ 12063 7667
= 51 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
imp 12062 12069
imp 12070 89
imp 12054 12071
imp 395 12072
all 12073
all 12074
imp 12039 89
imp 12075 12076
imp 12077 89
imp 12078 89
imp 12039 12079
imp 12080 89
spec 12022 51 1345
+ 258 0
= 12083 12026
spec 12028 0 1345
= 12083 1
+ 51 51
= 1 12026
= 12026 1
= 1 12087
= 12087 1
+ 51 0
s 12092
= 12093 193
add0 51
law 12095
refl 12093
law 12097
subst 12094 12092 51 12096 12098
addS 51 0
law 12100
subst 12091 12093 258 12099 12101
refl 12087
law 12103
subst 12090 12087 258 12102 12104
= 12026 193
refl 12026
law 12107
subst 12106 9185 51 9200 12108
subst 12089 258 12087 12105 12109
subst 12088 12026 12087 12110 12108
+ 12087 0
add0 12087
law 12113
= 12083 9662
refl 12083
law 12116
subst 12115 258 12087 12105 12117
subst 12086 12112 12087 12114 12118
subst 12086 12087 12026 12111 12119
mp 12084 12085 12120
intro 12121
mp 12030 1345 12122
* 0 12026
+ 12124 51
= 51 12125
spec 12034 0 1345
= 1 12125
= 12125 1
+ 0 51
spec 3 51 1345
= 12125 9657
= 12124 1
* 0 12087
spec 49 12087 1345
= 12124 48
refl 12124
law 12137
subst 12136 12026 12087 12110 12138
subst 12133 12134 0 12135 12139
refl 12125
law 12141
subst 12132 12124 0 12140 12142
subst 12129 12130 51 12131 12143
subst 12128 12125 51 12144 12142
mp 12126 12127 12145
intro 12146
mp 12036 12123 12147
intro 12148
mp 12039 1345 12149
mp 12075 1345 5007
mp 12039 12151 12149
intro 12152
mp 12078 12150 12153
intro 12154
mp 12081 12082 12155
intro 12156
mp 12024 12025 12157
intro 12158
gen 12159
mp 427 11983 12160
intro 12161
= 0 229
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
imp 227 12167
imp 12168 89
= 0 250
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
imp 247 12174
imp 12175 89
imp 1417 313
all 12177
all 12178
imp 12179 1436
imp 12180 89
imp 12181 89
imp 271 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
= 0 357
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
imp 355 12195
imp 12196 89
imp 12197 89
imp 12190 12198
imp 12199 89
imp 12200 89
imp 12176 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 240 12209
all 12210
imp 12211 89
imp 12169 12212
imp 12213 89
imp 12214 89
imp 12169 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
spec 388 0 1345
* 51 0
s 12222
= 216 12223
imp 12224 89
all 12225
imp 12226 89
* 1 12223
+ 12228 0
= 0 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12227 12234
imp 12235 89
* 241 0
s 12237
= 169 12238
imp 12239 89
all 12240
imp 12241 89
* 1 12238
+ 12243 17
= 0 12244
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 12242 12249
imp 12250 89
* 349 0
s 12252
= 348 12253
imp 12254 89
all 12255
imp 12256 89
* 1 12253
+ 12258 18
= 0 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 12257 12264
imp 12265 89
imp 12266 89
imp 1122 12267
imp 12268 89
imp 12269 89
imp 12251 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 240 12278
all 12279
imp 12280 89
imp 12236 12281
imp 12282 89
imp 12283 89
imp 12236 12284
imp 12285 89
spec 12218 0 1345
spec 220 12222 1345
mp 12227 1345 12288
* 0 12223
+ 12290 0
= 0 12291
spec 12231 0 1345
= 1 12291
= 12291 1
+ 0 0
add0 0
law 12297
= 12291 9662
= 12290 1
* 0 51
spec 49 51 1345
= 12290 48
= 12223 193
mul0 51
law 12305
refl 12223
law 12307
subst 12304 12222 0 12306 12308
refl 12290
law 12310
subst 12303 12223 51 12309 12311
subst 12300 12301 0 12302 12312
refl 12291
law 12314
subst 12299 12290 0 12313 12315
subst 12295 12296 0 12298 12316
subst 12294 12291 0 12317 12315
mp 12292 12293 12318
intro 12319
mp 12233 12289 12320
intro 12321
mp 12236 1345 12322
mp 12280 12323 8680
intro 12324
mp 12283 12323 12325
intro 12326
mp 12286 12287 12327
intro 12328
mp 12220 12221 12329
intro 12330
gen 12331
mp 391 12162 12332
intro 12333
imp 97 220
spec 175 0 1345
spec 12335 1 12336
mp 97 12337 8674
gen 12338
mp 221 12334 12339
intro 12340
spec 4994 1 4995
spec 8668 5 12342
spec 3870 1 3871
mp 108 12344 1345
mp 187 12345 1345
mp 186 12343 12346
mp 204 12347 1345
mp 4980 4981 12348
intro 12349
dne 12350
intro 12351
intro 12352
gen 12353
gen 12354
mp 215 12341 12355
intro 12356
mp 192 11192 1345
= 735 112
imp 12359 89
all 12360
imp 12361 89
spec 12360 1 1345
+ 734 5
= 12364 1
= 1 133
refl 135
law 12367
subst 12366 135 17 1345 12368
subst 6845 17 135 12369 6852
= 12364 128
+ 51 4731
+ 112 193
+ 127 6
= 1 12374
= 12374 1
+ 112 216
+ 127 7194
= 12378 1
+ 51 113
+ 51 4545
= 12381 216
spec 7431 1 7432
refl 12380
law 12384
subst 12382 113 4731 12383 12385
+ 127 216
+ 51 128
= 12387 12388
spec 7443 51 7444
spec 12389 1 12390
subst 12379 12380 12372 12386 12391
= 12374 128
refl 12373
law 12394
subst 12393 193 216 9676 12395
subst 12376 12377 12372 12392 12396
subst 12375 12373 12372 12397 12395
+ 7834 1
+ 7175 5
= 12400 1
+ 7175 1
= 12402 12388
spec 9060 112 9061
spec 12403 1 12404
subst 12401 12380 12372 12386 12405
= 12364 13
refl 317
law 12408
subst 12407 241 7834 8060 12409
subst 12365 12399 12372 12406 12410
subst 12365 12372 12373 12398 12411
subst 12371 193 5 10431 12412
subst 12365 135 17 12370 12413
mp 8663 12363 12414
intro 12415
mp 12362 1345 12416
intro 12417
gen 12418
mp 196 12358 12419
intro 12420
dne 12421
mp 8666 1345 12422
intro 12423
= 112 1
= 112 113
= 1 8046
refl 9632
law 12428
subst 12427 9632 17 10048 12429
subst 12426 0 1 11199 12430
subst 12425 25 5 1345 12431
mp 37 1345 12432
intro 12433
dne 12434
mp 8666 1345 12435
intro 12436
mp 192 12424 12437
intro 12438
dne 12439
mp 8666 1345 12440
intro 12441
gen 12442
mp 107 1345 12443
intro 12444
dne 12445
intro 12446
intro 12447
gen 12448
gen 12449
mp 211 12357 12450
intro 12451
imp 186 89
= 8 168
imp 12454 89
all 12455
imp 12456 89
imp 12453 12457
all 12458
imp 206 12459
all 12460
imp 97 89
imp 12462 11534
all 12463
ind 206
mp 97 1345 8674
intro 12466
dne 12467
intro 12468
gen 12469
mp 12464 12465 12470
= 25 241
imp 12472 89
all 12473
imp 12474 89
spec 175 1 1345
spec 174 17 12476
imp 11595 553
spec 12478 1 1345
= 735 6
imp 12480 89
all 12481
imp 12482 89
imp 808 12483
spec 175 17 1345
spec 12484 1 12485
mp 121 12486 1345
subst 2563 193 5 10431 12487
mp 8666 1345 12488
intro 12489
mp 478 12479 12490
mp 470 12477 12491
subst 11591 193 5 10431 12492
mp 12475 1345 12493
intro 12494
gen 12495
mp 196 12358 12496
intro 12497
dne 12498
mp 12457 1345 12499
intro 12500
spec 97 6 1345
subst 11517 0 1 11199 12502
mp 12457 1345 12503
intro 12504
mp 192 12501 12505
intro 12506
dne 12507
intro 12508
gen 12509
intro 12510
gen 12511
mp 12461 12471 12512
mp 207 12452 12513
intro 12514
= 193 0
imp 12516 89
= 6 193
imp 12518 89
all 12519
imp 12520 89
imp 12517 12521
imp 198 12522
all 12523
= 0 0
imp 12525 89
= 0 193
imp 12527 89
all 12528
imp 12529 89
imp 12526 12530
ind 198
refl 0
law 12533
mp 12525 1345 12534
intro 12535
dne 12536
intro 12537
mp 12531 12532 12538
= 193 193
spec 12519 1 1345
refl 193
law 12542
mp 12540 12541 12543
intro 12544
intro 12545
intro 12546
gen 12547
mp 12524 12539 12548
mp 199 12515 12549
intro 12550
mp 186 12343 1345
spec 110 1 1345
spec 109 5 12553
subst 3905 5 1 1345 3907
mp 2682 12554 12555
mp 204 12552 12556
mp 4980 4981 12557
intro 12558
intro 12559
gen 12560
gen 12561
mp 190 12551 12562
intro 12563
nz 1
law 12565
+ 5 193
= 12567 9630
+ 1 6
= 12569 9662
= 6 0
imp 12570 12571
+ 1 168
= 12573 13
= 168 5
imp 12574 12575
all 12576
spec 46 193 1345
spec 12577 0 12578
spec 12572 5 12579
+ 17 6
= 12581 1
= 1 9632
refl 9630
law 12584
subst 12583 9630 5 9636 12585
subst 9608 5 9630 12586 1345
+ 17 7194
= 12588 1
+ 17 216
= 12590 9618
spec 7285 51 7286
spec 12591 1 12592
subst 12589 8526 9605 9616 12593
= 12581 25
refl 12567
law 12596
subst 12595 193 216 9676 12597
subst 12582 8525 9605 12594 12598
subst 12582 9605 7 9651 12599
subst 12582 7 9630 12587 12600
mp 12568 12580 12601
mp 12516 12566 12602
mp 89 1345 12603
intro 12604
gen 12605
mp 179 1345 12606
intro 12607
dne 12608
intro 12609
gen 12610
mp 182 12564 12611
intro 12612
spec 11874 1 1345
+ 241 5
= 12615 193
= 1 135
refl 25
law 12618
subst 12617 25 5 1345 12619
subst 3905 5 25 12620 3907
= 12615 1
+ 51 42
s 25
= 1 2441
= 2441 1
+ 42 51
+ 5 112
+ 12628 51
= 12629 1
+ 1 9609
spec 8527 17 8529
+ 1 9627
+ 5 8042
= 12634 8
refl 12633
law 12636
subst 12635 9627 9609 10043 12637
+ 12628 1
= 12639 7283
spec 22 17 6975
spec 12640 51 12641
subst 12630 12633 12631 12638 12642
subst 12630 12631 12623 12632 12643
s 42
= 1 12629
+ 42 0
s 12647
+ 12628 0
s 12649
= 12650 193
add0 42
law 12652
refl 12648
law 12654
subst 12651 12647 42 12653 12655
addS 42 0
law 12657
subst 12630 12648 12645 12656 12658
refl 12627
law 12660
subst 12646 12627 12645 12659 12661
= 2441 193
spec 4732 1 4733
refl 12624
law 12665
subst 12663 25 42 12664 12666
subst 12626 12645 12627 12662 12667
subst 12626 12627 12623 12644 12668
subst 12625 12624 12623 12669 12666
+ 7834 5
= 12671 1
+ 51 135
= 12673 216
refl 9618
law 12675
subst 12674 25 42 12664 12676
= 12399 12380
spec 9060 17 9061
spec 12678 1 12679
subst 12672 9618 12623 12677 12680
= 12615 13
refl 169
law 12683
subst 12682 168 9609 10058 12684
subst 12622 9617 12623 12681 12685
subst 12622 12623 12624 12670 12686
subst 12616 25 5 12621 12687
mp 170 12614 12688
intro 12689
mp 11876 1345 12690
intro 12691
gen 12692
mp 107 1345 12693
intro 12694
dne 12695
intro 12696
gen 12697
gen 12698
mp 176 12613 12699
intro 12700
spec 130 1 1345
+ 113 5
= 12703 18
= 7758 113
= 4545 112
imp 12705 12706
= 4406 8
= 4405 5
imp 12708 12709
all 12710
spec 40 113 1345
spec 12711 17 12712
spec 12707 5 12713
+ 4545 17
= 12715 1
+ 1 12628
+ 133 5
= 1 12718
= 12718 1
+ 17 127
+ 12721 5
= 12722 1
+ 5 4731
spec 32 112 7301
+ 17 4545
= 12726 25
refl 7283
law 12728
subst 12727 113 4731 12383 12729
+ 12721 1
+ 17 128
= 12731 12732
spec 6932 112 6933
spec 12733 1 12734
subst 12723 7283 12724 12730 12735
subst 12723 12724 12717 12725 12736
= 12718 13
spec 7431 5 7432
refl 159
law 12740
subst 12738 135 12628 12739 12741
subst 12720 12639 12717 12737 12742
subst 12719 159 12717 12743 12741
+ 4731 5
+ 5 127
+ 12746 17
= 12747 1
+ 1 135
+ 5 133
= 12750 8
refl 12749
law 12752
subst 12751 135 12628 12739 12753
+ 12746 1
= 12755 7452
spec 22 112 6975
spec 12756 5 12757
subst 12748 12749 12717 12754 12758
= 12715 42
refl 12703
law 12761
subst 12760 113 4731 12383 12762
subst 12716 12745 12717 12759 12763
subst 12716 12717 159 12744 12764
subst 12716 159 18 1345 12765
mp 12704 12714 12766
mp 114 12702 12767
intro 12768
mp 132 1345 12769
intro 12770
gen 12771
mp 162 1345 12772
intro 12773
dne 12774
intro 12775
gen 12776
gen 12777
gen 12778
mp 167 12701 12779
intro 12780
* 248 112
+ 12782 1
= 12783 146
imp 12784 89
all 12785
imp 12786 89
* 686 127
+ 12788 1
= 12789 12782
imp 12790 89
all 12791
imp 12792 89
+ 7667 7538
+ 12782 12794
= 12795 146
spec 12791 12794 1345
+ 3414 64
+ 12788 12798
= 12799 8183
= 1 6815
refl 649
law 12802
subst 12801 649 127 1345 12803
subst 5741 127 649 12804 5743
* 6815 5
+ 3414 12806
+ 12788 12807
* 6815 1
= 12808 12809
= 1 4545
refl 113
law 12812
subst 12811 113 17 1345 12813
subst 6845 17 113 12814 6852
= 12808 1
+ 7667 968
+ 6858 12817
+ 64 12818
* 649 113
* 6815 4545
= 1 12821
= 12821 1
+ 5 248
* 12824 4731
+ 17 686
* 12826 12746
= 12827 1
+ 64 7667
+ 6858 968
+ 12829 12830
+ 7691 3414
+ 3099 3318
+ 12832 12833
= 12834 1
+ 7667 12830
+ 64 12836
+ 3414 12833
+ 7691 12838
= 12839 7709
+ 3414 6902
+ 3099 9045
= 12841 12842
spec 10102 6858 10103
spec 12843 968 12844
refl 12837
law 12846
subst 12840 12836 12818 12845 12847
+ 12832 1
+ 7691 9045
= 12849 12850
spec 7825 7667 7826
spec 12851 12830 12852
subst 12835 12837 12819 12848 12853
* 5 4731
* 248 4731
+ 12855 12856
* 17 12746
* 686 12746
+ 12858 12859
= 12860 1
+ 12829 12856
+ 12832 12859
= 12863 12849
= 12859 1
+ 7191 12782
+ 7511 12788
= 12867 1
+ 6858 12782
+ 3099 12788
= 12870 6902
spec 7518 112 7519
refl 12869
law 12873
subst 12871 12782 968 12872 12874
+ 1 12788
= 12867 12876
refl 12866
law 12878
subst 12877 7191 6858 7520 12879
subst 12868 12869 12830 12875 12880
* 686 8
+ 7511 7517
= 12882 12883
* 292 8
* 292 5
+ 12886 10246
= 12885 12887
all 12888
spec 74 248 1345
spec 12889 1 12890
spec 12884 112 12891
subst 12865 12866 12830 12881 12892
refl 12862
law 12894
subst 12864 12856 12830 12893 12895
+ 1 12859
= 12860 12897
= 12858 1
+ 59 7667
+ 69 3414
= 12901 9922
refl 12900
law 12903
subst 12902 59 64 9105 12904
spec 7043 1 7044
spec 72 112 12906
subst 12899 12900 12829 12905 12907
refl 12857
law 12909
subst 12898 12855 12829 12908 12910
subst 12861 12862 12831 12896 12911
* 12826 1
+ 70 7517
= 12913 12914
* 135 1
+ 444 59
= 12916 12917
all 12918
spec 80 5 1345
spec 12919 248 12920
spec 12915 4731 12921
subst 12828 12857 12831 12912 12922
subst 12828 12831 12819 12854 12923
* 12824 113
* 12826 4545
= 12926 12913
refl 12925
law 12928
subst 12927 113 4731 12383 12929
* 1 4545
= 12821 12931
spec 7137 5 7138
refl 12820
law 12934
subst 12932 649 12824 12933 12935
subst 12823 12925 12825 12930 12936
subst 12823 12825 12819 12924 12937
subst 12822 12820 12819 12938 12935
+ 6858 7667
+ 64 12940
+ 968 12941
+ 3099 3414
+ 7691 12943
+ 3318 12944
= 12945 1
+ 968 12940
+ 64 12947
+ 3318 12943
+ 7691 12949
= 12950 7709
= 12949 1
+ 968 7667
+ 6858 12953
+ 3318 3414
+ 3099 12955
= 12956 6902
+ 3318 1
+ 1 3318
= 12958 12959
spec 15 968 1345
spec 12960 7667 12961
refl 12954
law 12963
subst 12957 12953 12817 12962 12964
+ 3318 6902
+ 3099 12958
= 12966 12967
+ 3352 8
+ 3352 1
+ 5 12970
= 12969 12971
all 12972
spec 34 968 1345
spec 12973 6858 12974
spec 12968 7667 12975
subst 12952 12954 12818 12965 12976
refl 12948
law 12978
subst 12951 12947 12818 12977 12979
+ 3318 7709
+ 7691 12958
= 12981 12982
spec 12973 64 12974
spec 12983 12940 12984
subst 12946 12948 12819 12980 12985
* 649 1
+ 7667 12987
+ 968 12988
+ 3318 12807
= 12990 12958
= 12807 1
+ 64 6858
+ 7667 12993
+ 7691 3099
+ 3414 12995
= 12996 1
+ 7667 6858
+ 64 12998
+ 3414 3099
+ 7691 13000
= 13001 7709
spec 9923 6858 9924
refl 12999
law 13004
subst 13002 12998 12940 13003 13005
+ 3414 7709
= 13007 12850
spec 10102 64 10103
spec 13008 6858 13009
subst 12997 12999 12941 13006 13010
= 12807 9045
= 12806 1
* 12824 1
* 12826 5
= 13015 1
+ 59 7191
+ 69 7511
= 13018 1
+ 64 7191
+ 7691 7511
= 13021 7709
refl 13020
law 13023
subst 13022 7191 6858 7520 13024
= 13018 7524
refl 13017
law 13027
subst 13026 59 64 9105 13028
subst 13019 13020 12993 13025 13029
spec 12915 1 12921
subst 13016 13017 12993 13030 13031
= 12806 64
refl 12987
law 13034
subst 13033 649 12824 12933 13035
subst 13013 13014 12993 13032 13036
refl 12988
law 13038
subst 13012 12987 12993 13037 13039
subst 12992 12994 12941 13011 13040
refl 12989
law 13042
subst 12991 12988 12941 13041 13043
+ 1 12807
= 12808 13045
+ 12782 12988
refl 13047
law 13048
subst 13046 12782 968 12872 13049
subst 12816 12989 12942 13044 13050
subst 12816 12942 12819 12986 13051
subst 12816 12819 12820 12939 13052
subst 12810 113 17 12815 13053
subst 12800 649 127 12805 13054
mp 12796 12797 13055
intro 13056
mp 12793 1345 13057
intro 13058
gen 13059
mp 116 1345 13060
intro 13061
dne 13062
mp 12787 1345 13063
intro 13064
gen 13065
mp 131 1345 13066
intro 13067
dne 13068
intro 13069
intro 13070
gen 13071
gen 13072
gen 13073
gen 13074
mp 158 12781 13075
intro 13076
+ 1576 1
= 13078 133
imp 13079 89
all 13080
imp 13081 89
+ 686 127
+ 13083 1
= 13084 1576
imp 13085 89
all 13086
imp 13087 89
+ 1576 8
= 13089 133
spec 13086 8 1345
+ 13083 18
= 13092 4731
+ 6815 1
= 13092 13094
= 13092 1
+ 112 248
+ 5 13097
+ 1 13098
+ 649 113
+ 6815 4545
= 1 13101
= 13101 1
+ 12824 4731
+ 12826 12746
= 13105 1
+ 1 13097
+ 5 13107
spec 32 13097 7301
+ 248 4731
+ 5 13110
+ 686 12746
+ 17 13112
= 13113 25
= 13112 1
+ 1 1576
+ 5 13083
= 13117 8
spec 7137 112 7138
refl 13116
law 13120
subst 13118 1576 13097 13119 13121
+ 686 8
+ 5 4467
= 13123 13124
+ 292 8
+ 5 4482
= 13126 13127
all 13128
spec 34 248 1345
spec 13129 1 13130
spec 13125 112 13131
subst 13115 13116 13107 13122 13132
refl 13111
law 13134
subst 13114 13110 13107 13133 13135
+ 12826 1
+ 17 4467
= 13137 13138
spec 6932 248 6933
spec 13139 4731 13140
subst 13106 13111 13108 13136 13141
subst 13106 13108 13099 13109 13142
+ 12824 113
+ 12826 4545
= 13145 13137
refl 13144
law 13147
subst 13146 113 4731 12383 13148
+ 1 4545
= 13101 13150
refl 13100
law 13152
subst 13151 649 12824 12933 13153
subst 13103 13144 13104 13149 13154
subst 13103 13104 13099 13143 13155
subst 13102 13100 13099 13156 13153
+ 13097 13
+ 127 686
+ 13159 6984
= 13160 1
+ 1 12824
+ 112 13162
+ 5 12826
+ 127 13164
= 13165 1
+ 112 12824
+ 1 13167
+ 127 12826
+ 5 13169
= 13170 8
+ 127 25
= 13172 12732
spec 7443 5 7444
spec 13173 248 13174
refl 13168
law 13176
subst 13171 13167 13098 13175 13177
spec 7453 12824 7454
subst 13166 13168 13099 13178 13179
+ 248 13
+ 112 13181
+ 686 6984
+ 127 13183
= 13184 128
= 13183 1
+ 1 649
+ 5 6815
= 13188 8
refl 13187
law 13190
subst 13189 649 12824 12933 13191
spec 13125 5 13131
subst 13186 13187 13162 13192 13193
refl 13182
law 13195
subst 13185 13181 13162 13194 13196
+ 13159 1
+ 127 4467
= 13198 13199
+ 649 1
= 13201 7440
all 13202
spec 23 112 1345
spec 13203 248 13204
spec 13200 13 13205
subst 13161 13182 13163 13197 13206
subst 13161 13163 13099 13180 13207
+ 13097 8
+ 13159 18
= 13210 13198
refl 13209
law 13212
subst 13211 8 13 7243 13213
+ 1 18
= 13092 13215
refl 13089
law 13217
subst 13216 1576 13097 13119 13218
subst 13096 13209 13158 13214 13219
subst 13096 13158 13099 13208 13220
subst 13096 13099 13100 13157 13221
subst 13095 113 17 12815 13222
subst 13093 649 127 12805 13223
mp 13090 13091 13224
intro 13225
mp 13088 1345 13226
intro 13227
gen 13228
mp 116 1345 13229
intro 13230
dne 13231
mp 13082 1345 13232
intro 13233
gen 13234
mp 131 1345 13235
intro 13236
dne 13237
intro 13238
intro 13239
gen 13240
gen 13241
gen 13242
gen 13243
mp 145 13077 13244
intro 13245
= 7451 17
spec 11788 8 1345
+ 248 18
= 13249 1
= 13249 13
= 1 4405
subst 13252 4545 112 1345 4552
refl 112
law 13254
subst 8853 112 4545 13253 13255
+ 1 12746
+ 4405 5
= 1 13258
= 13258 1
+ 4728 5
= 13261 1
+ 5 5775
spec 32 127 7301
+ 17 649
= 13265 25
spec 7208 1 7209
refl 7452
law 13268
subst 13266 128 5775 13267 13269
+ 4728 1
+ 17 4455
= 13271 13272
spec 6932 127 6933
spec 13273 1 13274
subst 13262 7452 13263 13270 13275
subst 13262 13263 13257 13264 13276
= 13258 13
spec 7208 5 7209
refl 7758
law 13280
subst 13278 4545 12746 13279 13281
subst 13260 12755 13257 13277 13282
subst 13259 7758 13257 13283 13281
+ 127 13
+ 248 6984
= 13286 1
+ 5 4405
= 13288 8
refl 13150
law 13290
subst 13289 4545 12746 13279 13291
all 13125
spec 34 127 1345
spec 13293 1 13294
spec 7442 5 13295
subst 13287 13150 13257 13292 13296
= 13249 4455
refl 7451
law 13299
subst 13298 8 13 7243 13300
subst 13250 13285 13257 13297 13301
subst 13250 13257 7758 13284 13302
subst 13251 4545 112 13256 13303
subst 13250 113 17 12815 13304
mp 13247 13248 13305
intro 13306
mp 11790 1345 13307
intro 13308
gen 13309
mp 116 1345 13310
intro 13311
dne 13312
mp 6487 1345 13313
intro 13314
gen 13315
mp 116 1345 13316
intro 13317
dne 13318
intro 13319
intro 13320
gen 13321
gen 13322
gen 13323
mp 126 13246 13324
intro 13325
= 9630 1
spec 106 0 1345
= 9632 1
subst 13329 5 1 1345 9636
mp 13327 13328 13330
intro 13331
intro 13332
gen 13333
gen 13334
mp 111 13326 13335
intro 13336
= 9657 193
spec 100 51 1345
= 1 6
subst 13340 193 216 9676 12543
subst 9661 216 193 13341 9659
mp 13338 13339 13342
intro 13343
gen 13344
mp 103 13337 13345
intro 13346
spec 95 1 1345
spec 3 1 1345
mp 3 13348 13349
intro 13350
gen 13351
mp 98 13347 13352
intro 13353
= 9662 1
spec 90 0 1345
mp 13355 13356 9666
intro 13357
gen 13358
mp 93 13354 13359
intro 13360
* 69 193
* 5 193
* 17 13363
= 13362 13364
imp 84 13365
all 13366
* 59 0
* 1 0
* 5 13369
= 13368 13370
ind 84
* 69 0
= 13373 1
* 5 0
* 17 0
= 13376 70
= 1 13375
mul0 1
law 13379
refl 13369
law 13381
subst 13378 13369 0 13380 13382
refl 13375
law 13384
subst 13377 0 13369 13383 13385
= 1 13376
mul0 5
law 13388
subst 13387 13375 0 13389 13385
subst 11193 13375 13370 13386 13390
mul0 59
law 13392
subst 13374 0 13370 13391 13393
mp 13371 13372 13394
* 538 6
= 13396 1
+ 82 69
* 538 5
+ 13399 538
= 13400 1
+ 83 69
+ 10353 538
= 13403 1
+ 59 5
* 17 13405
+ 69 17
* 112 13407
= 13408 444
* 17 6
= 1 13410
mulS 5 1
law 13412
refl 13363
law 13414
subst 13411 13363 13405 13413 13415
refl 13406
law 13417
subst 13409 13405 13363 13416 13418
= 1 13408
+ 69 1
* 112 13421
+ 10353 444
= 13422 13423
spec 7893 59 7894
spec 13424 5 13425
subst 13420 13406 13402 13426 13418
subst 13404 13406 13364 13419 13427
= 13400 9410
refl 13398
law 13430
subst 13429 82 83 1345 13431
subst 13401 13402 13364 13428 13432
mulS 69 1
law 13434
subst 13397 13398 13364 13433 13435
intro 13436
gen 13437
mp 13367 13395 13438
gen 13439
gen 13440
mp 87 13361 13441
intro 13442
* 1966 5
= 13444 1
* 1 18
* 5 1966
= 13447 1
+ 3177 64
+ 7667 7691
= 13450 1
+ 70 64
+ 148 7691
+ 148 1
= 13453 13454
spec 66 1 1345
spec 65 5 13456
refl 13452
law 13458
subst 13455 64 59 13457 13459
+ 1 7691
= 13450 13461
spec 65 17 13456
refl 13449
law 13464
subst 13462 3177 70 13463 13465
subst 13451 13452 77 13460 13466
* 5 113
+ 7667 59
= 13468 13469
spec 73 17 7080
spec 13470 5 13471
subst 13448 13449 77 13467 13472
* 1966 1
* 1 1966
= 13474 13475
spec 66 18 1345
spec 13476 1 13477
subst 13445 13446 77 13473 13478
gen 13479
gen 13480
gen 13481
mp 81 13443 13482
intro 13483
* 17 12567
* 17 193
+ 69 13486
= 13485 13487
imp 72 13488
all 13489
* 5 9662
+ 59 13375
= 13491 13492
ind 72
* 17 9630
= 13495 1
= 69 1
+ 59 0
+ 69 0
= 13499 13421
refl 13498
law 13501
subst 13500 0 13375 13390 13502
= 1 13499
add0 59
law 13505
subst 13504 13498 59 13506 13502
subst 13497 13498 13492 13503 13507
= 13495 70
refl 13491
law 13510
subst 13509 9662 1 9666 13511
subst 13496 59 13492 13508 13512
mp 13493 13494 13513
* 112 12581
= 13515 1
* 17 9
* 112 347
= 13518 1
+ 68 17
* 112 18
+ 13521 112
= 13522 1
+ 71 17
+ 538 148
+ 13525 112
= 13526 1
+ 70 17
+ 69 13528
+ 148 112
+ 538 13530
+ 538 1
= 13531 13532
* 112 6
= 1 13534
mulS 17 1
law 13536
refl 13486
law 13538
subst 13535 13486 13528 13537 13539
refl 13529
law 13541
subst 13533 13528 13486 13540 13542
+ 13525 1
+ 538 13454
= 13544 13545
+ 7662 5
+ 13547 1
+ 7662 8
= 13548 13549
all 13550
spec 23 69 1345
spec 13551 70 13552
spec 13546 17 13553
subst 13527 13529 13487 13543 13554
= 13522 4731
refl 13520
law 13557
subst 13556 68 71 1345 13558
subst 13523 13524 13487 13555 13559
mulS 17 8
law 13561
subst 13519 13520 13487 13560 13562
= 13515 444
addS 5 1
law 13565
refl 13485
law 13567
subst 13564 12567 9 13566 13568
subst 13516 13517 13487 13563 13569
intro 13570
gen 13571
mp 13490 13514 13572
gen 13573
gen 13574
mp 75 13484 13575
intro 13576
= 13363 11219
imp 65 13578
all 13579
= 13369 48
ind 65
= 13375 1
* 0 5
= 1 13584
spec 49 1 1345
refl 48
law 13587
subst 13585 48 0 13586 13588
subst 13583 0 48 13589 13380
mp 13581 13582 13590
= 13410 1
= 13407 1
+ 64 5
* 6 17
= 1 13595
spec 62 1 1345
spec 61 5 13597
refl 11219
law 13599
subst 13596 11219 13594 13598 13600
= 13407 42
refl 13405
law 13603
subst 13602 59 64 1345 13604
subst 13593 13594 11219 13601 13605
subst 13592 13405 11219 13606 13413
intro 13607
gen 13608
mp 13580 13591 13609
gen 13610
mp 67 13577 13611
intro 13612
* 6 193
+ 13363 193
= 13614 13615
imp 61 13616
all 13617
+ 13369 0
= 11343 13619
ind 61
= 11347 1
+ 13375 0
= 1 13623
add0 13369
law 13625
refl 13619
law 13627
subst 13624 13619 13369 13626 13628
subst 11193 13369 13619 13629 13383
subst 13622 0 13619 13630 11351
mp 13620 13621 13631
* 168 6
= 13633 1
+ 9887 168
= 13635 1
+ 60 6
+ 69 5
+ 13638 168
= 13639 1
+ 60 5
s 13641
+ 13638 17
s 13643
= 13644 1
+ 13405 1
s 13646
+ 13407 5
s 13648
= 13649 1
+ 13405 193
+ 13407 6
= 13652 12569
refl 13651
law 13654
subst 13653 13405 13363 13416 13655
= 1 13652
addS 13405 1
law 13658
subst 13657 13651 13647 13659 13655
subst 13650 13651 13615 13656 13660
= 13644 193
+ 13638 1
+ 13421 5
= 13663 13664
+ 632 1
+ 13532 5
= 13666 13667
all 13668
spec 29 59 1345
spec 13669 1 13670
spec 13665 5 13671
refl 13642
law 13673
subst 13662 13641 13646 13672 13674
subst 13645 13647 13615 13661 13675
addS 60 5
law 13677
subst 13640 13642 13615 13676 13678
= 13635 12573
subst 13680 58 60 1345 11471
subst 13636 13637 13615 13679 13681
mulS 6 1
law 13683
subst 13634 11469 13615 13682 13684
intro 13685
gen 13686
mp 13618 13632 13687
gen 13688
mp 63 13613 13689
intro 13690
* 51 193
= 13692 193
imp 56 13693
all 13694
= 12222 0
ind 56
mp 13696 13697 12306
* 51 6
= 13699 1
+ 55 51
+ 222 51
= 13702 1
+ 55 0
s 13704
+ 222 0
s 13706
= 13707 1
s 55
= 223 193
refl 13709
law 13711
subst 13710 55 1 1345 13712
= 13707 193
add0 55
law 13715
refl 13705
law 13717
subst 13714 13704 55 13716 13718
subst 13708 13709 193 13713 13719
addS 55 0
law 13721
subst 13703 13705 193 13720 13722
mulS 51 1
law 13724
subst 13700 13701 193 13723 13725
intro 13726
gen 13727
mp 13695 13698 13728
mp 57 13691 13729
intro 13730
= 7026 1
+ 13369 1
+ 13375 5
= 13734 1
= 13734 13
refl 13733
law 13737
subst 13736 13369 0 13380 13738
subst 13735 2 1 13349 13739
mulS 1 0
law 13741
subst 13732 13733 1 13740 13742
gen 13743
mp 54 13731 13744
intro 13745
* 0 193
= 13747 0
imp 49 13748
all 13749
* 0 0
= 13751 0
ind 49
mul0 0
law 13754
mp 13752 13753 13755
* 0 6
= 13757 1
+ 48 0
+ 13584 0
= 13760 1
add0 48
law 13762
subst 13761 48 0 1345 13763
mulS 0 1
law 13765
subst 13758 13759 0 13764 13766
intro 13767
gen 13768
mp 13750 13756 13769
mp 50 13746 13770
intro 13771
= 113 25
imp 13773 5772
= 128 8
= 127 5
imp 13775 13776
all 13777
spec 40 17 1345
spec 13778 5 13779
spec 13774 1 13780
= 135 1
= 12628 1
spec 14 5 9658
subst 13783 13 8 13784 1345
subst 13782 42 8 13785 12664
mp 36 13781 13786
intro 13787
gen 13788
gen 13789
gen 13790
mp 47 13772 13791
intro 13792
+ 17 193
= 13794 12567
imp 13795 37
imp 38 13796
all 13797
= 9630 9662
imp 13799 104
ind 38
subst 13329 9662 1 9666 1345
subst 3867 9630 1 13802 12586
intro 13803
mp 13800 13801 13804
= 12624 9
inj 25 8
law 13807
+ 112 6
= 13809 1
subst 13810 12567 9 13566 1345
= 1 13809
addS 17 1
law 13813
refl 13794
law 13815
subst 13812 13794 12624 13814 13816
subst 12626 13794 9 13811 13817
mp 13806 13808 13818
mp 36 1345 13819
intro 13820
intro 13821
gen 13822
mp 13798 13805 13823
gen 13824
gen 13825
mp 41 13793 13826
intro 13827
+ 112 18
= 13829 1
+ 1966 5
= 13831 1
+ 6984 1
+ 17 112
+ 13834 1
= 13835 7736
spec 6932 17 6933
spec 13836 1 13837
= 13831 13
spec 4732 5 4733
refl 19
law 13841
subst 13839 18 6984 13840 13842
subst 13832 13833 31 13838 13843
= 1 13831
+ 1966 1
= 13846 7735
spec 7760 5 7761
spec 13847 1 13848
subst 13845 19 20 13849 13842
subst 13830 19 31 13844 13850
gen 13851
gen 13852
gen 13853
mp 35 13828 13854
intro 13855
+ 17 13
+ 135 17
= 1 13858
spec 7760 1 7761
spec 6931 5 13860
refl 26
law 13862
subst 13859 26 13857 13861 13863
= 13829 113
refl 20
law 13866
subst 13865 8 13 7243 13867
subst 13830 13857 26 13864 13868
subst 13832 20 26 13869 13849
gen 13870
gen 13871
gen 13872
mp 30 13856 13873
intro 13874
+ 18 193
+ 17 12567
= 13876 13877
imp 21 13878
all 13879
+ 8 0
+ 5 9662
= 13881 13882
ind 21
+ 18 0
= 13885 1
= 18 25
= 1 9630
refl 9662
law 13889
subst 13888 9662 1 9666 13890
refl 8
law 13892
subst 13887 1 9662 13891 13893
add0 8
law 13895
subst 13886 8 13882 13894 13896
mp 13883 13884 13897
+ 1966 6
= 13899 1
s 19
s 13831
= 13902 1
s 20
s 13829
= 13905 1
+ 17 9
+ 112 347
= 13908 113
= 1 12581
subst 13910 12567 9 13566 12597
refl 13907
law 13912
subst 13909 9 12567 13911 13913
= 1 13908
addS 17 8
law 13916
subst 13915 13907 13904 13917 13913
subst 13906 13907 13877 13914 13918
= 13902 193
refl 13901
law 13921
subst 13920 19 20 1345 13922
subst 13903 13904 13877 13919 13923
addS 18 1
law 13925
subst 13900 13901 13877 13924 13926
intro 13927
gen 13928
mp 13880 13898 13929
gen 13930
gen 13931
mp 24 13875 13932
intro 13933
= 12567 9600
imp 14 13935
all 13936
= 9662 2
ind 14
+ 0 5
= 1 13940
refl 2
law 13942
subst 13941 2 1 13349 13943
subst 13327 1 2 13944 9666
mp 13938 13939 13945
= 347 1
s 13
= 1 9603
spec 11 1 1345
spec 10 5 13950
subst 13949 9600 13948 13951 9678
= 347 193
refl 9
law 13954
subst 13953 8 13 1345 13955
subst 13947 13948 9600 13952 13956
subst 12582 9 9600 13957 13566
intro 13958
gen 13959
mp 13937 13946 13960
gen 13961
mp 16 13934 13962
intro 13963
+ 6 193
s 12567
= 13965 13966
imp 10 13967
all 13968
+ 193 0
= 13970 9663
ind 10
+ 6 0
= 13973 1
subst 12518 1 9662 13891 12543
add0 193
law 13976
subst 13974 193 9663 13975 13977
mp 13971 13972 13978
+ 168 6
= 13980 1
s 7
s 9606
= 13983 1
s 9
s 347
= 13986 193
refl 13985
law 13988
subst 13987 9 12567 13911 13989
= 13983 193
refl 13982
law 13992
subst 13991 7 9 1345 13993
subst 13984 13985 13966 13990 13994
addS 6 1
law 13996
subst 13981 13982 13966 13995 13997
intro 13998
gen 13999
mp 13969 13979 14000
gen 14001
mp 12 13964 14002
intro 14003
+ 0 193
= 14005 193
imp 3 14006
all 14007
= 12296 0
ind 3
mp 14009 14010 12298
+ 0 6
= 14012 1
s 2
s 13940
= 14015 193
refl 14014
law 14017
subst 14016 2 1 1345 14018
addS 0 1
law 14020
subst 14013 14014 193 14019 14021
intro 14022
gen 14023
mp 14008 14011 14024
mp 4 14004 14025"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ n5))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ n5)))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ n5))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ n5)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n7)))))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7)))))))))))))))))) :=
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
