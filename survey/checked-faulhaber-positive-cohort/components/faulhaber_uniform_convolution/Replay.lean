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
v n9
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
+ 11 2
v n12
= 12 13
imp 14 6
all 15
imp 16 6
v n2
s 18
+ 19 2
v n15
* 11 21
s 22
= 20 23
imp 24 6
all 25
imp 26 6
v n16
* 2 23
+ 29 18
= 28 30
imp 31 6
all 32
imp 33 6
imp 34 6
imp 27 35
imp 36 6
v n1
s 38
+ 39 2
v n13
* 11 41
s 42
= 40 43
imp 44 6
all 45
imp 46 6
v n14
* 2 43
+ 49 38
= 48 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 47 55
imp 56 6
* 38 2
z
= 58 59
s 59
s 61
+ 62 2
* 61 38
s 64
= 63 65
imp 66 6
all 67
imp 68 6
* 2 65
+ 70 61
= 18 71
imp 72 6
all 73
imp 74 6
imp 75 6
imp 69 76
imp 77 6
v n10
s 79
= 20 80
imp 81 6
all 82
imp 83 6
* 19 10
s 85
= 40 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 38
= 0 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
* 19 38
s 100
+ 101 2
s 19
* 103 10
s 104
= 102 105
imp 106 6
all 107
imp 108 6
* 2 105
+ 110 100
= 0 111
imp 112 6
all 113
imp 114 6
imp 115 6
imp 109 116
imp 117 6
imp 99 118
imp 84 119
all 120
all 121
v n5
s 123
+ 124 2
v n8
s 126
s 127
* 128 38
s 129
= 125 130
imp 131 6
all 132
imp 133 6
* 2 130
+ 135 123
= 18 136
imp 137 6
all 138
imp 139 6
imp 140 6
imp 134 141
imp 142 6
imp 143 6
imp 122 144
imp 145 6
imp 146 6
imp 78 147
imp 148 6
imp 149 6
all 150
imp 151 6
imp 152 6
all 153
imp 154 6
+ 61 2
= 156 65
imp 157 6
all 158
imp 159 6
+ 70 59
= 18 161
imp 162 6
all 163
imp 164 6
imp 165 6
imp 160 166
imp 167 6
* 127 38
s 169
= 3 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 0
= 18 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
= 40 4
imp 184 6
all 185
imp 186 6
* 11 0
s 188
= 20 189
imp 190 6
all 191
imp 192 6
* 2 189
+ 194 18
= 123 195
imp 196 6
all 197
imp 198 6
imp 199 6
imp 193 200
imp 201 6
v n25
* 124 203
s 204
= 20 205
imp 206 6
all 207
imp 208 6
v n26
* 2 205
+ 211 18
= 210 212
imp 213 6
all 214
imp 215 6
imp 216 6
imp 209 217
imp 218 6
v n21
= 20 220
imp 221 6
all 222
imp 223 6
imp 224 119
all 225
all 226
v n6
s 228
+ 229 2
v n19
s 231
* 232 38
s 233
= 230 234
imp 235 6
all 236
imp 237 6
* 2 234
+ 239 228
= 18 240
imp 241 6
all 242
imp 243 6
imp 244 6
imp 238 245
imp 246 6
imp 247 6
imp 227 248
imp 249 6
imp 250 6
imp 78 251
imp 252 6
imp 253 6
all 254
imp 255 6
imp 256 6
all 257
imp 258 6
s 41
= 20 260
imp 261 6
all 262
imp 263 6
imp 264 119
all 265
all 266
v n11
s 268
s 269
* 270 38
s 271
= 125 272
imp 273 6
all 274
imp 275 6
* 2 272
+ 277 123
= 18 278
imp 279 6
all 280
imp 281 6
imp 282 6
imp 276 283
imp 284 6
imp 285 6
imp 267 286
imp 287 6
imp 288 6
imp 78 289
imp 290 6
imp 291 6
all 292
imp 293 6
imp 294 6
all 295
imp 296 6
= 18 59
= 38 59
imp 298 299
= 156 10
imp 301 6
all 302
imp 303 6
= 40 0
imp 305 6
all 306
imp 307 6
* 10 18
+ 309 2
= 310 0
imp 311 6
imp 308 312
imp 313 6
imp 314 6
all 315
imp 316 6
imp 304 317
imp 318 6
imp 300 319
imp 320 6
v n17
s 322
s 323
+ 324 2
= 325 4
imp 326 6
all 327
imp 328 6
= 2 59
imp 329 330
+ 4 2
= 332 323
imp 333 6
all 334
imp 335 6
+ 13 10
v n20
s 338
= 337 339
s 203
= 20 341
imp 342 6
all 343
imp 344 6
imp 345 119
all 346
all 347
v n23
s 349
s 350
* 351 38
s 352
= 125 353
imp 354 6
all 355
imp 356 6
* 2 353
+ 358 123
= 18 359
imp 360 6
all 361
imp 362 6
imp 363 6
imp 357 364
imp 365 6
imp 366 6
imp 348 367
imp 368 6
imp 369 6
imp 78 370
imp 371 6
imp 372 6
all 373
imp 374 6
imp 375 6
all 376
imp 377 6
= 20 322
imp 379 6
all 380
imp 381 6
imp 382 119
all 383
all 384
s 21
* 386 38
s 387
= 3 388
imp 389 6
all 390
imp 391 6
* 2 388
+ 393 0
= 18 394
imp 395 6
all 396
imp 397 6
imp 398 6
imp 392 399
imp 400 6
imp 401 6
imp 385 402
imp 403 6
imp 404 6
imp 78 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
= 20 126
imp 414 6
all 415
imp 416 6
imp 417 119
all 418
all 419
* 229 38
s 421
= 12 422
imp 423 6
all 424
imp 425 6
* 2 422
+ 427 10
= 18 428
imp 429 6
all 430
imp 431 6
imp 432 6
imp 426 433
imp 434 6
imp 435 6
imp 420 436
imp 437 6
imp 438 6
imp 78 439
imp 440 6
imp 441 6
all 442
imp 443 6
imp 444 6
all 445
imp 446 6
* 58 0
= 448 18
imp 449 6
imp 447 450
imp 451 6
imp 452 6
imp 413 453
imp 454 6
imp 455 6
imp 378 456
imp 457 6
imp 458 6
imp 340 459
imp 460 6
imp 461 6
all 462
imp 463 6
imp 464 6
all 465
imp 466 6
imp 467 6
all 468
imp 469 6
imp 470 6
all 471
imp 472 6
imp 336 473
imp 474 6
imp 331 475
imp 476 6
= 0 58
imp 478 6
imp 477 479
imp 480 6
imp 481 6
imp 321 482
imp 483 6
imp 484 6
imp 297 485
imp 486 6
imp 487 6
imp 259 488
imp 489 6
imp 490 6
all 491
imp 492 6
imp 493 6
all 494
imp 495 6
imp 496 6
all 497
imp 498 6
imp 499 6
all 500
imp 501 6
* 2 38
= 18 503
imp 504 6
imp 502 505
imp 506 6
imp 507 6
imp 219 508
imp 509 6
imp 510 6
all 511
imp 512 6
imp 513 6
all 514
imp 515 6
+ 18 38
s 517
+ 518 2
s 11
* 520 0
s 521
= 519 522
imp 523 6
all 524
imp 525 6
* 2 522
+ 527 517
= 123 528
imp 529 6
all 530
imp 531 6
imp 532 6
imp 526 533
imp 534 6
imp 535 6
imp 516 536
imp 537 6
imp 538 6
imp 202 539
imp 540 6
imp 541 6
all 542
imp 543 6
imp 544 6
all 545
imp 546 6
imp 187 547
all 548
imp 549 6
imp 183 550
imp 551 6
imp 552 6
imp 168 553
imp 554 6
imp 555 6
all 556
imp 557 6
imp 558 6
all 559
imp 560 6
= 12 170
imp 562 6
all 563
imp 564 6
+ 175 10
= 18 566
imp 567 6
all 568
imp 569 6
imp 570 6
imp 565 571
imp 572 6
* 124 349
s 574
= 20 575
imp 576 6
all 577
imp 578 6
v n24
* 2 575
+ 581 18
= 580 582
imp 583 6
all 584
imp 585 6
imp 586 6
imp 579 587
imp 588 6
imp 589 508
imp 590 6
imp 591 6
all 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 536
imp 598 6
imp 599 6
imp 202 600
imp 601 6
imp 602 6
all 603
imp 604 6
imp 605 6
all 606
imp 607 6
imp 187 608
all 609
imp 610 6
imp 573 611
imp 612 6
imp 613 6
imp 168 614
imp 615 6
imp 616 6
all 617
imp 618 6
imp 619 6
all 620
imp 621 6
+ 0 38
+ 18 2
+ 10 624
= 623 625
imp 626 6
imp 622 627
imp 628 6
imp 629 6
imp 561 630
imp 631 6
imp 632 6
imp 155 633
imp 634 6
imp 635 6
all 636
imp 637 6
imp 638 6
all 639
imp 640 6
imp 641 6
all 642
imp 643 6
imp 644 6
imp 60 645
imp 646 6
imp 57 647
imp 37 648
imp 17 649
all 650
all 651
all 652
= 20 268
imp 654 6
all 655
imp 656 6
* 19 4
s 658
= 40 659
imp 660 6
all 661
imp 662 6
* 2 659
+ 664 38
= 79 665
imp 666 6
all 667
imp 668 6
imp 669 6
imp 663 670
imp 671 6
= 20 338
imp 673 6
all 674
imp 675 6
imp 676 119
all 677
all 678
v n7
s 680
+ 681 2
v n18
s 683
* 684 38
s 685
= 682 686
imp 687 6
all 688
imp 689 6
* 2 686
+ 691 680
= 18 692
imp 693 6
all 694
imp 695 6
imp 696 6
imp 690 697
imp 698 6
imp 699 6
imp 679 700
imp 701 6
imp 702 6
imp 78 703
imp 704 6
imp 705 6
all 706
imp 707 6
imp 708 6
all 709
imp 710 6
= 20 269
imp 712 6
all 713
imp 714 6
imp 715 119
all 716
all 717
s 4
s 719
* 720 38
s 721
= 230 722
imp 723 6
all 724
imp 725 6
* 2 722
+ 727 228
= 18 728
imp 729 6
all 730
imp 731 6
imp 732 6
imp 726 733
imp 734 6
imp 735 6
imp 718 736
imp 737 6
imp 738 6
imp 78 739
imp 740 6
imp 741 6
all 742
imp 743 6
imp 744 6
all 745
imp 746 6
= 10 59
imp 748 298
= 156 0
imp 750 6
all 751
imp 752 6
= 40 123
imp 754 6
all 755
imp 756 6
* 0 10
+ 758 2
= 759 123
imp 760 6
imp 757 761
imp 762 6
imp 763 6
all 764
imp 765 6
imp 753 766
imp 767 6
imp 749 768
imp 769 6
= 682 680
imp 771 6
all 772
imp 773 6
imp 774 299
+ 680 2
= 776 680
imp 777 6
all 778
imp 779 6
+ 79 10
= 781 79
= 20 21
imp 783 6
all 784
imp 785 6
imp 786 119
all 787
all 788
* 260 38
s 790
= 125 791
imp 792 6
all 793
imp 794 6
* 2 791
+ 796 123
= 18 797
imp 798 6
all 799
imp 800 6
imp 801 6
imp 795 802
imp 803 6
imp 804 6
imp 789 805
imp 806 6
imp 807 6
imp 78 808
imp 809 6
imp 810 6
all 811
imp 812 6
imp 813 6
all 814
imp 815 6
= 3 791
imp 817 6
all 818
imp 819 6
+ 796 0
= 18 821
imp 822 6
all 823
imp 824 6
imp 825 6
imp 820 826
imp 827 6
imp 828 6
imp 789 829
imp 830 6
imp 831 6
imp 78 832
imp 833 6
imp 834 6
all 835
imp 836 6
imp 837 6
all 838
imp 839 6
* 58 123
= 841 18
imp 842 6
imp 447 843
imp 844 6
imp 845 6
imp 840 846
imp 847 6
imp 848 6
imp 816 849
imp 850 6
imp 851 6
imp 782 852
imp 853 6
imp 854 6
all 855
imp 856 6
imp 857 6
all 858
imp 859 6
imp 860 6
all 861
imp 862 6
imp 863 6
all 864
imp 865 6
imp 780 866
imp 867 6
imp 775 868
imp 869 6
* 681 231
s 871
= 40 872
imp 873 6
all 874
imp 875 6
* 2 872
+ 877 38
= 338 878
imp 879 6
all 880
imp 881 6
imp 882 6
imp 876 883
imp 884 6
* 18 38
* 886 2
= 123 887
imp 888 6
imp 885 889
imp 890 6
imp 891 6
imp 870 892
imp 893 6
imp 894 6
imp 770 895
imp 896 6
imp 897 6
imp 747 898
imp 899 6
imp 900 6
imp 711 901
imp 902 6
imp 903 6
all 904
imp 905 6
imp 906 6
all 907
imp 908 6
imp 909 6
all 910
imp 911 6
imp 912 6
all 913
imp 914 6
imp 915 6
all 916
imp 917 6
imp 672 918
imp 657 919
all 920
all 921
* 19 680
s 923
= 40 924
imp 925 6
all 926
imp 927 6
* 2 924
+ 929 38
= 126 930
imp 931 6
all 932
imp 933 6
imp 934 6
imp 928 935
imp 936 6
* 681 322
s 938
= 40 939
imp 940 6
all 941
imp 942 6
* 2 939
+ 944 38
= 683 945
imp 946 6
all 947
imp 948 6
imp 949 6
imp 943 950
imp 951 6
imp 952 889
imp 953 6
imp 954 6
imp 870 955
imp 956 6
imp 957 6
imp 770 958
imp 959 6
imp 960 6
imp 747 961
imp 962 6
imp 963 6
imp 711 964
imp 965 6
imp 966 6
all 967
imp 968 6
imp 969 6
all 970
imp 971 6
imp 972 6
all 973
imp 974 6
imp 975 6
all 976
imp 977 6
imp 978 6
all 979
imp 980 6
imp 937 981
imp 657 982
all 983
all 984
= 20 41
imp 986 6
all 987
imp 988 6
imp 989 119
all 990
all 991
* 269 38
s 993
= 125 994
imp 995 6
all 996
imp 997 6
* 2 994
+ 999 123
= 18 1000
imp 1001 6
all 1002
imp 1003 6
imp 1004 6
imp 998 1005
imp 1006 6
imp 1007 6
imp 992 1008
imp 1009 6
imp 1010 6
imp 78 1011
imp 1012 6
imp 1013 6
all 1014
imp 1015 6
imp 1016 6
all 1017
imp 1018 6
s 229
* 1020 38
s 1021
= 3 1022
imp 1023 6
all 1024
imp 1025 6
* 2 1022
+ 1027 0
= 18 1028
imp 1029 6
all 1030
imp 1031 6
imp 1032 6
imp 1026 1033
imp 1034 6
= 40 681
imp 1036 6
all 1037
imp 1038 6
* 124 48
s 1040
= 20 1041
imp 1042 6
all 1043
imp 1044 6
* 2 1041
+ 1046 18
= 21 1047
imp 1048 6
all 1049
imp 1050 6
imp 1051 6
imp 1045 1052
imp 1053 6
+ 270 2
= 1055 123
imp 1056 6
all 1057
imp 1058 6
imp 1059 330
+ 123 2
= 1061 269
imp 1062 6
all 1063
imp 1064 6
+ 126 10
s 48
= 1066 1067
= 20 232
imp 1069 6
all 1070
imp 1071 6
imp 1072 119
all 1073
all 1074
* 324 38
s 1076
= 125 1077
imp 1078 6
all 1079
imp 1080 6
* 2 1077
+ 1082 123
= 18 1083
imp 1084 6
all 1085
imp 1086 6
imp 1087 6
imp 1081 1088
imp 1089 6
imp 1090 6
imp 1075 1091
imp 1092 6
imp 1093 6
imp 78 1094
imp 1095 6
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
all 1100
imp 1101 6
= 3 994
imp 1103 6
all 1104
imp 1105 6
+ 999 0
= 18 1107
imp 1108 6
all 1109
imp 1110 6
imp 1111 6
imp 1106 1112
imp 1113 6
imp 1114 6
imp 992 1115
imp 1116 6
imp 1117 6
imp 78 1118
imp 1119 6
imp 1120 6
all 1121
imp 1122 6
imp 1123 6
all 1124
imp 1125 6
imp 1126 453
imp 1127 6
imp 1128 6
imp 1102 1129
imp 1130 6
imp 1131 6
imp 1068 1132
imp 1133 6
imp 1134 6
all 1135
imp 1136 6
imp 1137 6
all 1138
imp 1139 6
imp 1140 6
all 1141
imp 1142 6
imp 1143 6
all 1144
imp 1145 6
imp 1065 1146
imp 1147 6
imp 1060 1148
imp 1149 6
= 18 58
imp 1151 6
imp 1150 1152
imp 1153 6
imp 1154 6
imp 1054 1155
imp 1156 6
imp 1157 6
all 1158
imp 1159 6
imp 1160 6
all 1161
imp 1162 6
imp 1163 536
imp 1164 6
imp 1165 6
imp 202 1166
imp 1167 6
imp 1168 6
all 1169
imp 1170 6
imp 1171 6
all 1172
imp 1173 6
imp 1039 1174
all 1175
imp 1176 6
imp 1035 1177
imp 1178 6
imp 1179 6
imp 168 1180
imp 1181 6
imp 1182 6
all 1183
imp 1184 6
imp 1185 6
all 1186
imp 1187 6
= 12 1022
imp 1189 6
all 1190
imp 1191 6
+ 1027 10
= 18 1193
imp 1194 6
all 1195
imp 1196 6
imp 1197 6
imp 1192 1198
imp 1199 6
* 124 13
s 1201
= 20 1202
imp 1203 6
all 1204
imp 1205 6
* 2 1202
+ 1207 18
= 41 1208
imp 1209 6
all 1210
imp 1211 6
imp 1212 6
imp 1206 1213
imp 1214 6
imp 1215 1155
imp 1216 6
imp 1217 6
all 1218
imp 1219 6
imp 1220 6
all 1221
imp 1222 6
imp 1223 536
imp 1224 6
imp 1225 6
imp 202 1226
imp 1227 6
imp 1228 6
all 1229
imp 1230 6
imp 1231 6
all 1232
imp 1233 6
imp 1039 1234
all 1235
imp 1236 6
imp 1200 1237
imp 1238 6
imp 1239 6
imp 168 1240
imp 1241 6
imp 1242 6
all 1243
imp 1244 6
imp 1245 6
all 1246
imp 1247 6
* 11 18
+ 2 1249
= 38 1250
imp 1248 1251
imp 1188 1252
imp 1019 1253
imp 985 1254
imp 922 1255
imp 653 1256
imp 9 1257
all 1258
all 1259
all 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
all 1270
= 12 4
imp 1272 6
all 1273
imp 1274 6
* 11 13
s 1276
= 20 1277
imp 1278 6
all 1279
imp 1280 6
* 2 1277
+ 1282 18
= 41 1283
imp 1284 6
all 1285
imp 1286 6
imp 1287 6
imp 1281 1288
imp 1289 6
* 11 79
s 1291
= 40 1292
imp 1293 6
all 1294
imp 1295 6
* 2 1292
+ 1297 38
= 268 1298
imp 1299 6
all 1300
imp 1301 6
imp 1302 6
imp 1296 1303
imp 1304 6
v n22
* 124 1306
s 1307
= 20 1308
imp 1309 6
all 1310
imp 1311 6
* 2 1308
+ 1313 18
= 349 1314
imp 1315 6
all 1316
imp 1317 6
imp 1318 6
imp 1312 1319
imp 1320 6
imp 1321 508
imp 1322 6
imp 1323 6
all 1324
imp 1325 6
imp 1326 6
all 1327
imp 1328 6
imp 1329 536
imp 1330 6
imp 1331 6
imp 202 1332
imp 1333 6
imp 1334 6
all 1335
imp 1336 6
imp 1337 6
all 1338
imp 1339 6
imp 187 1340
all 1341
imp 1342 6
imp 183 1343
imp 1344 6
imp 1345 6
imp 168 1346
imp 1347 6
imp 1348 6
all 1349
imp 1350 6
imp 1351 6
all 1352
imp 1353 6
* 124 338
s 1355
= 20 1356
imp 1357 6
all 1358
imp 1359 6
* 2 1356
+ 1361 18
= 220 1362
imp 1363 6
all 1364
imp 1365 6
imp 1366 6
imp 1360 1367
imp 1368 6
imp 1369 508
imp 1370 6
imp 1371 6
all 1372
imp 1373 6
imp 1374 6
all 1375
imp 1376 6
imp 1377 536
imp 1378 6
imp 1379 6
imp 202 1380
imp 1381 6
imp 1382 6
all 1383
imp 1384 6
imp 1385 6
all 1386
imp 1387 6
imp 187 1388
all 1389
imp 1390 6
imp 573 1391
imp 1392 6
imp 1393 6
imp 168 1394
imp 1395 6
imp 1396 6
all 1397
imp 1398 6
imp 1399 6
all 1400
imp 1401 6
imp 1402 627
imp 1403 6
imp 1404 6
imp 1354 1405
imp 1406 6
imp 1407 6
imp 155 1408
imp 1409 6
imp 1410 6
all 1411
imp 1412 6
imp 1413 6
all 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
imp 1419 6
imp 60 1420
imp 1421 6
imp 1305 1422
imp 1290 1423
imp 1275 1424
all 1425
all 1426
all 1427
* 19 228
s 1429
= 40 1430
imp 1431 6
all 1432
imp 1433 6
* 2 1430
+ 1435 38
= 680 1436
imp 1437 6
all 1438
imp 1439 6
imp 1440 6
imp 1434 1441
imp 1442 6
= 682 388
imp 1444 6
all 1445
imp 1446 6
+ 393 680
= 18 1448
imp 1449 6
all 1450
imp 1451 6
imp 1452 6
imp 1447 1453
imp 1454 6
imp 1455 6
imp 385 1456
imp 1457 6
imp 1458 6
imp 78 1459
imp 1460 6
imp 1461 6
all 1462
imp 1463 6
imp 1464 6
all 1465
imp 1466 6
* 681 28
s 1468
= 40 1469
imp 1470 6
all 1471
imp 1472 6
* 2 1469
+ 1474 38
= 322 1475
imp 1476 6
all 1477
imp 1478 6
imp 1479 6
imp 1473 1480
imp 1481 6
imp 1482 889
imp 1483 6
imp 1484 6
imp 870 1485
imp 1486 6
imp 1487 6
imp 770 1488
imp 1489 6
imp 1490 6
imp 747 1491
imp 1492 6
imp 1493 6
imp 1467 1494
imp 1495 6
imp 1496 6
all 1497
imp 1498 6
imp 1499 6
all 1500
imp 1501 6
imp 1502 6
all 1503
imp 1504 6
imp 1505 6
all 1506
imp 1507 6
imp 1508 6
all 1509
imp 1510 6
imp 1443 1511
imp 417 1512
all 1513
all 1514
* 19 0
s 1516
= 40 1517
imp 1518 6
all 1519
imp 1520 6
* 2 1517
+ 1522 38
= 123 1523
imp 1524 6
all 1525
imp 1526 6
imp 1527 6
imp 1521 1528
imp 1529 6
* 681 48
s 1531
= 40 1532
imp 1533 6
all 1534
imp 1535 6
* 2 1532
+ 1537 38
= 21 1538
imp 1539 6
all 1540
imp 1541 6
imp 1542 6
imp 1536 1543
imp 1544 6
imp 1545 889
imp 1546 6
imp 1547 6
imp 870 1548
imp 1549 6
imp 1550 6
imp 770 1551
imp 1552 6
imp 1553 6
imp 747 1554
imp 1555 6
imp 1556 6
imp 1467 1557
imp 1558 6
imp 1559 6
all 1560
imp 1561 6
imp 1562 6
all 1563
imp 1564 6
imp 1565 6
all 1566
imp 1567 6
imp 1568 6
all 1569
imp 1570 6
imp 1571 6
all 1572
imp 1573 6
imp 1530 1574
imp 417 1575
all 1576
all 1577
= 20 79
imp 1579 6
all 1580
imp 1581 6
imp 1582 119
all 1583
all 1584
imp 573 6
imp 1585 1586
imp 1587 6
imp 1588 6
imp 78 1589
imp 1590 6
imp 1591 6
all 1592
imp 1593 6
imp 1594 6
all 1595
imp 1596 6
+ 10 2
= 1598 4
imp 1599 6
all 1600
imp 1601 6
* 124 38
s 1603
= 3 1604
imp 1605 6
all 1606
imp 1607 6
* 2 1604
+ 1609 0
= 18 1610
imp 1611 6
all 1612
imp 1613 6
imp 1614 6
imp 1608 1615
imp 1616 6
= 40 228
imp 1618 6
all 1619
imp 1620 6
+ 80 2
= 1622 123
imp 1623 6
all 1624
imp 1625 6
imp 1626 330
= 1061 79
imp 1628 6
all 1629
imp 1630 6
= 1066 41
= 20 683
imp 1633 6
all 1634
imp 1635 6
imp 1636 119
all 1637
all 1638
s 28
* 1640 38
s 1641
= 125 1642
imp 1643 6
all 1644
imp 1645 6
* 2 1642
+ 1647 123
= 18 1648
imp 1649 6
all 1650
imp 1651 6
imp 1652 6
imp 1646 1653
imp 1654 6
imp 1655 6
imp 1639 1656
imp 1657 6
imp 1658 6
imp 78 1659
imp 1660 6
imp 1661 6
all 1662
imp 1663 6
imp 1664 6
all 1665
imp 1666 6
imp 1667 1129
imp 1668 6
imp 1669 6
imp 1632 1670
imp 1671 6
imp 1672 6
all 1673
imp 1674 6
imp 1675 6
all 1676
imp 1677 6
imp 1678 6
all 1679
imp 1680 6
imp 1681 6
all 1682
imp 1683 6
imp 1631 1684
imp 1685 6
imp 1627 1686
imp 1687 6
imp 1688 1152
imp 1689 6
imp 1690 6
imp 1054 1691
imp 1692 6
imp 1693 6
all 1694
imp 1695 6
imp 1696 6
all 1697
imp 1698 6
imp 1699 536
imp 1700 6
imp 1701 6
imp 202 1702
imp 1703 6
imp 1704 6
all 1705
imp 1706 6
imp 1707 6
all 1708
imp 1709 6
imp 1621 1710
all 1711
imp 1712 6
imp 1617 1713
imp 1714 6
imp 1715 6
imp 168 1716
imp 1717 6
imp 1718 6
all 1719
imp 1720 6
imp 1721 6
all 1722
imp 1723 6
= 12 1604
imp 1725 6
all 1726
imp 1727 6
+ 1609 10
= 18 1729
imp 1730 6
all 1731
imp 1732 6
imp 1733 6
imp 1728 1734
imp 1735 6
imp 1215 1691
imp 1737 6
imp 1738 6
all 1739
imp 1740 6
imp 1741 6
all 1742
imp 1743 6
imp 1744 536
imp 1745 6
imp 1746 6
imp 202 1747
imp 1748 6
imp 1749 6
all 1750
imp 1751 6
imp 1752 6
all 1753
imp 1754 6
imp 1621 1755
all 1756
imp 1757 6
imp 1736 1758
imp 1759 6
imp 1760 6
imp 168 1761
imp 1762 6
imp 1763 6
all 1764
imp 1765 6
imp 1766 6
all 1767
imp 1768 6
* 18 10
+ 2 1770
= 38 1771
imp 1769 1772
imp 1724 1773
imp 1602 1774
all 1775
all 1776
all 1777
imp 1597 1778
imp 1578 1779
imp 1515 1780
imp 1428 1781
all 1782
all 1783
all 1784
all 1785
all 1786
all 1787
all 1788
all 1789
all 1790
all 1791
imp 1271 1792"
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
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
s 109
+ 197 1
v n9
= 198 199
imp 200 76
all 201
imp 202 76
s 94
+ 204 1
v n12
= 205 206
imp 207 76
all 208
imp 209 76
v n15
* 204 211
s 212
= 142 213
imp 214 76
all 215
imp 216 76
v n16
* 1 213
+ 219 17
= 218 220
imp 221 76
all 222
imp 223 76
imp 224 76
imp 217 225
imp 226 76
v n13
* 204 228
s 229
= 7 230
imp 231 76
all 232
imp 233 76
v n14
* 1 230
+ 236 5
= 235 237
imp 238 76
all 239
imp 240 76
imp 241 76
imp 234 242
imp 243 76
= 52 0
s 189
+ 246 1
* 189 5
s 248
= 247 249
imp 250 76
all 251
imp 252 76
* 1 249
+ 254 189
= 17 255
imp 256 76
all 257
imp 258 76
imp 259 76
imp 253 260
imp 261 76
v n10
s 263
= 142 264
imp 265 76
all 266
imp 267 76
* 141 94
s 269
= 7 270
imp 271 76
all 272
imp 273 76
* 1 270
+ 275 5
= 109 276
imp 277 76
all 278
imp 279 76
imp 280 76
imp 274 281
imp 282 76
* 141 5
s 284
+ 285 1
s 141
* 287 94
s 288
= 286 289
imp 290 76
all 291
imp 292 76
* 1 289
+ 294 284
= 109 295
imp 296 76
all 297
imp 298 76
imp 299 76
imp 293 300
imp 301 76
imp 283 302
imp 268 303
all 304
all 305
v n5
s 307
+ 308 1
v n8
s 310
s 311
* 312 5
s 313
= 309 314
imp 315 76
all 316
imp 317 76
* 1 314
+ 319 307
= 17 320
imp 321 76
all 322
imp 323 76
imp 324 76
imp 318 325
imp 326 76
imp 327 76
imp 306 328
imp 329 76
imp 330 76
imp 262 331
imp 332 76
imp 333 76
all 334
imp 335 76
imp 336 76
all 337
imp 338 76
= 190 249
imp 340 76
all 341
imp 342 76
+ 254 0
= 17 344
imp 345 76
all 346
imp 347 76
imp 348 76
imp 343 349
imp 350 76
* 311 5
s 352
= 198 353
imp 354 76
all 355
imp 356 76
* 1 353
+ 358 109
= 17 359
imp 360 76
all 361
imp 362 76
imp 363 76
imp 357 364
imp 365 76
= 7 199
imp 367 76
all 368
imp 369 76
* 204 109
s 371
= 142 372
imp 373 76
all 374
imp 375 76
* 1 372
+ 377 17
= 307 378
imp 379 76
all 380
imp 381 76
imp 382 76
imp 376 383
imp 384 76
v n25
* 308 386
s 387
= 142 388
imp 389 76
all 390
imp 391 76
v n26
* 1 388
+ 394 17
= 393 395
imp 396 76
all 397
imp 398 76
imp 399 76
imp 392 400
imp 401 76
v n21
= 142 403
imp 404 76
all 405
imp 406 76
imp 407 303
all 408
all 409
v n6
s 411
+ 412 1
v n19
s 414
* 415 5
s 416
= 413 417
imp 418 76
all 419
imp 420 76
* 1 417
+ 422 411
= 17 423
imp 424 76
all 425
imp 426 76
imp 427 76
imp 421 428
imp 429 76
imp 430 76
imp 410 431
imp 432 76
imp 433 76
imp 262 434
imp 435 76
imp 436 76
all 437
imp 438 76
imp 439 76
all 440
imp 441 76
s 228
= 142 443
imp 444 76
all 445
imp 446 76
imp 447 303
all 448
all 449
v n11
s 451
s 452
* 453 5
s 454
= 309 455
imp 456 76
all 457
imp 458 76
* 1 455
+ 460 307
= 17 461
imp 462 76
all 463
imp 464 76
imp 465 76
imp 459 466
imp 467 76
imp 468 76
imp 450 469
imp 470 76
imp 471 76
imp 262 472
imp 473 76
imp 474 76
all 475
imp 476 76
imp 477 76
all 478
imp 479 76
= 17 0
= 5 0
imp 481 482
= 190 94
imp 484 76
all 485
imp 486 76
= 7 109
imp 488 76
all 489
imp 490 76
* 94 17
+ 492 1
= 493 109
imp 494 76
imp 491 495
imp 496 76
imp 497 76
all 498
imp 499 76
imp 487 500
imp 501 76
imp 483 502
imp 503 76
v n17
s 505
s 506
+ 507 1
= 508 199
imp 509 76
all 510
imp 511 76
imp 512 164
+ 199 1
= 514 506
imp 515 76
all 516
imp 517 76
+ 206 94
v n20
s 520
= 519 521
s 386
= 142 523
imp 524 76
all 525
imp 526 76
imp 527 303
all 528
all 529
v n23
s 531
s 532
* 533 5
s 534
= 309 535
imp 536 76
all 537
imp 538 76
* 1 535
+ 540 307
= 17 541
imp 542 76
all 543
imp 544 76
imp 545 76
imp 539 546
imp 547 76
imp 548 76
imp 530 549
imp 550 76
imp 551 76
imp 262 552
imp 553 76
imp 554 76
all 555
imp 556 76
imp 557 76
all 558
imp 559 76
= 142 505
imp 561 76
all 562
imp 563 76
imp 564 303
all 565
all 566
s 211
* 568 5
s 569
= 198 570
imp 571 76
all 572
imp 573 76
* 1 570
+ 575 109
= 17 576
imp 577 76
all 578
imp 579 76
imp 580 76
imp 574 581
imp 582 76
imp 583 76
imp 567 584
imp 585 76
imp 586 76
imp 262 587
imp 588 76
imp 589 76
all 590
imp 591 76
imp 592 76
all 593
imp 594 76
= 142 310
imp 596 76
all 597
imp 598 76
imp 599 303
all 600
all 601
* 412 5
s 603
= 205 604
imp 605 76
all 606
imp 607 76
* 1 604
+ 609 94
= 17 610
imp 611 76
all 612
imp 613 76
imp 614 76
imp 608 615
imp 616 76
imp 617 76
imp 602 618
imp 619 76
imp 620 76
imp 262 621
imp 622 76
imp 623 76
all 624
imp 625 76
imp 626 76
all 627
imp 628 76
* 52 109
= 630 17
imp 631 76
imp 629 632
imp 633 76
imp 634 76
imp 595 635
imp 636 76
imp 637 76
imp 560 638
imp 639 76
imp 640 76
imp 522 641
imp 642 76
imp 643 76
all 644
imp 645 76
imp 646 76
all 647
imp 648 76
imp 649 76
all 650
imp 651 76
imp 652 76
all 653
imp 654 76
imp 518 655
imp 656 76
imp 513 657
imp 658 76
= 109 52
imp 660 76
imp 659 661
imp 662 76
imp 663 76
imp 504 664
imp 665 76
imp 666 76
imp 480 667
imp 668 76
imp 669 76
imp 442 670
imp 671 76
imp 672 76
all 673
imp 674 76
imp 675 76
all 676
imp 677 76
imp 678 76
all 679
imp 680 76
imp 681 76
all 682
imp 683 76
= 17 57
imp 685 76
imp 684 686
imp 687 76
imp 688 76
imp 402 689
imp 690 76
imp 691 76
all 692
imp 693 76
imp 694 76
all 695
imp 696 76
s 18
+ 698 1
s 204
* 700 109
s 701
= 699 702
imp 703 76
all 704
imp 705 76
* 1 702
+ 707 18
= 307 708
imp 709 76
all 710
imp 711 76
imp 712 76
imp 706 713
imp 714 76
imp 715 76
imp 697 716
imp 717 76
imp 718 76
imp 385 719
imp 720 76
imp 721 76
all 722
imp 723 76
imp 724 76
all 725
imp 726 76
imp 370 727
all 728
imp 729 76
imp 366 730
imp 731 76
imp 732 76
imp 351 733
imp 734 76
imp 735 76
all 736
imp 737 76
imp 738 76
all 739
imp 740 76
= 205 353
imp 742 76
all 743
imp 744 76
+ 358 94
= 17 746
imp 747 76
all 748
imp 749 76
imp 750 76
imp 745 751
imp 752 76
* 308 531
s 754
= 142 755
imp 756 76
all 757
imp 758 76
v n24
* 1 755
+ 761 17
= 760 762
imp 763 76
all 764
imp 765 76
imp 766 76
imp 759 767
imp 768 76
imp 769 689
imp 770 76
imp 771 76
all 772
imp 773 76
imp 774 76
all 775
imp 776 76
imp 777 716
imp 778 76
imp 779 76
imp 385 780
imp 781 76
imp 782 76
all 783
imp 784 76
imp 785 76
all 786
imp 787 76
imp 370 788
all 789
imp 790 76
imp 753 791
imp 792 76
imp 793 76
imp 351 794
imp 795 76
imp 796 76
all 797
imp 798 76
imp 799 76
all 800
imp 801 76
+ 109 5
+ 94 25
= 803 804
imp 805 76
imp 802 806
imp 807 76
imp 808 76
imp 741 809
imp 810 76
imp 811 76
imp 339 812
imp 813 76
imp 814 76
all 815
imp 816 76
imp 817 76
all 818
imp 819 76
imp 820 76
all 821
imp 822 76
imp 823 76
imp 245 824
imp 825 76
imp 244 826
imp 227 827
imp 210 828
all 829
all 830
all 831
= 142 451
imp 833 76
all 834
imp 835 76
* 141 199
s 837
= 7 838
imp 839 76
all 840
imp 841 76
* 1 838
+ 843 5
= 263 844
imp 845 76
all 846
imp 847 76
imp 848 76
imp 842 849
imp 850 76
= 142 520
imp 852 76
all 853
imp 854 76
imp 855 303
all 856
all 857
v n7
s 859
+ 860 1
v n18
s 862
* 863 5
s 864
= 861 865
imp 866 76
all 867
imp 868 76
* 1 865
+ 870 859
= 17 871
imp 872 76
all 873
imp 874 76
imp 875 76
imp 869 876
imp 877 76
imp 878 76
imp 858 879
imp 880 76
imp 881 76
imp 262 882
imp 883 76
imp 884 76
all 885
imp 886 76
imp 887 76
all 888
imp 889 76
= 142 452
imp 891 76
all 892
imp 893 76
imp 894 303
all 895
all 896
s 199
s 898
* 899 5
s 900
= 413 901
imp 902 76
all 903
imp 904 76
* 1 901
+ 906 411
= 17 907
imp 908 76
all 909
imp 910 76
imp 911 76
imp 905 912
imp 913 76
imp 914 76
imp 897 915
imp 916 76
imp 917 76
imp 262 918
imp 919 76
imp 920 76
all 921
imp 922 76
imp 923 76
all 924
imp 925 76
= 94 0
imp 927 481
= 190 109
imp 929 76
all 930
imp 931 76
= 7 307
imp 933 76
all 934
imp 935 76
* 109 94
+ 937 1
= 938 307
imp 939 76
imp 936 940
imp 941 76
imp 942 76
all 943
imp 944 76
imp 932 945
imp 946 76
imp 928 947
imp 948 76
= 861 859
imp 950 76
all 951
imp 952 76
imp 953 482
+ 859 1
= 955 859
imp 956 76
all 957
imp 958 76
+ 263 94
= 960 263
= 142 211
imp 962 76
all 963
imp 964 76
imp 965 303
all 966
all 967
* 443 5
s 969
= 309 970
imp 971 76
all 972
imp 973 76
* 1 970
+ 975 307
= 17 976
imp 977 76
all 978
imp 979 76
imp 980 76
imp 974 981
imp 982 76
imp 983 76
imp 968 984
imp 985 76
imp 986 76
imp 262 987
imp 988 76
imp 989 76
all 990
imp 991 76
imp 992 76
all 993
imp 994 76
= 198 970
imp 996 76
all 997
imp 998 76
+ 975 109
= 17 1000
imp 1001 76
all 1002
imp 1003 76
imp 1004 76
imp 999 1005
imp 1006 76
imp 1007 76
imp 968 1008
imp 1009 76
imp 1010 76
imp 262 1011
imp 1012 76
imp 1013 76
all 1014
imp 1015 76
imp 1016 76
all 1017
imp 1018 76
* 52 307
= 1020 17
imp 1021 76
imp 629 1022
imp 1023 76
imp 1024 76
imp 1019 1025
imp 1026 76
imp 1027 76
imp 995 1028
imp 1029 76
imp 1030 76
imp 961 1031
imp 1032 76
imp 1033 76
all 1034
imp 1035 76
imp 1036 76
all 1037
imp 1038 76
imp 1039 76
all 1040
imp 1041 76
imp 1042 76
all 1043
imp 1044 76
imp 959 1045
imp 1046 76
imp 954 1047
imp 1048 76
* 860 414
s 1050
= 7 1051
imp 1052 76
all 1053
imp 1054 76
* 1 1051
+ 1056 5
= 520 1057
imp 1058 76
all 1059
imp 1060 76
imp 1061 76
imp 1055 1062
imp 1063 76
* 62 1
= 307 1065
imp 1066 76
imp 1064 1067
imp 1068 76
imp 1069 76
imp 1049 1070
imp 1071 76
imp 1072 76
imp 949 1073
imp 1074 76
imp 1075 76
imp 926 1076
imp 1077 76
imp 1078 76
imp 890 1079
imp 1080 76
imp 1081 76
all 1082
imp 1083 76
imp 1084 76
all 1085
imp 1086 76
imp 1087 76
all 1088
imp 1089 76
imp 1090 76
all 1091
imp 1092 76
imp 1093 76
all 1094
imp 1095 76
imp 851 1096
imp 836 1097
all 1098
all 1099
* 141 859
s 1101
= 7 1102
imp 1103 76
all 1104
imp 1105 76
* 1 1102
+ 1107 5
= 310 1108
imp 1109 76
all 1110
imp 1111 76
imp 1112 76
imp 1106 1113
imp 1114 76
* 860 505
s 1116
= 7 1117
imp 1118 76
all 1119
imp 1120 76
* 1 1117
+ 1122 5
= 862 1123
imp 1124 76
all 1125
imp 1126 76
imp 1127 76
imp 1121 1128
imp 1129 76
imp 1130 1067
imp 1131 76
imp 1132 76
imp 1049 1133
imp 1134 76
imp 1135 76
imp 949 1136
imp 1137 76
imp 1138 76
imp 926 1139
imp 1140 76
imp 1141 76
imp 890 1142
imp 1143 76
imp 1144 76
all 1145
imp 1146 76
imp 1147 76
all 1148
imp 1149 76
imp 1150 76
all 1151
imp 1152 76
imp 1153 76
all 1154
imp 1155 76
imp 1156 76
all 1157
imp 1158 76
imp 1115 1159
imp 836 1160
all 1161
all 1162
= 142 228
imp 1164 76
all 1165
imp 1166 76
imp 1167 303
all 1168
all 1169
* 452 5
s 1171
= 309 1172
imp 1173 76
all 1174
imp 1175 76
* 1 1172
+ 1177 307
= 17 1178
imp 1179 76
all 1180
imp 1181 76
imp 1182 76
imp 1176 1183
imp 1184 76
imp 1185 76
imp 1170 1186
imp 1187 76
imp 1188 76
imp 262 1189
imp 1190 76
imp 1191 76
all 1192
imp 1193 76
imp 1194 76
all 1195
imp 1196 76
s 412
* 1198 5
s 1199
= 198 1200
imp 1201 76
all 1202
imp 1203 76
* 1 1200
+ 1205 109
= 17 1206
imp 1207 76
all 1208
imp 1209 76
imp 1210 76
imp 1204 1211
imp 1212 76
= 7 860
imp 1214 76
all 1215
imp 1216 76
* 308 235
s 1218
= 142 1219
imp 1220 76
all 1221
imp 1222 76
* 1 1219
+ 1224 17
= 211 1225
imp 1226 76
all 1227
imp 1228 76
imp 1229 76
imp 1223 1230
imp 1231 76
+ 453 1
= 1233 307
imp 1234 76
all 1235
imp 1236 76
imp 1237 164
+ 307 1
= 1239 452
imp 1240 76
all 1241
imp 1242 76
+ 310 94
s 235
= 1244 1245
= 142 415
imp 1247 76
all 1248
imp 1249 76
imp 1250 303
all 1251
all 1252
* 507 5
s 1254
= 309 1255
imp 1256 76
all 1257
imp 1258 76
* 1 1255
+ 1260 307
= 17 1261
imp 1262 76
all 1263
imp 1264 76
imp 1265 76
imp 1259 1266
imp 1267 76
imp 1268 76
imp 1253 1269
imp 1270 76
imp 1271 76
imp 262 1272
imp 1273 76
imp 1274 76
all 1275
imp 1276 76
imp 1277 76
all 1278
imp 1279 76
= 198 1172
imp 1281 76
all 1282
imp 1283 76
+ 1177 109
= 17 1285
imp 1286 76
all 1287
imp 1288 76
imp 1289 76
imp 1284 1290
imp 1291 76
imp 1292 76
imp 1170 1293
imp 1294 76
imp 1295 76
imp 262 1296
imp 1297 76
imp 1298 76
all 1299
imp 1300 76
imp 1301 76
all 1302
imp 1303 76
imp 1304 635
imp 1305 76
imp 1306 76
imp 1280 1307
imp 1308 76
imp 1309 76
imp 1246 1310
imp 1311 76
imp 1312 76
all 1313
imp 1314 76
imp 1315 76
all 1316
imp 1317 76
imp 1318 76
all 1319
imp 1320 76
imp 1321 76
all 1322
imp 1323 76
imp 1243 1324
imp 1325 76
imp 1238 1326
imp 1327 76
= 17 52
imp 1329 76
imp 1328 1330
imp 1331 76
imp 1332 76
imp 1232 1333
imp 1334 76
imp 1335 76
all 1336
imp 1337 76
imp 1338 76
all 1339
imp 1340 76
imp 1341 716
imp 1342 76
imp 1343 76
imp 385 1344
imp 1345 76
imp 1346 76
all 1347
imp 1348 76
imp 1349 76
all 1350
imp 1351 76
imp 1217 1352
all 1353
imp 1354 76
imp 1213 1355
imp 1356 76
imp 1357 76
imp 351 1358
imp 1359 76
imp 1360 76
all 1361
imp 1362 76
imp 1363 76
all 1364
imp 1365 76
= 205 1200
imp 1367 76
all 1368
imp 1369 76
+ 1205 94
= 17 1371
imp 1372 76
all 1373
imp 1374 76
imp 1375 76
imp 1370 1376
imp 1377 76
* 308 206
s 1379
= 142 1380
imp 1381 76
all 1382
imp 1383 76
* 1 1380
+ 1385 17
= 228 1386
imp 1387 76
all 1388
imp 1389 76
imp 1390 76
imp 1384 1391
imp 1392 76
imp 1393 1333
imp 1394 76
imp 1395 76
all 1396
imp 1397 76
imp 1398 76
all 1399
imp 1400 76
imp 1401 716
imp 1402 76
imp 1403 76
imp 385 1404
imp 1405 76
imp 1406 76
all 1407
imp 1408 76
imp 1409 76
all 1410
imp 1411 76
imp 1217 1412
all 1413
imp 1414 76
imp 1378 1415
imp 1416 76
imp 1417 76
imp 351 1418
imp 1419 76
imp 1420 76
all 1421
imp 1422 76
imp 1423 76
all 1424
imp 1425 76
* 204 17
+ 1 1427
= 5 1428
imp 1426 1429
imp 1366 1430
imp 1197 1431
imp 1163 1432
imp 1100 1433
imp 832 1434
imp 203 1435
all 1436
all 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
imp 1449 1449
= 7 17
imp 1451 76
all 1452
imp 1453 76
imp 173 1454
all 1455
all 1456
= 198 308
imp 1458 76
all 1459
imp 1460 76
* 197 5
+ 1462 94
= 1463 307
* 197 1
+ 1465 17
= 1466 307
imp 1467 177
imp 1464 1468
imp 1461 1469
all 1470
all 1471
all 1472
all 1473
all 1474
all 1475
= 142 204
imp 1477 76
all 1478
imp 1479 76
* 204 1
+ 1481 17
= 1482 109
imp 1483 76
all 1484
imp 1485 76
imp 1486 76
imp 1480 1487
imp 1488 76
= 7 204
imp 1490 76
all 1491
imp 1492 76
+ 1481 5
= 1494 109
imp 1495 76
all 1496
imp 1497 76
imp 1498 76
imp 1493 1499
imp 1500 76
imp 1501 86
imp 1489 1502
all 1503
all 1504
all 1505
all 1506
* 270 1
+ 1508 5
= 1509 109
imp 1510 76
all 1511
imp 1512 76
imp 1513 76
imp 274 1514
imp 1515 76
imp 283 1516
all 1517
all 1518
all 1519
all 1520
= 7 372
imp 1522 76
all 1523
imp 1524 76
+ 377 5
= 307 1526
imp 1527 76
all 1528
imp 1529 76
imp 1530 76
imp 1525 1531
imp 1532 76
imp 1533 86
imp 385 1534
all 1535
all 1536
all 1537
all 1538
all 1539
= 205 249
imp 1541 76
all 1542
imp 1543 76
+ 254 94
= 17 1545
imp 1546 76
all 1547
imp 1548 76
imp 1549 76
imp 1544 1550
imp 1551 76
= 7 0
imp 1553 76
all 1554
imp 1555 76
* 308 263
s 1557
= 142 1558
imp 1559 76
all 1560
imp 1561 76
* 1 1558
+ 1563 17
= 451 1564
imp 1565 76
all 1566
imp 1567 76
imp 1568 76
imp 1562 1569
imp 1570 76
+ 898 1
= 1572 307
imp 1573 76
all 1574
imp 1575 76
imp 1576 164
= 1239 199
imp 1578 76
all 1579
imp 1580 76
= 1244 206
= 309 570
imp 1583 76
all 1584
imp 1585 76
+ 575 307
= 17 1587
imp 1588 76
all 1589
imp 1590 76
imp 1591 76
imp 1586 1592
imp 1593 76
imp 1594 76
imp 567 1595
imp 1596 76
imp 1597 76
imp 262 1598
imp 1599 76
imp 1600 76
all 1601
imp 1602 76
imp 1603 76
all 1604
imp 1605 76
imp 1606 1307
imp 1607 76
imp 1608 76
imp 1582 1609
imp 1610 76
imp 1611 76
all 1612
imp 1613 76
imp 1614 76
all 1615
imp 1616 76
imp 1617 76
all 1618
imp 1619 76
imp 1620 76
all 1621
imp 1622 76
imp 1581 1623
imp 1624 76
imp 1577 1625
imp 1626 76
imp 1627 1330
imp 1628 76
imp 1629 76
imp 1571 1630
imp 1631 76
imp 1632 76
all 1633
imp 1634 76
imp 1635 76
all 1636
imp 1637 76
imp 1638 716
imp 1639 76
imp 1640 76
imp 385 1641
imp 1642 76
imp 1643 76
all 1644
imp 1645 76
imp 1646 76
all 1647
imp 1648 76
imp 1556 1649
all 1650
imp 1651 76
imp 1552 1652
imp 1653 76
imp 1654 76
imp 351 1655
imp 1656 76
imp 1657 76
all 1658
imp 1659 76
imp 1660 76
all 1661
imp 1662 76
imp 1663 164
all 1664
all 1665
all 1666
all 1667
imp 481 76
* 17 94
+ 1 1670
= 5 1671
hyp
= 94 166
imp 1674 76
all 1675
spec 195 17 1673
= 0 17
imp 1678 76
= 2 94
imp 1680 76
all 1681
imp 1682 76
= 0 1
imp 1684 76
imp 1685 194
imp 84 1686
spec 183 0 1673
spec 1687 17 1688
spec 84 17 1673
mp 1683 1689 1690
refl 0
law 1692
subst 164 0 17 1673 1693
mp 481 1673 1694
intro 1695
mp 1679 1691 1696
mp 487 1677 1697
* 94 109
+ 5 1699
= 17 1700
* 1 307
+ 17 1702
= 94 1703
= 1 109
refl 94
law 1706
subst 1705 94 166 1673 1707
* 700 5
s 1709
= 198 1710
imp 1711 76
all 1712
imp 1713 76
* 1 1710
+ 1715 109
= 17 1716
imp 1717 76
all 1718
imp 1719 76
imp 1720 76
imp 1714 1721
imp 1722 76
= 7 197
imp 1724 76
all 1725
imp 1726 76
* 308 228
s 1728
= 142 1729
imp 1730 76
all 1731
imp 1732 76
* 1 1729
+ 1734 17
= 235 1735
imp 1736 76
all 1737
imp 1738 76
imp 1739 76
imp 1733 1740
imp 1741 76
+ 312 1
= 1743 307
imp 1744 76
all 1745
imp 1746 76
imp 1747 164
= 1239 311
imp 1749 76
all 1750
imp 1751 76
= 1244 452
s 218
= 142 1754
imp 1755 76
all 1756
imp 1757 76
imp 1758 303
all 1759
all 1760
s 1245
* 1762 5
s 1763
= 309 1764
imp 1765 76
all 1766
imp 1767 76
* 1 1764
+ 1769 307
= 17 1770
imp 1771 76
all 1772
imp 1773 76
imp 1774 76
imp 1768 1775
imp 1776 76
imp 1777 76
imp 1761 1778
imp 1779 76
imp 1780 76
imp 262 1781
imp 1782 76
imp 1783 76
all 1784
imp 1785 76
imp 1786 76
all 1787
imp 1788 76
imp 1789 1307
imp 1790 76
imp 1791 76
imp 1753 1792
imp 1793 76
imp 1794 76
all 1795
imp 1796 76
imp 1797 76
all 1798
imp 1799 76
imp 1800 76
all 1801
imp 1802 76
imp 1803 76
all 1804
imp 1805 76
imp 1752 1806
imp 1807 76
imp 1748 1808
imp 1809 76
imp 1810 1330
imp 1811 76
imp 1812 76
imp 1742 1813
imp 1814 76
imp 1815 76
all 1816
imp 1817 76
imp 1818 76
all 1819
imp 1820 76
imp 1821 716
imp 1822 76
imp 1823 76
imp 385 1824
imp 1825 76
imp 1826 76
all 1827
imp 1828 76
imp 1829 76
all 1830
imp 1831 76
imp 1727 1832
all 1833
imp 1834 76
imp 1723 1835
imp 1836 76
imp 1837 76
imp 351 1838
imp 1839 76
imp 1840 76
all 1841
imp 1842 76
imp 1843 76
all 1844
imp 1845 76
= 309 1710
imp 1847 76
all 1848
imp 1849 76
+ 1715 307
= 17 1851
imp 1852 76
all 1853
imp 1854 76
imp 1855 76
imp 1850 1856
imp 1857 76
* 308 211
s 1859
= 142 1860
imp 1861 76
all 1862
imp 1863 76
* 1 1860
+ 1865 17
= 218 1866
imp 1867 76
all 1868
imp 1869 76
imp 1870 76
imp 1864 1871
imp 1872 76
imp 1873 1813
imp 1874 76
imp 1875 76
all 1876
imp 1877 76
imp 1878 76
all 1879
imp 1880 76
imp 1881 716
imp 1882 76
imp 1883 76
imp 385 1884
imp 1885 76
imp 1886 76
all 1887
imp 1888 76
imp 1889 76
all 1890
imp 1891 76
imp 1727 1892
all 1893
imp 1894 76
imp 1858 1895
imp 1896 76
imp 1897 76
imp 351 1898
imp 1899 76
imp 1900 76
all 1901
imp 1902 76
imp 1903 76
all 1904
imp 1905 76
= 142 235
imp 1907 76
all 1908
imp 1909 76
imp 1910 303
all 1911
all 1912
s 206
* 1914 5
s 1915
= 861 1916
imp 1917 76
all 1918
imp 1919 76
* 1 1916
+ 1921 859
= 17 1922
imp 1923 76
all 1924
imp 1925 76
imp 1926 76
imp 1920 1927
imp 1928 76
imp 1929 76
imp 1913 1930
imp 1931 76
imp 1932 76
imp 262 1933
imp 1934 76
imp 1935 76
all 1936
imp 1937 76
imp 1938 76
all 1939
imp 1940 76
= 142 206
imp 1942 76
all 1943
imp 1944 76
* 141 310
s 1946
= 7 1947
imp 1948 76
all 1949
imp 1950 76
* 1 1947
+ 1952 5
= 199 1953
imp 1954 76
all 1955
imp 1956 76
imp 1957 76
imp 1951 1958
imp 1959 76
= 861 417
imp 1961 76
all 1962
imp 1963 76
+ 422 859
= 17 1965
imp 1966 76
all 1967
imp 1968 76
imp 1969 76
imp 1964 1970
imp 1971 76
imp 1972 76
imp 410 1973
imp 1974 76
imp 1975 76
imp 262 1976
imp 1977 76
imp 1978 76
all 1979
imp 1980 76
imp 1981 76
all 1982
imp 1983 76
* 860 862
s 1985
= 7 1986
imp 1987 76
all 1988
imp 1989 76
* 1 1986
+ 1991 5
= 414 1992
imp 1993 76
all 1994
imp 1995 76
imp 1996 76
imp 1990 1997
imp 1998 76
imp 1999 1067
imp 2000 76
imp 2001 76
imp 1049 2002
imp 2003 76
imp 2004 76
imp 949 2005
imp 2006 76
imp 2007 76
imp 926 2008
imp 2009 76
imp 2010 76
imp 1984 2011
imp 2012 76
imp 2013 76
all 2014
imp 2015 76
imp 2016 76
all 2017
imp 2018 76
imp 2019 76
all 2020
imp 2021 76
imp 2022 76
all 2023
imp 2024 76
imp 2025 76
all 2026
imp 2027 76
imp 1960 2028
imp 1945 2029
all 2030
all 2031
* 141 263
s 2033
= 7 2034
imp 2035 76
all 2036
imp 2037 76
* 1 2034
+ 2039 5
= 451 2040
imp 2041 76
all 2042
imp 2043 76
imp 2044 76
imp 2038 2045
imp 2046 76
* 860 520
s 2048
= 7 2049
imp 2050 76
all 2051
imp 2052 76
* 1 2049
+ 2054 5
= 403 2055
imp 2056 76
all 2057
imp 2058 76
imp 2059 76
imp 2053 2060
imp 2061 76
imp 2062 1067
imp 2063 76
imp 2064 76
imp 1049 2065
imp 2066 76
imp 2067 76
imp 949 2068
imp 2069 76
imp 2070 76
imp 926 2071
imp 2072 76
imp 2073 76
imp 1984 2074
imp 2075 76
imp 2076 76
all 2077
imp 2078 76
imp 2079 76
all 2080
imp 2081 76
imp 2082 76
all 2083
imp 2084 76
imp 2085 76
all 2086
imp 2087 76
imp 2088 76
all 2089
imp 2090 76
imp 2047 2091
imp 1945 2092
all 2093
all 2094
= 205 228
imp 2096 76
all 2097
imp 2098 76
* 204 218
s 2100
= 142 2101
imp 2102 76
all 2103
imp 2104 76
* 1 2101
+ 2106 17
= 505 2107
imp 2108 76
all 2109
imp 2110 76
imp 2111 76
imp 2105 2112
imp 2113 76
* 204 235
s 2115
= 7 2116
imp 2117 76
all 2118
imp 2119 76
* 1 2116
+ 2121 5
= 211 2122
imp 2123 76
all 2124
imp 2125 76
imp 2126 76
imp 2120 2127
imp 2128 76
* 308 393
s 2130
= 142 2131
imp 2132 76
all 2133
imp 2134 76
v n27
* 1 2131
+ 2137 17
= 2136 2138
imp 2139 76
all 2140
imp 2141 76
imp 2142 76
imp 2135 2143
imp 2144 76
imp 2145 689
imp 2146 76
imp 2147 76
all 2148
imp 2149 76
imp 2150 76
all 2151
imp 2152 76
imp 2153 716
imp 2154 76
imp 2155 76
imp 385 2156
imp 2157 76
imp 2158 76
all 2159
imp 2160 76
imp 2161 76
all 2162
imp 2163 76
imp 370 2164
all 2165
imp 2166 76
imp 366 2167
imp 2168 76
imp 2169 76
imp 351 2170
imp 2171 76
imp 2172 76
all 2173
imp 2174 76
imp 2175 76
all 2176
imp 2177 76
* 308 760
s 2179
= 142 2180
imp 2181 76
all 2182
imp 2183 76
* 1 2180
+ 2185 17
= 386 2186
imp 2187 76
all 2188
imp 2189 76
imp 2190 76
imp 2184 2191
imp 2192 76
imp 2193 689
imp 2194 76
imp 2195 76
all 2196
imp 2197 76
imp 2198 76
all 2199
imp 2200 76
imp 2201 716
imp 2202 76
imp 2203 76
imp 385 2204
imp 2205 76
imp 2206 76
all 2207
imp 2208 76
imp 2209 76
all 2210
imp 2211 76
imp 370 2212
all 2213
imp 2214 76
imp 753 2215
imp 2216 76
imp 2217 76
imp 351 2218
imp 2219 76
imp 2220 76
all 2221
imp 2222 76
imp 2223 76
all 2224
imp 2225 76
imp 2226 806
imp 2227 76
imp 2228 76
imp 2178 2229
imp 2230 76
imp 2231 76
imp 339 2232
imp 2233 76
imp 2234 76
all 2235
imp 2236 76
imp 2237 76
all 2238
imp 2239 76
imp 2240 76
all 2241
imp 2242 76
imp 2243 76
imp 245 2244
imp 2245 76
imp 2129 2246
imp 2114 2247
imp 2099 2248
all 2249
all 2250
all 2251
= 7 263
imp 2253 76
all 2254
imp 2255 76
= 205 235
imp 2257 76
all 2258
imp 2259 76
* 204 505
s 2261
= 142 2262
imp 2263 76
all 2264
imp 2265 76
* 1 2262
+ 2267 17
= 862 2268
imp 2269 76
all 2270
imp 2271 76
imp 2272 76
imp 2266 2273
imp 2274 76
= 7 213
imp 2276 76
all 2277
imp 2278 76
+ 219 5
= 218 2280
imp 2281 76
all 2282
imp 2283 76
imp 2284 76
imp 2279 2285
imp 2286 76
* 308 2136
s 2288
= 142 2289
imp 2290 76
all 2291
imp 2292 76
v n28
* 1 2289
+ 2295 17
= 2294 2296
imp 2297 76
all 2298
imp 2299 76
imp 2300 76
imp 2293 2301
imp 2302 76
imp 2303 689
imp 2304 76
imp 2305 76
all 2306
imp 2307 76
imp 2308 76
all 2309
imp 2310 76
imp 2311 716
imp 2312 76
imp 2313 76
imp 385 2314
imp 2315 76
imp 2316 76
all 2317
imp 2318 76
imp 2319 76
all 2320
imp 2321 76
imp 370 2322
all 2323
imp 2324 76
imp 366 2325
imp 2326 76
imp 2327 76
imp 351 2328
imp 2329 76
imp 2330 76
all 2331
imp 2332 76
imp 2333 76
all 2334
imp 2335 76
imp 753 730
imp 2337 76
imp 2338 76
imp 351 2339
imp 2340 76
imp 2341 76
all 2342
imp 2343 76
imp 2344 76
all 2345
imp 2346 76
imp 2347 806
imp 2348 76
imp 2349 76
imp 2336 2350
imp 2351 76
imp 2352 76
imp 339 2353
imp 2354 76
imp 2355 76
all 2356
imp 2357 76
imp 2358 76
all 2359
imp 2360 76
imp 2361 76
all 2362
imp 2363 76
imp 2364 76
imp 245 2365
imp 2366 76
imp 2287 2367
imp 2275 2368
imp 2260 2369
all 2370
all 2371
all 2372
* 141 451
s 2374
= 7 2375
imp 2376 76
all 2377
imp 2378 76
* 1 2375
+ 2380 5
= 206 2381
imp 2382 76
all 2383
imp 2384 76
imp 2385 76
imp 2379 2386
imp 2387 76
v n22
= 142 2389
imp 2390 76
all 2391
imp 2392 76
imp 2393 303
all 2394
all 2395
* 521 5
s 2397
= 861 2398
imp 2399 76
all 2400
imp 2401 76
* 1 2398
+ 2403 859
= 17 2404
imp 2405 76
all 2406
imp 2407 76
imp 2408 76
imp 2402 2409
imp 2410 76
imp 2411 76
imp 2396 2412
imp 2413 76
imp 2414 76
imp 262 2415
imp 2416 76
imp 2417 76
all 2418
imp 2419 76
imp 2420 76
all 2421
imp 2422 76
* 860 403
s 2424
= 7 2425
imp 2426 76
all 2427
imp 2428 76
* 1 2425
+ 2430 5
= 2389 2431
imp 2432 76
all 2433
imp 2434 76
imp 2435 76
imp 2429 2436
imp 2437 76
imp 2438 1067
imp 2439 76
imp 2440 76
imp 1049 2441
imp 2442 76
imp 2443 76
imp 949 2444
imp 2445 76
imp 2446 76
imp 926 2447
imp 2448 76
imp 2449 76
imp 2423 2450
imp 2451 76
imp 2452 76
all 2453
imp 2454 76
imp 2455 76
all 2456
imp 2457 76
imp 2458 76
all 2459
imp 2460 76
imp 2461 76
all 2462
imp 2463 76
imp 2464 76
all 2465
imp 2466 76
imp 2388 2467
imp 1167 2468
all 2469
all 2470
imp 2423 1079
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
imp 2482 76
all 2483
imp 2484 76
imp 2485 76
all 2486
imp 2487 76
imp 851 2488
imp 1167 2489
all 2490
all 2491
+ 311 1
= 2493 970
imp 2494 76
all 2495
imp 2496 76
+ 975 310
= 17 2498
imp 2499 76
all 2500
imp 2501 76
imp 2502 76
imp 2497 2503
imp 2504 76
imp 2505 76
imp 968 2506
imp 2507 76
imp 2508 76
imp 262 2509
imp 2510 76
imp 2511 76
all 2512
imp 2513 76
imp 2514 76
all 2515
imp 2516 76
s 197
* 2518 5
s 2519
= 413 2520
imp 2521 76
all 2522
imp 2523 76
* 1 2520
+ 2525 411
= 17 2526
imp 2527 76
all 2528
imp 2529 76
imp 2530 76
imp 2524 2531
imp 2532 76
= 7 308
imp 2534 76
all 2535
imp 2536 76
* 308 218
s 2538
= 142 2539
imp 2540 76
all 2541
imp 2542 76
* 1 2539
+ 2544 17
= 505 2545
imp 2546 76
all 2547
imp 2548 76
imp 2549 76
imp 2543 2550
imp 2551 76
+ 899 1
= 2553 307
imp 2554 76
all 2555
imp 2556 76
imp 2557 164
= 1239 898
imp 2559 76
all 2560
imp 2561 76
= 1244 1914
= 142 506
imp 2564 76
all 2565
imp 2566 76
imp 2567 303
all 2568
all 2569
s 568
* 2571 5
s 2572
= 309 2573
imp 2574 76
all 2575
imp 2576 76
* 1 2573
+ 2578 307
= 17 2579
imp 2580 76
all 2581
imp 2582 76
imp 2583 76
imp 2577 2584
imp 2585 76
imp 2586 76
imp 2570 2587
imp 2588 76
imp 2589 76
imp 262 2590
imp 2591 76
imp 2592 76
all 2593
imp 2594 76
imp 2595 76
all 2596
imp 2597 76
imp 2598 1307
imp 2599 76
imp 2600 76
imp 2563 2601
imp 2602 76
imp 2603 76
all 2604
imp 2605 76
imp 2606 76
all 2607
imp 2608 76
imp 2609 76
all 2610
imp 2611 76
imp 2612 76
all 2613
imp 2614 76
imp 2562 2615
imp 2616 76
imp 2558 2617
imp 2618 76
imp 2619 1330
imp 2620 76
imp 2621 76
imp 2552 2622
imp 2623 76
imp 2624 76
all 2625
imp 2626 76
imp 2627 76
all 2628
imp 2629 76
imp 2630 716
imp 2631 76
imp 2632 76
imp 385 2633
imp 2634 76
imp 2635 76
all 2636
imp 2637 76
imp 2638 76
all 2639
imp 2640 76
imp 2537 2641
all 2642
imp 2643 76
imp 2533 2644
imp 2645 76
imp 2646 76
imp 351 2647
imp 2648 76
imp 2649 76
all 2650
imp 2651 76
imp 2652 76
all 2653
imp 2654 76
= 205 2520
imp 2656 76
all 2657
imp 2658 76
+ 2525 94
= 17 2660
imp 2661 76
all 2662
imp 2663 76
imp 2664 76
imp 2659 2665
imp 2666 76
imp 1232 2622
imp 2668 76
imp 2669 76
all 2670
imp 2671 76
imp 2672 76
all 2673
imp 2674 76
imp 2675 716
imp 2676 76
imp 2677 76
imp 385 2678
imp 2679 76
imp 2680 76
all 2681
imp 2682 76
imp 2683 76
all 2684
imp 2685 76
imp 2537 2686
all 2687
imp 2688 76
imp 2667 2689
imp 2690 76
imp 2691 76
imp 351 2692
imp 2693 76
imp 2694 76
all 2695
imp 2696 76
imp 2697 76
all 2698
imp 2699 76
* 6 307
+ 1 2701
= 94 2702
imp 2700 2703
imp 2655 2704
imp 2517 2705
imp 2492 2706
imp 2471 2707
imp 2373 2708
imp 836 2709
= 205 211
imp 2711 76
all 2712
imp 2713 76
* 204 862
s 2715
= 142 2716
imp 2717 76
all 2718
imp 2719 76
* 1 2716
+ 2721 17
= 414 2722
imp 2723 76
all 2724
imp 2725 76
imp 2726 76
imp 2720 2727
imp 2728 76
= 7 2101
imp 2730 76
all 2731
imp 2732 76
+ 2106 5
= 505 2734
imp 2735 76
all 2736
imp 2737 76
imp 2738 76
imp 2733 2739
imp 2740 76
* 308 2294
s 2742
= 142 2743
imp 2744 76
all 2745
imp 2746 76
v n29
* 1 2743
+ 2749 17
= 2748 2750
imp 2751 76
all 2752
imp 2753 76
imp 2754 76
imp 2747 2755
imp 2756 76
imp 2757 689
imp 2758 76
imp 2759 76
all 2760
imp 2761 76
imp 2762 76
all 2763
imp 2764 76
imp 2765 716
imp 2766 76
imp 2767 76
imp 385 2768
imp 2769 76
imp 2770 76
all 2771
imp 2772 76
imp 2773 76
all 2774
imp 2775 76
imp 370 2776
all 2777
imp 2778 76
imp 366 2779
imp 2780 76
imp 2781 76
imp 351 2782
imp 2783 76
imp 2784 76
all 2785
imp 2786 76
imp 2787 76
all 2788
imp 2789 76
imp 753 2167
imp 2791 76
imp 2792 76
imp 351 2793
imp 2794 76
imp 2795 76
all 2796
imp 2797 76
imp 2798 76
all 2799
imp 2800 76
imp 2801 806
imp 2802 76
imp 2803 76
imp 2790 2804
imp 2805 76
imp 2806 76
imp 339 2807
imp 2808 76
imp 2809 76
all 2810
imp 2811 76
imp 2812 76
all 2813
imp 2814 76
imp 2815 76
all 2816
imp 2817 76
imp 2818 76
imp 245 2819
imp 2820 76
imp 2741 2821
imp 2729 2822
imp 2714 2823
all 2824
all 2825
all 2826
* 141 206
s 2828
= 7 2829
imp 2830 76
all 2831
imp 2832 76
* 1 2829
+ 2834 5
= 228 2835
imp 2836 76
all 2837
imp 2838 76
imp 2839 76
imp 2833 2840
imp 2841 76
= 142 531
imp 2843 76
all 2844
imp 2845 76
imp 2846 303
all 2847
all 2848
s 403
* 2850 5
s 2851
= 861 2852
imp 2853 76
all 2854
imp 2855 76
* 1 2852
+ 2857 859
= 17 2858
imp 2859 76
all 2860
imp 2861 76
imp 2862 76
imp 2856 2863
imp 2864 76
imp 2865 76
imp 2849 2866
imp 2867 76
imp 2868 76
imp 262 2869
imp 2870 76
imp 2871 76
all 2872
imp 2873 76
imp 2874 76
all 2875
imp 2876 76
* 860 2389
s 2878
= 7 2879
imp 2880 76
all 2881
imp 2882 76
* 1 2879
+ 2884 5
= 531 2885
imp 2886 76
all 2887
imp 2888 76
imp 2889 76
imp 2883 2890
imp 2891 76
imp 2892 1067
imp 2893 76
imp 2894 76
imp 1049 2895
imp 2896 76
imp 2897 76
imp 949 2898
imp 2899 76
imp 2900 76
imp 926 2901
imp 2902 76
imp 2903 76
imp 2877 2904
imp 2905 76
imp 2906 76
all 2907
imp 2908 76
imp 2909 76
all 2910
imp 2911 76
imp 2912 76
all 2913
imp 2914 76
imp 2915 76
all 2916
imp 2917 76
imp 2918 76
all 2919
imp 2920 76
imp 2842 2921
imp 1910 2922
all 2923
all 2924
imp 2877 2074
imp 2926 76
imp 2927 76
all 2928
imp 2929 76
imp 2930 76
all 2931
imp 2932 76
imp 2933 76
all 2934
imp 2935 76
imp 2936 76
all 2937
imp 2938 76
imp 2939 76
all 2940
imp 2941 76
imp 2047 2942
imp 1910 2943
all 2944
all 2945
= 142 218
imp 2947 76
all 2948
imp 2949 76
imp 2950 303
all 2951
all 2952
* 1245 5
s 2954
= 1572 2955
imp 2956 76
all 2957
imp 2958 76
* 1 2955
+ 2960 199
= 17 2961
imp 2962 76
all 2963
imp 2964 76
imp 2965 76
imp 2959 2966
imp 2967 76
imp 2968 76
imp 2953 2969
imp 2970 76
imp 2971 76
imp 262 2972
imp 2973 76
imp 2974 76
all 2975
imp 2976 76
imp 2977 76
all 2978
imp 2979 76
s 308
* 2981 5
s 2982
= 198 2983
imp 2984 76
all 2985
imp 2986 76
* 1 2983
+ 2988 109
= 17 2989
imp 2990 76
all 2991
imp 2992 76
imp 2993 76
imp 2987 2994
imp 2995 76
= 7 412
imp 2997 76
all 2998
imp 2999 76
* 308 505
s 3001
= 142 3002
imp 3003 76
all 3004
imp 3005 76
* 1 3002
+ 3007 17
= 862 3008
imp 3009 76
all 3010
imp 3011 76
imp 3012 76
imp 3006 3013
imp 3014 76
s 264
+ 3016 1
= 3017 307
imp 3018 76
all 3019
imp 3020 76
imp 3021 164
= 1239 264
imp 3023 76
all 3024
imp 3025 76
= 1244 443
= 142 863
imp 3028 76
all 3029
imp 3030 76
imp 3031 303
all 3032
all 3033
s 1754
* 3035 5
s 3036
= 309 3037
imp 3038 76
all 3039
imp 3040 76
* 1 3037
+ 3042 307
= 17 3043
imp 3044 76
all 3045
imp 3046 76
imp 3047 76
imp 3041 3048
imp 3049 76
imp 3050 76
imp 3034 3051
imp 3052 76
imp 3053 76
imp 262 3054
imp 3055 76
imp 3056 76
all 3057
imp 3058 76
imp 3059 76
all 3060
imp 3061 76
imp 3062 1307
imp 3063 76
imp 3064 76
imp 3027 3065
imp 3066 76
imp 3067 76
all 3068
imp 3069 76
imp 3070 76
all 3071
imp 3072 76
imp 3073 76
all 3074
imp 3075 76
imp 3076 76
all 3077
imp 3078 76
imp 3026 3079
imp 3080 76
imp 3022 3081
imp 3082 76
imp 3083 1330
imp 3084 76
imp 3085 76
imp 3015 3086
imp 3087 76
imp 3088 76
all 3089
imp 3090 76
imp 3091 76
all 3092
imp 3093 76
imp 3094 716
imp 3095 76
imp 3096 76
imp 385 3097
imp 3098 76
imp 3099 76
all 3100
imp 3101 76
imp 3102 76
all 3103
imp 3104 76
imp 3000 3105
all 3106
imp 3107 76
imp 2996 3108
imp 3109 76
imp 3110 76
imp 351 3111
imp 3112 76
imp 3113 76
all 3114
imp 3115 76
imp 3116 76
all 3117
imp 3118 76
= 205 2983
imp 3120 76
all 3121
imp 3122 76
+ 2988 94
= 17 3124
imp 3125 76
all 3126
imp 3127 76
imp 3128 76
imp 3123 3129
imp 3130 76
imp 1873 3086
imp 3132 76
imp 3133 76
all 3134
imp 3135 76
imp 3136 76
all 3137
imp 3138 76
imp 3139 716
imp 3140 76
imp 3141 76
imp 385 3142
imp 3143 76
imp 3144 76
all 3145
imp 3146 76
imp 3147 76
all 3148
imp 3149 76
imp 3000 3150
all 3151
imp 3152 76
imp 3131 3153
imp 3154 76
imp 3155 76
imp 351 3156
imp 3157 76
imp 3158 76
all 3159
imp 3160 76
imp 3161 76
all 3162
imp 3163 76
* 141 411
+ 1 3165
= 5 3166
imp 3164 3167
imp 3119 3168
imp 2980 3169
imp 2946 3170
imp 2925 3171
imp 2827 3172
imp 210 3173
all 3174
= 198 228
imp 3176 76
all 3177
imp 3178 76
= 205 218
imp 3180 76
all 3181
imp 3182 76
* 204 414
s 3184
= 142 3185
imp 3186 76
all 3187
imp 3188 76
* 1 3185
+ 3190 17
= 520 3191
imp 3192 76
all 3193
imp 3194 76
imp 3195 76
imp 3189 3196
imp 3197 76
= 7 2262
imp 3199 76
all 3200
imp 3201 76
+ 2267 5
= 862 3203
imp 3204 76
all 3205
imp 3206 76
imp 3207 76
imp 3202 3208
imp 3209 76
* 308 2748
s 3211
= 142 3212
imp 3213 76
all 3214
imp 3215 76
v n30
* 1 3212
+ 3218 17
= 3217 3219
imp 3220 76
all 3221
imp 3222 76
imp 3223 76
imp 3216 3224
imp 3225 76
imp 3226 689
imp 3227 76
imp 3228 76
all 3229
imp 3230 76
imp 3231 76
all 3232
imp 3233 76
imp 3234 716
imp 3235 76
imp 3236 76
imp 385 3237
imp 3238 76
imp 3239 76
all 3240
imp 3241 76
imp 3242 76
all 3243
imp 3244 76
imp 370 3245
all 3246
imp 3247 76
imp 366 3248
imp 3249 76
imp 3250 76
imp 351 3251
imp 3252 76
imp 3253 76
all 3254
imp 3255 76
imp 3256 76
all 3257
imp 3258 76
imp 753 2325
imp 3260 76
imp 3261 76
imp 351 3262
imp 3263 76
imp 3264 76
all 3265
imp 3266 76
imp 3267 76
all 3268
imp 3269 76
imp 3270 806
imp 3271 76
imp 3272 76
imp 3259 3273
imp 3274 76
imp 3275 76
imp 339 3276
imp 3277 76
imp 3278 76
all 3279
imp 3280 76
imp 3281 76
all 3282
imp 3283 76
imp 3284 76
all 3285
imp 3286 76
imp 3287 76
imp 245 3288
imp 3289 76
imp 3210 3290
imp 3198 3291
imp 3183 3292
all 3293
all 3294
all 3295
* 141 228
s 3297
= 7 3298
imp 3299 76
all 3300
imp 3301 76
* 1 3298
+ 3303 5
= 235 3304
imp 3305 76
all 3306
imp 3307 76
imp 3308 76
imp 3302 3309
imp 3310 76
= 142 760
imp 3312 76
all 3313
imp 3314 76
imp 3315 303
all 3316
all 3317
s 2389
* 3319 5
s 3320
= 861 3321
imp 3322 76
all 3323
imp 3324 76
* 1 3321
+ 3326 859
= 17 3327
imp 3328 76
all 3329
imp 3330 76
imp 3331 76
imp 3325 3332
imp 3333 76
imp 3334 76
imp 3318 3335
imp 3336 76
imp 3337 76
imp 262 3338
imp 3339 76
imp 3340 76
all 3341
imp 3342 76
imp 3343 76
all 3344
imp 3345 76
* 860 531
s 3347
= 7 3348
imp 3349 76
all 3350
imp 3351 76
* 1 3348
+ 3353 5
= 760 3354
imp 3355 76
all 3356
imp 3357 76
imp 3358 76
imp 3352 3359
imp 3360 76
imp 3361 1067
imp 3362 76
imp 3363 76
imp 1049 3364
imp 3365 76
imp 3366 76
imp 949 3367
imp 3368 76
imp 3369 76
imp 926 3370
imp 3371 76
imp 3372 76
imp 3346 3373
imp 3374 76
imp 3375 76
all 3376
imp 3377 76
imp 3378 76
all 3379
imp 3380 76
imp 3381 76
all 3382
imp 3383 76
imp 3384 76
all 3385
imp 3386 76
imp 3387 76
all 3388
imp 3389 76
imp 3311 3390
imp 965 3391
all 3392
all 3393
imp 3346 2450
imp 3395 76
imp 3396 76
all 3397
imp 3398 76
imp 3399 76
all 3400
imp 3401 76
imp 3402 76
all 3403
imp 3404 76
imp 3405 76
all 3406
imp 3407 76
imp 3408 76
all 3409
imp 3410 76
imp 2388 3411
imp 965 3412
all 3413
all 3414
* 308 862
s 3416
= 142 3417
imp 3418 76
all 3419
imp 3420 76
* 1 3417
+ 3422 17
= 414 3423
imp 3424 76
all 3425
imp 3426 76
imp 3427 76
imp 3421 3428
imp 3429 76
imp 3430 1333
imp 3431 76
imp 3432 76
all 3433
imp 3434 76
imp 3435 76
all 3436
imp 3437 76
imp 3438 716
imp 3439 76
imp 3440 76
imp 385 3441
imp 3442 76
imp 3443 76
all 3444
imp 3445 76
imp 3446 76
all 3447
imp 3448 76
imp 1217 3449
all 3450
imp 3451 76
imp 1213 3452
imp 3453 76
imp 3454 76
imp 351 3455
imp 3456 76
imp 3457 76
all 3458
imp 3459 76
imp 3460 76
all 3461
imp 3462 76
imp 2552 1333
imp 3464 76
imp 3465 76
all 3466
imp 3467 76
imp 3468 76
all 3469
imp 3470 76
imp 3471 716
imp 3472 76
imp 3473 76
imp 385 3474
imp 3475 76
imp 3476 76
all 3477
imp 3478 76
imp 3479 76
all 3480
imp 3481 76
imp 1217 3482
all 3483
imp 3484 76
imp 1378 3485
imp 3486 76
imp 3487 76
imp 351 3488
imp 3489 76
imp 3490 76
all 3491
imp 3492 76
imp 3493 76
all 3494
imp 3495 76
imp 3496 1429
imp 3463 3497
imp 1606 3498
imp 3415 3499
imp 3394 3500
imp 3296 3501
imp 3179 3502
all 3503
all 3504
= 198 235
imp 3506 76
all 3507
imp 3508 76
= 205 505
imp 3510 76
all 3511
imp 3512 76
* 204 520
s 3514
= 142 3515
imp 3516 76
all 3517
imp 3518 76
* 1 3515
+ 3520 17
= 403 3521
imp 3522 76
all 3523
imp 3524 76
imp 3525 76
imp 3519 3526
imp 3527 76
= 7 2716
imp 3529 76
all 3530
imp 3531 76
+ 2721 5
= 414 3533
imp 3534 76
all 3535
imp 3536 76
imp 3537 76
imp 3532 3538
imp 3539 76
* 308 3217
s 3541
= 142 3542
imp 3543 76
all 3544
imp 3545 76
v n31
* 1 3542
+ 3548 17
= 3547 3549
imp 3550 76
all 3551
imp 3552 76
imp 3553 76
imp 3546 3554
imp 3555 76
imp 3556 689
imp 3557 76
imp 3558 76
all 3559
imp 3560 76
imp 3561 76
all 3562
imp 3563 76
imp 3564 716
imp 3565 76
imp 3566 76
imp 385 3567
imp 3568 76
imp 3569 76
all 3570
imp 3571 76
imp 3572 76
all 3573
imp 3574 76
imp 370 3575
all 3576
imp 3577 76
imp 366 3578
imp 3579 76
imp 3580 76
imp 351 3581
imp 3582 76
imp 3583 76
all 3584
imp 3585 76
imp 3586 76
all 3587
imp 3588 76
imp 753 2779
imp 3590 76
imp 3591 76
imp 351 3592
imp 3593 76
imp 3594 76
all 3595
imp 3596 76
imp 3597 76
all 3598
imp 3599 76
imp 3600 806
imp 3601 76
imp 3602 76
imp 3589 3603
imp 3604 76
imp 3605 76
imp 339 3606
imp 3607 76
imp 3608 76
all 3609
imp 3610 76
imp 3611 76
all 3612
imp 3613 76
imp 3614 76
all 3615
imp 3616 76
imp 3617 76
imp 245 3618
imp 3619 76
imp 3540 3620
imp 3528 3621
imp 3513 3622
all 3623
all 3624
all 3625
* 141 235
s 3627
= 7 3628
imp 3629 76
all 3630
imp 3631 76
* 1 3628
+ 3633 5
= 211 3634
imp 3635 76
all 3636
imp 3637 76
imp 3638 76
imp 3632 3639
imp 3640 76
= 142 386
imp 3642 76
all 3643
imp 3644 76
imp 3645 303
all 3646
all 3647
* 532 5
s 3649
= 861 3650
imp 3651 76
all 3652
imp 3653 76
* 1 3650
+ 3655 859
= 17 3656
imp 3657 76
all 3658
imp 3659 76
imp 3660 76
imp 3654 3661
imp 3662 76
imp 3663 76
imp 3648 3664
imp 3665 76
imp 3666 76
imp 262 3667
imp 3668 76
imp 3669 76
all 3670
imp 3671 76
imp 3672 76
all 3673
imp 3674 76
* 860 760
s 3676
= 7 3677
imp 3678 76
all 3679
imp 3680 76
* 1 3677
+ 3682 5
= 386 3683
imp 3684 76
all 3685
imp 3686 76
imp 3687 76
imp 3681 3688
imp 3689 76
imp 3690 1067
imp 3691 76
imp 3692 76
imp 1049 3693
imp 3694 76
imp 3695 76
imp 949 3696
imp 3697 76
imp 3698 76
imp 926 3699
imp 3700 76
imp 3701 76
imp 3675 3702
imp 3703 76
imp 3704 76
all 3705
imp 3706 76
imp 3707 76
all 3708
imp 3709 76
imp 3710 76
all 3711
imp 3712 76
imp 3713 76
all 3714
imp 3715 76
imp 3716 76
all 3717
imp 3718 76
imp 3641 3719
imp 2950 3720
all 3721
all 3722
imp 3675 2904
imp 3724 76
imp 3725 76
all 3726
imp 3727 76
imp 3728 76
all 3729
imp 3730 76
imp 3731 76
all 3732
imp 3733 76
imp 3734 76
all 3735
imp 3736 76
imp 3737 76
all 3738
imp 3739 76
imp 2842 3740
imp 2950 3741
all 3742
all 3743
= 142 862
imp 3745 76
all 3746
imp 3747 76
imp 3748 303
all 3749
all 3750
* 1754 5
s 3752
= 309 3753
imp 3754 76
all 3755
imp 3756 76
* 1 3753
+ 3758 307
= 17 3759
imp 3760 76
all 3761
imp 3762 76
imp 3763 76
imp 3757 3764
imp 3765 76
imp 3766 76
imp 3751 3767
imp 3768 76
imp 3769 76
imp 262 3770
imp 3771 76
imp 3772 76
all 3773
imp 3774 76
imp 3775 76
all 3776
imp 3777 76
* 308 414
s 3779
= 142 3780
imp 3781 76
all 3782
imp 3783 76
* 1 3780
+ 3785 17
= 520 3786
imp 3787 76
all 3788
imp 3789 76
imp 3790 76
imp 3784 3791
imp 3792 76
imp 3793 1333
imp 3794 76
imp 3795 76
all 3796
imp 3797 76
imp 3798 76
all 3799
imp 3800 76
imp 3801 716
imp 3802 76
imp 3803 76
imp 385 3804
imp 3805 76
imp 3806 76
all 3807
imp 3808 76
imp 3809 76
all 3810
imp 3811 76
imp 1217 3812
all 3813
imp 3814 76
imp 1213 3815
imp 3816 76
imp 3817 76
imp 351 3818
imp 3819 76
imp 3820 76
all 3821
imp 3822 76
imp 3823 76
all 3824
imp 3825 76
imp 3015 1333
imp 3827 76
imp 3828 76
all 3829
imp 3830 76
imp 3831 76
all 3832
imp 3833 76
imp 3834 716
imp 3835 76
imp 3836 76
imp 385 3837
imp 3838 76
imp 3839 76
all 3840
imp 3841 76
imp 3842 76
all 3843
imp 3844 76
imp 1217 3845
all 3846
imp 3847 76
imp 1378 3848
imp 3849 76
imp 3850 76
imp 351 3851
imp 3852 76
imp 3853 76
all 3854
imp 3855 76
imp 3856 76
all 3857
imp 3858 76
imp 3859 1429
imp 3826 3860
imp 3778 3861
imp 3744 3862
imp 3723 3863
imp 3626 3864
imp 3509 3865
all 3866
all 3867
all 3868
= 198 211
imp 3870 76
all 3871
imp 3872 76
= 205 862
imp 3874 76
all 3875
imp 3876 76
* 204 403
s 3878
= 142 3879
imp 3880 76
all 3881
imp 3882 76
* 1 3879
+ 3884 17
= 2389 3885
imp 3886 76
all 3887
imp 3888 76
imp 3889 76
imp 3883 3890
imp 3891 76
= 7 3185
imp 3893 76
all 3894
imp 3895 76
+ 3190 5
= 520 3897
imp 3898 76
all 3899
imp 3900 76
imp 3901 76
imp 3896 3902
imp 3903 76
* 308 3547
s 3905
= 142 3906
imp 3907 76
all 3908
imp 3909 76
v n32
* 1 3906
+ 3912 17
= 3911 3913
imp 3914 76
all 3915
imp 3916 76
imp 3917 76
imp 3910 3918
imp 3919 76
imp 3920 689
imp 3921 76
imp 3922 76
all 3923
imp 3924 76
imp 3925 76
all 3926
imp 3927 76
imp 3928 716
imp 3929 76
imp 3930 76
imp 385 3931
imp 3932 76
imp 3933 76
all 3934
imp 3935 76
imp 3936 76
all 3937
imp 3938 76
imp 370 3939
all 3940
imp 3941 76
imp 366 3942
imp 3943 76
imp 3944 76
imp 351 3945
imp 3946 76
imp 3947 76
all 3948
imp 3949 76
imp 3950 76
all 3951
imp 3952 76
imp 753 3248
imp 3954 76
imp 3955 76
imp 351 3956
imp 3957 76
imp 3958 76
all 3959
imp 3960 76
imp 3961 76
all 3962
imp 3963 76
imp 3964 806
imp 3965 76
imp 3966 76
imp 3953 3967
imp 3968 76
imp 3969 76
imp 339 3970
imp 3971 76
imp 3972 76
all 3973
imp 3974 76
imp 3975 76
all 3976
imp 3977 76
imp 3978 76
all 3979
imp 3980 76
imp 3981 76
imp 245 3982
imp 3983 76
imp 3904 3984
imp 3892 3985
imp 3877 3986
all 3987
all 3988
all 3989
* 141 211
s 3991
= 7 3992
imp 3993 76
all 3994
imp 3995 76
* 1 3992
+ 3997 5
= 218 3998
imp 3999 76
all 4000
imp 4001 76
imp 4002 76
imp 3996 4003
imp 4004 76
= 142 393
imp 4006 76
all 4007
imp 4008 76
imp 4009 303
all 4010
all 4011
s 760
* 4013 5
s 4014
= 861 4015
imp 4016 76
all 4017
imp 4018 76
* 1 4015
+ 4020 859
= 17 4021
imp 4022 76
all 4023
imp 4024 76
imp 4025 76
imp 4019 4026
imp 4027 76
imp 4028 76
imp 4012 4029
imp 4030 76
imp 4031 76
imp 262 4032
imp 4033 76
imp 4034 76
all 4035
imp 4036 76
imp 4037 76
all 4038
imp 4039 76
* 860 386
s 4041
= 7 4042
imp 4043 76
all 4044
imp 4045 76
* 1 4042
+ 4047 5
= 393 4048
imp 4049 76
all 4050
imp 4051 76
imp 4052 76
imp 4046 4053
imp 4054 76
imp 4055 1067
imp 4056 76
imp 4057 76
imp 1049 4058
imp 4059 76
imp 4060 76
imp 949 4061
imp 4062 76
imp 4063 76
imp 926 4064
imp 4065 76
imp 4066 76
imp 4040 4067
imp 4068 76
imp 4069 76
all 4070
imp 4071 76
imp 4072 76
all 4073
imp 4074 76
imp 4075 76
all 4076
imp 4077 76
imp 4078 76
all 4079
imp 4080 76
imp 4081 76
all 4082
imp 4083 76
imp 4005 4084
imp 564 4085
all 4086
all 4087
= 235 1108
imp 4089 76
all 4090
imp 4091 76
imp 4092 76
imp 1106 4093
imp 4094 76
imp 4040 3373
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
imp 4106 76
all 4107
imp 4108 76
imp 4109 76
all 4110
imp 4111 76
imp 4095 4112
imp 564 4113
all 4114
all 4115
= 142 414
imp 4117 76
all 4118
imp 4119 76
imp 4120 303
all 4121
all 4122
* 506 5
s 4124
= 309 4125
imp 4126 76
all 4127
imp 4128 76
* 1 4125
+ 4130 307
= 17 4131
imp 4132 76
all 4133
imp 4134 76
imp 4135 76
imp 4129 4136
imp 4137 76
imp 4138 76
imp 4123 4139
imp 4140 76
imp 4141 76
imp 262 4142
imp 4143 76
imp 4144 76
all 4145
imp 4146 76
imp 4147 76
all 4148
imp 4149 76
* 308 520
s 4151
= 142 4152
imp 4153 76
all 4154
imp 4155 76
* 1 4152
+ 4157 17
= 403 4158
imp 4159 76
all 4160
imp 4161 76
imp 4162 76
imp 4156 4163
imp 4164 76
imp 4165 1333
imp 4166 76
imp 4167 76
all 4168
imp 4169 76
imp 4170 76
all 4171
imp 4172 76
imp 4173 716
imp 4174 76
imp 4175 76
imp 385 4176
imp 4177 76
imp 4178 76
all 4179
imp 4180 76
imp 4181 76
all 4182
imp 4183 76
imp 1217 4184
all 4185
imp 4186 76
imp 1213 4187
imp 4188 76
imp 4189 76
imp 351 4190
imp 4191 76
imp 4192 76
all 4193
imp 4194 76
imp 4195 76
all 4196
imp 4197 76
= 414 1386
imp 4199 76
all 4200
imp 4201 76
imp 4202 76
imp 1384 4203
imp 4204 76
imp 4205 1333
imp 4206 76
imp 4207 76
all 4208
imp 4209 76
imp 4210 76
all 4211
imp 4212 76
imp 4213 716
imp 4214 76
imp 4215 76
imp 385 4216
imp 4217 76
imp 4218 76
all 4219
imp 4220 76
imp 4221 76
all 4222
imp 4223 76
imp 1217 4224
all 4225
imp 4226 76
imp 1378 4227
imp 4228 76
imp 4229 76
imp 351 4230
imp 4231 76
imp 4232 76
all 4233
imp 4234 76
imp 4235 76
all 4236
imp 4237 76
imp 4238 1429
imp 4198 4239
imp 4150 4240
imp 4116 4241
imp 4088 4242
imp 3990 4243
imp 3873 4244
all 4245
all 4246
all 4247
all 4248
= 198 218
imp 4250 76
all 4251
imp 4252 76
= 205 414
imp 4254 76
all 4255
imp 4256 76
* 204 2389
s 4258
= 142 4259
imp 4260 76
all 4261
imp 4262 76
* 1 4259
+ 4264 17
= 531 4265
imp 4266 76
all 4267
imp 4268 76
imp 4269 76
imp 4263 4270
imp 4271 76
= 7 3515
imp 4273 76
all 4274
imp 4275 76
+ 3520 5
= 403 4277
imp 4278 76
all 4279
imp 4280 76
imp 4281 76
imp 4276 4282
imp 4283 76
* 308 3911
s 4285
= 142 4286
imp 4287 76
all 4288
imp 4289 76
v n33
* 1 4286
+ 4292 17
= 4291 4293
imp 4294 76
all 4295
imp 4296 76
imp 4297 76
imp 4290 4298
imp 4299 76
imp 4300 689
imp 4301 76
imp 4302 76
all 4303
imp 4304 76
imp 4305 76
all 4306
imp 4307 76
imp 4308 716
imp 4309 76
imp 4310 76
imp 385 4311
imp 4312 76
imp 4313 76
all 4314
imp 4315 76
imp 4316 76
all 4317
imp 4318 76
imp 370 4319
all 4320
imp 4321 76
imp 366 4322
imp 4323 76
imp 4324 76
imp 351 4325
imp 4326 76
imp 4327 76
all 4328
imp 4329 76
imp 4330 76
all 4331
imp 4332 76
imp 753 3578
imp 4334 76
imp 4335 76
imp 351 4336
imp 4337 76
imp 4338 76
all 4339
imp 4340 76
imp 4341 76
all 4342
imp 4343 76
imp 4344 806
imp 4345 76
imp 4346 76
imp 4333 4347
imp 4348 76
imp 4349 76
imp 339 4350
imp 4351 76
imp 4352 76
all 4353
imp 4354 76
imp 4355 76
all 4356
imp 4357 76
imp 4358 76
all 4359
imp 4360 76
imp 4361 76
imp 245 4362
imp 4363 76
imp 4284 4364
imp 4272 4365
imp 4257 4366
all 4367
all 4368
all 4369
* 141 218
s 4371
= 7 4372
imp 4373 76
all 4374
imp 4375 76
* 1 4372
+ 4377 5
= 505 4378
imp 4379 76
all 4380
imp 4381 76
imp 4382 76
imp 4376 4383
imp 4384 76
= 142 2136
imp 4386 76
all 4387
imp 4388 76
imp 4389 303
all 4390
all 4391
* 523 5
s 4393
= 861 4394
imp 4395 76
all 4396
imp 4397 76
* 1 4394
+ 4399 859
= 17 4400
imp 4401 76
all 4402
imp 4403 76
imp 4404 76
imp 4398 4405
imp 4406 76
imp 4407 76
imp 4392 4408
imp 4409 76
imp 4410 76
imp 262 4411
imp 4412 76
imp 4413 76
all 4414
imp 4415 76
imp 4416 76
all 4417
imp 4418 76
* 860 393
s 4420
= 7 4421
imp 4422 76
all 4423
imp 4424 76
* 1 4421
+ 4426 5
= 2136 4427
imp 4428 76
all 4429
imp 4430 76
imp 4431 76
imp 4425 4432
imp 4433 76
imp 4434 1067
imp 4435 76
imp 4436 76
imp 1049 4437
imp 4438 76
imp 4439 76
imp 949 4440
imp 4441 76
imp 4442 76
imp 926 4443
imp 4444 76
imp 4445 76
imp 4419 4446
imp 4447 76
imp 4448 76
all 4449
imp 4450 76
imp 4451 76
all 4452
imp 4453 76
imp 4454 76
all 4455
imp 4456 76
imp 4457 76
all 4458
imp 4459 76
imp 4460 76
all 4461
imp 4462 76
imp 4385 4463
imp 3748 4464
all 4465
all 4466
imp 4419 3702
imp 4468 76
imp 4469 76
all 4470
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
imp 1115 4484
imp 3748 4485
all 4486
all 4487
= 309 865
imp 4489 76
all 4490
imp 4491 76
+ 870 307
= 17 4493
imp 4494 76
all 4495
imp 4496 76
imp 4497 76
imp 4492 4498
imp 4499 76
imp 4500 76
imp 858 4501
imp 4502 76
imp 4503 76
imp 262 4504
imp 4505 76
imp 4506 76
all 4507
imp 4508 76
imp 4509 76
all 4510
imp 4511 76
* 308 403
s 4513
= 142 4514
imp 4515 76
all 4516
imp 4517 76
* 1 4514
+ 4519 17
= 2389 4520
imp 4521 76
all 4522
imp 4523 76
imp 4524 76
imp 4518 4525
imp 4526 76
imp 4527 1333
imp 4528 76
imp 4529 76
all 4530
imp 4531 76
imp 4532 76
all 4533
imp 4534 76
imp 4535 716
imp 4536 76
imp 4537 76
imp 385 4538
imp 4539 76
imp 4540 76
all 4541
imp 4542 76
imp 4543 76
all 4544
imp 4545 76
imp 1217 4546
all 4547
imp 4548 76
imp 1213 4549
imp 4550 76
imp 4551 76
imp 351 4552
imp 4553 76
imp 4554 76
all 4555
imp 4556 76
imp 4557 76
all 4558
imp 4559 76
imp 4560 1430
imp 4512 4561
imp 4488 4562
imp 4467 4563
imp 4370 4564
imp 4253 4565
all 4566
all 4567
all 4568
all 4569
all 4570
= 198 505
imp 4572 76
all 4573
imp 4574 76
= 205 520
imp 4576 76
all 4577
imp 4578 76
* 204 531
s 4580
= 142 4581
imp 4582 76
all 4583
imp 4584 76
* 1 4581
+ 4586 17
= 760 4587
imp 4588 76
all 4589
imp 4590 76
imp 4591 76
imp 4585 4592
imp 4593 76
= 7 3879
imp 4595 76
all 4596
imp 4597 76
+ 3884 5
= 2389 4599
imp 4600 76
all 4601
imp 4602 76
imp 4603 76
imp 4598 4604
imp 4605 76
* 308 4291
s 4607
= 142 4608
imp 4609 76
all 4610
imp 4611 76
v n34
* 1 4608
+ 4614 17
= 4613 4615
imp 4616 76
all 4617
imp 4618 76
imp 4619 76
imp 4612 4620
imp 4621 76
imp 4622 689
imp 4623 76
imp 4624 76
all 4625
imp 4626 76
imp 4627 76
all 4628
imp 4629 76
imp 4630 716
imp 4631 76
imp 4632 76
imp 385 4633
imp 4634 76
imp 4635 76
all 4636
imp 4637 76
imp 4638 76
all 4639
imp 4640 76
imp 370 4641
all 4642
imp 4643 76
imp 366 4644
imp 4645 76
imp 4646 76
imp 351 4647
imp 4648 76
imp 4649 76
all 4650
imp 4651 76
imp 4652 76
all 4653
imp 4654 76
imp 753 3942
imp 4656 76
imp 4657 76
imp 351 4658
imp 4659 76
imp 4660 76
all 4661
imp 4662 76
imp 4663 76
all 4664
imp 4665 76
imp 4666 806
imp 4667 76
imp 4668 76
imp 4655 4669
imp 4670 76
imp 4671 76
imp 339 4672
imp 4673 76
imp 4674 76
all 4675
imp 4676 76
imp 4677 76
all 4678
imp 4679 76
imp 4680 76
all 4681
imp 4682 76
imp 4683 76
imp 245 4684
imp 4685 76
imp 4606 4686
imp 4594 4687
imp 4579 4688
all 4689
all 4690
all 4691
= 862 844
imp 4693 76
all 4694
imp 4695 76
imp 4696 76
imp 842 4697
imp 4698 76
= 142 2294
imp 4700 76
all 4701
imp 4702 76
imp 4703 303
all 4704
all 4705
s 393
* 4707 5
s 4708
= 861 4709
imp 4710 76
all 4711
imp 4712 76
* 1 4709
+ 4714 859
= 17 4715
imp 4716 76
all 4717
imp 4718 76
imp 4719 76
imp 4713 4720
imp 4721 76
imp 4722 76
imp 4706 4723
imp 4724 76
imp 4725 76
imp 262 4726
imp 4727 76
imp 4728 76
all 4729
imp 4730 76
imp 4731 76
all 4732
imp 4733 76
* 860 2136
s 4735
= 7 4736
imp 4737 76
all 4738
imp 4739 76
* 1 4736
+ 4741 5
= 2294 4742
imp 4743 76
all 4744
imp 4745 76
imp 4746 76
imp 4740 4747
imp 4748 76
imp 4749 1067
imp 4750 76
imp 4751 76
imp 1049 4752
imp 4753 76
imp 4754 76
imp 949 4755
imp 4756 76
imp 4757 76
imp 926 4758
imp 4759 76
imp 4760 76
imp 4734 4761
imp 4762 76
imp 4763 76
all 4764
imp 4765 76
imp 4766 76
all 4767
imp 4768 76
imp 4769 76
all 4770
imp 4771 76
imp 4772 76
all 4773
imp 4774 76
imp 4775 76
all 4776
imp 4777 76
imp 4699 4778
imp 4120 4779
all 4780
all 4781
imp 4734 4067
imp 4783 76
imp 4784 76
all 4785
imp 4786 76
imp 4787 76
all 4788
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
imp 1115 4799
imp 4120 4800
all 4801
all 4802
= 309 417
imp 4804 76
all 4805
imp 4806 76
+ 422 307
= 17 4808
imp 4809 76
all 4810
imp 4811 76
imp 4812 76
imp 4807 4813
imp 4814 76
imp 4815 76
imp 410 4816
imp 4817 76
imp 4818 76
imp 262 4819
imp 4820 76
imp 4821 76
all 4822
imp 4823 76
imp 4824 76
all 4825
imp 4826 76
= 531 1225
imp 4828 76
all 4829
imp 4830 76
imp 4831 76
imp 1223 4832
imp 4833 76
imp 4834 1333
imp 4835 76
imp 4836 76
all 4837
imp 4838 76
imp 4839 76
all 4840
imp 4841 76
imp 4842 716
imp 4843 76
imp 4844 76
imp 385 4845
imp 4846 76
imp 4847 76
all 4848
imp 4849 76
imp 4850 76
all 4851
imp 4852 76
imp 1217 4853
all 4854
imp 4855 76
imp 1213 4856
imp 4857 76
imp 4858 76
imp 351 4859
imp 4860 76
imp 4861 76
all 4862
imp 4863 76
imp 4864 76
all 4865
imp 4866 76
imp 4867 1430
imp 4827 4868
imp 4803 4869
imp 4782 4870
imp 4692 4871
imp 4575 4872
all 4873
all 4874
all 4875
all 4876
all 4877
all 4878
= 198 862
imp 4880 76
all 4881
imp 4882 76
= 205 403
imp 4884 76
all 4885
imp 4886 76
* 204 760
s 4888
= 142 4889
imp 4890 76
all 4891
imp 4892 76
* 1 4889
+ 4894 17
= 386 4895
imp 4896 76
all 4897
imp 4898 76
imp 4899 76
imp 4893 4900
imp 4901 76
= 7 4259
imp 4903 76
all 4904
imp 4905 76
+ 4264 5
= 531 4907
imp 4908 76
all 4909
imp 4910 76
imp 4911 76
imp 4906 4912
imp 4913 76
* 308 4613
s 4915
= 142 4916
imp 4917 76
all 4918
imp 4919 76
v n35
* 1 4916
+ 4922 17
= 4921 4923
imp 4924 76
all 4925
imp 4926 76
imp 4927 76
imp 4920 4928
imp 4929 76
imp 4930 689
imp 4931 76
imp 4932 76
all 4933
imp 4934 76
imp 4935 76
all 4936
imp 4937 76
imp 4938 716
imp 4939 76
imp 4940 76
imp 385 4941
imp 4942 76
imp 4943 76
all 4944
imp 4945 76
imp 4946 76
all 4947
imp 4948 76
imp 370 4949
all 4950
imp 4951 76
imp 366 4952
imp 4953 76
imp 4954 76
imp 351 4955
imp 4956 76
imp 4957 76
all 4958
imp 4959 76
imp 4960 76
all 4961
imp 4962 76
imp 753 4322
imp 4964 76
imp 4965 76
imp 351 4966
imp 4967 76
imp 4968 76
all 4969
imp 4970 76
imp 4971 76
all 4972
imp 4973 76
imp 4974 806
imp 4975 76
imp 4976 76
imp 4963 4977
imp 4978 76
imp 4979 76
imp 339 4980
imp 4981 76
imp 4982 76
all 4983
imp 4984 76
imp 4985 76
all 4986
imp 4987 76
imp 4988 76
all 4989
imp 4990 76
imp 4991 76
imp 245 4992
imp 4993 76
imp 4914 4994
imp 4902 4995
imp 4887 4996
all 4997
all 4998
all 4999
= 142 2748
imp 5001 76
all 5002
imp 5003 76
imp 5004 303
all 5005
all 5006
s 2136
* 5008 5
s 5009
= 861 5010
imp 5011 76
all 5012
imp 5013 76
* 1 5010
+ 5015 859
= 17 5016
imp 5017 76
all 5018
imp 5019 76
imp 5020 76
imp 5014 5021
imp 5022 76
imp 5023 76
imp 5007 5024
imp 5025 76
imp 5026 76
imp 262 5027
imp 5028 76
imp 5029 76
all 5030
imp 5031 76
imp 5032 76
all 5033
imp 5034 76
* 860 2294
s 5036
= 7 5037
imp 5038 76
all 5039
imp 5040 76
* 1 5037
+ 5042 5
= 2748 5043
imp 5044 76
all 5045
imp 5046 76
imp 5047 76
imp 5041 5048
imp 5049 76
imp 5050 1067
imp 5051 76
imp 5052 76
imp 1049 5053
imp 5054 76
imp 5055 76
imp 949 5056
imp 5057 76
imp 5058 76
imp 926 5059
imp 5060 76
imp 5061 76
imp 5035 5062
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
imp 5076 76
all 5077
imp 5078 76
imp 851 5079
imp 855 5080
all 5081
all 5082
imp 5035 4446
imp 5084 76
imp 5085 76
all 5086
imp 5087 76
imp 5088 76
all 5089
imp 5090 76
imp 5091 76
all 5092
imp 5093 76
imp 5094 76
all 5095
imp 5096 76
imp 5097 76
all 5098
imp 5099 76
imp 1115 5100
imp 855 5101
all 5102
all 5103
= 309 2398
imp 5105 76
all 5106
imp 5107 76
+ 2403 307
= 17 5109
imp 5110 76
all 5111
imp 5112 76
imp 5113 76
imp 5108 5114
imp 5115 76
imp 5116 76
imp 2396 5117
imp 5118 76
imp 5119 76
imp 262 5120
imp 5121 76
imp 5122 76
all 5123
imp 5124 76
imp 5125 76
all 5126
imp 5127 76
imp 5128 1431
imp 5104 5129
imp 5083 5130
imp 5000 5131
imp 4883 5132
all 5133
all 5134
all 5135
all 5136
all 5137
all 5138
all 5139
* 204 386
s 5141
= 142 5142
imp 5143 76
all 5144
imp 5145 76
* 1 5142
+ 5147 17
= 393 5148
imp 5149 76
all 5150
imp 5151 76
imp 5152 76
imp 5146 5153
imp 5154 76
= 7 4581
imp 5156 76
all 5157
imp 5158 76
+ 4586 5
= 760 5160
imp 5161 76
all 5162
imp 5163 76
imp 5164 76
imp 5159 5165
imp 5166 76
* 308 4921
s 5168
= 142 5169
imp 5170 76
all 5171
imp 5172 76
v n36
* 1 5169
+ 5175 17
= 5174 5176
imp 5177 76
all 5178
imp 5179 76
imp 5180 76
imp 5173 5181
imp 5182 76
imp 5183 689
imp 5184 76
imp 5185 76
all 5186
imp 5187 76
imp 5188 76
all 5189
imp 5190 76
imp 5191 716
imp 5192 76
imp 5193 76
imp 385 5194
imp 5195 76
imp 5196 76
all 5197
imp 5198 76
imp 5199 76
all 5200
imp 5201 76
imp 370 5202
all 5203
imp 5204 76
imp 366 5205
imp 5206 76
imp 5207 76
imp 351 5208
imp 5209 76
imp 5210 76
all 5211
imp 5212 76
imp 5213 76
all 5214
imp 5215 76
imp 753 4644
imp 5217 76
imp 5218 76
imp 351 5219
imp 5220 76
imp 5221 76
all 5222
imp 5223 76
imp 5224 76
all 5225
imp 5226 76
imp 5227 806
imp 5228 76
imp 5229 76
imp 5216 5230
imp 5231 76
imp 5232 76
imp 339 5233
imp 5234 76
imp 5235 76
all 5236
imp 5237 76
imp 5238 76
all 5239
imp 5240 76
imp 5241 76
all 5242
imp 5243 76
imp 5244 76
imp 245 5245
imp 5246 76
imp 5167 5247
imp 5155 5248
imp 210 5249
all 5250
all 5251
all 5252
* 860 2748
s 5254
= 7 5255
imp 5256 76
all 5257
imp 5258 76
* 1 5255
+ 5260 5
= 3217 5261
imp 5262 76
all 5263
imp 5264 76
imp 5265 76
imp 5259 5266
imp 5267 76
imp 5268 1067
imp 5269 76
imp 5270 76
imp 1049 5271
imp 5272 76
imp 5273 76
imp 949 5274
imp 5275 76
imp 5276 76
imp 926 5277
imp 5278 76
imp 5279 76
imp 890 5280
imp 5281 76
imp 5282 76
all 5283
imp 5284 76
imp 5285 76
all 5286
imp 5287 76
imp 5288 76
all 5289
imp 5290 76
imp 5291 76
all 5292
imp 5293 76
imp 5294 76
all 5295
imp 5296 76
imp 851 5297
imp 836 5298
all 5299
all 5300
imp 890 4761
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
imp 5312 76
all 5313
imp 5314 76
imp 5315 76
all 5316
imp 5317 76
imp 1115 5318
imp 836 5319
all 5320
all 5321
imp 5322 1432
imp 5301 5323
imp 5253 5324
imp 203 5325
all 5326
all 5327
all 5328
all 5329
all 5330
all 5331
all 5332
all 5333
* 204 393
s 5335
= 142 5336
imp 5337 76
all 5338
imp 5339 76
* 1 5336
+ 5341 17
= 2136 5342
imp 5343 76
all 5344
imp 5345 76
imp 5346 76
imp 5340 5347
imp 5348 76
= 386 237
imp 5350 76
all 5351
imp 5352 76
imp 5353 76
imp 234 5354
imp 5355 76
* 308 5174
s 5357
= 142 5358
imp 5359 76
all 5360
imp 5361 76
v n37
* 1 5358
+ 5364 17
= 5363 5365
imp 5366 76
all 5367
imp 5368 76
imp 5369 76
imp 5362 5370
imp 5371 76
imp 5372 689
imp 5373 76
imp 5374 76
all 5375
imp 5376 76
imp 5377 76
all 5378
imp 5379 76
imp 5380 716
imp 5381 76
imp 5382 76
imp 385 5383
imp 5384 76
imp 5385 76
all 5386
imp 5387 76
imp 5388 76
all 5389
imp 5390 76
imp 370 5391
all 5392
imp 5393 76
imp 366 5394
imp 5395 76
imp 5396 76
imp 351 5397
imp 5398 76
imp 5399 76
all 5400
imp 5401 76
imp 5402 76
all 5403
imp 5404 76
= 4921 762
imp 5406 76
all 5407
imp 5408 76
imp 5409 76
imp 759 5410
imp 5411 76
imp 5412 689
imp 5413 76
imp 5414 76
all 5415
imp 5416 76
imp 5417 76
all 5418
imp 5419 76
imp 5420 716
imp 5421 76
imp 5422 76
imp 385 5423
imp 5424 76
imp 5425 76
all 5426
imp 5427 76
imp 5428 76
all 5429
imp 5430 76
imp 370 5431
all 5432
imp 5433 76
imp 753 5434
imp 5435 76
imp 5436 76
imp 351 5437
imp 5438 76
imp 5439 76
all 5440
imp 5441 76
imp 5442 76
all 5443
imp 5444 76
imp 5445 806
imp 5446 76
imp 5447 76
imp 5405 5448
imp 5449 76
imp 5450 76
imp 339 5451
imp 5452 76
imp 5453 76
all 5454
imp 5455 76
imp 5456 76
all 5457
imp 5458 76
imp 5459 76
all 5460
imp 5461 76
imp 5462 76
imp 245 5463
imp 5464 76
imp 5356 5465
imp 5349 5466
imp 210 5467
all 5468
all 5469
all 5470
* 860 3217
s 5472
= 7 5473
imp 5474 76
all 5475
imp 5476 76
* 1 5473
+ 5478 5
= 3547 5479
imp 5480 76
all 5481
imp 5482 76
imp 5483 76
imp 5477 5484
imp 5485 76
imp 5486 1067
imp 5487 76
imp 5488 76
imp 1049 5489
imp 5490 76
imp 5491 76
imp 949 5492
imp 5493 76
imp 5494 76
imp 926 5495
imp 5496 76
imp 5497 76
imp 890 5498
imp 5499 76
imp 5500 76
all 5501
imp 5502 76
imp 5503 76
all 5504
imp 5505 76
imp 5506 76
all 5507
imp 5508 76
imp 5509 76
all 5510
imp 5511 76
imp 5512 76
all 5513
imp 5514 76
imp 851 5515
imp 836 5516
all 5517
all 5518
= 2748 1123
imp 5520 76
all 5521
imp 5522 76
imp 5523 76
imp 1121 5524
imp 5525 76
imp 5526 1067
imp 5527 76
imp 5528 76
imp 1049 5529
imp 5530 76
imp 5531 76
imp 949 5532
imp 5533 76
imp 5534 76
imp 926 5535
imp 5536 76
imp 5537 76
imp 890 5538
imp 5539 76
imp 5540 76
all 5541
imp 5542 76
imp 5543 76
all 5544
imp 5545 76
imp 5546 76
all 5547
imp 5548 76
imp 5549 76
all 5550
imp 5551 76
imp 5552 76
all 5553
imp 5554 76
imp 1115 5555
imp 836 5556
all 5557
all 5558
imp 5559 1432
imp 5519 5560
imp 5471 5561
imp 203 5562
all 5563
all 5564
all 5565
all 5566
all 5567
all 5568
all 5569
all 5570
all 5571
* 204 2136
s 5573
= 142 5574
imp 5575 76
all 5576
imp 5577 76
* 1 5574
+ 5579 17
= 2294 5580
imp 5581 76
all 5582
imp 5583 76
imp 5584 76
imp 5578 5585
imp 5586 76
* 308 5363
s 5588
= 142 5589
imp 5590 76
all 5591
imp 5592 76
v n38
* 1 5589
+ 5595 17
= 5594 5596
imp 5597 76
all 5598
imp 5599 76
imp 5600 76
imp 5593 5601
imp 5602 76
imp 5603 689
imp 5604 76
imp 5605 76
all 5606
imp 5607 76
imp 5608 76
all 5609
imp 5610 76
imp 5611 716
imp 5612 76
imp 5613 76
imp 385 5614
imp 5615 76
imp 5616 76
all 5617
imp 5618 76
imp 5619 76
all 5620
imp 5621 76
imp 370 5622
all 5623
imp 5624 76
imp 366 5625
imp 5626 76
imp 5627 76
imp 351 5628
imp 5629 76
imp 5630 76
all 5631
imp 5632 76
imp 5633 76
all 5634
imp 5635 76
imp 5636 809
imp 5637 76
imp 5638 76
imp 339 5639
imp 5640 76
imp 5641 76
all 5642
imp 5643 76
imp 5644 76
all 5645
imp 5646 76
imp 5647 76
all 5648
imp 5649 76
imp 5650 76
imp 245 5651
imp 5652 76
imp 244 5653
imp 5587 5654
imp 210 5655
all 5656
all 5657
all 5658
* 860 3547
s 5660
= 7 5661
imp 5662 76
all 5663
imp 5664 76
* 1 5661
+ 5666 5
= 3911 5667
imp 5668 76
all 5669
imp 5670 76
imp 5671 76
imp 5665 5672
imp 5673 76
imp 5674 1067
imp 5675 76
imp 5676 76
imp 1049 5677
imp 5678 76
imp 5679 76
imp 949 5680
imp 5681 76
imp 5682 76
imp 926 5683
imp 5684 76
imp 5685 76
imp 890 5686
imp 5687 76
imp 5688 76
all 5689
imp 5690 76
imp 5691 76
all 5692
imp 5693 76
imp 5694 76
all 5695
imp 5696 76
imp 5697 76
all 5698
imp 5699 76
imp 5700 76
all 5701
imp 5702 76
imp 851 5703
imp 836 5704
all 5705
all 5706
imp 5707 1433
imp 5659 5708
imp 203 5709
all 5710
all 5711
all 5712
all 5713
all 5714
all 5715
all 5716
all 5717
all 5718
all 5719
= 2748 220
imp 5721 76
all 5722
imp 5723 76
imp 5724 76
imp 217 5725
imp 5726 76
v n39
= 5728 395
imp 5729 76
all 5730
imp 5731 76
imp 5732 76
imp 392 5733
imp 5734 76
imp 5735 689
imp 5736 76
imp 5737 76
all 5738
imp 5739 76
imp 5740 76
all 5741
imp 5742 76
imp 5743 716
imp 5744 76
imp 5745 76
imp 385 5746
imp 5747 76
imp 5748 76
all 5749
imp 5750 76
imp 5751 76
all 5752
imp 5753 76
imp 370 5754
all 5755
imp 5756 76
imp 366 5757
imp 5758 76
imp 5759 76
imp 351 5760
imp 5761 76
imp 5762 76
all 5763
imp 5764 76
imp 5765 76
all 5766
imp 5767 76
imp 5768 809
imp 5769 76
imp 5770 76
imp 339 5771
imp 5772 76
imp 5773 76
all 5774
imp 5775 76
imp 5776 76
all 5777
imp 5778 76
imp 5779 76
all 5780
imp 5781 76
imp 5782 76
imp 245 5783
imp 5784 76
imp 244 5785
imp 5727 5786
imp 210 5787
all 5788
all 5789
all 5790
= 4291 1057
imp 5792 76
all 5793
imp 5794 76
imp 5795 76
imp 1055 5796
imp 5797 76
imp 5798 1067
imp 5799 76
imp 5800 76
imp 1049 5801
imp 5802 76
imp 5803 76
imp 949 5804
imp 5805 76
imp 5806 76
imp 926 5807
imp 5808 76
imp 5809 76
imp 890 5810
imp 5811 76
imp 5812 76
all 5813
imp 5814 76
imp 5815 76
all 5816
imp 5817 76
imp 5818 76
all 5819
imp 5820 76
imp 5821 76
all 5822
imp 5823 76
imp 5824 76
all 5825
imp 5826 76
imp 851 5827
imp 836 5828
all 5829
all 5830
imp 5831 1433
imp 5791 5832
imp 203 5833
all 5834
all 5835
all 5836
all 5837
all 5838
all 5839
all 5840
all 5841
all 5842
all 5843
all 5844
mp 1449 1673 1673
spec 1448 228 5846
spec 5845 206 5847
spec 5720 451 5848
spec 5572 263 5849
spec 5334 199 5850
spec 5140 310 5851
spec 4879 859 5852
spec 4571 411 5853
spec 4249 307 5854
spec 3869 1 5855
spec 3505 109 5856
spec 3175 17 5857
spec 2710 5 5858
= 8 451
imp 5860 76
all 5861
imp 5862 76
subst 5863 94 166 1673 1673
mp 2256 5859 5864
mp 2252 5865 1673
mp 2095 5866 1673
mp 2032 5867 1673
mp 1941 5868 1673
* 204 5
s 5870
= 413 5871
imp 5872 76
all 5873
imp 5874 76
* 1 5871
+ 5876 411
= 17 5877
imp 5878 76
all 5879
imp 5880 76
imp 5881 76
imp 5875 5882
imp 5883 76
= 2493 307
imp 5885 76
all 5886
imp 5887 76
imp 5888 164
= 1239 310
imp 5890 76
all 5891
imp 5892 76
= 1244 451
= 309 2955
imp 5895 76
all 5896
imp 5897 76
+ 2960 307
= 17 5899
imp 5900 76
all 5901
imp 5902 76
imp 5903 76
imp 5898 5904
imp 5905 76
imp 5906 76
imp 2953 5907
imp 5908 76
imp 5909 76
imp 262 5910
imp 5911 76
imp 5912 76
all 5913
imp 5914 76
imp 5915 76
all 5916
imp 5917 76
imp 5918 1307
imp 5919 76
imp 5920 76
imp 5894 5921
imp 5922 76
imp 5923 76
all 5924
imp 5925 76
imp 5926 76
all 5927
imp 5928 76
imp 5929 76
all 5930
imp 5931 76
imp 5932 76
all 5933
imp 5934 76
imp 5893 5935
imp 5936 76
imp 5889 5937
imp 5938 76
imp 5939 1330
imp 5940 76
imp 5941 76
imp 2552 5942
imp 5943 76
imp 5944 76
all 5945
imp 5946 76
imp 5947 76
all 5948
imp 5949 76
imp 5950 716
imp 5951 76
imp 5952 76
imp 385 5953
imp 5954 76
imp 5955 76
all 5956
imp 5957 76
imp 5958 76
all 5959
imp 5960 76
imp 491 5961
all 5962
imp 5963 76
imp 5884 5964
imp 5965 76
imp 5966 76
imp 351 5967
imp 5968 76
imp 5969 76
all 5970
imp 5971 76
imp 5972 76
all 5973
imp 5974 76
subst 5975 94 166 1673 1673
mp 1906 5869 5976
= 309 5871
imp 5978 76
all 5979
imp 5980 76
+ 5876 307
= 17 5982
imp 5983 76
all 5984
imp 5985 76
imp 5986 76
imp 5981 5987
imp 5988 76
imp 1232 5942
imp 5990 76
imp 5991 76
all 5992
imp 5993 76
imp 5994 76
all 5995
imp 5996 76
imp 5997 716
imp 5998 76
imp 5999 76
imp 385 6000
imp 6001 76
imp 6002 76
all 6003
imp 6004 76
imp 6005 76
all 6006
imp 6007 76
imp 491 6008
all 6009
imp 6010 76
imp 5989 6011
imp 6012 76
imp 6013 76
imp 351 6014
imp 6015 76
imp 6016 76
all 6017
imp 6018 76
imp 6019 76
all 6020
imp 6021 76
subst 6022 94 166 1673 1673
mp 1846 5977 6023
subst 1704 166 94 1708 6024
mp 1701 1673 6025
intro 6026
gen 6027
mp 1676 1698 6028
intro 6029
dne 6030
mp 1672 1673 6031
intro 6032
= 17 1
+ 1 1699
= 0 6035
= 1 5
= 190 307
imp 6038 76
all 6039
imp 6040 76
imp 6041 164
= 1239 0
imp 6043 76
all 6044
imp 6045 76
= 1244 0
= 142 0
imp 6048 76
all 6049
imp 6050 76
imp 6051 303
all 6052
all 6053
= 309 249
imp 6055 76
all 6056
imp 6057 76
+ 254 307
= 17 6059
imp 6060 76
all 6061
imp 6062 76
imp 6063 76
imp 6058 6064
imp 6065 76
imp 6066 76
imp 6054 6067
imp 6068 76
imp 6069 76
imp 262 6070
imp 6071 76
imp 6072 76
all 6073
imp 6074 76
imp 6075 76
all 6076
imp 6077 76
imp 6078 1307
imp 6079 76
imp 6080 76
imp 6047 6081
imp 6082 76
imp 6083 76
all 6084
imp 6085 76
imp 6086 76
all 6087
imp 6088 76
imp 6089 76
all 6090
imp 6091 76
imp 6092 76
all 6093
imp 6094 76
imp 6046 6095
imp 6096 76
imp 6042 6097
imp 6098 76
imp 6099 1330
imp 6100 76
imp 6101 76
imp 1393 6102
imp 6103 76
imp 6104 76
all 6105
imp 6106 76
imp 6107 76
all 6108
imp 6109 76
imp 6110 716
imp 6111 76
imp 6112 76
imp 385 6113
imp 6114 76
imp 6115 76
all 6116
imp 6117 76
imp 6118 76
all 6119
imp 6120 76
imp 1556 6121
all 6122
imp 6123 76
imp 1552 6124
imp 6125 76
imp 6126 76
imp 351 6127
imp 6128 76
imp 6129 76
all 6130
imp 6131 76
imp 6132 76
all 6133
imp 6134 76
imp 1742 6102
imp 6136 76
imp 6137 76
all 6138
imp 6139 76
imp 6140 76
all 6141
imp 6142 76
imp 6143 716
imp 6144 76
imp 6145 76
imp 385 6146
imp 6147 76
imp 6148 76
all 6149
imp 6150 76
imp 6151 76
all 6152
imp 6153 76
imp 1556 6154
all 6155
imp 6156 76
imp 1552 6157
imp 6158 76
imp 6159 76
imp 351 6160
imp 6161 76
imp 6162 76
all 6163
imp 6164 76
imp 6165 76
all 6166
imp 6167 76
imp 6168 164
imp 1232 1630
imp 6170 76
imp 6171 76
all 6172
imp 6173 76
imp 6174 76
all 6175
imp 6176 76
imp 6177 716
imp 6178 76
imp 6179 76
imp 385 6180
imp 6181 76
imp 6182 76
all 6183
imp 6184 76
imp 6185 76
all 6186
imp 6187 76
imp 1556 6188
all 6189
imp 6190 76
imp 1552 6191
imp 6192 76
imp 6193 76
imp 351 6194
imp 6195 76
imp 6196 76
all 6197
imp 6198 76
imp 6199 76
all 6200
imp 6201 76
imp 6202 164
all 6203
= 218 1564
imp 6205 76
all 6206
imp 6207 76
imp 6208 76
imp 1562 6209
imp 6210 76
imp 6211 1630
imp 6212 76
imp 6213 76
all 6214
imp 6215 76
imp 6216 76
all 6217
imp 6218 76
imp 6219 716
imp 6220 76
imp 6221 76
imp 385 6222
imp 6223 76
imp 6224 76
all 6225
imp 6226 76
imp 6227 76
all 6228
imp 6229 76
imp 1556 6230
all 6231
imp 6232 76
imp 1552 6233
imp 6234 76
imp 6235 76
imp 351 6236
imp 6237 76
imp 6238 76
all 6239
imp 6240 76
imp 6241 76
all 6242
imp 6243 76
imp 6244 164
all 6245
all 6246
spec 1667 307 1673
spec 6247 109 6248
spec 6204 0 6249
spec 6169 1 6250
= 198 5871
imp 6252 76
all 6253
imp 6254 76
+ 5876 109
= 17 6256
imp 6257 76
all 6258
imp 6259 76
imp 6260 76
imp 6255 6261
imp 6262 76
imp 1742 5942
imp 6264 76
imp 6265 76
all 6266
imp 6267 76
imp 6268 76
all 6269
imp 6270 76
imp 6271 716
imp 6272 76
imp 6273 76
imp 385 6274
imp 6275 76
imp 6276 76
all 6277
imp 6278 76
imp 6279 76
all 6280
imp 6281 76
imp 491 6282
all 6283
imp 6284 76
imp 6263 6285
imp 6286 76
imp 6287 76
imp 351 6288
imp 6289 76
imp 6290 76
all 6291
imp 6292 76
imp 6293 76
all 6294
imp 6295 76
subst 6296 17 0 1673 1673
mp 6135 6251 6297
refl 1
law 6299
subst 6037 1 0 6298 6300
* 1 109
+ 0 6302
= 0 6303
= 1 94
refl 17
law 6306
subst 6305 17 0 1673 6307
* 0 109
+ 0 6309
= 1 6310
* 0 94
+ 0 6312
= 6310 1
+ 0 0
add0 0
law 6316
= 6310 2
spec 49 94 1673
refl 6313
law 6320
subst 6318 6312 0 6319 6321
subst 6314 6315 0 6317 6322
subst 6311 6313 0 6323 6321
subst 6304 0 17 6308 6324
subst 6036 0 1 6301 6325
= 198 249
imp 6327 76
all 6328
imp 6329 76
+ 254 109
= 17 6331
imp 6332 76
all 6333
imp 6334 76
imp 6335 76
imp 6330 6336
imp 6337 76
imp 1232 6102
imp 6339 76
imp 6340 76
all 6341
imp 6342 76
imp 6343 76
all 6344
imp 6345 76
imp 6346 716
imp 6347 76
imp 6348 76
imp 385 6349
imp 6350 76
imp 6351 76
all 6352
imp 6353 76
imp 6354 76
all 6355
imp 6356 76
imp 1556 6357
all 6358
imp 6359 76
imp 6338 6360
imp 6361 76
imp 6362 76
imp 351 6363
imp 6364 76
imp 6365 76
all 6366
imp 6367 76
imp 6368 76
all 6369
imp 6370 76
imp 1873 6102
imp 6372 76
imp 6373 76
all 6374
imp 6375 76
imp 6376 76
all 6377
imp 6378 76
imp 6379 716
imp 6380 76
imp 6381 76
imp 385 6382
imp 6383 76
imp 6384 76
all 6385
imp 6386 76
imp 6387 76
all 6388
imp 6389 76
imp 1556 6390
all 6391
imp 6392 76
imp 1552 6393
imp 6394 76
imp 6395 76
imp 351 6396
imp 6397 76
imp 6398 76
all 6399
imp 6400 76
imp 6401 76
all 6402
imp 6403 76
imp 6404 164
imp 2552 1630
imp 6406 76
imp 6407 76
all 6408
imp 6409 76
imp 6410 76
all 6411
imp 6412 76
imp 6413 716
imp 6414 76
imp 6415 76
imp 385 6416
imp 6417 76
imp 6418 76
all 6419
imp 6420 76
imp 6421 76
all 6422
imp 6423 76
imp 1556 6424
all 6425
imp 6426 76
imp 1552 6427
imp 6428 76
imp 6429 76
imp 351 6430
imp 6431 76
imp 6432 76
all 6433
imp 6434 76
imp 6435 76
all 6436
imp 6437 76
imp 6438 164
all 6439
= 862 1564
imp 6441 76
all 6442
imp 6443 76
imp 6444 76
imp 1562 6445
imp 6446 76
imp 6447 1630
imp 6448 76
imp 6449 76
all 6450
imp 6451 76
imp 6452 76
all 6453
imp 6454 76
imp 6455 716
imp 6456 76
imp 6457 76
imp 385 6458
imp 6459 76
imp 6460 76
all 6461
imp 6462 76
imp 6463 76
all 6464
imp 6465 76
imp 1556 6466
all 6467
imp 6468 76
imp 1552 6469
imp 6470 76
imp 6471 76
imp 351 6472
imp 6473 76
imp 6474 76
all 6475
imp 6476 76
imp 6477 76
all 6478
imp 6479 76
imp 6480 164
all 6481
all 6482
spec 1667 859 1673
spec 6483 411 6484
spec 6440 0 6485
spec 6405 5 6486
imp 1873 5942
imp 6488 76
imp 6489 76
all 6490
imp 6491 76
imp 6492 76
all 6493
imp 6494 76
imp 6495 716
imp 6496 76
imp 6497 76
imp 385 6498
imp 6499 76
imp 6500 76
all 6501
imp 6502 76
imp 6503 76
all 6504
imp 6505 76
imp 491 6506
all 6507
imp 6508 76
imp 5989 6509
imp 6510 76
imp 6511 76
imp 351 6512
imp 6513 76
imp 6514 76
all 6515
imp 6516 76
imp 6517 76
all 6518
imp 6519 76
subst 6520 17 0 1673 1673
mp 6371 6487 6521
subst 6034 0 1671 6326 6522
mp 1672 1673 6523
intro 6524
mp 1669 6033 6525
intro 6526
dne 6527
intro 6528
intro 6529
intro 6530
gen 6531
gen 6532
gen 6533
intro 6534
intro 6535
intro 6536
intro 6537
gen 6538
gen 6539
gen 6540
gen 6541
gen 6542
gen 6543
gen 6544
gen 6545
gen 6546
gen 6547
intro 6548
intro 6549
* 189 17
s 6551
= 198 6552
imp 6553 76
all 6554
imp 6555 76
* 1 6552
+ 6557 109
= 94 6558
imp 6559 76
all 6560
imp 6561 76
imp 6562 76
imp 6556 6563
imp 6564 76
= 7 6552
imp 6566 76
all 6567
imp 6568 76
+ 6557 5
= 94 6570
imp 6571 76
all 6572
imp 6573 76
imp 6574 76
imp 6569 6575
imp 6576 76
= 94 1
imp 6577 6578
imp 6565 6579
* 189 94
s 6581
= 142 6582
imp 6583 76
all 6584
imp 6585 76
* 1 6582
+ 6587 17
= 109 6588
imp 6589 76
all 6590
imp 6591 76
imp 6592 76
imp 6586 6593
imp 6594 76
= 7 6582
imp 6596 76
all 6597
imp 6598 76
+ 6587 5
= 109 6600
imp 6601 76
all 6602
imp 6603 76
imp 6604 76
imp 6599 6605
imp 6606 76
imp 6607 86
imp 6595 6608
all 6609
= 411 378
imp 6611 76
all 6612
imp 6613 76
imp 6614 76
imp 376 6615
imp 6616 76
= 411 1526
imp 6618 76
all 6619
imp 6620 76
imp 6621 76
imp 1525 6622
imp 6623 76
imp 6624 86
imp 6617 6625
all 6626
all 6627
all 6628
spec 1539 5 1673
spec 6629 1 6630
spec 1537 0 6631
spec 6610 17 6632
spec 6580 0 6633
mp 1552 6634 1673
mp 351 6635 1673
intro 6636
mp 1651 1673 1673
intro 6638
intro 6639
mp 1653 1673 6640
intro 6641
dne 6642
mp 1651 6637 6643
intro 6644
mp 1552 1673 1673
intro 6646
intro 6647
mp 1653 1673 6648
intro 6649
dne 6650
mp 1552 6645 6651
intro 6652
mp 1654 1673 1673
intro 6654
intro 6655
mp 1656 1673 6656
intro 6657
dne 6658
mp 1654 6653 6659
intro 6660
mp 351 1673 1673
intro 6662
intro 6663
mp 1656 1673 6664
intro 6665
dne 6666
mp 351 6661 6667
intro 6668
mp 1657 6669 1673
mp 481 1673 6670
intro 6671
gen 6672
mp 1659 1673 6673
intro 6674
dne 6675
mp 482 1673 6676
intro 6677
gen 6678
mp 1662 1673 6679
intro 6680
dne 6681
intro 6682
gen 6683
gen 6684
gen 6685
gen 6686
mp 1668 6550 6687
intro 6688
* 372 1
+ 6690 5
= 6691 307
imp 6692 76
all 6693
imp 6694 76
imp 6695 76
imp 1525 6696
imp 6697 76
+ 6690 17
= 6699 307
imp 6700 76
all 6701
imp 6702 76
imp 6703 76
imp 376 6704
imp 6705 76
* 197 307
s 6707
= 205 6708
imp 6709 76
all 6710
imp 6711 76
* 6708 1
+ 6713 94
= 6714 411
imp 6715 76
all 6716
imp 6717 76
imp 6718 76
imp 6712 6719
imp 6720 76
= 7 6708
imp 6722 76
all 6723
imp 6724 76
+ 6713 5
= 6726 411
imp 6727 76
all 6728
imp 6729 76
imp 6730 76
imp 6725 6731
imp 6732 76
imp 6733 6034
imp 6721 6734
* 308 411
s 6736
= 142 6737
imp 6738 76
all 6739
imp 6740 76
* 6737 1
+ 6742 17
= 6743 859
imp 6744 76
all 6745
imp 6746 76
imp 6747 76
imp 6741 6748
imp 6749 76
= 7 6737
imp 6751 76
all 6752
imp 6753 76
+ 6742 5
= 6755 859
imp 6756 76
all 6757
imp 6758 76
imp 6759 76
imp 6754 6760
imp 6761 76
imp 6762 86
imp 6750 6763
all 6764
= 1482 310
imp 6766 76
all 6767
imp 6768 76
imp 6769 76
imp 1480 6770
imp 6771 76
= 1494 310
imp 6773 76
all 6774
imp 6775 76
imp 6776 76
imp 1493 6777
imp 6778 76
imp 6779 86
imp 6772 6780
all 6781
all 6782
spec 1506 109 1673
spec 6783 269 6784
spec 6765 5 6785
spec 6735 1 6786
* 1 6708
+ 6788 5
= 411 6789
imp 6790 76
all 6791
imp 6792 76
imp 6793 76
imp 6725 6794
imp 6795 76
imp 6796 6733
s 3165
= 7 6798
imp 6799 76
all 6800
imp 6801 76
* 1 6798
+ 6803 5
= 859 6804
imp 6805 76
all 6806
imp 6807 76
imp 6808 76
imp 6802 6809
imp 6810 76
* 6798 1
+ 6812 5
= 6813 859
imp 6814 76
all 6815
imp 6816 76
imp 6817 76
imp 6802 6818
imp 6819 76
imp 6811 6820
all 6821
= 310 276
imp 6823 76
all 6824
imp 6825 76
imp 6826 76
imp 274 6827
imp 6828 76
= 1509 310
imp 6830 76
all 6831
imp 6832 76
imp 6833 76
imp 274 6834
imp 6835 76
imp 6829 6836
all 6837
all 6838
spec 1520 109 1673
spec 6839 94 6840
spec 6822 17 6841
spec 6797 5 6842
mp 385 6843 1673
mp 6706 6787 6844
spec 6797 1 6842
mp 1533 6846 1673
mp 6698 6845 6847
intro 6848
intro 6849
gen 6850
gen 6851
gen 6852
gen 6853
gen 6854
mp 1540 6689 6855
intro 6856
mp 274 1673 1673
intro 6858
intro 6859
mp 282 1673 6860
intro 6861
dne 6862
mp 274 1673 6863
mp 280 1673 1673
intro 6865
intro 6866
mp 282 1673 6867
intro 6868
dne 6869
spec 6701 1 1673
* 372 5
+ 6872 17
= 6873 1
= 1 307
refl 109
law 6876
subst 6875 109 276 1673 6877
= 6873 42
= 6690 377
spec 59 270 1673
spec 6880 1 6881
refl 1509
law 6883
subst 6879 1508 275 6882 6884
subst 6874 276 109 6878 6885
mp 1510 6871 6886
intro 6887
mp 6703 1673 6888
intro 6889
gen 6890
mp 279 6870 6891
intro 6892
dne 6893
mp 1513 6864 6894
intro 6895
intro 6896
gen 6897
gen 6898
gen 6899
gen 6900
mp 1521 6857 6901
intro 6902
imp 1467 76
all 6904
= 94 17
+ 1462 17
= 1463 6907
+ 1 109
+ 1 94
= 6909 6910
= 109 94
imp 6911 6912
+ 1 307
= 6914 13
= 307 5
imp 6915 6916
all 6917
spec 46 94 1673
spec 6918 17 6919
spec 6913 1462 6920
* 308 17
+ 6922 109
= 6923 1
= 411 1
* 308 1
+ 6926 94
+ 6922 94
= 6927 6928
= 1 17
= 8 94
imp 6931 76
all 6932
imp 6933 76
imp 6934 6034
imp 103 6935
spec 187 5 1673
spec 6936 1 6937
= 205 308
imp 6939 76
all 6940
imp 6941 76
= 198 412
imp 6943 76
all 6944
imp 6945 76
* 308 5
+ 6947 94
= 6948 411
+ 6926 109
= 6950 411
imp 6951 177
imp 6949 6952
imp 6946 6953
= 309 860
imp 6955 76
all 6956
imp 6957 76
+ 603 109
= 6959 859
* 412 1
+ 6961 307
= 6962 859
imp 6963 177
imp 6960 6964
imp 6958 6965
all 6966
= 413 311
imp 6968 76
all 6969
imp 6970 76
* 860 5
+ 6972 307
= 6973 310
* 860 1
+ 6975 17
= 6976 310
imp 6977 177
imp 6974 6978
imp 6971 6979
all 6980
all 6981
= 198 898
imp 6983 76
all 6984
imp 6985 76
+ 352 94
= 6987 199
* 311 1
+ 6989 17
= 6990 199
imp 6991 177
imp 6988 6992
imp 6986 6993
all 6994
all 6995
all 6996
= 1463 263
= 1466 263
imp 6999 177
imp 6998 7000
imp 1461 7001
all 7002
all 7003
all 7004
all 7005
spec 1475 307 1673
spec 7006 109 7007
spec 6997 17 7008
spec 6982 94 7009
spec 6967 1 7010
spec 6954 5 7011
mp 6942 7012 1673
mp 1467 7013 1673
mp 1464 7014 1673
mp 90 6938 7015
= 309 412
imp 7017 76
all 7018
imp 7019 76
= 6923 411
= 6927 411
imp 7022 6934
imp 7021 7023
imp 7020 7024
= 413 860
imp 7026 76
all 7027
imp 7028 76
+ 603 307
= 7030 859
+ 6961 109
= 7032 859
imp 7033 177
imp 7031 7034
imp 7029 7035
all 7036
= 861 311
imp 7038 76
all 7039
imp 7040 76
+ 6972 411
= 7042 310
imp 7043 6978
imp 7041 7044
all 7045
all 7046
spec 6997 94 7008
spec 7047 17 7048
spec 7037 5 7049
spec 7025 1 7050
mp 1461 7051 1673
mp 1464 7052 1673
mp 1467 7053 1673
mp 177 7016 7054
refl 5
law 7056
subst 6930 5 1 7055 7057
subst 6037 1 5 7058 6300
refl 6907
law 7060
subst 6929 5 1 7059 7061
= 1 6948
refl 1466
law 7064
subst 7063 1466 307 1673 7065
subst 6925 1466 6907 7062 7066
subst 6924 307 6907 7067 1673
mp 6908 6921 7068
mp 6906 1673 7069
intro 7070
gen 7071
mp 6905 1673 7072
intro 7073
dne 7074
mp 37 1673 7075
intro 7076
gen 7077
mp 1485 1673 7078
intro 7079
dne 7080
intro 7081
mp 1498 1673 1673
intro 7083
intro 7084
mp 1500 1673 7085
intro 7086
dne 7087
mp 1498 7082 7088
intro 7089
mp 1493 1673 1673
intro 7091
intro 7092
mp 1500 1673 7093
intro 7094
dne 7095
mp 1493 7090 7096
intro 7097
mp 1501 7098 1673
intro 7099
mp 1486 1673 1673
intro 7101
intro 7102
mp 1488 1673 7103
intro 7104
dne 7105
mp 1486 7100 7106
intro 7107
mp 1480 1673 1673
intro 7109
intro 7110
mp 1488 1673 7111
intro 7112
dne 7113
mp 1480 7108 7114
intro 7115
mp 1489 7116 1673
intro 7117
intro 7118
gen 7119
gen 7120
gen 7121
gen 7122
mp 1507 6903 7123
intro 7124
s 6923
+ 7126 1
= 7127 6923
imp 7128 76
all 7129
imp 7130 76
spec 154 1463 1673
+ 6948 1
= 7133 6923
imp 7134 76
all 7135
imp 7136 76
= 7127 6948
imp 7138 76
all 7139
imp 7140 76
* 412 94
+ 7142 307
s 7143
+ 7144 1
* 412 17
+ 7146 109
= 7145 7147
imp 7148 76
all 7149
imp 7150 76
+ 7147 1
= 7152 5
imp 7153 76
all 7154
imp 7155 76
= 7145 5
imp 7157 76
all 7158
imp 7159 76
imp 7156 7160
imp 7151 7161
* 860 109
+ 7163 411
s 7164
+ 7165 1
= 7166 17
imp 7167 76
all 7168
imp 7169 76
= 7166 5
imp 7171 76
all 7172
imp 7173 76
imp 90 7174
imp 7170 7175
all 7176
s 1463
spec 107 7178 1673
spec 7177 1466 7179
spec 7162 1463 7180
+ 6922 308
+ 7182 1
= 7183 6948
imp 7184 76
all 7185
imp 7186 76
= 7127 7182
imp 7188 76
all 7189
imp 7190 76
+ 7142 412
= 7145 7192
imp 7193 76
all 7194
imp 7195 76
+ 7192 1
= 7197 5
imp 7198 76
all 7199
imp 7200 76
imp 7201 7160
imp 7196 7202
+ 1462 197
spec 7177 7204 7179
spec 7203 1466 7205
+ 6922 197
+ 7207 1
= 7208 7182
imp 7209 76
all 7210
imp 7211 76
= 7127 7207
imp 7213 76
all 7214
imp 7215 76
+ 7142 308
= 7145 7217
imp 7218 76
all 7219
imp 7220 76
+ 7217 1
= 7222 5
imp 7223 76
all 7224
imp 7225 76
imp 7226 7160
imp 7221 7227
+ 1462 204
spec 7177 7229 7179
spec 7228 7204 7230
= 7178 7229
= 7126 1
imp 7233 7160
spec 92 7178 1673
spec 7234 7229 7235
= 1 7207
addS 1462 94
law 7238
refl 7229
law 7240
subst 7237 7229 7178 7239 7241
mp 7232 7236 7242
mp 7216 7231 7243
+ 6922 1
= 7245 6922
imp 7246 76
all 7247
imp 7248 76
+ 7142 1
= 7250 7142
imp 7251 76
all 7252
imp 7253 76
= 309 5
imp 7255 76
all 7256
imp 7257 76
+ 7142 5
= 7222 7259
imp 7260 76
all 7261
imp 7262 76
imp 7258 7263
imp 7254 7264
+ 7163 1
= 7266 7163
imp 7267 76
all 7268
imp 7269 76
+ 7163 17
+ 7271 1
+ 7163 5
= 7272 7273
imp 7274 76
all 7275
imp 7276 76
imp 90 7277
imp 7270 7278
all 7279
* 311 307
+ 7281 1
= 7282 94
imp 7283 76
all 7284
imp 7285 76
+ 7281 17
+ 7287 1
= 7288 117
imp 7289 76
all 7290
imp 7291 76
imp 90 7292
imp 7286 7293
all 7294
all 7295
spec 126 1462 1673
spec 7296 1462 7297
spec 7280 204 7298
spec 7265 197 7299
spec 79 1462 1673
mp 7249 7300 7301
mp 1461 7302 1673
mp 7212 7244 7303
mp 7191 7206 7304
+ 6947 1
= 7306 6948
imp 7307 76
all 7308
imp 7309 76
= 7183 6947
imp 7311 76
all 7312
imp 7313 76
= 7197 7146
imp 7315 76
all 7316
imp 7317 76
+ 7146 1
= 7319 5
imp 7320 76
all 7321
imp 7322 76
imp 7323 7201
imp 7318 7324
+ 7163 860
+ 7326 1
= 7327 17
imp 7328 76
all 7329
imp 7330 76
= 7327 5
imp 7332 76
all 7333
imp 7334 76
imp 90 7335
imp 7331 7336
all 7337
spec 107 7204 1673
spec 7338 1465 7339
spec 7325 1466 7340
* 308 141
+ 7342 1
= 7343 6947
imp 7344 76
all 7345
imp 7346 76
= 7183 7342
imp 7348 76
all 7349
imp 7350 76
* 412 204
= 7197 7352
imp 7353 76
all 7354
imp 7355 76
+ 7352 1
= 7357 5
imp 7358 76
all 7359
imp 7360 76
imp 7361 7201
imp 7356 7362
* 197 6
spec 7338 7364 7339
spec 7363 1465 7365
= 7204 7364
= 7182 1
imp 7368 7201
spec 92 7204 1673
spec 7369 7364 7370
= 1 7342
mulS 197 5
law 7373
refl 7364
law 7375
subst 7372 7364 7204 7374 7376
mp 7367 7371 7377
mp 7351 7366 7378
= 309 308
imp 7380 76
all 7381
imp 7382 76
= 413 412
imp 7384 76
all 7385
imp 7386 76
= 205 5
imp 7388 76
all 7389
imp 7390 76
= 7357 603
imp 7392 76
all 7393
imp 7394 76
imp 7391 7395
imp 7387 7396
= 861 860
imp 7398 76
all 7399
imp 7400 76
* 860 17
+ 7402 1
= 7403 6972
imp 7404 76
all 7405
imp 7406 76
imp 90 7407
imp 7401 7408
all 7409
= 2493 94
imp 7411 76
all 7412
imp 7413 76
* 311 17
+ 7415 1
= 7416 130
imp 7417 76
all 7418
imp 7419 76
imp 90 7420
imp 7414 7421
all 7422
all 7423
spec 139 197 1673
spec 7424 197 7425
spec 7410 6 7426
spec 7397 1 7427
spec 79 197 1673
mp 7383 7428 7429
mp 159 7430 1673
mp 7347 7379 7431
mp 7314 7341 7432
= 1466 1466
spec 7308 17 1673
mp 7434 7435 7065
intro 7436
mp 7310 7433 7437
mp 7187 7305 7438
mp 7141 7181 7439
= 1466 1463
= 6948 1
imp 7442 7156
spec 92 1466 1673
spec 7443 1463 7444
= 1 6923
refl 1463
law 7447
subst 7446 1463 307 1673 7448
subst 7442 307 1463 7449 1673
mp 7441 7445 7450
mp 7137 7440 7451
mp 7131 7132 7452
intro 7453
imp 177 76
spec 1456 1 1673
spec 1455 5 7456
mp 7455 7457 1673
mp 159 7454 7458
intro 7459
dne 7460
intro 7461
intro 7462
intro 7463
gen 7464
gen 7465
gen 7466
gen 7467
gen 7468
gen 7469
mp 1476 7125 7470
intro 7471
imp 6037 76
spec 183 1 1673
spec 182 5 7474
imp 103 76
imp 7476 6934
spec 179 5 1673
spec 7477 1 7478
mp 173 7479 1673
mp 177 7475 7480
imp 6034 103
spec 92 5 1673
spec 7482 1 7483
subst 6037 1 5 1673 6300
mp 86 7484 7485
mp 90 1673 7486
intro 7487
mp 7473 7481 7488
intro 7489
gen 7490
gen 7491
mp 1457 7472 7492
intro 7493
intro 1673
mp 1450 7494 7495
intro 7496
spec 171 1 1673
imp 194 1685
spec 162 0 1673
spec 7499 1 7500
mp 194 7501 1673
subst 6037 1 0 1673 6300
mp 1684 7502 7503
intro 7504
mp 165 7498 7505
intro 7506
gen 7507
mp 196 7497 7508
intro 7509
= 142 17
imp 7511 76
all 7512
imp 7513 76
spec 154 5 1673
= 205 17
imp 7516 76
all 7517
imp 7518 76
imp 90 7391
imp 7519 7520
= 198 17
imp 7522 76
all 7523
imp 7524 76
= 198 5
imp 7526 76
all 7527
imp 7528 76
imp 90 7529
imp 7525 7530
all 7531
spec 107 6 1673
spec 7532 1 7533
spec 7521 5 7534
imp 6034 76
imp 7536 7391
imp 103 7537
spec 183 5 1673
spec 7538 1 7539
mp 90 7540 1673
mp 160 7541 1673
mp 159 7535 7542
mp 177 7543 1673
mp 7514 7515 7544
intro 7545
dne 7546
intro 7547
intro 7548
gen 7549
gen 7550
mp 188 7510 7551
intro 7552
mp 165 7498 1673
= 198 94
imp 7555 76
all 7556
imp 7557 76
spec 7556 1 1673
+ 197 5
= 7560 1
= 1 115
refl 117
law 7563
subst 7562 117 17 1673 7564
subst 6305 17 117 7565 6307
= 7560 110
subst 6930 5 166 1673 7057
+ 189 6910
+ 94 166
+ 109 6
= 1 7571
= 7571 1
+ 94 190
+ 189 5
+ 109 7575
= 7576 1
+ 189 95
+ 189 803
= 7579 190
= 110 6909
spec 15 94 1673
spec 7581 1 7582
refl 7578
law 7584
subst 7580 95 6910 7583 7585
+ 109 190
+ 189 110
= 7587 7588
+ 307 8
+ 5 1239
= 7590 7591
all 7592
spec 34 94 1673
spec 7593 189 7594
spec 7589 1 7595
subst 7577 7578 7569 7586 7596
= 7571 110
= 6 1
+ 1 189
spec 15 1 1673
spec 14 189 7601
+ 5 189
= 1 7603
= 7603 1
+ 1 0
s 7606
+ 5 0
s 7608
= 7609 166
add0 1
law 7611
refl 7607
law 7613
subst 7610 7606 1 7612 7614
addS 1 0
law 7616
subst 7605 7607 166 7615 7617
refl 7600
law 7619
subst 7604 7600 166 7618 7620
subst 7599 7600 190 7602 7621
refl 7570
law 7623
subst 7598 166 190 7622 7624
subst 7573 7574 7569 7597 7625
subst 7572 7570 7569 7626 7624
+ 189 94
+ 7628 1
+ 189 109
+ 7630 5
= 7631 1
+ 7630 1
= 7633 7588
+ 7575 1
+ 189 8
= 7635 7636
all 7637
spec 23 189 1673
spec 7638 94 7639
spec 7634 1 7640
subst 7632 7578 7569 7586 7641
= 7560 13
= 197 1
+ 94 189
spec 7581 189 7582
+ 109 189
= 1 7647
= 7647 1
+ 94 0
s 7650
+ 109 0
s 7652
= 7653 166
add0 94
law 7655
refl 7651
law 7657
subst 7654 7650 94 7656 7658
addS 94 0
law 7660
subst 7649 7651 204 7659 7661
refl 7645
law 7663
subst 7648 7645 204 7662 7664
subst 7644 7645 7628 7646 7665
refl 205
law 7667
subst 7643 204 7628 7666 7668
subst 7561 7629 7569 7642 7669
subst 7561 7569 7570 7627 7670
subst 7567 166 5 7568 7671
subst 7561 117 17 7566 7672
mp 7516 7559 7673
intro 7674
mp 7558 1673 7675
intro 7676
gen 7677
mp 169 7554 7678
intro 7679
dne 7680
mp 7519 1673 7681
intro 7682
= 94 95
= 1 7650
+ 17 0
add0 17
law 7687
refl 7686
law 7689
subst 7685 7686 17 7688 7690
subst 7684 0 1 7503 7691
subst 6578 25 5 1673 7692
mp 37 1673 7693
intro 7694
dne 7695
mp 7519 1673 7696
intro 7697
mp 165 7683 7698
intro 7699
dne 7700
mp 7519 1673 7701
intro 7702
gen 7703
mp 89 1673 7704
intro 7705
dne 7706
intro 7707
intro 7708
gen 7709
gen 7710
mp 184 7553 7711
intro 7712
imp 159 76
= 8 141
imp 7715 76
all 7716
imp 7717 76
imp 7714 7718
all 7719
imp 179 7720
all 7721
imp 84 76
= 8 0
imp 7724 76
all 7725
imp 7726 76
imp 7723 7727
all 7728
ind 179
spec 84 1 1673
mp 84 1673 7731
intro 7732
dne 7733
intro 7734
gen 7735
mp 7729 7730 7736
= 25 204
imp 7738 76
all 7739
imp 7740 76
= 8 197
imp 7742 76
all 7743
imp 7744 76
spec 148 1 1673
spec 147 17 7746
= 110 5
imp 7748 76
all 7749
imp 7750 76
imp 7751 76
= 8 109
imp 7753 76
all 7754
imp 7755 76
imp 7752 7756
spec 7757 1 1673
= 198 6
imp 7759 76
all 7760
imp 7761 76
imp 7751 7762
spec 148 17 1673
spec 7763 1 7764
mp 103 7765 1673
subst 7529 166 5 7568 7766
mp 7519 1673 7767
intro 7768
mp 7476 7758 7769
mp 6934 7747 7770
subst 7745 166 5 7568 7771
mp 7741 1673 7772
intro 7773
gen 7774
mp 169 7554 7775
intro 7776
dne 7777
mp 7718 1673 7778
intro 7779
= 8 204
imp 7781 76
all 7782
imp 7783 76
spec 84 6 1673
subst 7784 0 1 7503 7785
mp 7718 1673 7786
intro 7787
mp 165 7780 7788
intro 7789
dne 7790
intro 7791
gen 7792
intro 7793
gen 7794
mp 7722 7737 7795
mp 180 7713 7796
intro 7797
= 166 0
imp 7799 76
= 6 166
imp 7801 76
all 7802
imp 7803 76
imp 7800 7804
imp 171 7805
all 7806
= 0 0
imp 7808 76
= 0 166
imp 7810 76
all 7811
imp 7812 76
imp 7809 7813
ind 171
mp 7808 1673 1693
intro 7816
dne 7817
intro 7818
mp 7814 7815 7819
= 166 166
spec 7802 1 1673
refl 166
law 7823
mp 7821 7822 7824
intro 7825
intro 7826
intro 7827
gen 7828
mp 7807 7820 7829
mp 172 7798 7830
intro 7831
mp 159 7535 1673
spec 92 1 1673
spec 91 5 7834
subst 6930 5 1 1673 7057
mp 6037 7835 7836
mp 177 7833 7837
mp 7514 7515 7838
intro 7839
intro 7840
gen 7841
gen 7842
mp 163 7832 7843
intro 7844
nz 1
law 7846
+ 5 166
= 7848 7608
+ 1 6
= 7850 7606
= 6 0
imp 7851 7852
+ 1 141
= 7854 13
= 141 5
imp 7855 7856
all 7857
spec 46 166 1673
spec 7858 0 7859
spec 7853 5 7860
+ 17 6
= 7862 1
+ 141 5
= 7864 1
= 1 7686
add0 5
law 7867
refl 7608
law 7869
subst 7866 7608 5 7868 7870
subst 7865 5 7608 7871 1673
+ 189 13
= 1 7864
+ 189 17
+ 7875 5
= 7876 1
+ 189 18
= 7878 190
= 25 42
spec 15 5 1673
spec 7880 1 7881
refl 7636
law 7883
subst 7879 8 13 7882 7884
+ 7875 1
+ 189 25
= 7886 7887
spec 7638 5 7639
spec 7888 1 7889
subst 7877 7636 7873 7885 7890
= 7864 13
= 141 1
spec 7880 189 7881
+ 17 189
= 1 7895
= 7895 1
s 7686
= 7898 166
refl 7609
law 7900
subst 7899 7608 5 7868 7901
addS 5 0
law 7903
subst 7897 7609 6 7902 7904
refl 7603
law 7906
subst 7896 7603 6 7905 7907
subst 7893 7603 7575 7894 7908
refl 7
law 7910
subst 7892 6 7575 7909 7911
subst 7865 7635 7873 7891 7912
subst 7874 7 7873 7913 7911
+ 5 190
+ 17 7575
= 7916 1
+ 17 190
= 7918 7887
+ 94 8
+ 5 95
= 7920 7921
all 7922
spec 34 5 1673
spec 7923 189 7924
spec 7919 1 7925
subst 7917 7636 7873 7885 7926
= 7862 25
refl 7848
law 7929
subst 7928 166 190 7622 7930
subst 7863 7915 7873 7927 7931
subst 7863 7873 7 7914 7932
subst 7863 7 7608 7872 7933
mp 7849 7861 7934
mp 7799 7847 7935
mp 76 1673 7936
intro 7937
gen 7938
mp 152 1673 7939
intro 7940
dne 7941
intro 7942
gen 7943
mp 155 7845 7944
intro 7945
= 205 141
imp 7947 76
all 7948
imp 7949 76
spec 7948 1 1673
+ 204 5
= 7952 166
= 1 117
refl 25
law 7955
subst 7954 25 5 1673 7956
subst 6930 5 25 7957 7057
= 7952 1
+ 189 42
s 25
s 117
= 1 7962
= 7962 1
+ 42 189
+ 5 94
+ 7966 189
= 7967 1
+ 1 7875
= 7915 7636
spec 34 1 1673
spec 33 189 7971
spec 7970 17 7972
+ 1 7895
+ 5 7645
= 7975 8
= 95 6910
spec 15 17 1673
spec 7977 189 7978
refl 7974
law 7980
subst 7976 7895 7875 7979 7981
+ 7966 1
= 7983 7921
spec 23 1 1673
spec 22 17 7985
spec 7984 189 7986
subst 7968 7974 7969 7982 7987
subst 7968 7969 7960 7973 7988
s 42
= 1 7967
+ 42 0
s 7992
+ 7966 0
s 7994
= 7995 166
add0 42
law 7997
refl 7993
law 7999
subst 7996 7992 42 7998 8000
addS 42 0
law 8002
subst 7968 7993 7990 8001 8003
refl 7965
law 8005
subst 7991 7965 7990 8004 8006
= 7962 166
spec 7977 1 7978
refl 7961
law 8010
subst 8008 25 42 8009 8011
subst 7964 7990 7965 8007 8012
subst 7964 7965 7960 7989 8013
subst 7963 7961 7960 8014 8011
+ 7628 5
= 8016 1
+ 189 117
= 8018 190
refl 7887
law 8020
subst 8019 25 42 8009 8021
= 7629 7578
spec 7638 17 7639
spec 8023 1 8024
subst 8017 7887 7960 8022 8025
= 7952 13
= 204 1
= 1 7645
= 7645 1
= 7651 166
refl 7898
law 8032
subst 8031 7686 17 7688 8033
addS 17 0
law 8035
subst 8030 7898 141 8034 8036
refl 7895
law 8038
subst 8029 7895 141 8037 8039
subst 8028 7895 7875 7979 8040
refl 142
law 8042
subst 8027 141 7875 8041 8043
subst 7959 7886 7960 8026 8044
subst 7959 7960 7961 8015 8045
subst 7953 25 5 7958 8046
mp 143 7951 8047
intro 8048
mp 7950 1673 8049
intro 8050
gen 8051
mp 89 1673 8052
intro 8053
dne 8054
intro 8055
gen 8056
gen 8057
mp 149 7946 8058
intro 8059
* 307 94
+ 8061 1
= 8062 128
imp 8063 76
all 8064
imp 8065 76
* 411 109
+ 8067 1
= 8068 8061
imp 8069 76
all 8070
imp 8071 76
* 5 94
* 109 1
+ 8073 8074
+ 8061 8075
= 8076 128
spec 8070 8075 1673
* 17 109
+ 8079 57
+ 8067 8080
* 1 94
= 8081 8082
+ 307 5
+ 411 17
= 1 8085
refl 8084
law 8087
subst 8086 8084 109 1673 8088
subst 6875 109 8084 8089 6877
* 8085 5
+ 8079 8091
+ 8067 8092
* 8085 1
= 8093 8094
= 1 803
refl 95
law 8097
subst 8096 95 17 1673 8098
subst 6305 17 95 8099 6307
= 8093 1
* 94 307
+ 8073 8102
+ 1702 8103
+ 57 8104
* 8084 95
* 8085 803
= 1 8107
= 8107 1
+ 5 307
* 8110 6910
+ 17 411
+ 5 109
* 8112 8113
= 8114 1
+ 57 8073
+ 1702 8102
+ 8116 8117
* 5 17
+ 8119 8079
* 5 411
* 109 411
+ 8121 8122
+ 8120 8123
= 8124 1
+ 8073 8117
+ 57 8126
+ 8079 8123
+ 8119 8128
+ 8119 1
= 8129 8130
+ 8121 1
+ 8079 8132
+ 8079 1
+ 8121 8134
= 8133 8135
+ 8102 8
+ 8102 1
+ 5 8138
= 8137 8139
all 8140
spec 34 8073 1673
spec 8141 1702 8142
spec 8136 8102 8143
refl 8127
law 8145
subst 8131 8126 8104 8144 8146
+ 8120 1
+ 8119 8134
= 8148 8149
+ 1670 5
+ 8151 1
+ 1670 8
= 8152 8153
all 8154
spec 23 57 1673
spec 8155 8073 8156
spec 8150 8117 8157
subst 8125 8127 8105 8147 8158
* 5 6910
* 307 6910
+ 8160 8161
* 17 8113
* 411 8113
+ 8163 8164
= 8165 1
+ 8116 8161
+ 8120 8164
= 8168 8148
= 8164 1
* 307 1
+ 8171 8061
* 411 5
+ 8173 8067
= 8174 1
+ 1702 8061
+ 8121 8067
= 8177 8132
* 411 1
* 1 411
= 8179 8180
spec 59 307 1673
spec 8181 94 8182
refl 8176
law 8184
subst 8178 8061 8102 8183 8185
+ 1 8067
= 8174 8187
spec 8181 1 8182
refl 8172
law 8190
subst 8188 8171 1702 8189 8191
subst 8175 8176 8117 8186 8192
* 411 8
+ 8173 8179
= 8194 8195
* 859 8
* 859 5
* 859 1
+ 8198 8199
= 8197 8200
all 8201
spec 67 307 1673
spec 8202 1 8203
spec 8196 94 8204
subst 8170 8172 8117 8193 8205
refl 8167
law 8207
subst 8169 8161 8117 8206 8208
+ 1 8164
= 8165 8210
= 8163 1
+ 52 8073
+ 62 8079
+ 1 8079
= 8214 8215
* 1 17
= 63 8217
spec 59 5 1673
spec 8218 1 8219
refl 8213
law 8221
subst 8216 52 57 8220 8222
* 94 8
* 94 1
+ 130 8225
= 8224 8226
all 8227
spec 67 5 1673
spec 8228 1 8229
spec 65 94 8230
subst 8212 8213 8116 8223 8231
refl 8162
law 8233
subst 8211 8160 8116 8232 8234
subst 8166 8167 8118 8209 8235
* 8112 1
+ 63 8179
= 8237 8238
* 117 1
+ 8225 52
= 8240 8241
all 8242
spec 73 5 1673
spec 8243 307 8244
spec 8239 6910 8245
subst 8115 8162 8118 8236 8246
subst 8115 8118 8105 8159 8247
* 8110 95
* 8112 803
= 8250 8237
refl 8249
law 8252
subst 8251 95 6910 7583 8253
* 1 803
= 8107 8255
+ 411 1
+ 1 411
= 8257 8258
spec 15 307 1673
spec 8259 5 8260
refl 8106
law 8262
subst 8256 8084 8110 8261 8263
subst 8109 8249 8111 8254 8264
subst 8109 8111 8105 8248 8265
subst 8108 8106 8105 8266 8263
+ 1702 8073
+ 57 8268
+ 8102 8269
+ 8121 8079
+ 8119 8271
+ 8122 8272
= 8273 1
+ 8102 8268
+ 57 8275
+ 8122 8271
+ 8119 8277
= 8278 8130
= 8277 1
+ 8102 8073
+ 1702 8281
+ 8122 8079
+ 8121 8283
= 8284 8132
+ 8122 1
+ 1 8122
= 8286 8287
spec 15 8102 1673
spec 8288 8073 8289
refl 8282
law 8291
subst 8285 8281 8103 8290 8292
+ 8122 8132
+ 8121 8286
= 8294 8295
* 307 859
+ 8297 8
+ 8297 1
+ 5 8299
= 8298 8300
all 8301
spec 34 8102 1673
spec 8302 1702 8303
spec 8296 8073 8304
subst 8280 8282 8104 8293 8305
refl 8276
law 8307
subst 8279 8275 8104 8306 8308
+ 8122 8130
+ 8119 8286
= 8310 8311
spec 8302 57 8303
spec 8312 8268 8313
subst 8274 8276 8105 8309 8314
* 8084 1
+ 8073 8316
+ 8102 8317
+ 8122 8092
= 8319 8286
= 8092 1
+ 57 1702
+ 8073 8322
+ 8119 8121
+ 8079 8324
= 8325 1
+ 8073 1702
+ 57 8327
+ 8079 8121
+ 8119 8329
= 8330 8130
= 8134 8215
spec 15 8073 1673
spec 8332 1702 8333
refl 8328
law 8335
subst 8331 8327 8268 8334 8336
+ 8079 8130
= 8338 8149
spec 8141 57 8142
spec 8339 1702 8340
subst 8326 8328 8269 8337 8341
= 8092 8134
= 8091 1
* 8110 1
* 8112 5
= 8346 1
+ 52 8171
+ 62 8173
= 8349 1
+ 57 8171
+ 8119 8173
= 8352 8130
refl 8351
law 8354
subst 8353 8171 1702 8189 8355
+ 1 8173
= 8349 8357
refl 8348
law 8359
subst 8358 52 57 8220 8360
subst 8350 8351 8322 8356 8361
spec 8239 1 8245
subst 8347 8348 8322 8362 8363
= 8091 57
refl 8316
law 8366
subst 8365 8084 8110 8261 8367
subst 8344 8345 8322 8364 8368
refl 8317
law 8370
subst 8343 8316 8322 8369 8371
subst 8321 8323 8269 8342 8372
refl 8318
law 8374
subst 8320 8317 8269 8373 8375
+ 1 8092
= 8093 8377
+ 8061 8317
refl 8379
law 8380
subst 8378 8061 8102 8183 8381
subst 8101 8318 8270 8376 8382
subst 8101 8270 8105 8315 8383
subst 8101 8105 8106 8267 8384
subst 8095 95 17 8100 8385
subst 8083 8084 109 8090 8386
mp 8077 8078 8387
intro 8388
mp 8072 1673 8389
intro 8390
gen 8391
mp 98 1673 8392
intro 8393
dne 8394
mp 8066 1673 8395
intro 8396
gen 8397
mp 113 1673 8398
intro 8399
dne 8400
intro 8401
intro 8402
gen 8403
gen 8404
gen 8405
gen 8406
mp 140 8060 8407
intro 8408
+ 307 94
+ 8410 1
= 8411 115
imp 8412 76
all 8413
imp 8414 76
+ 411 109
+ 8416 1
= 8417 8410
imp 8418 76
all 8419
imp 8420 76
+ 8410 8
= 8422 115
spec 8419 8 1673
+ 8416 18
= 8425 6910
+ 8085 1
= 8425 8427
= 8425 1
+ 94 307
+ 5 8430
+ 1 8431
+ 8084 95
+ 8085 803
= 1 8434
= 8434 1
+ 8110 6910
+ 8112 8113
= 8438 1
+ 1 8430
+ 5 8440
spec 7923 1 7924
spec 32 8430 8442
+ 307 6910
+ 5 8444
+ 411 8113
+ 17 8446
= 8447 25
= 8446 1
+ 1 8410
+ 5 8416
= 8451 8
spec 8259 94 8260
refl 8450
law 8454
subst 8452 8410 8430 8453 8455
+ 411 8
+ 5 8257
= 8457 8458
+ 859 8
+ 5 955
= 8460 8461
all 8462
spec 34 307 1673
spec 8463 1 8464
spec 8459 94 8465
subst 8449 8450 8440 8456 8466
refl 8445
law 8468
subst 8448 8444 8440 8467 8469
+ 8112 1
+ 17 8257
= 8471 8472
+ 117 1
= 8474 7920
all 8475
spec 23 5 1673
spec 8476 307 8477
spec 8473 6910 8478
subst 8439 8445 8441 8470 8479
subst 8439 8441 8432 8443 8480
+ 8110 95
+ 8112 803
= 8483 8471
refl 8482
law 8485
subst 8484 95 6910 7583 8486
+ 1 803
= 8434 8488
refl 8433
law 8490
subst 8489 8084 8110 8261 8491
subst 8436 8482 8437 8487 8492
subst 8436 8437 8432 8481 8493
subst 8435 8433 8432 8494 8491
+ 8430 13
+ 109 411
+ 5 17
+ 8497 8498
= 8499 1
+ 1 8110
+ 94 8501
+ 5 8112
+ 109 8503
= 8504 1
+ 94 8110
+ 1 8506
+ 109 8112
+ 5 8508
= 8509 8
+ 109 25
+ 17 110
= 8511 8512
spec 7593 5 7594
spec 8513 307 8514
refl 8507
law 8516
subst 8510 8506 8431 8515 8517
+ 109 8
+ 5 110
= 8519 8520
spec 7593 1 7594
spec 8521 8110 8522
subst 8505 8507 8432 8518 8523
+ 307 13
+ 94 8525
+ 411 8498
+ 109 8527
= 8528 110
= 8527 1
+ 1 8084
+ 5 8085
= 8532 8
refl 8531
law 8534
subst 8533 8084 8110 8261 8535
spec 8459 5 8465
subst 8530 8531 8501 8536 8537
refl 8526
law 8539
subst 8529 8525 8501 8538 8540
+ 8497 1
+ 109 8257
= 8542 8543
+ 8084 1
= 8545 7590
all 8546
spec 23 94 1673
spec 8547 307 8548
spec 8544 13 8549
subst 8500 8526 8502 8541 8550
subst 8500 8502 8432 8524 8551
+ 8430 8
+ 8497 18
= 8554 8542
refl 8553
law 8556
subst 8555 8 13 7882 8557
+ 1 18
= 8425 8559
refl 8422
law 8561
subst 8560 8410 8430 8453 8562
subst 8429 8553 8496 8558 8563
subst 8429 8496 8432 8552 8564
subst 8429 8432 8433 8495 8565
subst 8428 95 17 8100 8566
subst 8426 8084 109 8090 8567
mp 8423 8424 8568
intro 8569
mp 8421 1673 8570
intro 8571
gen 8572
mp 98 1673 8573
intro 8574
dne 8575
mp 8415 1673 8576
intro 8577
gen 8578
mp 113 1673 8579
intro 8580
dne 8581
intro 8582
intro 8583
gen 8584
gen 8585
gen 8586
gen 8587
mp 127 8409 8588
intro 8589
= 110 17
imp 8591 76
all 8592
imp 8593 76
= 1239 94
imp 8595 76
all 8596
imp 8597 76
= 8519 17
spec 8596 8 1673
+ 307 18
= 8601 1
= 8601 13
+ 307 17
= 1 8604
refl 803
law 8606
subst 8605 803 94 1673 8607
subst 1705 94 803 8608 1707
+ 1 8113
+ 803 1
+ 8604 5
= 1 8612
= 8612 1
+ 8113 1
+ 17 307
+ 8616 5
= 8617 1
+ 5 6909
spec 32 109 8442
+ 17 8084
= 8621 25
= 1239 6914
spec 15 109 1673
spec 8623 1 8624
refl 8520
law 8626
subst 8622 110 6909 8625 8627
+ 8616 1
+ 17 1239
= 8629 8630
spec 8476 109 8477
spec 8631 1 8632
subst 8618 8520 8619 8628 8633
subst 8618 8619 8610 8620 8634
= 8612 13
spec 8623 5 8624
refl 8611
law 8638
subst 8636 803 8113 8637 8639
subst 8614 8615 8610 8635 8640
subst 8613 8611 8610 8641 8639
+ 109 13
+ 307 8498
= 8644 1
+ 5 8604
= 8646 8
refl 8488
law 8648
subst 8647 803 8113 8637 8649
all 8459
spec 34 109 1673
spec 8651 1 8652
spec 7592 5 8653
subst 8645 8488 8610 8650 8654
= 8601 1239
refl 8519
law 8657
subst 8656 8 13 7882 8658
subst 8602 8643 8610 8655 8659
subst 8602 8610 8611 8642 8660
subst 8603 803 94 8609 8661
subst 8602 95 17 8100 8662
mp 8599 8600 8663
intro 8664
mp 8598 1673 8665
intro 8666
gen 8667
mp 98 1673 8668
intro 8669
dne 8670
mp 8594 1673 8671
intro 8672
gen 8673
mp 98 1673 8674
intro 8675
dne 8676
intro 8677
intro 8678
gen 8679
gen 8680
gen 8681
mp 108 8590 8682
intro 8683
= 7608 1
spec 88 0 1673
= 7686 1
subst 8687 5 1 1673 7868
mp 8685 8686 8688
intro 8689
intro 8690
gen 8691
gen 8692
mp 93 8684 8693
intro 8694
spec 82 1 1673
spec 3 1 1673
mp 3 8696 8697
intro 8698
gen 8699
mp 85 8695 8700
intro 8701
= 7606 1
spec 77 0 1673
mp 8703 8704 7612
intro 8705
gen 8706
mp 80 8702 8707
intro 8708
+ 94 17
* 8710 5
= 8711 1
* 1 18
* 5 8710
= 8714 1
+ 8217 57
+ 8073 8119
= 8717 1
+ 63 57
+ 130 8119
+ 130 1
= 8720 8721
spec 59 1 1673
spec 58 5 8723
refl 8719
law 8725
subst 8722 57 52 8724 8726
+ 1 8119
= 8717 8728
spec 58 17 8723
refl 8716
law 8731
subst 8729 8217 63 8730 8732
subst 8718 8719 70 8727 8733
* 5 95
+ 8073 52
= 8735 8736
spec 67 1 1673
spec 66 17 8738
spec 8737 5 8739
subst 8715 8716 70 8734 8740
* 8710 1
* 1 8710
= 8742 8743
spec 59 18 1673
spec 8744 1 8745
subst 8712 8713 70 8741 8746
gen 8747
gen 8748
gen 8749
mp 74 8709 8750
intro 8751
* 17 7848
* 17 166
+ 62 8754
= 8753 8755
imp 65 8756
all 8757
* 5 7606
* 5 0
+ 52 8760
= 8759 8761
ind 65
* 17 7608
= 8764 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 8768 8769
* 17 0
= 1 8771
mul0 5
law 8773
refl 8760
law 8775
subst 8772 8760 0 8774 8776
refl 8767
law 8778
subst 8770 0 8760 8777 8779
= 1 8768
add0 52
law 8782
subst 8781 8767 52 8783 8779
subst 8766 8767 8761 8780 8784
= 8764 63
refl 8759
law 8787
subst 8786 7606 1 7612 8788
subst 8765 52 8761 8785 8789
mp 8762 8763 8790
* 94 7862
= 8792 1
* 17 9
* 94 698
= 8795 1
+ 61 17
* 94 18
+ 8798 94
= 8799 1
+ 64 17
+ 492 130
+ 8802 94
= 8803 1
+ 63 17
+ 62 8805
+ 130 94
+ 492 8807
= 8808 493
* 94 6
= 1 8810
mulS 17 1
law 8812
refl 8754
law 8814
subst 8811 8754 8805 8813 8815
refl 8806
law 8817
subst 8809 8805 8754 8816 8818
+ 8802 1
+ 492 8721
= 8820 8821
+ 937 5
+ 8823 1
+ 937 8
= 8824 8825
all 8826
spec 23 62 1673
spec 8827 63 8828
spec 8822 17 8829
subst 8804 8806 8755 8819 8830
= 8799 6910
refl 8797
law 8833
subst 8832 61 64 1673 8834
subst 8800 8801 8755 8831 8835
mulS 17 8
law 8837
subst 8796 8797 8755 8836 8838
= 8792 8225
addS 5 1
law 8841
refl 8753
law 8843
subst 8840 7848 9 8842 8844
subst 8793 8794 8755 8839 8845
intro 8846
gen 8847
mp 8758 8791 8848
gen 8849
gen 8850
mp 68 8752 8851
intro 8852
* 5 166
* 166 5
= 8854 8855
imp 58 8856
all 8857
* 1 0
= 8859 48
ind 58
= 8760 1
* 0 5
= 1 8863
spec 49 1 1673
refl 48
law 8866
subst 8864 48 0 8865 8867
mul0 1
law 8869
subst 8862 0 48 8868 8870
mp 8860 8861 8871
* 17 6
= 8873 1
+ 52 5
+ 62 17
= 8876 1
+ 57 5
* 6 17
= 1 8879
spec 55 1 1673
spec 54 5 8881
refl 8855
law 8883
subst 8880 8855 8878 8882 8884
= 8876 42
refl 8875
law 8887
subst 8886 52 57 1673 8888
subst 8877 8878 8855 8885 8889
mulS 5 1
law 8891
subst 8874 8875 8855 8890 8892
intro 8893
gen 8894
mp 8858 8872 8895
gen 8896
mp 60 8853 8897
intro 8898
* 6 166
+ 8854 166
= 8900 8901
imp 54 8902
all 8903
* 166 0
+ 8859 0
= 8905 8906
ind 54
* 6 0
= 8909 1
+ 8760 0
= 1 8911
add0 8859
law 8913
refl 8906
law 8915
subst 8912 8906 8859 8914 8916
= 1 8760
refl 8859
law 8919
subst 8918 8859 0 8870 8920
subst 1684 8859 8906 8917 8921
mul0 166
law 8923
subst 8910 0 8906 8922 8924
mp 8907 8908 8925
* 141 6
= 8927 1
+ 51 6
+ 284 141
= 8930 1
+ 53 6
+ 62 5
+ 8933 141
= 8934 1
+ 53 5
s 8936
+ 8933 17
s 8938
= 8939 1
+ 8875 1
s 8941
+ 8876 5
s 8943
= 8944 1
+ 8875 166
+ 8876 6
= 8947 7850
= 1 8873
refl 8854
law 8950
subst 8949 8854 8875 8892 8951
refl 8946
law 8953
subst 8948 8875 8854 8952 8954
= 1 8947
addS 8875 1
law 8957
subst 8956 8946 8942 8958 8954
subst 8945 8946 8901 8955 8959
= 8939 166
+ 8933 1
+ 8769 5
= 8962 8963
+ 492 5
+ 8965 1
+ 493 5
= 8966 8967
all 8968
spec 29 52 1673
spec 8969 1 8970
spec 8964 5 8971
refl 8937
law 8973
subst 8961 8936 8941 8972 8974
subst 8940 8942 8901 8960 8975
addS 53 5
law 8977
subst 8935 8937 8901 8976 8978
= 8930 7854
refl 8929
law 8981
subst 8980 51 53 1673 8982
subst 8931 8932 8901 8979 8983
mulS 6 1
law 8985
subst 8928 8929 8901 8984 8986
intro 8987
gen 8988
mp 8904 8926 8989
gen 8990
mp 56 8899 8991
intro 8992
* 0 166
= 8994 0
imp 49 8995
all 8996
* 0 0
= 8998 0
ind 49
mul0 0
law 9001
mp 8999 9000 9002
* 0 6
= 9004 1
+ 48 0
+ 8863 0
= 9007 1
add0 48
law 9009
subst 9008 48 0 1673 9010
mulS 0 1
law 9012
subst 9005 9006 0 9011 9013
intro 9014
gen 9015
mp 8997 9003 9016
mp 50 8993 9017
intro 9018
= 95 25
imp 9020 6906
= 110 8
= 109 5
imp 9022 9023
all 9024
spec 40 17 1673
spec 9025 5 9026
spec 9021 1 9027
= 117 1
= 7966 1
spec 14 5 7601
subst 9030 13 8 9031 1673
subst 9029 42 8 9032 8009
mp 36 9028 9033
intro 9034
gen 9035
gen 9036
gen 9037
mp 47 9019 9038
intro 9039
+ 17 166
= 9041 7848
imp 9042 37
imp 38 9043
all 9044
= 7608 7606
imp 9046 86
ind 38
subst 8687 7606 1 7612 1673
subst 6034 7608 1 9049 7871
intro 9050
mp 9047 9048 9051
= 7961 9
inj 25 8
law 9054
+ 94 6
= 9056 1
subst 9057 7848 9 8842 1673
= 1 9056
addS 17 1
law 9060
refl 9041
law 9062
subst 9059 9041 7961 9061 9063
subst 7964 9041 9 9058 9064
mp 9053 9055 9065
mp 36 1673 9066
intro 9067
intro 9068
gen 9069
mp 9045 9052 9070
gen 9071
gen 9072
mp 41 9040 9073
intro 9074
+ 94 18
= 9076 1
+ 8710 5
= 9078 1
+ 8498 1
+ 17 94
+ 9081 1
+ 17 95
= 9082 9083
spec 8476 17 8477
spec 9084 1 9085
= 9078 13
spec 7977 5 7978
refl 19
law 9089
subst 9087 18 8498 9088 9090
subst 9079 9080 31 9086 9091
= 1 9078
+ 8710 1
= 9094 804
= 8611 8519
all 9096
spec 23 17 1673
spec 9097 5 9098
spec 9095 1 9099
subst 9093 19 20 9100 9090
subst 9077 19 31 9092 9101
gen 9102
gen 9103
gen 9104
mp 35 9075 9105
intro 9106
+ 17 13
+ 117 17
= 1 9109
spec 9097 1 9098
spec 8475 5 9111
refl 26
law 9113
subst 9110 26 9108 9112 9114
= 9076 95
refl 20
law 9117
subst 9116 8 13 7882 9118
subst 9077 9108 26 9115 9119
subst 9079 20 26 9120 9100
gen 9121
gen 9122
gen 9123
mp 30 9107 9124
intro 9125
+ 18 166
+ 17 7848
= 9127 9128
imp 21 9129
all 9130
+ 8 0
+ 5 7606
= 9132 9133
ind 21
+ 18 0
= 9136 1
= 18 25
= 1 7608
refl 7606
law 9140
subst 9139 7606 1 7612 9141
refl 8
law 9143
subst 9138 1 7606 9142 9144
add0 8
law 9146
subst 9137 8 9133 9145 9147
mp 9134 9135 9148
+ 8710 6
= 9150 1
s 19
s 9078
= 9153 1
s 20
s 9076
= 9156 1
+ 17 9
+ 94 698
= 9159 95
= 1 7862
subst 9161 7848 9 8842 7930
refl 9158
law 9163
subst 9160 9 7848 9162 9164
= 1 9159
addS 17 8
law 9167
subst 9166 9158 9155 9168 9164
subst 9157 9158 9128 9165 9169
= 9153 166
refl 9152
law 9172
subst 9171 19 20 1673 9173
subst 9154 9155 9128 9170 9174
addS 18 1
law 9176
subst 9151 9152 9128 9175 9177
intro 9178
gen 9179
mp 9131 9149 9180
gen 9181
gen 9182
mp 24 9126 9183
intro 9184
+ 166 5
= 7848 9186
imp 14 9187
all 9188
= 7606 2
ind 14
+ 0 5
= 1 9192
refl 2
law 9194
subst 9193 2 1 8697 9195
subst 8685 1 2 9196 7612
mp 9190 9191 9197
= 698 1
s 13
+ 6 17
= 1 9201
spec 11 1 1673
spec 10 5 9203
refl 9186
law 9205
subst 9202 9186 9200 9204 9206
= 698 166
refl 9
law 9209
subst 9208 8 13 1673 9210
subst 9199 9200 9186 9207 9211
subst 7863 9 9186 9212 8842
intro 9213
gen 9214
mp 9189 9198 9215
gen 9216
mp 16 9185 9217
intro 9218
+ 6 166
s 7848
= 9220 9221
imp 10 9222
all 9223
+ 166 0
= 9225 7607
ind 10
+ 6 0
= 9228 1
subst 7801 1 7606 9142 7824
add0 166
law 9231
subst 9229 166 7607 9230 9232
mp 9226 9227 9233
+ 141 6
= 9235 1
s 7
s 7864
= 9238 1
s 9
s 698
= 9241 166
refl 9240
law 9243
subst 9242 9 7848 9162 9244
= 9238 166
refl 9237
law 9247
subst 9246 7 9 1673 9248
subst 9239 9240 9221 9245 9249
addS 6 1
law 9251
subst 9236 9237 9221 9250 9252
intro 9253
gen 9254
mp 9224 9234 9255
gen 9256
mp 12 9219 9257
intro 9258
+ 0 166
= 9260 166
imp 3 9261
all 9262
= 6315 0
ind 3
mp 9264 9265 6317
+ 0 6
= 9267 1
s 2
s 9192
= 9270 166
refl 9269
law 9272
subst 9271 2 1 1673 9273
addS 0 1
law 9275
subst 9268 9269 166 9274 9276
intro 9277
gen 9278
mp 9263 9266 9279
mp 4 9259 9280"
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
