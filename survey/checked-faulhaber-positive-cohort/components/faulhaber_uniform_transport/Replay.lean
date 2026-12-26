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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n5
s 13
v n8
* 14 15
s 16
= 12 17
imp 18 6
all 19
imp 20 6
v n9
* 2 17
+ 23 10
= 22 24
imp 25 6
all 26
imp 27 6
imp 28 6
imp 21 29
imp 30 6
v n7
s 32
+ 33 2
= 34 13
imp 35 6
all 36
imp 37 6
z
= 2 39
imp 38 40
+ 13 2
= 42 32
imp 43 6
all 44
imp 45 6
+ 15 0
v n10
= 47 48
s 39
s 50
+ 51 2
v n1
* 50 53
s 54
= 52 55
imp 56 6
all 57
imp 58 6
* 2 55
+ 60 50
= 10 61
imp 62 6
all 63
imp 64 6
imp 65 6
imp 59 66
imp 67 6
v n15
= 12 69
imp 70 6
all 71
imp 72 6
s 53
+ 74 2
* 11 0
s 76
= 75 77
imp 78 6
all 79
imp 80 6
* 2 77
+ 82 53
= 4 83
imp 84 6
all 85
imp 86 6
imp 87 6
imp 81 88
imp 89 6
* 11 53
s 91
+ 92 2
s 11
* 94 0
s 95
= 93 96
imp 97 6
all 98
imp 99 6
* 2 96
+ 101 91
= 4 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 90 109
imp 73 110
all 111
all 112
+ 14 2
v n13
s 115
* 116 53
s 117
= 114 118
imp 119 6
all 120
imp 121 6
* 2 118
+ 123 13
= 10 124
imp 125 6
all 126
imp 127 6
imp 128 6
imp 122 129
imp 130 6
imp 131 6
imp 113 132
imp 133 6
imp 134 6
imp 68 135
imp 136 6
imp 137 6
all 138
imp 139 6
imp 140 6
all 141
imp 142 6
= 12 115
imp 144 6
all 145
imp 146 6
imp 147 110
all 148
all 149
s 4
+ 151 2
v n11
s 153
* 154 53
s 155
= 152 156
imp 157 6
all 158
imp 159 6
* 2 156
+ 161 4
= 10 162
imp 163 6
all 164
imp 165 6
imp 166 6
imp 160 167
imp 168 6
imp 169 6
imp 150 170
imp 171 6
imp 172 6
imp 68 173
imp 174 6
imp 175 6
all 176
imp 177 6
imp 178 6
all 179
imp 180 6
= 12 15
imp 182 6
all 183
imp 184 6
imp 185 110
all 186
all 187
v n6
s 189
* 190 53
s 191
= 3 192
imp 193 6
all 194
imp 195 6
* 2 192
+ 197 0
= 10 198
imp 199 6
all 200
imp 201 6
imp 202 6
imp 196 203
imp 204 6
imp 205 6
imp 188 206
imp 207 6
imp 208 6
imp 68 209
imp 210 6
imp 211 6
all 212
imp 213 6
imp 214 6
all 215
imp 216 6
* 53 2
* 218 4
= 219 10
imp 220 6
imp 217 221
imp 222 6
imp 223 6
imp 181 224
imp 225 6
imp 226 6
imp 143 227
imp 228 6
imp 229 6
imp 49 230
imp 231 6
imp 232 6
all 233
imp 234 6
imp 235 6
all 236
imp 237 6
imp 238 6
all 239
imp 240 6
imp 241 6
all 242
imp 243 6
imp 46 244
imp 245 6
imp 41 246
imp 247 6
= 0 218
imp 249 6
imp 248 250
imp 251 6
imp 252 6
imp 31 253
imp 254 6
imp 255 6
all 256
imp 257 6
imp 258 6
all 259
imp 260 6
v n17
= 12 262
imp 263 6
all 264
imp 265 6
imp 266 110
all 267
all 268
s 69
* 270 53
s 271
= 34 272
imp 273 6
all 274
imp 275 6
* 2 272
+ 277 32
= 10 278
imp 279 6
all 280
imp 281 6
imp 282 6
imp 276 283
imp 284 6
imp 285 6
imp 269 286
imp 287 6
imp 288 6
imp 68 289
imp 290 6
imp 291 6
all 292
imp 293 6
imp 294 6
all 295
imp 296 6
v n12
s 298
= 12 299
imp 300 6
all 301
imp 302 6
imp 303 110
all 304
all 305
+ 190 2
s 48
s 308
* 309 53
s 310
= 307 311
imp 312 6
all 313
imp 314 6
* 2 311
+ 316 189
= 10 317
imp 318 6
all 319
imp 320 6
imp 321 6
imp 315 322
imp 323 6
imp 324 6
imp 306 325
imp 326 6
imp 327 6
imp 68 328
imp 329 6
imp 330 6
all 331
imp 332 6
imp 333 6
all 334
imp 335 6
= 0 39
= 10 39
imp 337 338
+ 50 2
= 340 4
imp 341 6
all 342
imp 343 6
= 75 13
imp 345 6
all 346
imp 347 6
* 4 0
+ 349 2
= 350 13
imp 351 6
imp 348 352
imp 353 6
imp 354 6
all 355
imp 356 6
imp 344 357
imp 358 6
imp 339 359
imp 360 6
+ 308 2
= 362 15
imp 363 6
all 364
imp 365 6
= 53 39
imp 366 367
+ 15 2
= 369 48
imp 370 6
all 371
imp 372 6
+ 153 0
= 374 115
v n18
= 12 376
imp 377 6
all 378
imp 379 6
imp 380 110
all 381
all 382
v n16
s 384
* 385 53
s 386
= 114 387
imp 388 6
all 389
imp 390 6
* 2 387
+ 392 13
= 10 393
imp 394 6
all 395
imp 396 6
imp 397 6
imp 391 398
imp 399 6
imp 400 6
imp 383 401
imp 402 6
imp 403 6
imp 68 404
imp 405 6
imp 406 6
all 407
imp 408 6
imp 409 6
all 410
imp 411 6
= 12 384
imp 413 6
all 414
imp 415 6
imp 416 110
all 417
all 418
v n14
s 420
* 421 53
s 422
= 152 423
imp 424 6
all 425
imp 426 6
* 2 423
+ 428 4
= 10 429
imp 430 6
all 431
imp 432 6
imp 433 6
imp 427 434
imp 435 6
imp 436 6
imp 419 437
imp 438 6
imp 439 6
imp 68 440
imp 441 6
imp 442 6
all 443
imp 444 6
imp 445 6
all 446
imp 447 6
* 218 13
= 449 10
imp 450 6
imp 217 451
imp 452 6
imp 453 6
imp 448 454
imp 455 6
imp 456 6
imp 412 457
imp 458 6
imp 459 6
imp 375 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 465 6
all 466
imp 467 6
imp 468 6
all 469
imp 470 6
imp 471 6
all 472
imp 473 6
imp 373 474
imp 475 6
imp 368 476
imp 477 6
s 15
* 479 420
s 480
= 75 481
imp 482 6
all 483
imp 484 6
* 2 481
+ 486 53
= 69 487
imp 488 6
all 489
imp 490 6
imp 491 6
imp 485 492
imp 493 6
* 10 53
* 495 2
= 13 496
imp 497 6
imp 494 498
imp 499 6
imp 500 6
imp 478 501
imp 502 6
imp 503 6
imp 361 504
imp 505 6
imp 506 6
imp 336 507
imp 508 6
imp 509 6
imp 297 510
imp 511 6
imp 512 6
all 513
imp 514 6
imp 515 6
all 516
imp 517 6
imp 518 6
all 519
imp 520 6
imp 521 6
all 522
imp 523 6
imp 524 6
all 525
imp 526 6
= 53 2
imp 527 528
imp 261 529
imp 9 530
all 531
all 532
all 533
= 340 55
imp 535 6
all 536
imp 537 6
+ 60 39
= 10 539
imp 540 6
all 541
imp 542 6
imp 543 6
imp 538 544
imp 545 6
* 14 53
s 547
= 152 548
imp 549 6
all 550
imp 551 6
* 2 548
+ 553 4
= 10 554
imp 555 6
all 556
imp 557 6
imp 558 6
imp 552 559
imp 560 6
= 75 189
imp 562 6
all 563
imp 564 6
* 1 4
s 566
= 12 567
imp 568 6
all 569
imp 570 6
* 2 567
+ 572 10
= 13 573
imp 574 6
all 575
imp 576 6
imp 577 6
imp 571 578
imp 579 6
* 14 298
s 581
= 12 582
imp 583 6
all 584
imp 585 6
* 2 582
+ 587 10
= 115 588
imp 589 6
all 590
imp 591 6
imp 592 6
imp 586 593
imp 594 6
+ 154 2
= 596 13
imp 597 6
all 598
imp 599 6
imp 600 40
= 42 153
imp 602 6
all 603
imp 604 6
= 47 420
v n19
= 12 607
imp 608 6
all 609
imp 610 6
imp 611 110
all 612
all 613
s 262
* 615 53
s 616
= 114 617
imp 618 6
all 619
imp 620 6
* 2 617
+ 622 13
= 10 623
imp 624 6
all 625
imp 626 6
imp 627 6
imp 621 628
imp 629 6
imp 630 6
imp 614 631
imp 632 6
imp 633 6
imp 68 634
imp 635 6
imp 636 6
all 637
imp 638 6
imp 639 6
all 640
imp 641 6
imp 642 227
imp 643 6
imp 644 6
imp 606 645
imp 646 6
imp 647 6
all 648
imp 649 6
imp 650 6
all 651
imp 652 6
imp 653 6
all 654
imp 655 6
imp 656 6
all 657
imp 658 6
imp 605 659
imp 660 6
imp 601 661
imp 662 6
= 10 218
imp 664 6
imp 663 665
imp 666 6
imp 667 6
imp 595 668
imp 669 6
imp 670 6
all 671
imp 672 6
imp 673 6
all 674
imp 675 6
+ 10 53
s 677
+ 678 2
s 1
* 680 4
s 681
= 679 682
imp 683 6
all 684
imp 685 6
* 2 682
+ 687 677
= 13 688
imp 689 6
all 690
imp 691 6
imp 692 6
imp 686 693
imp 694 6
imp 695 6
imp 676 696
imp 697 6
imp 698 6
imp 580 699
imp 700 6
imp 701 6
all 702
imp 703 6
imp 704 6
all 705
imp 706 6
imp 565 707
all 708
imp 709 6
imp 561 710
imp 711 6
imp 712 6
imp 546 713
imp 714 6
imp 715 6
all 716
imp 717 6
imp 718 6
all 719
imp 720 6
= 3 548
imp 722 6
all 723
imp 724 6
+ 553 0
= 10 726
imp 727 6
all 728
imp 729 6
imp 730 6
imp 725 731
imp 732 6
v n21
= 12 734
imp 735 6
all 736
imp 737 6
imp 738 110
all 739
all 740
s 607
* 742 53
s 743
= 34 744
imp 745 6
all 746
imp 747 6
* 2 744
+ 749 32
= 10 750
imp 751 6
all 752
imp 753 6
imp 754 6
imp 748 755
imp 756 6
imp 757 6
imp 741 758
imp 759 6
imp 760 6
imp 68 761
imp 762 6
imp 763 6
all 764
imp 765 6
imp 766 6
all 767
imp 768 6
+ 421 2
= 770 15
imp 771 6
all 772
imp 773 6
imp 774 367
= 369 420
imp 776 6
all 777
imp 778 6
= 374 262
v n22
= 12 781
imp 782 6
all 783
imp 784 6
imp 785 110
all 786
all 787
v n20
s 789
* 790 53
s 791
= 114 792
imp 793 6
all 794
imp 795 6
* 2 792
+ 797 13
= 10 798
imp 799 6
all 800
imp 801 6
imp 802 6
imp 796 803
imp 804 6
imp 805 6
imp 788 806
imp 807 6
imp 808 6
imp 68 809
imp 810 6
imp 811 6
all 812
imp 813 6
imp 814 6
all 815
imp 816 6
imp 817 457
imp 818 6
imp 819 6
imp 780 820
imp 821 6
imp 822 6
all 823
imp 824 6
imp 825 6
all 826
imp 827 6
imp 828 6
all 829
imp 830 6
imp 831 6
all 832
imp 833 6
imp 779 834
imp 835 6
imp 775 836
imp 837 6
* 479 376
s 839
= 75 840
imp 841 6
all 842
imp 843 6
* 2 840
+ 845 53
= 607 846
imp 847 6
all 848
imp 849 6
imp 850 6
imp 844 851
imp 852 6
imp 853 498
imp 854 6
imp 855 6
imp 838 856
imp 857 6
imp 858 6
imp 361 859
imp 860 6
imp 861 6
imp 336 862
imp 863 6
imp 864 6
imp 769 865
imp 866 6
imp 867 6
all 868
imp 869 6
imp 870 6
all 871
imp 872 6
imp 873 6
all 874
imp 875 6
imp 876 6
all 877
imp 878 6
imp 879 6
all 880
imp 881 6
imp 882 696
imp 883 6
imp 884 6
imp 580 885
imp 886 6
imp 887 6
all 888
imp 889 6
imp 890 6
all 891
imp 892 6
imp 565 893
all 894
imp 895 6
imp 733 896
imp 897 6
imp 898 6
imp 546 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 907 528
imp 721 908
all 909
all 910
imp 534 911
all 912
all 913
all 914
all 915
all 916
all 917
all 918"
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
v n10
* 201 350
s 351
= 147 352
imp 353 76
all 354
imp 355 76
v n11
* 1 352
+ 358 17
= 357 359
imp 360 76
all 361
imp 362 76
imp 363 76
imp 356 364
imp 365 76
v n9
s 367
+ 368 1
= 369 200
imp 370 76
all 371
imp 372 76
imp 373 161
+ 200 1
= 375 367
imp 376 76
all 377
imp 378 76
v n8
+ 380 99
v n12
= 381 382
s 316
+ 384 1
= 385 319
imp 386 76
all 387
imp 388 76
+ 324 316
= 17 390
imp 391 76
all 392
imp 393 76
imp 394 76
imp 389 395
imp 396 76
v n17
= 147 398
imp 399 76
all 400
imp 401 76
* 146 5
s 403
+ 404 1
s 146
* 406 99
s 407
= 405 408
imp 409 76
all 410
imp 411 76
* 1 408
+ 413 403
= 114 414
imp 415 76
all 416
imp 417 76
imp 418 76
imp 412 419
imp 420 76
imp 267 421
imp 402 422
all 423
all 424
+ 201 1
v n15
s 427
* 428 5
s 429
= 426 430
imp 431 76
all 432
imp 433 76
* 1 430
+ 435 200
= 17 436
imp 437 76
all 438
imp 439 76
imp 440 76
imp 434 441
imp 442 76
imp 443 76
imp 425 444
imp 445 76
imp 446 76
imp 397 447
imp 448 76
imp 449 76
all 450
imp 451 76
imp 452 76
all 453
imp 454 76
v n13
= 147 456
imp 457 76
all 458
imp 459 76
imp 460 422
all 461
all 462
s 357
* 464 5
s 465
= 199 466
imp 467 76
all 468
imp 469 76
* 1 466
+ 471 114
= 17 472
imp 473 76
all 474
imp 475 76
imp 476 76
imp 470 477
imp 478 76
imp 479 76
imp 463 480
imp 481 76
imp 482 76
imp 397 483
imp 484 76
imp 485 76
all 486
imp 487 76
imp 488 76
all 489
imp 490 76
= 147 380
imp 492 76
all 493
imp 494 76
imp 495 422
all 496
all 497
v n6
s 499
* 500 5
s 501
= 333 502
imp 503 76
all 504
imp 505 76
* 1 502
+ 507 99
= 17 508
imp 509 76
all 510
imp 511 76
imp 512 76
imp 506 513
imp 514 76
imp 515 76
imp 498 516
imp 517 76
imp 518 76
imp 397 519
imp 520 76
imp 521 76
all 522
imp 523 76
imp 524 76
all 525
imp 526 76
* 52 114
= 528 17
imp 529 76
imp 527 530
imp 531 76
imp 532 76
imp 491 533
imp 534 76
imp 535 76
imp 455 536
imp 537 76
imp 538 76
imp 383 539
imp 540 76
imp 541 76
all 542
imp 543 76
imp 544 76
all 545
imp 546 76
imp 547 76
all 548
imp 549 76
imp 550 76
all 551
imp 552 76
imp 379 553
imp 554 76
imp 374 555
imp 556 76
= 17 52
imp 558 76
imp 557 559
imp 560 76
imp 561 76
imp 366 562
imp 563 76
imp 564 76
all 565
imp 566 76
imp 567 76
all 568
imp 569 76
s 18
+ 571 1
s 221
* 573 114
s 574
= 572 575
imp 576 76
all 577
imp 578 76
* 1 575
+ 580 18
= 200 581
imp 582 76
all 583
imp 584 76
imp 585 76
imp 579 586
imp 587 76
imp 588 76
imp 570 589
imp 590 76
imp 591 76
imp 296 592
imp 593 76
imp 594 76
all 595
imp 596 76
imp 597 76
all 598
imp 599 76
imp 349 600
all 601
imp 602 76
imp 345 603
imp 604 76
imp 605 76
imp 332 606
imp 607 76
imp 608 76
all 609
imp 610 76
imp 611 76
all 612
imp 613 76
imp 614 161
all 615
all 616
all 617
all 618
v n7
s 620
+ 621 1
= 622 430
imp 623 76
all 624
imp 625 76
+ 435 620
= 17 627
imp 628 76
all 629
imp 630 76
imp 631 76
imp 626 632
imp 633 76
imp 634 76
imp 425 635
imp 636 76
imp 637 76
imp 397 638
imp 639 76
imp 640 76
all 641
imp 642 76
imp 643 76
all 644
imp 645 76
s 382
= 147 647
imp 648 76
all 649
imp 650 76
imp 651 422
all 652
all 653
+ 500 1
s 350
s 656
* 657 5
s 658
= 655 659
imp 660 76
all 661
imp 662 76
* 1 659
+ 664 499
= 17 665
imp 666 76
all 667
imp 668 76
imp 669 76
imp 663 670
imp 671 76
imp 672 76
imp 654 673
imp 674 76
imp 675 76
imp 397 676
imp 677 76
imp 678 76
all 679
imp 680 76
imp 681 76
all 682
imp 683 76
= 99 0
= 17 0
imp 685 686
= 317 114
imp 688 76
all 689
imp 690 76
= 7 200
imp 692 76
all 693
imp 694 76
* 114 99
+ 696 1
= 697 200
imp 698 76
imp 695 699
imp 700 76
imp 701 76
all 702
imp 703 76
imp 691 704
imp 705 76
imp 687 706
imp 707 76
+ 647 1
= 709 380
imp 710 76
all 711
imp 712 76
= 5 0
imp 713 714
+ 380 1
= 716 382
imp 717 76
all 718
imp 719 76
+ 357 99
= 721 427
v n20
= 147 723
imp 724 76
all 725
imp 726 76
imp 727 422
all 728
all 729
v n18
s 731
* 732 5
s 733
= 426 734
imp 735 76
all 736
imp 737 76
* 1 734
+ 739 200
= 17 740
imp 741 76
all 742
imp 743 76
imp 744 76
imp 738 745
imp 746 76
imp 747 76
imp 730 748
imp 749 76
imp 750 76
imp 397 751
imp 752 76
imp 753 76
all 754
imp 755 76
imp 756 76
all 757
imp 758 76
v n16
= 147 760
imp 761 76
all 762
imp 763 76
imp 764 422
all 765
all 766
v n14
s 768
* 769 5
s 770
= 199 771
imp 772 76
all 773
imp 774 76
* 1 771
+ 776 114
= 17 777
imp 778 76
all 779
imp 780 76
imp 781 76
imp 775 782
imp 783 76
imp 784 76
imp 767 785
imp 786 76
imp 787 76
imp 397 788
imp 789 76
imp 790 76
all 791
imp 792 76
imp 793 76
all 794
imp 795 76
* 52 200
= 797 17
imp 798 76
imp 527 799
imp 800 76
imp 801 76
imp 796 802
imp 803 76
imp 804 76
imp 759 805
imp 806 76
imp 807 76
imp 722 808
imp 809 76
imp 810 76
all 811
imp 812 76
imp 813 76
all 814
imp 815 76
imp 816 76
all 817
imp 818 76
imp 819 76
all 820
imp 821 76
imp 720 822
imp 823 76
imp 715 824
imp 825 76
s 380
* 827 768
s 828
= 7 829
imp 830 76
all 831
imp 832 76
* 1 829
+ 834 5
= 427 835
imp 836 76
all 837
imp 838 76
imp 839 76
imp 833 840
imp 841 76
* 62 1
= 200 843
imp 844 76
imp 842 845
imp 846 76
imp 847 76
imp 826 848
imp 849 76
imp 850 76
imp 708 851
imp 852 76
imp 853 76
imp 684 854
imp 855 76
imp 856 76
imp 646 857
imp 858 76
imp 859 76
all 860
imp 861 76
imp 862 76
all 863
imp 864 76
imp 865 76
all 866
imp 867 76
imp 868 76
all 869
imp 870 76
imp 871 76
all 872
imp 873 76
imp 874 589
imp 875 76
imp 876 76
imp 296 877
imp 878 76
imp 879 76
all 880
imp 881 76
imp 882 76
all 883
imp 884 76
imp 349 885
all 886
imp 887 76
imp 345 888
imp 889 76
imp 890 76
imp 332 891
imp 892 76
imp 893 76
all 894
imp 895 76
imp 896 76
all 897
imp 898 76
imp 899 161
all 900
all 901
all 902
all 903
all 904
s 198
* 906 5
s 907
= 333 908
imp 909 76
all 910
imp 911 76
* 1 908
+ 913 99
= 17 914
imp 915 76
all 916
imp 917 76
imp 918 76
imp 912 919
imp 920 76
= 7 201
imp 922 76
all 923
imp 924 76
* 201 357
s 926
= 147 927
imp 928 76
all 929
imp 930 76
* 1 927
+ 932 17
= 382 933
imp 934 76
all 935
imp 936 76
imp 937 76
imp 931 938
imp 939 76
+ 656 1
= 941 200
imp 942 76
all 943
imp 944 76
imp 945 161
= 375 350
imp 947 76
all 948
imp 949 76
= 381 456
= 147 731
imp 952 76
all 953
imp 954 76
imp 955 422
all 956
all 957
s 760
* 959 5
s 960
= 426 961
imp 962 76
all 963
imp 964 76
* 1 961
+ 966 200
= 17 967
imp 968 76
all 969
imp 970 76
imp 971 76
imp 965 972
imp 973 76
imp 974 76
imp 958 975
imp 976 76
imp 977 76
imp 397 978
imp 979 76
imp 980 76
all 981
imp 982 76
imp 983 76
all 984
imp 985 76
imp 986 536
imp 987 76
imp 988 76
imp 951 989
imp 990 76
imp 991 76
all 992
imp 993 76
imp 994 76
all 995
imp 996 76
imp 997 76
all 998
imp 999 76
imp 1000 76
all 1001
imp 1002 76
imp 950 1003
imp 1004 76
imp 946 1005
imp 1006 76
imp 1007 559
imp 1008 76
imp 1009 76
imp 940 1010
imp 1011 76
imp 1012 76
all 1013
imp 1014 76
imp 1015 76
all 1016
imp 1017 76
imp 1018 589
imp 1019 76
imp 1020 76
imp 296 1021
imp 1022 76
imp 1023 76
all 1024
imp 1025 76
imp 1026 76
all 1027
imp 1028 76
imp 925 1029
all 1030
imp 1031 76
imp 921 1032
imp 1033 76
imp 1034 76
imp 332 1035
imp 1036 76
imp 1037 76
all 1038
imp 1039 76
imp 1040 76
all 1041
imp 1042 76
= 199 502
imp 1044 76
all 1045
imp 1046 76
+ 507 114
= 17 1048
imp 1049 76
all 1050
imp 1051 76
imp 1052 76
imp 1047 1053
imp 1054 76
= 7 620
imp 1056 76
all 1057
imp 1058 76
* 201 456
s 1060
= 147 1061
imp 1062 76
all 1063
imp 1064 76
* 1 1061
+ 1066 17
= 768 1067
imp 1068 76
all 1069
imp 1070 76
imp 1071 76
imp 1065 1072
imp 1073 76
= 709 200
imp 1075 76
all 1076
imp 1077 76
imp 1078 161
= 375 382
imp 1080 76
all 1081
imp 1082 76
= 381 427
imp 759 536
imp 1085 76
imp 1086 76
imp 1084 1087
imp 1088 76
imp 1089 76
all 1090
imp 1091 76
imp 1092 76
all 1093
imp 1094 76
imp 1095 76
all 1096
imp 1097 76
imp 1098 76
all 1099
imp 1100 76
imp 1083 1101
imp 1102 76
imp 1079 1103
imp 1104 76
imp 1105 559
imp 1106 76
imp 1107 76
imp 1074 1108
imp 1109 76
imp 1110 76
all 1111
imp 1112 76
imp 1113 76
all 1114
imp 1115 76
imp 1116 589
imp 1117 76
imp 1118 76
imp 296 1119
imp 1120 76
imp 1121 76
all 1122
imp 1123 76
imp 1124 76
all 1125
imp 1126 76
imp 1059 1127
all 1128
imp 1129 76
imp 1055 1130
imp 1131 76
imp 1132 76
imp 332 1133
imp 1134 76
imp 1135 76
all 1136
imp 1137 76
imp 1138 76
all 1139
imp 1140 76
* 500 380
s 1142
= 147 1143
imp 1144 76
all 1145
imp 1146 76
* 1 1143
+ 1148 17
= 367 1149
imp 1150 76
all 1151
imp 1152 76
imp 1153 76
imp 1147 1154
imp 1155 76
= 622 499
imp 1157 76
all 1158
imp 1159 76
imp 1160 161
+ 499 1
= 1162 620
imp 1163 76
all 1164
imp 1165 76
+ 367 99
= 1167 350
= 147 427
imp 1169 76
all 1170
imp 1171 76
imp 1172 422
all 1173
all 1174
s 456
* 1176 5
s 1177
= 426 1178
imp 1179 76
all 1180
imp 1181 76
* 1 1178
+ 1183 200
= 17 1184
imp 1185 76
all 1186
imp 1187 76
imp 1188 76
imp 1182 1189
imp 1190 76
imp 1191 76
imp 1175 1192
imp 1193 76
imp 1194 76
imp 397 1195
imp 1196 76
imp 1197 76
all 1198
imp 1199 76
imp 1200 76
all 1201
imp 1202 76
= 147 768
imp 1204 76
all 1205
imp 1206 76
imp 1207 422
all 1208
all 1209
* 647 5
s 1211
= 199 1212
imp 1213 76
all 1214
imp 1215 76
* 1 1212
+ 1217 114
= 17 1218
imp 1219 76
all 1220
imp 1221 76
imp 1222 76
imp 1216 1223
imp 1224 76
imp 1225 76
imp 1210 1226
imp 1227 76
imp 1228 76
imp 397 1229
imp 1230 76
imp 1231 76
all 1232
imp 1233 76
imp 1234 76
all 1235
imp 1236 76
imp 1237 533
imp 1238 76
imp 1239 76
imp 1203 1240
imp 1241 76
imp 1242 76
imp 1168 1243
imp 1244 76
imp 1245 76
all 1246
imp 1247 76
imp 1248 76
all 1249
imp 1250 76
imp 1251 76
all 1252
imp 1253 76
imp 1254 76
all 1255
imp 1256 76
imp 1166 1257
imp 1258 76
imp 1161 1259
imp 1260 76
imp 1261 559
imp 1262 76
imp 1263 76
imp 1156 1264
imp 1265 76
imp 1266 76
all 1267
imp 1268 76
imp 1269 76
all 1270
imp 1271 76
= 17 8
imp 1273 76
imp 1272 1274
imp 1275 76
imp 1276 76
imp 1141 1277
imp 1278 76
imp 1279 76
all 1280
imp 1281 76
imp 1282 76
all 1283
imp 1284 76
imp 1043 1285
all 1286
all 1287
all 1288
all 1289
all 1290
= 622 961
imp 1292 76
all 1293
imp 1294 76
+ 966 620
= 17 1296
imp 1297 76
all 1298
imp 1299 76
imp 1300 76
imp 1295 1301
imp 1302 76
imp 1303 76
imp 958 1304
imp 1305 76
imp 1306 76
imp 397 1307
imp 1308 76
imp 1309 76
all 1310
imp 1311 76
imp 1312 76
all 1313
imp 1314 76
+ 1176 1
= 1316 380
imp 1317 76
all 1318
imp 1319 76
imp 1320 714
= 716 456
imp 1322 76
all 1323
imp 1324 76
= 721 760
v n21
= 147 1327
imp 1328 76
all 1329
imp 1330 76
imp 1331 422
all 1332
all 1333
v n19
s 1335
* 1336 5
s 1337
= 426 1338
imp 1339 76
all 1340
imp 1341 76
* 1 1338
+ 1343 200
= 17 1344
imp 1345 76
all 1346
imp 1347 76
imp 1348 76
imp 1342 1349
imp 1350 76
imp 1351 76
imp 1334 1352
imp 1353 76
imp 1354 76
imp 397 1355
imp 1356 76
imp 1357 76
all 1358
imp 1359 76
imp 1360 76
all 1361
imp 1362 76
imp 1363 805
imp 1364 76
imp 1365 76
imp 1326 1366
imp 1367 76
imp 1368 76
all 1369
imp 1370 76
imp 1371 76
all 1372
imp 1373 76
imp 1374 76
all 1375
imp 1376 76
imp 1377 76
all 1378
imp 1379 76
imp 1325 1380
imp 1381 76
imp 1321 1382
imp 1383 76
* 827 427
s 1385
= 7 1386
imp 1387 76
all 1388
imp 1389 76
* 1 1386
+ 1391 5
= 760 1392
imp 1393 76
all 1394
imp 1395 76
imp 1396 76
imp 1390 1397
imp 1398 76
imp 1399 845
imp 1400 76
imp 1401 76
imp 1384 1402
imp 1403 76
imp 1404 76
imp 708 1405
imp 1406 76
imp 1407 76
imp 684 1408
imp 1409 76
imp 1410 76
imp 1315 1411
imp 1412 76
imp 1413 76
all 1414
imp 1415 76
imp 1416 76
all 1417
imp 1418 76
imp 1419 76
all 1420
imp 1421 76
imp 1422 76
all 1423
imp 1424 76
imp 1425 76
all 1426
imp 1427 76
imp 1428 589
imp 1429 76
imp 1430 76
imp 296 1431
imp 1432 76
imp 1433 76
all 1434
imp 1435 76
imp 1436 76
all 1437
imp 1438 76
imp 925 1439
all 1440
imp 1441 76
imp 921 1442
imp 1443 76
imp 1444 76
imp 332 1445
imp 1446 76
imp 1447 76
all 1448
imp 1449 76
imp 1450 76
all 1451
imp 1452 76
= 622 734
imp 1454 76
all 1455
imp 1456 76
+ 739 620
= 17 1458
imp 1459 76
all 1460
imp 1461 76
imp 1462 76
imp 1457 1463
imp 1464 76
imp 1465 76
imp 730 1466
imp 1467 76
imp 1468 76
imp 397 1469
imp 1470 76
imp 1471 76
all 1472
imp 1473 76
imp 1474 76
all 1475
imp 1476 76
+ 428 1
= 1478 380
imp 1479 76
all 1480
imp 1481 76
imp 1482 714
= 716 427
imp 1484 76
all 1485
imp 1486 76
= 721 731
v n23
= 147 1489
imp 1490 76
all 1491
imp 1492 76
imp 1493 422
all 1494
all 1495
s 1327
* 1497 5
s 1498
= 426 1499
imp 1500 76
all 1501
imp 1502 76
* 1 1499
+ 1504 200
= 17 1505
imp 1506 76
all 1507
imp 1508 76
imp 1509 76
imp 1503 1510
imp 1511 76
imp 1512 76
imp 1496 1513
imp 1514 76
imp 1515 76
imp 397 1516
imp 1517 76
imp 1518 76
all 1519
imp 1520 76
imp 1521 76
all 1522
imp 1523 76
imp 1524 805
imp 1525 76
imp 1526 76
imp 1488 1527
imp 1528 76
imp 1529 76
all 1530
imp 1531 76
imp 1532 76
all 1533
imp 1534 76
imp 1535 76
all 1536
imp 1537 76
imp 1538 76
all 1539
imp 1540 76
imp 1487 1541
imp 1542 76
imp 1483 1543
imp 1544 76
* 827 398
s 1546
= 7 1547
imp 1548 76
all 1549
imp 1550 76
* 1 1547
+ 1552 5
= 731 1553
imp 1554 76
all 1555
imp 1556 76
imp 1557 76
imp 1551 1558
imp 1559 76
imp 1560 845
imp 1561 76
imp 1562 76
imp 1545 1563
imp 1564 76
imp 1565 76
imp 708 1566
imp 1567 76
imp 1568 76
imp 684 1569
imp 1570 76
imp 1571 76
imp 1477 1572
imp 1573 76
imp 1574 76
all 1575
imp 1576 76
imp 1577 76
all 1578
imp 1579 76
imp 1580 76
all 1581
imp 1582 76
imp 1583 76
all 1584
imp 1585 76
imp 1586 76
all 1587
imp 1588 76
imp 1589 589
imp 1590 76
imp 1591 76
imp 296 1592
imp 1593 76
imp 1594 76
all 1595
imp 1596 76
imp 1597 76
all 1598
imp 1599 76
imp 1059 1600
all 1601
imp 1602 76
imp 1055 1603
imp 1604 76
imp 1605 76
imp 332 1606
imp 1607 76
imp 1608 76
all 1609
imp 1610 76
imp 1611 76
all 1612
imp 1613 76
= 622 1178
imp 1615 76
all 1616
imp 1617 76
+ 1183 620
= 17 1619
imp 1620 76
all 1621
imp 1622 76
imp 1623 76
imp 1618 1624
imp 1625 76
imp 1626 76
imp 1175 1627
imp 1628 76
imp 1629 76
imp 397 1630
imp 1631 76
imp 1632 76
all 1633
imp 1634 76
imp 1635 76
all 1636
imp 1637 76
= 147 1176
imp 1639 76
all 1640
imp 1641 76
imp 1642 422
all 1643
all 1644
s 464
* 1646 5
s 1647
= 655 1648
imp 1649 76
all 1650
imp 1651 76
* 1 1648
+ 1653 499
= 17 1654
imp 1655 76
all 1656
imp 1657 76
imp 1658 76
imp 1652 1659
imp 1660 76
imp 1661 76
imp 1645 1662
imp 1663 76
imp 1664 76
imp 397 1665
imp 1666 76
imp 1667 76
all 1668
imp 1669 76
imp 1670 76
all 1671
imp 1672 76
= 941 367
imp 1674 76
all 1675
imp 1676 76
imp 1677 714
+ 367 1
= 1679 350
imp 1680 76
all 1681
imp 1682 76
+ 382 99
= 1684 456
= 199 430
imp 1686 76
all 1687
imp 1688 76
+ 435 114
= 17 1690
imp 1691 76
all 1692
imp 1693 76
imp 1694 76
imp 1689 1695
imp 1696 76
imp 1697 76
imp 425 1698
imp 1699 76
imp 1700 76
imp 397 1701
imp 1702 76
imp 1703 76
all 1704
imp 1705 76
imp 1706 76
all 1707
imp 1708 76
imp 1709 802
imp 1710 76
imp 1711 76
imp 986 1712
imp 1713 76
imp 1714 76
imp 1685 1715
imp 1716 76
imp 1717 76
all 1718
imp 1719 76
imp 1720 76
all 1721
imp 1722 76
imp 1723 76
all 1724
imp 1725 76
imp 1726 76
all 1727
imp 1728 76
imp 1683 1729
imp 1730 76
imp 1678 1731
imp 1732 76
* 368 382
s 1734
= 7 1735
imp 1736 76
all 1737
imp 1738 76
* 1 1735
+ 1740 5
= 456 1741
imp 1742 76
all 1743
imp 1744 76
imp 1745 76
imp 1739 1746
imp 1747 76
imp 1748 845
imp 1749 76
imp 1750 76
imp 1733 1751
imp 1752 76
imp 1753 76
imp 708 1754
imp 1755 76
imp 1756 76
imp 1673 1757
imp 1758 76
imp 1759 76
imp 1638 1760
imp 1761 76
imp 1762 76
all 1763
imp 1764 76
imp 1765 76
all 1766
imp 1767 76
imp 1768 76
all 1769
imp 1770 76
imp 1771 76
all 1772
imp 1773 76
imp 1774 76
all 1775
imp 1776 76
imp 1777 1274
imp 1778 76
imp 1779 76
imp 1614 1780
imp 1781 76
imp 1782 76
all 1783
imp 1784 76
imp 1785 76
all 1786
imp 1787 76
imp 1453 1788
all 1789
all 1790
all 1791
all 1792
all 1793
all 1794
= 333 114
imp 1796 76
all 1797
imp 1798 76
* 201 380
s 1800
= 147 1801
imp 1802 76
all 1803
imp 1804 76
* 1 1801
+ 1806 17
= 367 1807
imp 1808 76
all 1809
imp 1810 76
imp 1811 76
imp 1805 1812
imp 1813 76
= 622 200
imp 1815 76
all 1816
imp 1817 76
imp 1818 161
= 375 620
imp 1820 76
all 1821
imp 1822 76
= 381 350
imp 1203 536
imp 1825 76
imp 1826 76
imp 1824 1827
imp 1828 76
imp 1829 76
all 1830
imp 1831 76
imp 1832 76
all 1833
imp 1834 76
imp 1835 76
all 1836
imp 1837 76
imp 1838 76
all 1839
imp 1840 76
imp 1823 1841
imp 1842 76
imp 1819 1843
imp 1844 76
= 99 52
imp 1846 76
imp 1845 1847
imp 1848 76
imp 1849 76
imp 1814 1850
imp 1851 76
imp 1852 76
all 1853
imp 1854 76
imp 1855 76
all 1856
imp 1857 76
= 941 380
imp 1859 76
all 1860
imp 1861 76
imp 1862 714
= 716 350
imp 1864 76
all 1865
imp 1866 76
= 721 456
imp 986 805
imp 1869 76
imp 1870 76
imp 1868 1871
imp 1872 76
imp 1873 76
all 1874
imp 1875 76
imp 1876 76
all 1877
imp 1878 76
imp 1879 76
all 1880
imp 1881 76
imp 1882 76
all 1883
imp 1884 76
imp 1867 1885
imp 1886 76
imp 1863 1887
imp 1888 76
imp 1889 848
imp 1890 76
imp 1891 76
imp 708 1892
imp 1893 76
imp 1894 76
imp 684 1895
imp 1896 76
imp 1897 76
imp 646 1898
imp 1899 76
imp 1900 76
all 1901
imp 1902 76
imp 1903 76
all 1904
imp 1905 76
imp 1906 76
all 1907
imp 1908 76
imp 1909 76
all 1910
imp 1911 76
imp 1912 76
all 1913
imp 1914 76
imp 1915 91
imp 1858 1916
imp 1799 1917
all 1918
all 1919
all 1920
* 201 5
s 1922
= 199 1923
imp 1924 76
all 1925
imp 1926 76
* 1 1923
+ 1928 114
= 17 1929
imp 1930 76
all 1931
imp 1932 76
imp 1933 76
imp 1927 1934
imp 1935 76
= 7 499
imp 1937 76
all 1938
imp 1939 76
* 201 382
s 1941
= 147 1942
imp 1943 76
all 1944
imp 1945 76
* 1 1942
+ 1947 17
= 456 1948
imp 1949 76
all 1950
imp 1951 76
imp 1952 76
imp 1946 1953
imp 1954 76
+ 464 1
= 1956 200
imp 1957 76
all 1958
imp 1959 76
imp 1960 161
= 375 357
imp 1962 76
all 1963
imp 1964 76
= 381 768
= 147 1335
imp 1967 76
all 1968
imp 1969 76
imp 1970 422
all 1971
all 1972
s 398
* 1974 5
s 1975
= 426 1976
imp 1977 76
all 1978
imp 1979 76
* 1 1976
+ 1981 200
= 17 1982
imp 1983 76
all 1984
imp 1985 76
imp 1986 76
imp 1980 1987
imp 1988 76
imp 1989 76
imp 1973 1990
imp 1991 76
imp 1992 76
imp 397 1993
imp 1994 76
imp 1995 76
all 1996
imp 1997 76
imp 1998 76
all 1999
imp 2000 76
imp 2001 536
imp 2002 76
imp 2003 76
imp 1966 2004
imp 2005 76
imp 2006 76
all 2007
imp 2008 76
imp 2009 76
all 2010
imp 2011 76
imp 2012 76
all 2013
imp 2014 76
imp 2015 76
all 2016
imp 2017 76
imp 1965 2018
imp 2019 76
imp 1961 2020
imp 2021 76
imp 2022 559
imp 2023 76
imp 2024 76
imp 1955 2025
imp 2026 76
imp 2027 76
all 2028
imp 2029 76
imp 2030 76
all 2031
imp 2032 76
imp 2033 589
imp 2034 76
imp 2035 76
imp 296 2036
imp 2037 76
imp 2038 76
all 2039
imp 2040 76
imp 2041 76
all 2042
imp 2043 76
imp 1940 2044
all 2045
imp 2046 76
imp 1936 2047
imp 2048 76
imp 2049 76
imp 332 2050
imp 2051 76
imp 2052 76
all 2053
imp 2054 76
imp 2055 76
all 2056
imp 2057 76
= 333 1923
imp 2059 76
all 2060
imp 2061 76
+ 1928 99
= 17 2063
imp 2064 76
all 2065
imp 2066 76
imp 2067 76
imp 2062 2068
imp 2069 76
= 622 1338
imp 2071 76
all 2072
imp 2073 76
+ 1343 620
= 17 2075
imp 2076 76
all 2077
imp 2078 76
imp 2079 76
imp 2074 2080
imp 2081 76
imp 2082 76
imp 1334 2083
imp 2084 76
imp 2085 76
imp 397 2086
imp 2087 76
imp 2088 76
all 2089
imp 2090 76
imp 2091 76
all 2092
imp 2093 76
+ 769 1
= 2095 380
imp 2096 76
all 2097
imp 2098 76
imp 2099 714
= 716 768
imp 2101 76
all 2102
imp 2103 76
= 721 398
v n22
= 147 2106
imp 2107 76
all 2108
imp 2109 76
imp 2110 422
all 2111
all 2112
s 723
* 2114 5
s 2115
= 426 2116
imp 2117 76
all 2118
imp 2119 76
* 1 2116
+ 2121 200
= 17 2122
imp 2123 76
all 2124
imp 2125 76
imp 2126 76
imp 2120 2127
imp 2128 76
imp 2129 76
imp 2113 2130
imp 2131 76
imp 2132 76
imp 397 2133
imp 2134 76
imp 2135 76
all 2136
imp 2137 76
imp 2138 76
all 2139
imp 2140 76
imp 2141 805
imp 2142 76
imp 2143 76
imp 2105 2144
imp 2145 76
imp 2146 76
all 2147
imp 2148 76
imp 2149 76
all 2150
imp 2151 76
imp 2152 76
all 2153
imp 2154 76
imp 2155 76
all 2156
imp 2157 76
imp 2104 2158
imp 2159 76
imp 2100 2160
imp 2161 76
* 827 731
s 2163
= 7 2164
imp 2165 76
all 2166
imp 2167 76
* 1 2164
+ 2169 5
= 1335 2170
imp 2171 76
all 2172
imp 2173 76
imp 2174 76
imp 2168 2175
imp 2176 76
imp 2177 845
imp 2178 76
imp 2179 76
imp 2162 2180
imp 2181 76
imp 2182 76
imp 708 2183
imp 2184 76
imp 2185 76
imp 684 2186
imp 2187 76
imp 2188 76
imp 2094 2189
imp 2190 76
imp 2191 76
all 2192
imp 2193 76
imp 2194 76
all 2195
imp 2196 76
imp 2197 76
all 2198
imp 2199 76
imp 2200 76
all 2201
imp 2202 76
imp 2203 76
all 2204
imp 2205 76
imp 2206 589
imp 2207 76
imp 2208 76
imp 296 2209
imp 2210 76
imp 2211 76
all 2212
imp 2213 76
imp 2214 76
all 2215
imp 2216 76
imp 1940 2217
all 2218
imp 2219 76
imp 2070 2220
imp 2221 76
imp 2222 76
imp 332 2223
imp 2224 76
imp 2225 76
all 2226
imp 2227 76
imp 2228 76
all 2229
imp 2230 76
imp 2231 91
imp 2058 2232
all 2233
all 2234
imp 1921 2235
= 333 198
imp 2237 76
all 2238
imp 2239 76
imp 2240 1917
all 2241
all 2242
all 2243
s 201
* 2245 5
s 2246
= 199 2247
imp 2248 76
all 2249
imp 2250 76
* 1 2247
+ 2252 114
= 17 2253
imp 2254 76
all 2255
imp 2256 76
imp 2257 76
imp 2251 2258
imp 2259 76
= 7 500
imp 2261 76
all 2262
imp 2263 76
imp 2264 2044
all 2265
imp 2266 76
imp 2260 2267
imp 2268 76
imp 2269 76
imp 332 2270
imp 2271 76
imp 2272 76
all 2273
imp 2274 76
imp 2275 76
all 2276
imp 2277 76
= 333 2247
imp 2279 76
all 2280
imp 2281 76
+ 2252 99
= 17 2283
imp 2284 76
all 2285
imp 2286 76
imp 2287 76
imp 2282 2288
imp 2289 76
imp 2264 2217
all 2291
imp 2292 76
imp 2290 2293
imp 2294 76
imp 2295 76
imp 332 2296
imp 2297 76
imp 2298 76
all 2299
imp 2300 76
imp 2301 76
all 2302
imp 2303 76
imp 2304 91
imp 2278 2305
all 2306
all 2307
imp 2244 2308
imp 2236 2309
all 2310
= 333 0
imp 2312 76
all 2313
imp 2314 76
* 201 620
s 2316
= 147 2317
imp 2318 76
all 2319
imp 2320 76
* 1 2317
+ 2322 17
= 380 2323
imp 2324 76
all 2325
imp 2326 76
imp 2327 76
imp 2321 2328
imp 2329 76
= 655 200
imp 2331 76
all 2332
imp 2333 76
imp 2334 161
= 375 499
imp 2336 76
all 2337
imp 2338 76
= 381 367
= 426 1212
imp 2341 76
all 2342
imp 2343 76
+ 1217 200
= 17 2345
imp 2346 76
all 2347
imp 2348 76
imp 2349 76
imp 2344 2350
imp 2351 76
imp 2352 76
imp 1210 2353
imp 2354 76
imp 2355 76
imp 397 2356
imp 2357 76
imp 2358 76
all 2359
imp 2360 76
imp 2361 76
all 2362
imp 2363 76
imp 2364 536
imp 2365 76
imp 2366 76
imp 2340 2367
imp 2368 76
imp 2369 76
all 2370
imp 2371 76
imp 2372 76
all 2373
imp 2374 76
imp 2375 76
all 2376
imp 2377 76
imp 2378 76
all 2379
imp 2380 76
imp 2339 2381
imp 2382 76
imp 2335 2383
imp 2384 76
imp 2385 1847
imp 2386 76
imp 2387 76
imp 2330 2388
imp 2389 76
imp 2390 76
all 2391
imp 2392 76
imp 2393 76
all 2394
imp 2395 76
= 622 771
imp 2397 76
all 2398
imp 2399 76
+ 776 620
= 17 2401
imp 2402 76
all 2403
imp 2404 76
imp 2405 76
imp 2400 2406
imp 2407 76
imp 2408 76
imp 767 2409
imp 2410 76
imp 2411 76
imp 397 2412
imp 2413 76
imp 2414 76
all 2415
imp 2416 76
imp 2417 76
all 2418
imp 2419 76
= 369 380
imp 2421 76
all 2422
imp 2423 76
imp 2424 714
= 716 367
imp 2426 76
all 2427
imp 2428 76
= 721 382
imp 455 805
imp 2431 76
imp 2432 76
imp 2430 2433
imp 2434 76
imp 2435 76
all 2436
imp 2437 76
imp 2438 76
all 2439
imp 2440 76
imp 2441 76
all 2442
imp 2443 76
imp 2444 76
all 2445
imp 2446 76
imp 2429 2447
imp 2448 76
imp 2425 2449
imp 2450 76
* 827 456
s 2452
= 7 2453
imp 2454 76
all 2455
imp 2456 76
* 1 2453
+ 2458 5
= 768 2459
imp 2460 76
all 2461
imp 2462 76
imp 2463 76
imp 2457 2464
imp 2465 76
imp 2466 845
imp 2467 76
imp 2468 76
imp 2451 2469
imp 2470 76
imp 2471 76
imp 708 2472
imp 2473 76
imp 2474 76
imp 684 2475
imp 2476 76
imp 2477 76
imp 2420 2478
imp 2479 76
imp 2480 76
all 2481
imp 2482 76
imp 2483 76
all 2484
imp 2485 76
imp 2486 76
all 2487
imp 2488 76
imp 2489 76
all 2490
imp 2491 76
imp 2492 76
all 2493
imp 2494 76
imp 2495 91
imp 2396 2496
imp 2315 2497
all 2498
all 2499
all 2500
= 199 319
imp 2502 76
all 2503
imp 2504 76
+ 324 114
= 17 2506
imp 2507 76
all 2508
imp 2509 76
imp 2510 76
imp 2505 2511
imp 2512 76
imp 349 1029
all 2514
imp 2515 76
imp 2513 2516
imp 2517 76
imp 2518 76
imp 332 2519
imp 2520 76
imp 2521 76
all 2522
imp 2523 76
imp 2524 76
all 2525
imp 2526 76
imp 1384 1563
imp 2528 76
imp 2529 76
imp 708 2530
imp 2531 76
imp 2532 76
imp 684 2533
imp 2534 76
imp 2535 76
imp 1477 2536
imp 2537 76
imp 2538 76
all 2539
imp 2540 76
imp 2541 76
all 2542
imp 2543 76
imp 2544 76
all 2545
imp 2546 76
imp 2547 76
all 2548
imp 2549 76
imp 2550 76
all 2551
imp 2552 76
imp 2553 589
imp 2554 76
imp 2555 76
imp 296 2556
imp 2557 76
imp 2558 76
all 2559
imp 2560 76
imp 2561 76
all 2562
imp 2563 76
imp 349 2564
all 2565
imp 2566 76
imp 345 2567
imp 2568 76
imp 2569 76
imp 332 2570
imp 2571 76
imp 2572 76
all 2573
imp 2574 76
imp 2575 76
all 2576
imp 2577 76
imp 2578 91
imp 2527 2579
all 2580
all 2581
imp 2501 2582
ind 2236
= 1 5
= 1 17
imp 349 2044
all 2587
imp 2588 76
imp 345 2589
imp 2590 76
imp 2591 76
imp 332 2592
imp 2593 76
imp 2594 76
all 2595
imp 2596 76
imp 2597 76
all 2598
imp 2599 76
imp 2600 161
imp 1074 562
imp 2602 76
imp 2603 76
all 2604
imp 2605 76
imp 2606 76
all 2607
imp 2608 76
imp 2609 589
imp 2610 76
imp 2611 76
imp 296 2612
imp 2613 76
imp 2614 76
all 2615
imp 2616 76
imp 2617 76
all 2618
imp 2619 76
imp 349 2620
all 2621
imp 2622 76
imp 345 2623
imp 2624 76
imp 2625 76
imp 332 2626
imp 2627 76
imp 2628 76
all 2629
imp 2630 76
imp 2631 76
all 2632
imp 2633 76
imp 2634 161
all 2635
= 427 359
imp 2637 76
all 2638
imp 2639 76
imp 2640 76
imp 356 2641
imp 2642 76
imp 2643 562
imp 2644 76
imp 2645 76
all 2646
imp 2647 76
imp 2648 76
all 2649
imp 2650 76
imp 2651 589
imp 2652 76
imp 2653 76
imp 296 2654
imp 2655 76
imp 2656 76
all 2657
imp 2658 76
imp 2659 76
all 2660
imp 2661 76
imp 349 2662
all 2663
imp 2664 76
imp 345 2665
imp 2666 76
imp 2667 76
imp 332 2668
imp 2669 76
imp 2670 76
all 2671
imp 2672 76
imp 2673 76
all 2674
imp 2675 76
imp 2676 161
all 2677
all 2678
hyp
spec 618 114 2680
spec 2679 99 2681
spec 2636 17 2682
spec 2601 5 2683
mp 2527 2684 2680
refl 5
law 2686
subst 2586 5 0 2685 2687
= 0 1
imp 349 2217
all 2690
imp 2691 76
imp 345 2692
imp 2693 76
imp 2694 76
imp 332 2695
imp 2696 76
imp 2697 76
all 2698
imp 2699 76
imp 2700 76
all 2701
imp 2702 76
imp 2703 161
= 622 2116
imp 2705 76
all 2706
imp 2707 76
+ 2121 620
= 17 2709
imp 2710 76
all 2711
imp 2712 76
imp 2713 76
imp 2708 2714
imp 2715 76
imp 2716 76
imp 2113 2717
imp 2718 76
imp 2719 76
imp 397 2720
imp 2721 76
imp 2722 76
all 2723
imp 2724 76
imp 2725 76
all 2726
imp 2727 76
* 827 1335
s 2729
= 7 2730
imp 2731 76
all 2732
imp 2733 76
* 1 2730
+ 2735 5
= 723 2736
imp 2737 76
all 2738
imp 2739 76
imp 2740 76
imp 2734 2741
imp 2742 76
imp 2743 845
imp 2744 76
imp 2745 76
imp 826 2746
imp 2747 76
imp 2748 76
imp 708 2749
imp 2750 76
imp 2751 76
imp 684 2752
imp 2753 76
imp 2754 76
imp 2728 2755
imp 2756 76
imp 2757 76
all 2758
imp 2759 76
imp 2760 76
all 2761
imp 2762 76
imp 2763 76
all 2764
imp 2765 76
imp 2766 76
all 2767
imp 2768 76
imp 2769 76
all 2770
imp 2771 76
imp 2772 589
imp 2773 76
imp 2774 76
imp 296 2775
imp 2776 76
imp 2777 76
all 2778
imp 2779 76
imp 2780 76
all 2781
imp 2782 76
imp 349 2783
all 2784
imp 2785 76
imp 345 2786
imp 2787 76
imp 2788 76
imp 332 2789
imp 2790 76
imp 2791 76
all 2792
imp 2793 76
imp 2794 76
all 2795
imp 2796 76
imp 2797 161
all 2798
* 827 723
s 2800
= 7 2801
imp 2802 76
all 2803
imp 2804 76
* 1 2801
+ 2806 5
= 1327 2807
imp 2808 76
all 2809
imp 2810 76
imp 2811 76
imp 2805 2812
imp 2813 76
imp 2814 845
imp 2815 76
imp 2816 76
imp 826 2817
imp 2818 76
imp 2819 76
imp 708 2820
imp 2821 76
imp 2822 76
imp 684 2823
imp 2824 76
imp 2825 76
imp 646 2826
imp 2827 76
imp 2828 76
all 2829
imp 2830 76
imp 2831 76
all 2832
imp 2833 76
imp 2834 76
all 2835
imp 2836 76
imp 2837 76
all 2838
imp 2839 76
imp 2840 76
all 2841
imp 2842 76
imp 2843 589
imp 2844 76
imp 2845 76
imp 296 2846
imp 2847 76
imp 2848 76
all 2849
imp 2850 76
imp 2851 76
all 2852
imp 2853 76
imp 349 2854
all 2855
imp 2856 76
imp 345 2857
imp 2858 76
imp 2859 76
imp 332 2860
imp 2861 76
imp 2862 76
all 2863
imp 2864 76
imp 2865 76
all 2866
imp 2867 76
imp 2868 161
all 2869
all 2870
= 2106 835
imp 2872 76
all 2873
imp 2874 76
imp 2875 76
imp 833 2876
imp 2877 76
imp 2878 845
imp 2879 76
imp 2880 76
imp 826 2881
imp 2882 76
imp 2883 76
imp 708 2884
imp 2885 76
imp 2886 76
imp 684 2887
imp 2888 76
imp 2889 76
imp 646 2890
imp 2891 76
imp 2892 76
all 2893
imp 2894 76
imp 2895 76
all 2896
imp 2897 76
imp 2898 76
all 2899
imp 2900 76
imp 2901 76
all 2902
imp 2903 76
imp 2904 76
all 2905
imp 2906 76
imp 2907 589
imp 2908 76
imp 2909 76
imp 296 2910
imp 2911 76
imp 2912 76
all 2913
imp 2914 76
imp 2915 76
all 2916
imp 2917 76
imp 349 2918
all 2919
imp 2920 76
imp 345 2921
imp 2922 76
imp 2923 76
imp 332 2924
imp 2925 76
imp 2926 76
all 2927
imp 2928 76
imp 2929 76
all 2930
imp 2931 76
imp 2932 161
all 2933
all 2934
all 2935
spec 904 620 2680
spec 2936 499 2937
spec 2871 200 2938
spec 2799 17 2939
spec 2704 1 2940
mp 2578 2941 2680
refl 1
law 2943
subst 2585 1 0 2942 2944
refl 0
law 2946
subst 2689 0 1 2945 2947
subst 2585 0 5 2688 2948
intro 2949
intro 2950
gen 2951
gen 2952
intro 2953
mp 2583 2584 2954
* 621 5
s 2956
= 199 2957
imp 2958 76
all 2959
imp 2960 76
* 1 2957
+ 2962 114
= 17 2963
imp 2964 76
all 2965
imp 2966 76
imp 2967 76
imp 2961 2968
imp 2969 76
= 7 380
imp 2971 76
all 2972
imp 2973 76
* 201 768
s 2975
= 147 2976
imp 2977 76
all 2978
imp 2979 76
* 1 2976
+ 2981 17
= 427 2982
imp 2983 76
all 2984
imp 2985 76
imp 2986 76
imp 2980 2987
imp 2988 76
= 1316 200
imp 2990 76
all 2991
imp 2992 76
imp 2993 161
= 375 456
imp 2995 76
all 2996
imp 2997 76
= 381 760
imp 1363 536
imp 3000 76
imp 3001 76
imp 2999 3002
imp 3003 76
imp 3004 76
all 3005
imp 3006 76
imp 3007 76
all 3008
imp 3009 76
imp 3010 76
all 3011
imp 3012 76
imp 3013 76
all 3014
imp 3015 76
imp 2998 3016
imp 3017 76
imp 2994 3018
imp 3019 76
imp 3020 559
imp 3021 76
imp 3022 76
imp 2989 3023
imp 3024 76
imp 3025 76
all 3026
imp 3027 76
imp 3028 76
all 3029
imp 3030 76
imp 3031 589
imp 3032 76
imp 3033 76
imp 296 3034
imp 3035 76
imp 3036 76
all 3037
imp 3038 76
imp 3039 76
all 3040
imp 3041 76
imp 2974 3042
all 3043
imp 3044 76
imp 2970 3045
imp 3046 76
imp 3047 76
imp 332 3048
imp 3049 76
imp 3050 76
all 3051
imp 3052 76
imp 3053 76
all 3054
imp 3055 76
* 621 367
s 3057
= 147 3058
imp 3059 76
all 3060
imp 3061 76
* 1 3058
+ 3063 17
= 350 3064
imp 3065 76
all 3066
imp 3067 76
imp 3068 76
imp 3062 3069
imp 3070 76
+ 827 1
= 3072 620
imp 3073 76
all 3074
imp 3075 76
imp 3076 161
+ 620 1
= 3078 380
imp 3079 76
all 3080
imp 3081 76
+ 350 99
= 3083 357
= 426 771
imp 3085 76
all 3086
imp 3087 76
+ 776 200
= 17 3089
imp 3090 76
all 3091
imp 3092 76
imp 3093 76
imp 3088 3094
imp 3095 76
imp 3096 76
imp 767 3097
imp 3098 76
imp 3099 76
imp 397 3100
imp 3101 76
imp 3102 76
all 3103
imp 3104 76
imp 3105 76
all 3106
imp 3107 76
= 199 1178
imp 3109 76
all 3110
imp 3111 76
+ 1183 114
= 17 3113
imp 3114 76
all 3115
imp 3116 76
imp 3117 76
imp 3112 3118
imp 3119 76
imp 3120 76
imp 1175 3121
imp 3122 76
imp 3123 76
imp 397 3124
imp 3125 76
imp 3126 76
all 3127
imp 3128 76
imp 3129 76
all 3130
imp 3131 76
imp 3132 533
imp 3133 76
imp 3134 76
imp 3108 3135
imp 3136 76
imp 3137 76
imp 3084 3138
imp 3139 76
imp 3140 76
all 3141
imp 3142 76
imp 3143 76
all 3144
imp 3145 76
imp 3146 76
all 3147
imp 3148 76
imp 3149 76
all 3150
imp 3151 76
imp 3082 3152
imp 3153 76
imp 3077 3154
imp 3155 76
imp 3156 559
imp 3157 76
imp 3158 76
imp 3071 3159
imp 3160 76
imp 3161 76
all 3162
imp 3163 76
imp 3164 76
all 3165
imp 3166 76
= 99 8
imp 3168 76
imp 3167 3169
imp 3170 76
imp 3171 76
imp 3056 3172
imp 3173 76
imp 3174 76
all 3175
imp 3176 76
imp 3177 76
all 3178
s 500
* 3180 5
s 3181
= 333 3182
imp 3183 76
all 3184
imp 3185 76
* 1 3182
+ 3187 99
= 17 3188
imp 3189 76
all 3190
imp 3191 76
imp 3192 76
imp 3186 3193
imp 3194 76
= 7 621
imp 3196 76
all 3197
imp 3198 76
imp 3199 1127
all 3200
imp 3201 76
imp 3195 3202
imp 3203 76
imp 3204 76
imp 332 3205
imp 3206 76
imp 3207 76
all 3208
imp 3209 76
imp 3210 76
all 3211
imp 3212 76
* 827 5
s 3214
= 199 3215
imp 3216 76
all 3217
imp 3218 76
* 1 3215
+ 3220 114
= 17 3221
imp 3222 76
all 3223
imp 3224 76
imp 3225 76
imp 3219 3226
imp 3227 76
= 7 367
imp 3229 76
all 3230
imp 3231 76
* 201 427
s 3233
= 147 3234
imp 3235 76
all 3236
imp 3237 76
* 1 3234
+ 3239 17
= 760 3240
imp 3241 76
all 3242
imp 3243 76
imp 3244 76
imp 3238 3245
imp 3246 76
= 2095 200
imp 3248 76
all 3249
imp 3250 76
imp 3251 161
= 375 768
imp 3253 76
all 3254
imp 3255 76
= 381 398
imp 2141 536
imp 3258 76
imp 3259 76
imp 3257 3260
imp 3261 76
imp 3262 76
all 3263
imp 3264 76
imp 3265 76
all 3266
imp 3267 76
imp 3268 76
all 3269
imp 3270 76
imp 3271 76
all 3272
imp 3273 76
imp 3256 3274
imp 3275 76
imp 3252 3276
imp 3277 76
imp 3278 559
imp 3279 76
imp 3280 76
imp 3247 3281
imp 3282 76
imp 3283 76
all 3284
imp 3285 76
imp 3286 76
all 3287
imp 3288 76
imp 3289 589
imp 3290 76
imp 3291 76
imp 296 3292
imp 3293 76
imp 3294 76
all 3295
imp 3296 76
imp 3297 76
all 3298
imp 3299 76
imp 3232 3300
all 3301
imp 3302 76
imp 3228 3303
imp 3304 76
imp 3305 76
imp 332 3306
imp 3307 76
imp 3308 76
all 3309
imp 3310 76
imp 3311 76
all 3312
imp 3313 76
* 827 350
s 3315
= 147 3316
imp 3317 76
all 3318
imp 3319 76
* 1 3316
+ 3321 17
= 357 3322
imp 3323 76
all 3324
imp 3325 76
imp 3326 76
imp 3320 3327
imp 3328 76
imp 2424 161
imp 796 533
imp 3331 76
imp 3332 76
imp 455 3333
imp 3334 76
imp 3335 76
imp 2430 3336
imp 3337 76
imp 3338 76
all 3339
imp 3340 76
imp 3341 76
all 3342
imp 3343 76
imp 3344 76
all 3345
imp 3346 76
imp 3347 76
all 3348
imp 3349 76
imp 2429 3350
imp 3351 76
imp 3330 3352
imp 3353 76
imp 3354 559
imp 3355 76
imp 3356 76
imp 3329 3357
imp 3358 76
imp 3359 76
all 3360
imp 3361 76
imp 3362 76
all 3363
imp 3364 76
imp 3365 1274
imp 3366 76
imp 3367 76
imp 3314 3368
imp 3369 76
imp 3370 76
all 3371
imp 3372 76
imp 3373 76
all 3374
imp 3375 76
imp 3213 3376
imp 925 3042
all 3378
imp 3379 76
imp 921 3380
imp 3381 76
imp 3382 76
imp 332 3383
imp 3384 76
imp 3385 76
all 3386
imp 3387 76
imp 3388 76
all 3389
imp 3390 76
* 201 760
s 3392
= 147 3393
imp 3394 76
all 3395
imp 3396 76
* 1 3393
+ 3398 17
= 398 3399
imp 3400 76
all 3401
imp 3402 76
imp 3403 76
imp 3397 3404
imp 3405 76
= 1478 200
imp 3407 76
all 3408
imp 3409 76
imp 3410 161
= 375 427
imp 3412 76
all 3413
imp 3414 76
= 381 731
imp 1524 536
imp 3417 76
imp 3418 76
imp 3416 3419
imp 3420 76
imp 3421 76
all 3422
imp 3423 76
imp 3424 76
all 3425
imp 3426 76
imp 3427 76
all 3428
imp 3429 76
imp 3430 76
all 3431
imp 3432 76
imp 3415 3433
imp 3434 76
imp 3411 3435
imp 3436 76
imp 3437 559
imp 3438 76
imp 3439 76
imp 3406 3440
imp 3441 76
imp 3442 76
all 3443
imp 3444 76
imp 3445 76
all 3446
imp 3447 76
imp 3448 589
imp 3449 76
imp 3450 76
imp 296 3451
imp 3452 76
imp 3453 76
all 3454
imp 3455 76
imp 3456 76
all 3457
imp 3458 76
imp 1059 3459
all 3460
imp 3461 76
imp 1055 3462
imp 3463 76
imp 3464 76
imp 332 3465
imp 3466 76
imp 3467 76
all 3468
imp 3469 76
imp 3470 76
all 3471
imp 3472 76
* 500 357
s 3474
= 147 3475
imp 3476 76
all 3477
imp 3478 76
* 1 3475
+ 3480 17
= 382 3481
imp 3482 76
all 3483
imp 3484 76
imp 3485 76
imp 3479 3486
imp 3487 76
= 941 499
imp 3489 76
all 3490
imp 3491 76
imp 3492 161
= 1162 350
imp 3494 76
all 3495
imp 3496 76
= 1167 456
imp 986 1240
imp 3499 76
imp 3500 76
imp 3498 3501
imp 3502 76
imp 3503 76
all 3504
imp 3505 76
imp 3506 76
all 3507
imp 3508 76
imp 3509 76
all 3510
imp 3511 76
imp 3512 76
all 3513
imp 3514 76
imp 3497 3515
imp 3516 76
imp 3493 3517
imp 3518 76
imp 3519 559
imp 3520 76
imp 3521 76
imp 3488 3522
imp 3523 76
imp 3524 76
all 3525
imp 3526 76
imp 3527 76
all 3528
imp 3529 76
imp 3530 1274
imp 3531 76
imp 3532 76
imp 3473 3533
imp 3534 76
imp 3535 76
all 3536
imp 3537 76
imp 3538 76
all 3539
imp 3540 76
imp 3391 3541
all 3542
imp 3247 1010
imp 3544 76
imp 3545 76
all 3546
imp 3547 76
imp 3548 76
all 3549
imp 3550 76
imp 3551 589
imp 3552 76
imp 3553 76
imp 296 3554
imp 3555 76
imp 3556 76
all 3557
imp 3558 76
imp 3559 76
all 3560
imp 3561 76
imp 925 3562
all 3563
imp 3564 76
imp 921 3565
imp 3566 76
imp 3567 76
imp 332 3568
imp 3569 76
imp 3570 76
all 3571
imp 3572 76
imp 3573 76
all 3574
imp 3575 76
* 201 398
s 3577
= 147 3578
imp 3579 76
all 3580
imp 3581 76
* 1 3578
+ 3583 17
= 731 3584
imp 3585 76
all 3586
imp 3587 76
imp 3588 76
imp 3582 3589
imp 3590 76
imp 3591 1108
imp 3592 76
imp 3593 76
all 3594
imp 3595 76
imp 3596 76
all 3597
imp 3598 76
imp 3599 589
imp 3600 76
imp 3601 76
imp 296 3602
imp 3603 76
imp 3604 76
all 3605
imp 3606 76
imp 3607 76
all 3608
imp 3609 76
imp 1059 3610
all 3611
imp 3612 76
imp 1055 3613
imp 3614 76
imp 3615 76
imp 332 3616
imp 3617 76
imp 3618 76
all 3619
imp 3620 76
imp 3621 76
all 3622
imp 3623 76
* 500 382
s 3625
= 147 3626
imp 3627 76
all 3628
imp 3629 76
* 1 3626
+ 3631 17
= 456 3632
imp 3633 76
all 3634
imp 3635 76
imp 3636 76
imp 3630 3637
imp 3638 76
imp 3639 1264
imp 3640 76
imp 3641 76
all 3642
imp 3643 76
imp 3644 76
all 3645
imp 3646 76
imp 3647 1274
imp 3648 76
imp 3649 76
imp 3624 3650
imp 3651 76
imp 3652 76
all 3653
imp 3654 76
imp 3655 76
all 3656
imp 3657 76
imp 3576 3658
all 3659
all 3660
= 398 933
imp 3662 76
all 3663
imp 3664 76
imp 3665 76
imp 931 3666
imp 3667 76
imp 3668 1010
imp 3669 76
imp 3670 76
all 3671
imp 3672 76
imp 3673 76
all 3674
imp 3675 76
imp 3676 589
imp 3677 76
imp 3678 76
imp 296 3679
imp 3680 76
imp 3681 76
all 3682
imp 3683 76
imp 3684 76
all 3685
imp 3686 76
imp 925 3687
all 3688
imp 3689 76
imp 921 3690
imp 3691 76
imp 3692 76
imp 332 3693
imp 3694 76
imp 3695 76
all 3696
imp 3697 76
imp 3698 76
all 3699
imp 3700 76
= 1335 1067
imp 3702 76
all 3703
imp 3704 76
imp 3705 76
imp 1065 3706
imp 3707 76
imp 3708 1108
imp 3709 76
imp 3710 76
all 3711
imp 3712 76
imp 3713 76
all 3714
imp 3715 76
imp 3716 589
imp 3717 76
imp 3718 76
imp 296 3719
imp 3720 76
imp 3721 76
all 3722
imp 3723 76
imp 3724 76
all 3725
imp 3726 76
imp 1059 3727
all 3728
imp 3729 76
imp 1055 3730
imp 3731 76
imp 3732 76
imp 332 3733
imp 3734 76
imp 3735 76
all 3736
imp 3737 76
imp 3738 76
all 3739
imp 3740 76
= 768 1149
imp 3742 76
all 3743
imp 3744 76
imp 3745 76
imp 1147 3746
imp 3747 76
imp 3748 1264
imp 3749 76
imp 3750 76
all 3751
imp 3752 76
imp 3753 76
all 3754
imp 3755 76
imp 3756 1274
imp 3757 76
imp 3758 76
imp 3741 3759
imp 3760 76
imp 3761 76
all 3762
imp 3763 76
imp 3764 76
all 3765
imp 3766 76
imp 3701 3767
all 3768
all 3769
all 3770
spec 1290 200 2680
spec 3771 114 3772
spec 3661 99 3773
spec 3543 17 3774
spec 3377 5 3775
mp 2278 3776 2680
= 99 17
* 368 5
s 3779
= 199 3780
imp 3781 76
all 3782
imp 3783 76
* 1 3780
+ 3785 114
= 17 3786
imp 3787 76
all 3788
imp 3789 76
imp 3790 76
imp 3784 3791
imp 3792 76
= 7 350
imp 3794 76
all 3795
imp 3796 76
v n25
= 147 3798
imp 3799 76
all 3800
imp 3801 76
imp 3802 422
all 3803
all 3804
s 1489
* 3806 5
s 3807
= 622 3808
imp 3809 76
all 3810
imp 3811 76
* 1 3808
+ 3813 620
= 17 3814
imp 3815 76
all 3816
imp 3817 76
imp 3818 76
imp 3812 3819
imp 3820 76
imp 3821 76
imp 3805 3822
imp 3823 76
imp 3824 76
imp 397 3825
imp 3826 76
imp 3827 76
all 3828
imp 3829 76
imp 3830 76
all 3831
imp 3832 76
+ 732 1
= 3834 380
imp 3835 76
all 3836
imp 3837 76
imp 3838 714
= 716 731
imp 3840 76
all 3841
imp 3842 76
= 721 1327
v n26
= 147 3845
imp 3846 76
all 3847
imp 3848 76
imp 3849 422
all 3850
all 3851
v n24
s 3853
* 3854 5
s 3855
= 426 3856
imp 3857 76
all 3858
imp 3859 76
* 1 3856
+ 3861 200
= 17 3862
imp 3863 76
all 3864
imp 3865 76
imp 3866 76
imp 3860 3867
imp 3868 76
imp 3869 76
imp 3852 3870
imp 3871 76
imp 3872 76
imp 397 3873
imp 3874 76
imp 3875 76
all 3876
imp 3877 76
imp 3878 76
all 3879
imp 3880 76
imp 3881 805
imp 3882 76
imp 3883 76
imp 3844 3884
imp 3885 76
imp 3886 76
all 3887
imp 3888 76
imp 3889 76
all 3890
imp 3891 76
imp 3892 76
all 3893
imp 3894 76
imp 3895 76
all 3896
imp 3897 76
imp 3843 3898
imp 3899 76
imp 3839 3900
imp 3901 76
* 827 2106
s 3903
= 7 3904
imp 3905 76
all 3906
imp 3907 76
* 1 3904
+ 3909 5
= 1489 3910
imp 3911 76
all 3912
imp 3913 76
imp 3914 76
imp 3908 3915
imp 3916 76
imp 3917 845
imp 3918 76
imp 3919 76
imp 3902 3920
imp 3921 76
imp 3922 76
imp 708 3923
imp 3924 76
imp 3925 76
imp 684 3926
imp 3927 76
imp 3928 76
imp 3833 3929
imp 3930 76
imp 3931 76
all 3932
imp 3933 76
imp 3934 76
all 3935
imp 3936 76
imp 3937 76
all 3938
imp 3939 76
imp 3940 76
all 3941
imp 3942 76
imp 3943 76
all 3944
imp 3945 76
imp 3946 589
imp 3947 76
imp 3948 76
imp 296 3949
imp 3950 76
imp 3951 76
all 3952
imp 3953 76
imp 3954 76
all 3955
imp 3956 76
imp 3797 3957
all 3958
imp 3959 76
imp 3793 3960
imp 3961 76
imp 3962 76
imp 332 3963
imp 3964 76
imp 3965 76
all 3966
imp 3967 76
imp 3968 76
all 3969
imp 3970 76
= 147 959
imp 3972 76
all 3973
imp 3974 76
imp 3975 422
all 3976
all 3977
s 769
* 3979 5
s 3980
= 655 3981
imp 3982 76
all 3983
imp 3984 76
* 1 3981
+ 3986 499
= 17 3987
imp 3988 76
all 3989
imp 3990 76
imp 3991 76
imp 3985 3992
imp 3993 76
imp 3994 76
imp 3978 3995
imp 3996 76
imp 3997 76
imp 397 3998
imp 3999 76
imp 4000 76
all 4001
imp 4002 76
imp 4003 76
all 4004
imp 4005 76
= 1316 382
imp 4007 76
all 4008
imp 4009 76
imp 4010 714
+ 382 1
= 4012 456
imp 4013 76
all 4014
imp 4015 76
+ 427 99
= 4017 760
= 199 734
imp 4019 76
all 4020
imp 4021 76
+ 739 114
= 17 4023
imp 4024 76
all 4025
imp 4026 76
imp 4027 76
imp 4022 4028
imp 4029 76
imp 4030 76
imp 730 4031
imp 4032 76
imp 4033 76
imp 397 4034
imp 4035 76
imp 4036 76
all 4037
imp 4038 76
imp 4039 76
all 4040
imp 4041 76
imp 4042 802
imp 4043 76
imp 4044 76
imp 1363 4045
imp 4046 76
imp 4047 76
imp 4018 4048
imp 4049 76
imp 4050 76
all 4051
imp 4052 76
imp 4053 76
all 4054
imp 4055 76
imp 4056 76
all 4057
imp 4058 76
imp 4059 76
all 4060
imp 4061 76
imp 4016 4062
imp 4063 76
imp 4011 4064
imp 4065 76
* 647 398
s 4067
= 7 4068
imp 4069 76
all 4070
imp 4071 76
* 1 4068
+ 4073 5
= 731 4074
imp 4075 76
all 4076
imp 4077 76
imp 4078 76
imp 4072 4079
imp 4080 76
imp 4081 845
imp 4082 76
imp 4083 76
imp 4066 4084
imp 4085 76
imp 4086 76
imp 708 4087
imp 4088 76
imp 4089 76
imp 4006 4090
imp 4091 76
imp 4092 76
imp 1477 4093
imp 4094 76
imp 4095 76
all 4096
imp 4097 76
imp 4098 76
all 4099
imp 4100 76
imp 4101 76
all 4102
imp 4103 76
imp 4104 76
all 4105
imp 4106 76
imp 4107 76
all 4108
imp 4109 76
= 114 8
imp 4111 76
imp 4110 4112
imp 4113 76
imp 4114 76
imp 3971 4115
imp 4116 76
imp 4117 76
all 4118
imp 4119 76
imp 4120 76
all 4121
s 621
* 4123 5
s 4124
= 426 4125
imp 4126 76
all 4127
imp 4128 76
* 1 4125
+ 4130 200
= 17 4131
imp 4132 76
all 4133
imp 4134 76
imp 4135 76
imp 4129 4136
imp 4137 76
= 7 827
imp 4139 76
all 4140
imp 4141 76
= 622 1499
imp 4143 76
all 4144
imp 4145 76
+ 1504 620
= 17 4147
imp 4148 76
all 4149
imp 4150 76
imp 4151 76
imp 4146 4152
imp 4153 76
imp 4154 76
imp 1496 4155
imp 4156 76
imp 4157 76
imp 397 4158
imp 4159 76
imp 4160 76
all 4161
imp 4162 76
imp 4163 76
all 4164
imp 4165 76
+ 959 1
= 4167 380
imp 4168 76
all 4169
imp 4170 76
imp 4171 714
= 716 760
imp 4173 76
all 4174
imp 4175 76
= 721 1335
= 147 3853
imp 4178 76
all 4179
imp 4180 76
imp 4181 422
all 4182
all 4183
s 2106
* 4185 5
s 4186
= 426 4187
imp 4188 76
all 4189
imp 4190 76
* 1 4187
+ 4192 200
= 17 4193
imp 4194 76
all 4195
imp 4196 76
imp 4197 76
imp 4191 4198
imp 4199 76
imp 4200 76
imp 4184 4201
imp 4202 76
imp 4203 76
imp 397 4204
imp 4205 76
imp 4206 76
all 4207
imp 4208 76
imp 4209 76
all 4210
imp 4211 76
imp 4212 805
imp 4213 76
imp 4214 76
imp 4177 4215
imp 4216 76
imp 4217 76
all 4218
imp 4219 76
imp 4220 76
all 4221
imp 4222 76
imp 4223 76
all 4224
imp 4225 76
imp 4226 76
all 4227
imp 4228 76
imp 4176 4229
imp 4230 76
imp 4172 4231
imp 4232 76
imp 4233 2817
imp 4234 76
imp 4235 76
imp 708 4236
imp 4237 76
imp 4238 76
imp 684 4239
imp 4240 76
imp 4241 76
imp 4166 4242
imp 4243 76
imp 4244 76
all 4245
imp 4246 76
imp 4247 76
all 4248
imp 4249 76
imp 4250 76
all 4251
imp 4252 76
imp 4253 76
all 4254
imp 4255 76
imp 4256 76
all 4257
imp 4258 76
imp 4259 589
imp 4260 76
imp 4261 76
imp 296 4262
imp 4263 76
imp 4264 76
all 4265
imp 4266 76
imp 4267 76
all 4268
imp 4269 76
imp 4142 4270
all 4271
imp 4272 76
imp 4138 4273
imp 4274 76
imp 4275 76
imp 332 4276
imp 4277 76
imp 4278 76
all 4279
imp 4280 76
imp 4281 76
all 4282
imp 4283 76
s 827
* 4285 5
s 4286
= 333 4287
imp 4288 76
all 4289
imp 4290 76
* 1 4287
+ 4292 99
= 17 4293
imp 4294 76
all 4295
imp 4296 76
imp 4297 76
imp 4291 4298
imp 4299 76
= 7 368
imp 4301 76
all 4302
imp 4303 76
= 622 4187
imp 4305 76
all 4306
imp 4307 76
+ 4192 620
= 17 4309
imp 4310 76
all 4311
imp 4312 76
imp 4313 76
imp 4308 4314
imp 4315 76
imp 4316 76
imp 4184 4317
imp 4318 76
imp 4319 76
imp 397 4320
imp 4321 76
imp 4322 76
all 4323
imp 4324 76
imp 4325 76
all 4326
imp 4327 76
+ 1974 1
= 4329 380
imp 4330 76
all 4331
imp 4332 76
imp 4333 714
= 716 398
imp 4335 76
all 4336
imp 4337 76
= 721 723
= 426 3808
imp 4340 76
all 4341
imp 4342 76
+ 3813 200
= 17 4344
imp 4345 76
all 4346
imp 4347 76
imp 4348 76
imp 4343 4349
imp 4350 76
imp 4351 76
imp 3805 4352
imp 4353 76
imp 4354 76
imp 397 4355
imp 4356 76
imp 4357 76
all 4358
imp 4359 76
imp 4360 76
all 4361
imp 4362 76
imp 4363 805
imp 4364 76
imp 4365 76
imp 4339 4366
imp 4367 76
imp 4368 76
all 4369
imp 4370 76
imp 4371 76
all 4372
imp 4373 76
imp 4374 76
all 4375
imp 4376 76
imp 4377 76
all 4378
imp 4379 76
imp 4338 4380
imp 4381 76
imp 4334 4382
imp 4383 76
* 827 1327
s 4385
= 7 4386
imp 4387 76
all 4388
imp 4389 76
* 1 4386
+ 4391 5
= 2106 4392
imp 4393 76
all 4394
imp 4395 76
imp 4396 76
imp 4390 4397
imp 4398 76
imp 4399 845
imp 4400 76
imp 4401 76
imp 4384 4402
imp 4403 76
imp 4404 76
imp 708 4405
imp 4406 76
imp 4407 76
imp 684 4408
imp 4409 76
imp 4410 76
imp 4328 4411
imp 4412 76
imp 4413 76
all 4414
imp 4415 76
imp 4416 76
all 4417
imp 4418 76
imp 4419 76
all 4420
imp 4421 76
imp 4422 76
all 4423
imp 4424 76
imp 4425 76
all 4426
imp 4427 76
imp 4428 589
imp 4429 76
imp 4430 76
imp 296 4431
imp 4432 76
imp 4433 76
all 4434
imp 4435 76
imp 4436 76
all 4437
imp 4438 76
imp 4304 4439
all 4440
imp 4441 76
imp 4300 4442
imp 4443 76
imp 4444 76
imp 332 4445
imp 4446 76
imp 4447 76
all 4448
imp 4449 76
imp 4450 76
all 4451
imp 4452 76
* 656 5
s 4454
= 199 4455
imp 4456 76
all 4457
imp 4458 76
* 1 4455
+ 4460 114
= 17 4461
imp 4462 76
all 4463
imp 4464 76
imp 4465 76
imp 4459 4466
imp 4467 76
= 7 357
imp 4469 76
all 4470
imp 4471 76
= 622 3856
imp 4473 76
all 4474
imp 4475 76
+ 3861 620
= 17 4477
imp 4478 76
all 4479
imp 4480 76
imp 4481 76
imp 4476 4482
imp 4483 76
imp 4484 76
imp 3852 4485
imp 4486 76
imp 4487 76
imp 397 4488
imp 4489 76
imp 4490 76
all 4491
imp 4492 76
imp 4493 76
all 4494
imp 4495 76
+ 1336 1
= 4497 380
imp 4498 76
all 4499
imp 4500 76
imp 4501 714
= 716 1335
imp 4503 76
all 4504
imp 4505 76
= 721 2106
v n27
= 147 4508
imp 4509 76
all 4510
imp 4511 76
imp 4512 422
all 4513
all 4514
s 3798
* 4516 5
s 4517
= 426 4518
imp 4519 76
all 4520
imp 4521 76
* 1 4518
+ 4523 200
= 17 4524
imp 4525 76
all 4526
imp 4527 76
imp 4528 76
imp 4522 4529
imp 4530 76
imp 4531 76
imp 4515 4532
imp 4533 76
imp 4534 76
imp 397 4535
imp 4536 76
imp 4537 76
all 4538
imp 4539 76
imp 4540 76
all 4541
imp 4542 76
imp 4543 805
imp 4544 76
imp 4545 76
imp 4507 4546
imp 4547 76
imp 4548 76
all 4549
imp 4550 76
imp 4551 76
all 4552
imp 4553 76
imp 4554 76
all 4555
imp 4556 76
imp 4557 76
all 4558
imp 4559 76
imp 4506 4560
imp 4561 76
imp 4502 4562
imp 4563 76
* 827 1489
s 4565
= 7 4566
imp 4567 76
all 4568
imp 4569 76
* 1 4566
+ 4571 5
= 3853 4572
imp 4573 76
all 4574
imp 4575 76
imp 4576 76
imp 4570 4577
imp 4578 76
imp 4579 845
imp 4580 76
imp 4581 76
imp 4564 4582
imp 4583 76
imp 4584 76
imp 708 4585
imp 4586 76
imp 4587 76
imp 684 4588
imp 4589 76
imp 4590 76
imp 4496 4591
imp 4592 76
imp 4593 76
all 4594
imp 4595 76
imp 4596 76
all 4597
imp 4598 76
imp 4599 76
all 4600
imp 4601 76
imp 4602 76
all 4603
imp 4604 76
imp 4605 76
all 4606
imp 4607 76
imp 4608 589
imp 4609 76
imp 4610 76
imp 296 4611
imp 4612 76
imp 4613 76
all 4614
imp 4615 76
imp 4616 76
all 4617
imp 4618 76
imp 4472 4619
all 4620
imp 4621 76
imp 4468 4622
imp 4623 76
imp 4624 76
imp 332 4625
imp 4626 76
imp 4627 76
all 4628
imp 4629 76
imp 4630 76
all 4631
imp 4632 76
= 147 1974
imp 4634 76
all 4635
imp 4636 76
imp 4637 422
all 4638
all 4639
s 428
* 4641 5
s 4642
= 655 4643
imp 4644 76
all 4645
imp 4646 76
* 1 4643
+ 4648 499
= 17 4649
imp 4650 76
all 4651
imp 4652 76
imp 4653 76
imp 4647 4654
imp 4655 76
imp 4656 76
imp 4640 4657
imp 4658 76
imp 4659 76
imp 397 4660
imp 4661 76
imp 4662 76
all 4663
imp 4664 76
imp 4665 76
all 4666
imp 4667 76
= 2095 456
imp 4669 76
all 4670
imp 4671 76
imp 4672 714
+ 456 1
= 4674 768
imp 4675 76
all 4676
imp 4677 76
+ 760 99
= 4679 398
= 199 1338
imp 4681 76
all 4682
imp 4683 76
+ 1343 114
= 17 4685
imp 4686 76
all 4687
imp 4688 76
imp 4689 76
imp 4684 4690
imp 4691 76
imp 4692 76
imp 1334 4693
imp 4694 76
imp 4695 76
imp 397 4696
imp 4697 76
imp 4698 76
all 4699
imp 4700 76
imp 4701 76
all 4702
imp 4703 76
imp 4704 802
imp 4705 76
imp 4706 76
imp 2141 4707
imp 4708 76
imp 4709 76
imp 4680 4710
imp 4711 76
imp 4712 76
all 4713
imp 4714 76
imp 4715 76
all 4716
imp 4717 76
imp 4718 76
all 4719
imp 4720 76
imp 4721 76
all 4722
imp 4723 76
imp 4678 4724
imp 4725 76
imp 4673 4726
imp 4727 76
* 1176 731
s 4729
= 7 4730
imp 4731 76
all 4732
imp 4733 76
* 1 4730
+ 4735 5
= 1335 4736
imp 4737 76
all 4738
imp 4739 76
imp 4740 76
imp 4734 4741
imp 4742 76
imp 4743 845
imp 4744 76
imp 4745 76
imp 4728 4746
imp 4747 76
imp 4748 76
imp 708 4749
imp 4750 76
imp 4751 76
imp 4668 4752
imp 4753 76
imp 4754 76
imp 2094 4755
imp 4756 76
imp 4757 76
all 4758
imp 4759 76
imp 4760 76
all 4761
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
imp 4772 1274
imp 4773 76
imp 4774 76
imp 4633 4775
imp 4776 76
imp 4777 76
all 4778
imp 4779 76
imp 4780 76
all 4781
imp 4782 76
imp 4453 4783
imp 925 3957
all 4785
imp 4786 76
imp 921 4787
imp 4788 76
imp 4789 76
imp 332 4790
imp 4791 76
imp 4792 76
all 4793
imp 4794 76
imp 4795 76
all 4796
imp 4797 76
= 622 4518
imp 4799 76
all 4800
imp 4801 76
+ 4523 620
= 17 4803
imp 4804 76
all 4805
imp 4806 76
imp 4807 76
imp 4802 4808
imp 4809 76
imp 4810 76
imp 4515 4811
imp 4812 76
imp 4813 76
imp 397 4814
imp 4815 76
imp 4816 76
all 4817
imp 4818 76
imp 4819 76
all 4820
imp 4821 76
+ 2114 1
= 4823 380
imp 4824 76
all 4825
imp 4826 76
imp 4827 714
= 716 723
imp 4829 76
all 4830
imp 4831 76
= 721 1489
v n28
= 147 4834
imp 4835 76
all 4836
imp 4837 76
imp 4838 422
all 4839
all 4840
s 3845
* 4842 5
s 4843
= 426 4844
imp 4845 76
all 4846
imp 4847 76
* 1 4844
+ 4849 200
= 17 4850
imp 4851 76
all 4852
imp 4853 76
imp 4854 76
imp 4848 4855
imp 4856 76
imp 4857 76
imp 4841 4858
imp 4859 76
imp 4860 76
imp 397 4861
imp 4862 76
imp 4863 76
all 4864
imp 4865 76
imp 4866 76
all 4867
imp 4868 76
imp 4869 805
imp 4870 76
imp 4871 76
imp 4833 4872
imp 4873 76
imp 4874 76
all 4875
imp 4876 76
imp 4877 76
all 4878
imp 4879 76
imp 4880 76
all 4881
imp 4882 76
imp 4883 76
all 4884
imp 4885 76
imp 4832 4886
imp 4887 76
imp 4828 4888
imp 4889 76
* 827 3853
s 4891
= 7 4892
imp 4893 76
all 4894
imp 4895 76
* 1 4892
+ 4897 5
= 3798 4898
imp 4899 76
all 4900
imp 4901 76
imp 4902 76
imp 4896 4903
imp 4904 76
imp 4905 845
imp 4906 76
imp 4907 76
imp 4890 4908
imp 4909 76
imp 4910 76
imp 708 4911
imp 4912 76
imp 4913 76
imp 684 4914
imp 4915 76
imp 4916 76
imp 4822 4917
imp 4918 76
imp 4919 76
all 4920
imp 4921 76
imp 4922 76
all 4923
imp 4924 76
imp 4925 76
all 4926
imp 4927 76
imp 4928 76
all 4929
imp 4930 76
imp 4931 76
all 4932
imp 4933 76
imp 4934 589
imp 4935 76
imp 4936 76
imp 296 4937
imp 4938 76
imp 4939 76
all 4940
imp 4941 76
imp 4942 76
all 4943
imp 4944 76
imp 1059 4945
all 4946
imp 4947 76
imp 1055 4948
imp 4949 76
imp 4950 76
imp 332 4951
imp 4952 76
imp 4953 76
all 4954
imp 4955 76
imp 4956 76
all 4957
imp 4958 76
= 1478 367
imp 4960 76
all 4961
imp 4962 76
imp 4963 714
= 1679 427
imp 4965 76
all 4966
imp 4967 76
= 1684 731
imp 1524 1712
imp 4970 76
imp 4971 76
imp 4969 4972
imp 4973 76
imp 4974 76
all 4975
imp 4976 76
imp 4977 76
all 4978
imp 4979 76
imp 4980 76
all 4981
imp 4982 76
imp 4983 76
all 4984
imp 4985 76
imp 4968 4986
imp 4987 76
imp 4964 4988
imp 4989 76
* 368 1335
s 4991
= 7 4992
imp 4993 76
all 4994
imp 4995 76
* 1 4992
+ 4997 5
= 723 4998
imp 4999 76
all 5000
imp 5001 76
imp 5002 76
imp 4996 5003
imp 5004 76
imp 5005 845
imp 5006 76
imp 5007 76
imp 4990 5008
imp 5009 76
imp 5010 76
imp 708 5011
imp 5012 76
imp 5013 76
imp 1673 5014
imp 5015 76
imp 5016 76
imp 2728 5017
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
imp 5028 76
all 5029
imp 5030 76
imp 5031 76
all 5032
imp 5033 76
imp 5034 1274
imp 5035 76
imp 5036 76
imp 4959 5037
imp 5038 76
imp 5039 76
all 5040
imp 5041 76
imp 5042 76
all 5043
imp 5044 76
imp 4798 5045
all 5046
imp 1384 4582
imp 5048 76
imp 5049 76
imp 708 5050
imp 5051 76
imp 5052 76
imp 684 5053
imp 5054 76
imp 5055 76
imp 4496 5056
imp 5057 76
imp 5058 76
all 5059
imp 5060 76
imp 5061 76
all 5062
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
imp 5073 589
imp 5074 76
imp 5075 76
imp 296 5076
imp 5077 76
imp 5078 76
all 5079
imp 5080 76
imp 5081 76
all 5082
imp 5083 76
imp 925 5084
all 5085
imp 5086 76
imp 921 5087
imp 5088 76
imp 5089 76
imp 332 5090
imp 5091 76
imp 5092 76
all 5093
imp 5094 76
imp 5095 76
all 5096
imp 5097 76
= 622 4844
imp 5099 76
all 5100
imp 5101 76
+ 4849 620
= 17 5103
imp 5104 76
all 5105
imp 5106 76
imp 5107 76
imp 5102 5108
imp 5109 76
imp 5110 76
imp 4841 5111
imp 5112 76
imp 5113 76
imp 397 5114
imp 5115 76
imp 5116 76
all 5117
imp 5118 76
imp 5119 76
all 5120
imp 5121 76
* 827 3798
s 5123
= 7 5124
imp 5125 76
all 5126
imp 5127 76
* 1 5124
+ 5129 5
= 3845 5130
imp 5131 76
all 5132
imp 5133 76
imp 5134 76
imp 5128 5135
imp 5136 76
imp 5137 845
imp 5138 76
imp 5139 76
imp 1545 5140
imp 5141 76
imp 5142 76
imp 708 5143
imp 5144 76
imp 5145 76
imp 684 5146
imp 5147 76
imp 5148 76
imp 5122 5149
imp 5150 76
imp 5151 76
all 5152
imp 5153 76
imp 5154 76
all 5155
imp 5156 76
imp 5157 76
all 5158
imp 5159 76
imp 5160 76
all 5161
imp 5162 76
imp 5163 76
all 5164
imp 5165 76
imp 5166 589
imp 5167 76
imp 5168 76
imp 296 5169
imp 5170 76
imp 5171 76
all 5172
imp 5173 76
imp 5174 76
all 5175
imp 5176 76
imp 1059 5177
all 5178
imp 5179 76
imp 1055 5180
imp 5181 76
imp 5182 76
imp 332 5183
imp 5184 76
imp 5185 76
all 5186
imp 5187 76
imp 5188 76
all 5189
imp 5190 76
* 368 723
s 5192
= 7 5193
imp 5194 76
all 5195
imp 5196 76
* 1 5193
+ 5198 5
= 1327 5199
imp 5200 76
all 5201
imp 5202 76
imp 5203 76
imp 5197 5204
imp 5205 76
imp 5206 845
imp 5207 76
imp 5208 76
imp 1733 5209
imp 5210 76
imp 5211 76
imp 708 5212
imp 5213 76
imp 5214 76
imp 1673 5215
imp 5216 76
imp 5217 76
imp 4166 5218
imp 5219 76
imp 5220 76
all 5221
imp 5222 76
imp 5223 76
all 5224
imp 5225 76
imp 5226 76
all 5227
imp 5228 76
imp 5229 76
all 5230
imp 5231 76
imp 5232 76
all 5233
imp 5234 76
imp 5235 1274
imp 5236 76
imp 5237 76
imp 5191 5238
imp 5239 76
imp 5240 76
all 5241
imp 5242 76
imp 5243 76
all 5244
imp 5245 76
imp 5098 5246
all 5247
all 5248
imp 1384 4908
imp 5250 76
imp 5251 76
imp 708 5252
imp 5253 76
imp 5254 76
imp 684 5255
imp 5256 76
imp 5257 76
imp 1315 5258
imp 5259 76
imp 5260 76
all 5261
imp 5262 76
imp 5263 76
all 5264
imp 5265 76
imp 5266 76
all 5267
imp 5268 76
imp 5269 76
all 5270
imp 5271 76
imp 5272 76
all 5273
imp 5274 76
imp 5275 589
imp 5276 76
imp 5277 76
imp 296 5278
imp 5279 76
imp 5280 76
all 5281
imp 5282 76
imp 5283 76
all 5284
imp 5285 76
imp 925 5286
all 5287
imp 5288 76
imp 921 5289
imp 5290 76
imp 5291 76
imp 332 5292
imp 5293 76
imp 5294 76
all 5295
imp 5296 76
imp 5297 76
all 5298
imp 5299 76
* 827 3845
s 5301
= 7 5302
imp 5303 76
all 5304
imp 5305 76
* 1 5302
+ 5307 5
= 4508 5308
imp 5309 76
all 5310
imp 5311 76
imp 5312 76
imp 5306 5313
imp 5314 76
imp 5315 845
imp 5316 76
imp 5317 76
imp 1545 5318
imp 5319 76
imp 5320 76
imp 708 5321
imp 5322 76
imp 5323 76
imp 684 5324
imp 5325 76
imp 5326 76
imp 1477 5327
imp 5328 76
imp 5329 76
all 5330
imp 5331 76
imp 5332 76
all 5333
imp 5334 76
imp 5335 76
all 5336
imp 5337 76
imp 5338 76
all 5339
imp 5340 76
imp 5341 76
all 5342
imp 5343 76
imp 5344 589
imp 5345 76
imp 5346 76
imp 296 5347
imp 5348 76
imp 5349 76
all 5350
imp 5351 76
imp 5352 76
all 5353
imp 5354 76
imp 1059 5355
all 5356
imp 5357 76
imp 1055 5358
imp 5359 76
imp 5360 76
imp 332 5361
imp 5362 76
imp 5363 76
all 5364
imp 5365 76
imp 5366 76
all 5367
imp 5368 76
* 368 1327
s 5370
= 7 5371
imp 5372 76
all 5373
imp 5374 76
* 1 5371
+ 5376 5
= 2106 5377
imp 5378 76
all 5379
imp 5380 76
imp 5381 76
imp 5375 5382
imp 5383 76
imp 5384 845
imp 5385 76
imp 5386 76
imp 1733 5387
imp 5388 76
imp 5389 76
imp 708 5390
imp 5391 76
imp 5392 76
imp 1673 5393
imp 5394 76
imp 5395 76
imp 1638 5396
imp 5397 76
imp 5398 76
all 5399
imp 5400 76
imp 5401 76
all 5402
imp 5403 76
imp 5404 76
all 5405
imp 5406 76
imp 5407 76
all 5408
imp 5409 76
imp 5410 76
all 5411
imp 5412 76
imp 5413 1274
imp 5414 76
imp 5415 76
imp 5369 5416
imp 5417 76
imp 5418 76
all 5419
imp 5420 76
imp 5421 76
all 5422
imp 5423 76
imp 5300 5424
all 5425
all 5426
all 5427
= 3845 1392
imp 5429 76
all 5430
imp 5431 76
imp 5432 76
imp 1390 5433
imp 5434 76
imp 5435 845
imp 5436 76
imp 5437 76
imp 1384 5438
imp 5439 76
imp 5440 76
imp 708 5441
imp 5442 76
imp 5443 76
imp 684 5444
imp 5445 76
imp 5446 76
imp 1315 5447
imp 5448 76
imp 5449 76
all 5450
imp 5451 76
imp 5452 76
all 5453
imp 5454 76
imp 5455 76
all 5456
imp 5457 76
imp 5458 76
all 5459
imp 5460 76
imp 5461 76
all 5462
imp 5463 76
imp 5464 589
imp 5465 76
imp 5466 76
imp 296 5467
imp 5468 76
imp 5469 76
all 5470
imp 5471 76
imp 5472 76
all 5473
imp 5474 76
imp 925 5475
all 5476
imp 5477 76
imp 921 5478
imp 5479 76
imp 5480 76
imp 332 5481
imp 5482 76
imp 5483 76
all 5484
imp 5485 76
imp 5486 76
all 5487
imp 5488 76
= 4834 1553
imp 5490 76
all 5491
imp 5492 76
imp 5493 76
imp 1551 5494
imp 5495 76
imp 5496 845
imp 5497 76
imp 5498 76
imp 1545 5499
imp 5500 76
imp 5501 76
imp 708 5502
imp 5503 76
imp 5504 76
imp 684 5505
imp 5506 76
imp 5507 76
imp 1477 5508
imp 5509 76
imp 5510 76
all 5511
imp 5512 76
imp 5513 76
all 5514
imp 5515 76
imp 5516 76
all 5517
imp 5518 76
imp 5519 76
all 5520
imp 5521 76
imp 5522 76
all 5523
imp 5524 76
imp 5525 589
imp 5526 76
imp 5527 76
imp 296 5528
imp 5529 76
imp 5530 76
all 5531
imp 5532 76
imp 5533 76
all 5534
imp 5535 76
imp 1059 5536
all 5537
imp 5538 76
imp 1055 5539
imp 5540 76
imp 5541 76
imp 332 5542
imp 5543 76
imp 5544 76
all 5545
imp 5546 76
imp 5547 76
all 5548
imp 5549 76
= 1489 1741
imp 5551 76
all 5552
imp 5553 76
imp 5554 76
imp 1739 5555
imp 5556 76
imp 5557 845
imp 5558 76
imp 5559 76
imp 1733 5560
imp 5561 76
imp 5562 76
imp 708 5563
imp 5564 76
imp 5565 76
imp 1673 5566
imp 5567 76
imp 5568 76
imp 1638 5569
imp 5570 76
imp 5571 76
all 5572
imp 5573 76
imp 5574 76
all 5575
imp 5576 76
imp 5577 76
all 5578
imp 5579 76
imp 5580 76
all 5581
imp 5582 76
imp 5583 76
all 5584
imp 5585 76
imp 5586 1274
imp 5587 76
imp 5588 76
imp 5550 5589
imp 5590 76
imp 5591 76
all 5592
imp 5593 76
imp 5594 76
all 5595
imp 5596 76
imp 5489 5597
all 5598
all 5599
all 5600
all 5601
spec 1794 350 2680
spec 5602 367 5603
spec 5428 380 5604
spec 5249 200 5605
spec 5047 114 5606
spec 4784 17 5607
mp 4284 5608 2680
= 114 99
= 200 114
= 99 5
= 17 1
= 1 200
+ 99 17
= 1 499
refl 200
law 5617
subst 5616 200 5615 2680 5618
+ 114 99
= 5620 1
refl 114
law 5622
subst 5614 114 8 2680 5623
refl 8
law 5625
+ 1 99
= 5627 18
= 1 114
refl 99
law 5630
subst 5629 99 5 2680 5631
= 25 18
= 1 99
refl 17
law 5635
subst 5634 17 1 2680 5636
subst 5633 1 17 5637 5626
subst 5628 5 99 5632 5638
subst 5621 8 8 5626 5639
refl 5615
law 5641
subst 5621 5615 8 5640 5642
subst 5621 8 114 5624 5643
subst 5614 5615 200 5619 5644
intro 5645
* 368 357
s 5647
= 147 5648
imp 5649 76
all 5650
imp 5651 76
* 1 5648
+ 5653 17
= 382 5654
imp 5655 76
all 5656
imp 5657 76
imp 5658 76
imp 5652 5659
imp 5660 76
imp 1677 161
imp 1709 533
imp 5663 76
imp 5664 76
imp 986 5665
imp 5666 76
imp 5667 76
imp 1685 5668
imp 5669 76
imp 5670 76
all 5671
imp 5672 76
imp 5673 76
all 5674
imp 5675 76
imp 5676 76
all 5677
imp 5678 76
imp 5679 76
all 5680
imp 5681 76
imp 1683 5682
imp 5683 76
imp 5662 5684
imp 5685 76
= 114 52
imp 5687 76
imp 5686 5688
imp 5689 76
imp 5690 76
imp 5661 5691
imp 5692 76
imp 5693 76
all 5694
imp 5695 76
imp 5696 76
all 5697
imp 5698 76
= 622 621
imp 5700 76
all 5701
imp 5702 76
= 3072 827
imp 5704 76
all 5705
imp 5706 76
* 656 382
s 5708
= 147 5709
imp 5710 76
all 5711
imp 5712 76
* 1 5709
+ 5714 17
= 456 5715
imp 5716 76
all 5717
imp 5718 76
imp 5719 76
imp 5713 5720
imp 5721 76
= 1956 350
imp 5723 76
all 5724
imp 5725 76
imp 5726 161
+ 350 1
= 5728 357
imp 5729 76
all 5730
imp 5731 76
+ 456 99
= 5733 768
= 199 961
imp 5735 76
all 5736
imp 5737 76
+ 966 114
= 17 5739
imp 5740 76
all 5741
imp 5742 76
imp 5743 76
imp 5738 5744
imp 5745 76
imp 5746 76
imp 958 5747
imp 5748 76
imp 5749 76
imp 397 5750
imp 5751 76
imp 5752 76
all 5753
imp 5754 76
imp 5755 76
all 5756
imp 5757 76
imp 5758 533
imp 5759 76
imp 5760 76
imp 2001 5761
imp 5762 76
imp 5763 76
imp 5734 5764
imp 5765 76
imp 5766 76
all 5767
imp 5768 76
imp 5769 76
all 5770
imp 5771 76
imp 5772 76
all 5773
imp 5774 76
imp 5775 76
all 5776
imp 5777 76
imp 5732 5778
imp 5779 76
imp 5727 5780
imp 5781 76
= 200 52
imp 5783 76
imp 5782 5784
imp 5785 76
imp 5786 76
imp 5722 5787
imp 5788 76
imp 5789 76
all 5790
imp 5791 76
imp 5792 76
all 5793
imp 5794 76
= 99 1
imp 4772 5796
imp 5795 5797
imp 5707 5798
= 369 368
imp 5800 76
all 5801
imp 5802 76
* 464 456
s 5804
= 147 5805
imp 5806 76
all 5807
imp 5808 76
* 1 5805
+ 5810 17
= 768 5811
imp 5812 76
all 5813
imp 5814 76
imp 5815 76
imp 5809 5816
imp 5817 76
= 709 357
imp 5819 76
all 5820
imp 5821 76
imp 5822 161
+ 357 1
= 5824 382
imp 5825 76
all 5826
imp 5827 76
+ 768 99
= 5829 427
= 199 1976
imp 5831 76
all 5832
imp 5833 76
+ 1981 114
= 17 5835
imp 5836 76
all 5837
imp 5838 76
imp 5839 76
imp 5834 5840
imp 5841 76
imp 5842 76
imp 1973 5843
imp 5844 76
imp 5845 76
imp 397 5846
imp 5847 76
imp 5848 76
all 5849
imp 5850 76
imp 5851 76
all 5852
imp 5853 76
imp 5854 533
imp 5855 76
imp 5856 76
imp 759 5857
imp 5858 76
imp 5859 76
imp 5830 5860
imp 5861 76
imp 5862 76
all 5863
imp 5864 76
imp 5865 76
all 5866
imp 5867 76
imp 5868 76
all 5869
imp 5870 76
imp 5871 76
all 5872
imp 5873 76
imp 5828 5874
imp 5875 76
imp 5823 5876
imp 5877 76
imp 5878 1847
imp 5879 76
imp 5880 76
imp 5818 5881
imp 5882 76
imp 5883 76
all 5884
imp 5885 76
imp 5886 76
all 5887
imp 5888 76
= 147 732
imp 5890 76
all 5891
imp 5892 76
imp 5893 422
all 5894
all 5895
s 959
* 5897 5
s 5898
= 655 5899
imp 5900 76
all 5901
imp 5902 76
* 1 5899
+ 5904 499
= 17 5905
imp 5906 76
all 5907
imp 5908 76
imp 5909 76
imp 5903 5910
imp 5911 76
imp 5912 76
imp 5896 5913
imp 5914 76
imp 5915 76
imp 397 5916
imp 5917 76
imp 5918 76
all 5919
imp 5920 76
imp 5921 76
all 5922
imp 5923 76
= 1478 768
imp 5925 76
all 5926
imp 5927 76
imp 5928 714
+ 768 1
= 5930 427
imp 5931 76
all 5932
imp 5933 76
+ 398 99
= 5935 731
= 199 2116
imp 5937 76
all 5938
imp 5939 76
+ 2121 114
= 17 5941
imp 5942 76
all 5943
imp 5944 76
imp 5945 76
imp 5940 5946
imp 5947 76
imp 5948 76
imp 2113 5949
imp 5950 76
imp 5951 76
imp 397 5952
imp 5953 76
imp 5954 76
all 5955
imp 5956 76
imp 5957 76
all 5958
imp 5959 76
imp 5960 802
imp 5961 76
imp 5962 76
imp 1524 5963
imp 5964 76
imp 5965 76
imp 5936 5966
imp 5967 76
imp 5968 76
all 5969
imp 5970 76
imp 5971 76
all 5972
imp 5973 76
imp 5974 76
all 5975
imp 5976 76
imp 5977 76
all 5978
imp 5979 76
imp 5934 5980
imp 5981 76
imp 5929 5982
imp 5983 76
* 769 1335
s 5985
= 7 5986
imp 5987 76
all 5988
imp 5989 76
* 1 5986
+ 5991 5
= 723 5992
imp 5993 76
all 5994
imp 5995 76
imp 5996 76
imp 5990 5997
imp 5998 76
imp 5999 845
imp 6000 76
imp 6001 76
imp 5984 6002
imp 6003 76
imp 6004 76
imp 708 6005
imp 6006 76
imp 6007 76
imp 5924 6008
imp 6009 76
imp 6010 76
imp 2728 6011
imp 6012 76
imp 6013 76
all 6014
imp 6015 76
imp 6016 76
all 6017
imp 6018 76
imp 6019 76
all 6020
imp 6021 76
imp 6022 76
all 6023
imp 6024 76
imp 6025 76
all 6026
imp 6027 76
imp 6028 91
imp 5889 6029
imp 5803 6030
all 6031
= 333 656
imp 6033 76
all 6034
imp 6035 76
imp 3020 1847
imp 6037 76
imp 6038 76
imp 2989 6039
imp 6040 76
imp 6041 76
all 6042
imp 6043 76
imp 6044 76
all 6045
imp 6046 76
imp 4259 91
imp 6047 6048
imp 6036 6049
all 6050
all 6051
spec 6052 499 2680
spec 6032 17 6053
spec 5799 1 6054
spec 79 500 2680
mp 5703 6055 6056
mp 5699 6057 2680
mp 4110 6058 2680
mp 5613 5646 6059
intro 6060
= 655 3780
imp 6062 76
all 6063
imp 6064 76
+ 3785 499
= 17 6066
imp 6067 76
all 6068
imp 6069 76
imp 6070 76
imp 6065 6071
imp 6072 76
imp 3797 3459
all 6074
imp 6075 76
imp 6073 6076
imp 6077 76
imp 6078 76
imp 332 6079
imp 6080 76
imp 6081 76
all 6082
imp 6083 76
imp 6084 76
all 6085
imp 6086 76
= 622 4455
imp 6088 76
all 6089
imp 6090 76
+ 4460 620
= 17 6092
imp 6093 76
all 6094
imp 6095 76
imp 6096 76
imp 6091 6097
imp 6098 76
= 4167 200
imp 6100 76
all 6101
imp 6102 76
imp 6103 161
= 375 760
imp 6105 76
all 6106
imp 6107 76
= 381 1335
imp 4212 536
imp 6110 76
imp 6111 76
imp 6109 6112
imp 6113 76
imp 6114 76
all 6115
imp 6116 76
imp 6117 76
all 6118
imp 6119 76
imp 6120 76
all 6121
imp 6122 76
imp 6123 76
all 6124
imp 6125 76
imp 6108 6126
imp 6127 76
imp 6104 6128
imp 6129 76
imp 6130 559
imp 6131 76
imp 6132 76
imp 3591 6133
imp 6134 76
imp 6135 76
all 6136
imp 6137 76
imp 6138 76
all 6139
imp 6140 76
imp 6141 589
imp 6142 76
imp 6143 76
imp 296 6144
imp 6145 76
imp 6146 76
all 6147
imp 6148 76
imp 6149 76
all 6150
imp 6151 76
imp 4472 6152
all 6153
imp 6154 76
imp 6099 6155
imp 6156 76
imp 6157 76
imp 332 6158
imp 6159 76
imp 6160 76
all 6161
imp 6162 76
imp 6163 76
all 6164
imp 6165 76
= 333 4455
imp 6167 76
all 6168
imp 6169 76
+ 4460 99
= 17 6171
imp 6172 76
all 6173
imp 6174 76
imp 6175 76
imp 6170 6176
imp 6177 76
imp 6178 4622
imp 6179 76
imp 6180 76
imp 332 6181
imp 6182 76
imp 6183 76
all 6184
imp 6185 76
imp 6186 76
all 6187
imp 6188 76
= 114 1
imp 6189 6190
imp 6166 6191
= 7 382
imp 6193 76
all 6194
imp 6195 76
* 201 731
s 6197
= 147 6198
imp 6199 76
all 6200
imp 6201 76
* 1 6198
+ 6203 17
= 1335 6204
imp 6205 76
all 6206
imp 6207 76
imp 6208 76
imp 6202 6209
imp 6210 76
= 4329 200
imp 6212 76
all 6213
imp 6214 76
imp 6215 161
= 375 398
imp 6217 76
all 6218
imp 6219 76
= 381 723
imp 4363 536
imp 6222 76
imp 6223 76
imp 6221 6224
imp 6225 76
imp 6226 76
all 6227
imp 6228 76
imp 6229 76
all 6230
imp 6231 76
imp 6232 76
all 6233
imp 6234 76
imp 6235 76
all 6236
imp 6237 76
imp 6220 6238
imp 6239 76
imp 6216 6240
imp 6241 76
imp 6242 559
imp 6243 76
imp 6244 76
imp 6211 6245
imp 6246 76
imp 6247 76
all 6248
imp 6249 76
imp 6250 76
all 6251
imp 6252 76
imp 6253 589
imp 6254 76
imp 6255 76
imp 296 6256
imp 6257 76
imp 6258 76
all 6259
imp 6260 76
imp 6261 76
all 6262
imp 6263 76
imp 6196 6264
all 6265
imp 6266 76
imp 479 6267
imp 6268 76
imp 6269 76
imp 332 6270
imp 6271 76
imp 6272 76
all 6273
imp 6274 76
imp 6275 76
all 6276
imp 6277 76
= 333 466
imp 6279 76
all 6280
imp 6281 76
+ 471 99
= 17 6283
imp 6284 76
all 6285
imp 6286 76
imp 6287 76
imp 6282 6288
imp 6289 76
imp 6196 4945
all 6291
imp 6292 76
imp 6290 6293
imp 6294 76
imp 6295 76
imp 332 6296
imp 6297 76
imp 6298 76
all 6299
imp 6300 76
imp 6301 76
all 6302
imp 6303 76
imp 6304 91
imp 6278 6305
all 6306
= 333 350
imp 6308 76
all 6309
imp 6310 76
imp 6311 6049
all 6312
all 6313
all 6314
= 199 464
imp 6316 76
all 6317
imp 6318 76
* 500 427
s 6320
= 147 6321
imp 6322 76
all 6323
imp 6324 76
* 1 6321
+ 6326 17
= 760 6327
imp 6328 76
all 6329
imp 6330 76
imp 6331 76
imp 6325 6332
imp 6333 76
= 2095 499
imp 6335 76
all 6336
imp 6337 76
imp 6338 161
= 1162 768
imp 6340 76
all 6341
imp 6342 76
= 1167 398
imp 2141 1240
imp 6345 76
imp 6346 76
imp 6344 6347
imp 6348 76
imp 6349 76
all 6350
imp 6351 76
imp 6352 76
all 6353
imp 6354 76
imp 6355 76
all 6356
imp 6357 76
imp 6358 76
all 6359
imp 6360 76
imp 6343 6361
imp 6362 76
imp 6339 6363
imp 6364 76
imp 6365 5688
imp 6366 76
imp 6367 76
imp 6334 6368
imp 6369 76
imp 6370 76
all 6371
imp 6372 76
imp 6373 76
all 6374
imp 6375 76
= 4329 367
imp 6377 76
all 6378
imp 6379 76
imp 6380 714
= 1679 398
imp 6382 76
all 6383
imp 6384 76
= 1684 723
imp 4363 1712
imp 6387 76
imp 6388 76
imp 6386 6389
imp 6390 76
imp 6391 76
all 6392
imp 6393 76
imp 6394 76
all 6395
imp 6396 76
imp 6397 76
all 6398
imp 6399 76
imp 6400 76
all 6401
imp 6402 76
imp 6385 6403
imp 6404 76
imp 6381 6405
imp 6406 76
imp 6407 5387
imp 6408 76
imp 6409 76
imp 708 6410
imp 6411 76
imp 6412 76
imp 1673 6413
imp 6414 76
imp 6415 76
imp 4328 6416
imp 6417 76
imp 6418 76
all 6419
imp 6420 76
imp 6421 76
all 6422
imp 6423 76
imp 6424 76
all 6425
imp 6426 76
imp 6427 76
all 6428
imp 6429 76
imp 6430 76
all 6431
imp 6432 76
imp 6433 5613
imp 6376 6434
imp 6319 6435
= 426 647
imp 6437 76
all 6438
imp 6439 76
* 621 760
s 6441
= 147 6442
imp 6443 76
all 6444
imp 6445 76
* 1 6442
+ 6447 17
= 398 6448
imp 6449 76
all 6450
imp 6451 76
imp 6452 76
imp 6446 6453
imp 6454 76
= 1478 620
imp 6456 76
all 6457
imp 6458 76
imp 6459 161
= 3078 427
imp 6461 76
all 6462
imp 6463 76
= 3083 731
imp 1524 3135
imp 6466 76
imp 6467 76
imp 6465 6468
imp 6469 76
imp 6470 76
all 6471
imp 6472 76
imp 6473 76
all 6474
imp 6475 76
imp 6476 76
all 6477
imp 6478 76
imp 6479 76
all 6480
imp 6481 76
imp 6464 6482
imp 6483 76
imp 6460 6484
imp 6485 76
imp 6486 1847
imp 6487 76
imp 6488 76
imp 6455 6489
imp 6490 76
imp 6491 76
all 6492
imp 6493 76
imp 6494 76
all 6495
imp 6496 76
= 147 769
imp 6498 76
all 6499
imp 6500 76
imp 6501 422
all 6502
all 6503
s 647
* 6505 5
s 6506
= 655 6507
imp 6508 76
all 6509
imp 6510 76
* 1 6507
+ 6512 499
= 17 6513
imp 6514 76
all 6515
imp 6516 76
imp 6517 76
imp 6511 6518
imp 6519 76
imp 6520 76
imp 6504 6521
imp 6522 76
imp 6523 76
imp 397 6524
imp 6525 76
imp 6526 76
all 6527
imp 6528 76
imp 6529 76
all 6530
imp 6531 76
= 3834 350
imp 6533 76
all 6534
imp 6535 76
imp 6536 714
= 5728 731
imp 6538 76
all 6539
imp 6540 76
= 5733 1327
imp 5758 802
imp 6543 76
imp 6544 76
imp 3881 6545
imp 6546 76
imp 6547 76
imp 6542 6548
imp 6549 76
imp 6550 76
all 6551
imp 6552 76
imp 6553 76
all 6554
imp 6555 76
imp 6556 76
all 6557
imp 6558 76
imp 6559 76
all 6560
imp 6561 76
imp 6541 6562
imp 6563 76
imp 6537 6564
imp 6565 76
* 656 2106
s 6567
= 7 6568
imp 6569 76
all 6570
imp 6571 76
* 1 6568
+ 6573 5
= 1489 6574
imp 6575 76
all 6576
imp 6577 76
imp 6578 76
imp 6572 6579
imp 6580 76
imp 6581 845
imp 6582 76
imp 6583 76
imp 6566 6584
imp 6585 76
imp 6586 76
imp 708 6587
imp 6588 76
imp 6589 76
imp 6532 6590
imp 6591 76
imp 6592 76
imp 3833 6593
imp 6594 76
imp 6595 76
all 6596
imp 6597 76
imp 6598 76
all 6599
imp 6600 76
imp 6601 76
all 6602
imp 6603 76
imp 6604 76
all 6605
imp 6606 76
imp 6607 76
all 6608
imp 6609 76
imp 6610 91
imp 6497 6611
imp 6440 6612
all 6613
= 333 1176
imp 6615 76
all 6616
imp 6617 76
imp 6130 1847
imp 6619 76
imp 6620 76
imp 3591 6621
imp 6622 76
imp 6623 76
all 6624
imp 6625 76
imp 6626 76
all 6627
imp 6628 76
imp 4608 91
imp 6629 6630
imp 6618 6631
all 6632
all 6633
spec 6634 17 2680
spec 6614 5 6635
spec 6436 1 6636
= 5728 656
imp 6638 76
all 6639
imp 6640 76
= 199 357
imp 6642 76
all 6643
imp 6644 76
= 5824 5
imp 6646 76
all 6647
imp 6648 76
= 199 5
imp 6650 76
all 6651
imp 6652 76
imp 6649 6653
imp 6645 6654
= 426 17
imp 6656 76
all 6657
imp 6658 76
= 426 5
imp 6660 76
all 6661
imp 6662 76
imp 95 6663
imp 6659 6664
all 6665
spec 112 146 2680
spec 6666 367 6667
spec 6655 368 6668
mp 6311 6669 2680
spec 89 367 2680
mp 6641 6670 6671
mp 6036 6637 6672
mp 6047 6673 2680
mp 4259 6674 2680
intro 6675
intro 6676
intro 6677
gen 6678
gen 6679
gen 6680
mp 6315 2680 6681
spec 6307 99 6682
spec 6192 5 6683
mp 6087 6684 2680
mp 3971 6685 2680
mp 5612 6061 6686
intro 6687
mp 4111 2680 2680
intro 6689
intro 6690
mp 4113 2680 6691
intro 6692
dne 6693
mp 4111 6688 6694
intro 6695
mp 4110 2680 2680
intro 6697
intro 6698
mp 4113 2680 6699
intro 6700
dne 6701
mp 4110 6696 6702
intro 6703
mp 4114 2680 2680
intro 6705
intro 6706
mp 4116 2680 6707
intro 6708
dne 6709
mp 4114 6704 6710
intro 6711
mp 3971 2680 2680
intro 6713
intro 6714
mp 4116 2680 6715
intro 6716
dne 6717
mp 3971 6712 6718
intro 6719
mp 4117 6720 2680
mp 5611 2680 6721
intro 6722
gen 6723
mp 4119 2680 6724
intro 6725
dne 6726
mp 5610 2680 6727
intro 6728
gen 6729
mp 4122 5609 6730
intro 6731
dne 6732
intro 6733
mp 3168 2680 2680
intro 6735
intro 6736
mp 3170 2680 6737
intro 6738
dne 6739
mp 3168 6734 6740
intro 6741
mp 3167 2680 2680
intro 6743
intro 6744
mp 3170 2680 6745
intro 6746
dne 6747
mp 3167 6742 6748
intro 6749
mp 3171 2680 2680
intro 6751
intro 6752
mp 3173 2680 6753
intro 6754
dne 6755
mp 3171 6750 6756
intro 6757
mp 3056 2680 2680
intro 6759
intro 6760
mp 3173 2680 6761
intro 6762
dne 6763
mp 3056 6758 6764
intro 6765
mp 3174 6766 2680
mp 3778 2680 6767
intro 6768
gen 6769
mp 3176 2680 6770
intro 6771
dne 6772
mp 37 2680 6773
intro 6774
gen 6775
mp 3179 3777 6776
intro 6777
dne 6778
intro 6779
intro 6780
gen 6781
gen 6782
intro 6783
intro 6784
gen 6785
mp 2311 2955 6786
gen 6787
gen 6788
gen 6789
gen 6790
gen 6791
gen 6792
intro 6793
imp 4233 2180
imp 6795 76
imp 6796 76
imp 708 6797
imp 6798 76
imp 6799 76
imp 684 6800
imp 6801 76
imp 6802 76
imp 2094 6803
imp 6804 76
imp 6805 76
all 6806
imp 6807 76
imp 6808 76
all 6809
imp 6810 76
imp 6811 76
all 6812
imp 6813 76
imp 6814 76
all 6815
imp 6816 76
imp 6817 76
all 6818
imp 6819 76
imp 6820 589
imp 6821 76
imp 6822 76
imp 296 6823
imp 6824 76
imp 6825 76
all 6826
imp 6827 76
imp 6828 76
all 6829
imp 6830 76
imp 2974 6831
all 6832
imp 6833 76
imp 2970 6834
imp 6835 76
imp 6836 76
imp 332 6837
imp 6838 76
imp 6839 76
all 6840
imp 6841 76
imp 6842 76
all 6843
imp 6844 76
imp 5726 714
imp 2001 6545
imp 6847 76
imp 6848 76
imp 5734 6849
imp 6850 76
imp 6851 76
all 6852
imp 6853 76
imp 6854 76
all 6855
imp 6856 76
imp 6857 76
all 6858
imp 6859 76
imp 6860 76
all 6861
imp 6862 76
imp 5732 6863
imp 6864 76
imp 6846 6865
imp 6866 76
* 656 456
s 6868
= 7 6869
imp 6870 76
all 6871
imp 6872 76
* 1 6869
+ 6874 5
= 768 6875
imp 6876 76
all 6877
imp 6878 76
imp 6879 76
imp 6873 6880
imp 6881 76
imp 6882 845
imp 6883 76
imp 6884 76
imp 6867 6885
imp 6886 76
imp 6887 76
imp 708 6888
imp 6889 76
imp 6890 76
imp 6532 6891
imp 6892 76
imp 6893 76
imp 2420 6894
imp 6895 76
imp 6896 76
all 6897
imp 6898 76
imp 6899 76
all 6900
imp 6901 76
imp 6902 76
all 6903
imp 6904 76
imp 6905 76
all 6906
imp 6907 76
imp 6908 76
all 6909
imp 6910 76
imp 6911 3169
imp 6912 76
imp 6913 76
imp 6845 6914
imp 6915 76
imp 6916 76
all 6917
imp 6918 76
imp 6919 76
all 6920
imp 6921 76
imp 4384 2746
imp 6923 76
imp 6924 76
imp 708 6925
imp 6926 76
imp 6927 76
imp 684 6928
imp 6929 76
imp 6930 76
imp 2728 6931
imp 6932 76
imp 6933 76
all 6934
imp 6935 76
imp 6936 76
all 6937
imp 6938 76
imp 6939 76
all 6940
imp 6941 76
imp 6942 76
all 6943
imp 6944 76
imp 6945 76
all 6946
imp 6947 76
imp 6948 589
imp 6949 76
imp 6950 76
imp 296 6951
imp 6952 76
imp 6953 76
all 6954
imp 6955 76
imp 6956 76
all 6957
imp 6958 76
imp 3232 6959
all 6960
imp 6961 76
imp 3228 6962
imp 6963 76
imp 6964 76
imp 332 6965
imp 6966 76
imp 6967 76
all 6968
imp 6969 76
imp 6970 76
all 6971
imp 6972 76
= 147 428
imp 6974 76
all 6975
imp 6976 76
imp 6977 422
all 6978
all 6979
s 1176
* 6981 5
s 6982
= 655 6983
imp 6984 76
all 6985
imp 6986 76
* 1 6983
+ 6988 499
= 17 6989
imp 6990 76
all 6991
imp 6992 76
imp 6993 76
imp 6987 6994
imp 6995 76
imp 6996 76
imp 6980 6997
imp 6998 76
imp 6999 76
imp 397 7000
imp 7001 76
imp 7002 76
all 7003
imp 7004 76
imp 7005 76
all 7006
imp 7007 76
imp 5822 714
imp 5854 802
imp 7010 76
imp 7011 76
imp 759 7012
imp 7013 76
imp 7014 76
imp 5830 7015
imp 7016 76
imp 7017 76
all 7018
imp 7019 76
imp 7020 76
all 7021
imp 7022 76
imp 7023 76
all 7024
imp 7025 76
imp 7026 76
all 7027
imp 7028 76
imp 5828 7029
imp 7030 76
imp 7009 7031
imp 7032 76
* 464 768
s 7034
= 7 7035
imp 7036 76
all 7037
imp 7038 76
* 1 7035
+ 7040 5
= 427 7041
imp 7042 76
all 7043
imp 7044 76
imp 7045 76
imp 7039 7046
imp 7047 76
imp 7048 845
imp 7049 76
imp 7050 76
imp 7033 7051
imp 7052 76
imp 7053 76
imp 708 7054
imp 7055 76
imp 7056 76
imp 7008 7057
imp 7058 76
imp 7059 76
imp 646 7060
imp 7061 76
imp 7062 76
all 7063
imp 7064 76
imp 7065 76
all 7066
imp 7067 76
imp 7068 76
all 7069
imp 7070 76
imp 7071 76
all 7072
imp 7073 76
imp 7074 76
all 7075
imp 7076 76
imp 7077 4112
imp 7078 76
imp 7079 76
imp 6973 7080
imp 7081 76
imp 7082 76
all 7083
imp 7084 76
imp 7085 76
all 7086
imp 7087 76
* 500 99
s 7089
= 147 7090
imp 7091 76
all 7092
imp 7093 76
* 1 7090
+ 7095 17
= 114 7096
imp 7097 76
all 7098
imp 7099 76
imp 7100 76
imp 7094 7101
imp 7102 76
* 3180 99
s 7104
= 572 7105
imp 7106 76
all 7107
imp 7108 76
* 1 7105
+ 7110 18
= 114 7111
imp 7112 76
all 7113
imp 7114 76
imp 7115 76
imp 7109 7116
imp 7117 76
imp 7118 76
imp 7077 7119
imp 7120 76
imp 7121 76
imp 7103 7122
imp 7123 76
imp 7124 76
all 7125
imp 7126 76
imp 7127 76
all 7128
= 199 198
imp 7130 76
all 7131
imp 7132 76
spec 1440 99 2680
spec 79 221 2680
mp 7133 7134 7135
imp 3902 2817
imp 7137 76
imp 7138 76
imp 708 7139
imp 7140 76
imp 7141 76
imp 684 7142
imp 7143 76
imp 7144 76
imp 4166 7145
imp 7146 76
imp 7147 76
all 7148
imp 7149 76
imp 7150 76
all 7151
imp 7152 76
imp 7153 76
all 7154
imp 7155 76
imp 7156 76
all 7157
imp 7158 76
imp 7159 76
all 7160
imp 7161 76
imp 7162 589
imp 7163 76
imp 7164 76
imp 296 7165
imp 7166 76
imp 7167 76
all 7168
imp 7169 76
imp 7170 76
all 7171
imp 7172 76
imp 3797 7173
all 7174
imp 7175 76
imp 3793 7176
imp 7177 76
imp 7178 76
imp 332 7179
imp 7180 76
imp 7181 76
all 7182
imp 7183 76
imp 7184 76
all 7185
imp 7186 76
* 647 427
s 7188
= 7 7189
imp 7190 76
all 7191
imp 7192 76
* 1 7189
+ 7194 5
= 760 7195
imp 7196 76
all 7197
imp 7198 76
imp 7199 76
imp 7193 7200
imp 7201 76
imp 7202 845
imp 7203 76
imp 7204 76
imp 4066 7205
imp 7206 76
imp 7207 76
imp 708 7208
imp 7209 76
imp 7210 76
imp 4006 7211
imp 7212 76
imp 7213 76
imp 1315 7214
imp 7215 76
imp 7216 76
all 7217
imp 7218 76
imp 7219 76
all 7220
imp 7221 76
imp 7222 76
all 7223
imp 7224 76
imp 7225 76
all 7226
imp 7227 76
imp 7228 76
all 7229
imp 7230 76
= 200 8
imp 7232 76
imp 7231 7233
imp 7234 76
imp 7235 76
imp 7187 7236
imp 7237 76
imp 7238 76
all 7239
imp 7240 76
imp 7241 76
all 7242
imp 7243 76
imp 4564 4402
imp 7245 76
imp 7246 76
imp 708 7247
imp 7248 76
imp 7249 76
imp 684 7250
imp 7251 76
imp 7252 76
imp 4328 7253
imp 7254 76
imp 7255 76
all 7256
imp 7257 76
imp 7258 76
all 7259
imp 7260 76
imp 7261 76
all 7262
imp 7263 76
imp 7264 76
all 7265
imp 7266 76
imp 7267 76
all 7268
imp 7269 76
imp 7270 589
imp 7271 76
imp 7272 76
imp 296 7273
imp 7274 76
imp 7275 76
all 7276
imp 7277 76
imp 7278 76
all 7279
imp 7280 76
imp 4472 7281
all 7282
imp 7283 76
imp 4468 7284
imp 7285 76
imp 7286 76
imp 332 7287
imp 7288 76
imp 7289 76
all 7290
imp 7291 76
imp 7292 76
all 7293
imp 7294 76
= 622 1976
imp 7296 76
all 7297
imp 7298 76
+ 1981 620
= 17 7300
imp 7301 76
all 7302
imp 7303 76
imp 7304 76
imp 7299 7305
imp 7306 76
imp 7307 76
imp 1973 7308
imp 7309 76
imp 7310 76
imp 397 7311
imp 7312 76
imp 7313 76
all 7314
imp 7315 76
imp 7316 76
all 7317
imp 7318 76
* 1176 760
s 7320
= 7 7321
imp 7322 76
all 7323
imp 7324 76
* 1 7321
+ 7326 5
= 398 7327
imp 7328 76
all 7329
imp 7330 76
imp 7331 76
imp 7325 7332
imp 7333 76
imp 7334 845
imp 7335 76
imp 7336 76
imp 4728 7337
imp 7338 76
imp 7339 76
imp 708 7340
imp 7341 76
imp 7342 76
imp 4668 7343
imp 7344 76
imp 7345 76
imp 7319 7346
imp 7347 76
imp 7348 76
all 7349
imp 7350 76
imp 7351 76
all 7352
imp 7353 76
imp 7354 76
all 7355
imp 7356 76
imp 7357 76
all 7358
imp 7359 76
imp 7360 76
all 7361
imp 7362 76
= 499 8
imp 7364 76
imp 7363 7365
imp 7366 76
imp 7367 76
imp 7295 7368
imp 7369 76
imp 7370 76
all 7371
imp 7372 76
imp 7373 76
all 7374
imp 7375 76
= 426 3780
imp 7377 76
all 7378
imp 7379 76
+ 3785 200
= 17 7381
imp 7382 76
all 7383
imp 7384 76
imp 7385 76
imp 7380 7386
imp 7387 76
imp 7388 7176
imp 7389 76
imp 7390 76
imp 332 7391
imp 7392 76
imp 7393 76
all 7394
imp 7395 76
imp 7396 76
all 7397
imp 7398 76
= 200 25
imp 7400 76
imp 7231 7401
imp 7402 76
imp 7403 76
imp 7399 7404
imp 7405 76
imp 7406 76
all 7407
imp 7408 76
spec 7374 5 2680
spec 7407 1 2680
= 200 325
imp 7412 76
all 7413
imp 7414 76
imp 7415 76
imp 323 7416
imp 7417 76
= 333 2957
imp 7419 76
all 7420
imp 7421 76
+ 2962 99
= 200 7423
imp 7424 76
all 7425
imp 7426 76
imp 7427 76
imp 7422 7428
imp 7429 76
= 380 289
imp 7431 76
all 7432
imp 7433 76
imp 7434 76
imp 287 7435
imp 7436 76
= 380 581
imp 7438 76
all 7439
imp 7440 76
imp 7441 76
imp 579 7442
imp 7443 76
imp 7444 76
imp 6820 7445
imp 7446 76
imp 7447 76
imp 7437 7448
imp 7449 76
imp 7450 76
all 7451
imp 7452 76
imp 7453 76
all 7454
imp 7455 76
imp 2974 7456
all 7457
imp 7458 76
imp 7430 7459
imp 7460 76
imp 7461 76
imp 7418 7462
imp 7463 76
imp 7464 76
all 7465
imp 7466 76
spec 6971 99 2680
* 316 99
s 7469
= 317 7470
imp 7471 76
all 7472
imp 7473 76
* 1 7470
+ 7475 0
= 114 7476
imp 7477 76
all 7478
imp 7479 76
imp 7480 76
imp 7474 7481
imp 7482 76
* 221 499
s 7484
= 147 7485
imp 7486 76
all 7487
imp 7488 76
* 1 7485
+ 7490 17
= 620 7491
imp 7492 76
all 7493
imp 7494 76
imp 7495 76
imp 7489 7496
imp 7497 76
* 573 499
s 7499
= 572 7500
imp 7501 76
all 7502
imp 7503 76
* 1 7500
+ 7505 18
= 620 7506
imp 7507 76
all 7508
imp 7509 76
imp 7510 76
imp 7504 7511
imp 7512 76
imp 7513 76
imp 1589 7514
imp 7515 76
imp 7516 76
imp 7498 7517
imp 7518 76
imp 7519 76
all 7520
imp 7521 76
imp 7522 76
all 7523
imp 7524 76
imp 1059 7525
all 7526
imp 7527 76
imp 7103 7528
imp 7529 76
imp 7530 76
imp 7483 7531
imp 7532 76
spec 7465 17 2680
mp 7483 2680 2680
mp 7103 2680 2680
* 221 620
s 7537
= 147 7538
imp 7539 76
all 7540
imp 7541 76
* 1 7538
+ 7543 17
= 380 7544
imp 7545 76
all 7546
imp 7547 76
imp 7548 76
imp 7542 7549
imp 7550 76
* 573 620
s 7552
= 572 7553
imp 7554 76
all 7555
imp 7556 76
* 1 7553
+ 7558 18
= 380 7559
imp 7560 76
all 7561
imp 7562 76
imp 7563 76
imp 7557 7564
imp 7565 76
imp 7566 76
imp 6820 7567
imp 7568 76
imp 7569 76
imp 7551 7570
imp 7571 76
imp 7572 76
all 7573
imp 7574 76
imp 7575 76
all 7576
imp 7577 76
imp 4142 7578
spec 7579 1 2680
= 3078 621
imp 7581 76
all 7582
imp 7583 76
= 716 5
imp 7585 76
all 7586
imp 7587 76
imp 7588 182
imp 495 7589
= 333 17
imp 7591 76
all 7592
imp 7593 76
= 333 5
imp 7595 76
all 7596
imp 7597 76
imp 95 7598
imp 7594 7599
all 7600
spec 112 163 2680
spec 7601 499 7602
spec 7590 500 7603
mp 1059 7604 2680
spec 89 499 2680
mp 7584 7605 7606
mp 3199 7580 7607
intro 7608
gen 7609
mp 7527 7536 7610
intro 7611
mp 7530 7535 7612
intro 7613
mp 7533 7534 7614
intro 7615
mp 7467 7468 7616
intro 7617
mp 6973 2680 7618
mp 7077 2680 2680
= 426 7105
imp 7621 76
all 7622
imp 7623 76
+ 7110 200
= 114 7625
imp 7626 76
all 7627
imp 7628 76
imp 7629 76
imp 7624 7630
imp 7631 76
* 4123 114
s 7633
= 655 7634
imp 7635 76
all 7636
imp 7637 76
* 1 7634
+ 7639 499
= 200 7640
imp 7641 76
all 7642
imp 7643 76
imp 7644 76
imp 7638 7645
imp 7646 76
= 7 7634
imp 7648 76
all 7649
imp 7650 76
+ 7639 5
= 200 7652
imp 7653 76
all 7654
imp 7655 76
imp 7656 76
imp 7651 7657
imp 7658 76
= 200 1
imp 7659 7660
imp 7647 7661
* 4285 200
s 7663
= 147 7664
imp 7665 76
all 7666
imp 7667 76
* 1 7664
+ 7669 17
= 499 7670
imp 7671 76
all 7672
imp 7673 76
imp 7674 76
imp 7668 7675
imp 7676 76
= 7 7664
imp 7678 76
all 7679
imp 7680 76
+ 7669 5
= 499 7682
imp 7683 76
all 7684
imp 7685 76
imp 7686 76
imp 7681 7687
imp 7688 76
imp 7689 91
imp 7677 7690
all 7691
= 7 7485
imp 7693 76
all 7694
imp 7695 76
+ 7490 5
= 620 7697
imp 7698 76
all 7699
imp 7700 76
imp 7701 76
imp 7696 7702
imp 7703 76
imp 7704 91
imp 7498 7705
all 7706
all 7707
= 380 301
imp 7709 76
all 7710
imp 7711 76
imp 7712 76
imp 300 7713
imp 7714 76
imp 7715 91
imp 7437 7716
all 7717
all 7718
all 7719
spec 314 99 2680
spec 7720 17 7721
spec 7708 201 7722
spec 7692 114 7723
spec 7662 8 7724
mp 7632 7725 2680
mp 7118 7726 2680
mp 4111 7620 7727
intro 7728
mp 7079 7619 7729
intro 7730
mp 7082 7411 7731
intro 7732
mp 7409 7410 7733
intro 7734
intro 7735
mp 7118 2680 2680
intro 7737
intro 7738
mp 7120 2680 7739
intro 7740
dne 7741
mp 7118 7736 7742
intro 7743
intro 7620
intro 7745
mp 7120 2680 7746
intro 7747
dne 7748
mp 7077 7744 7749
intro 7750
mp 7121 2680 2680
intro 7752
intro 7753
mp 7123 2680 7754
intro 7755
dne 7756
mp 7121 7751 7757
intro 7758
intro 7536
intro 7760
mp 7123 2680 7761
intro 7762
dne 7763
mp 7103 7759 7764
intro 7765
mp 7124 7766 2680
mp 7376 2680 7767
intro 7768
gen 7769
mp 7126 2680 7770
intro 7771
dne 7772
mp 7244 2680 7773
intro 7774
gen 7775
mp 7129 7136 7776
intro 7777
dne 7778
intro 7779
mp 1441 2680 2680
intro 7781
intro 7782
mp 1443 2680 7783
intro 7784
dne 7785
mp 1441 7780 7786
intro 7787
mp 921 2680 2680
intro 7789
intro 7790
mp 1443 2680 7791
intro 7792
dne 7793
mp 921 7788 7794
intro 7795
mp 1444 2680 2680
intro 7797
intro 7798
mp 1446 2680 7799
intro 7800
dne 7801
mp 1444 7796 7802
intro 7803
mp 332 2680 2680
intro 7805
intro 7806
mp 1446 2680 7807
intro 7808
dne 7809
mp 332 7804 7810
intro 7811
mp 1447 7812 2680
mp 7088 2680 7813
intro 7814
gen 7815
mp 1449 2680 7816
intro 7817
dne 7818
mp 6922 2680 7819
intro 7820
gen 7821
mp 1452 2680 7822
intro 7823
dne 7824
intro 7825
gen 7826
gen 7827
gen 7828
gen 7829
gen 7830
gen 7831
mp 1795 6794 7832
intro 7833
imp 3179 76
imp 3365 4112
imp 7836 76
imp 7837 76
imp 3314 7838
imp 7839 76
imp 7840 76
all 7841
imp 7842 76
imp 7843 76
all 7844
imp 7845 76
imp 3365 7119
imp 7847 76
imp 7848 76
imp 7103 7849
imp 7850 76
imp 7851 76
all 7852
imp 7853 76
imp 7854 76
all 7855
spec 1030 99 2680
mp 7133 7857 7135
imp 3793 6076
imp 7859 76
imp 7860 76
imp 332 7861
imp 7862 76
imp 7863 76
all 7864
imp 7865 76
imp 7866 76
all 7867
imp 7868 76
imp 5686 559
imp 7870 76
imp 7871 76
imp 5661 7872
imp 7873 76
imp 7874 76
all 7875
imp 7876 76
imp 7877 76
all 7878
imp 7879 76
imp 7880 7233
imp 7881 76
imp 7882 76
imp 7869 7883
imp 7884 76
imp 7885 76
all 7886
imp 7887 76
imp 7888 76
all 7889
imp 7890 76
imp 4468 6155
imp 7892 76
imp 7893 76
imp 332 7894
imp 7895 76
imp 7896 76
all 7897
imp 7898 76
imp 7899 76
all 7900
imp 7901 76
imp 5782 559
imp 7903 76
imp 7904 76
imp 5722 7905
imp 7906 76
imp 7907 76
all 7908
imp 7909 76
imp 7910 76
all 7911
imp 7912 76
imp 7913 7365
imp 7914 76
imp 7915 76
imp 7902 7916
imp 7917 76
imp 7918 76
all 7919
imp 7920 76
imp 7921 76
all 7922
imp 7923 76
imp 7388 6076
imp 7925 76
imp 7926 76
imp 332 7927
imp 7928 76
imp 7929 76
all 7930
imp 7931 76
imp 7932 76
all 7933
imp 7934 76
imp 7880 7401
imp 7936 76
imp 7937 76
imp 7935 7938
imp 7939 76
imp 7940 76
all 7941
imp 7942 76
spec 7922 5 2680
spec 7941 1 2680
imp 3031 7445
imp 7946 76
imp 7947 76
imp 7437 7948
imp 7949 76
imp 7950 76
all 7951
imp 7952 76
imp 7953 76
all 7954
imp 7955 76
imp 2974 7956
all 7957
imp 7958 76
imp 7430 7959
imp 7960 76
imp 7961 76
imp 7418 7962
imp 7963 76
imp 7964 76
all 7965
imp 7966 76
spec 3312 99 2680
imp 1116 7514
imp 7969 76
imp 7970 76
imp 7498 7971
imp 7972 76
imp 7973 76
all 7974
imp 7975 76
imp 7976 76
all 7977
imp 7978 76
imp 1059 7979
all 7980
imp 7981 76
imp 7103 7982
imp 7983 76
imp 7984 76
imp 7483 7985
imp 7986 76
spec 7965 17 2680
imp 3031 7567
imp 7989 76
imp 7990 76
imp 7551 7991
imp 7992 76
imp 7993 76
all 7994
imp 7995 76
imp 7996 76
all 7997
imp 7998 76
imp 4142 7999
spec 8000 1 2680
mp 3199 8001 7607
intro 8002
gen 8003
mp 7981 7536 8004
intro 8005
mp 7984 7535 8006
intro 8007
mp 7987 7988 8008
intro 8009
mp 7967 7968 8010
intro 8011
mp 3314 2680 8012
mp 3365 2680 2680
mp 4111 8014 7727
intro 8015
mp 7837 8013 8016
intro 8017
mp 7840 7945 8018
intro 8019
mp 7943 7944 8020
intro 8021
intro 8022
mp 7847 2680 7739
intro 8024
dne 8025
mp 7118 8023 8026
intro 8027
intro 8014
intro 8029
mp 7847 2680 8030
intro 8031
dne 8032
mp 3365 8028 8033
intro 8034
mp 7848 2680 2680
intro 8036
intro 8037
mp 7850 2680 8038
intro 8039
dne 8040
mp 7848 8035 8041
intro 8042
mp 7850 2680 7761
intro 8044
dne 8045
mp 7103 8043 8046
intro 8047
mp 7851 8048 2680
mp 7924 2680 8049
intro 8050
gen 8051
mp 7853 2680 8052
intro 8053
dne 8054
mp 7891 2680 8055
intro 8056
gen 8057
mp 7856 7858 8058
intro 8059
dne 8060
intro 8061
mp 1031 2680 2680
intro 8063
intro 8064
mp 1033 2680 8065
intro 8066
dne 8067
mp 1031 8062 8068
intro 8069
mp 1033 2680 7791
intro 8071
dne 8072
mp 921 8070 8073
intro 8074
mp 1034 2680 2680
intro 8076
intro 8077
mp 1036 2680 8078
intro 8079
dne 8080
mp 1034 8075 8081
intro 8082
mp 1036 2680 7807
intro 8084
dne 8085
mp 332 8083 8086
intro 8087
mp 1037 8088 2680
mp 7846 2680 8089
intro 8090
gen 8091
mp 1039 2680 8092
intro 8093
dne 8094
mp 7835 2680 8095
intro 8096
gen 8097
mp 1042 2680 8098
intro 8099
dne 8100
intro 8101
gen 8102
gen 8103
gen 8104
gen 8105
gen 8106
mp 1291 7834 8107
intro 8108
* 316 17
s 8110
= 199 8111
imp 8112 76
all 8113
imp 8114 76
* 1 8111
+ 8116 114
= 99 8117
imp 8118 76
all 8119
imp 8120 76
imp 8121 76
imp 8115 8122
imp 8123 76
= 7 8111
imp 8125 76
all 8126
imp 8127 76
+ 8116 5
= 99 8129
imp 8130 76
all 8131
imp 8132 76
imp 8133 76
imp 8128 8134
imp 8135 76
imp 8136 5796
imp 8124 8137
= 147 7470
imp 8139 76
all 8140
imp 8141 76
+ 7475 17
= 114 8143
imp 8144 76
all 8145
imp 8146 76
imp 8147 76
imp 8142 8148
imp 8149 76
= 7 7470
imp 8151 76
all 8152
imp 8153 76
+ 7475 5
= 114 8155
imp 8156 76
all 8157
imp 8158 76
imp 8159 76
imp 8154 8160
imp 8161 76
imp 8162 91
imp 8150 8163
all 8164
= 499 289
imp 8166 76
all 8167
imp 8168 76
imp 8169 76
imp 287 8170
imp 8171 76
= 499 301
imp 8173 76
all 8174
imp 8175 76
imp 8176 76
imp 300 8177
imp 8178 76
imp 8179 91
imp 8172 8180
all 8181
all 8182
all 8183
spec 314 5 2680
spec 8184 1 8185
spec 312 0 8186
spec 8165 17 8187
spec 8138 0 8188
mp 345 8189 2680
mp 332 8190 2680
intro 8191
mp 887 2680 2680
intro 8193
intro 8194
mp 889 2680 8195
intro 8196
dne 8197
mp 887 8192 8198
intro 8199
mp 345 2680 2680
intro 8201
intro 8202
mp 889 2680 8203
intro 8204
dne 8205
mp 345 8200 8206
intro 8207
mp 890 2680 2680
intro 8209
intro 8210
mp 892 2680 8211
intro 8212
dne 8213
mp 890 8208 8214
intro 8215
mp 892 2680 7807
intro 8217
dne 8218
mp 332 8216 8219
intro 8220
mp 893 8221 2680
mp 686 2680 8222
intro 8223
gen 8224
mp 895 2680 8225
intro 8226
dne 8227
mp 714 2680 8228
intro 8229
gen 8230
mp 898 2680 8231
intro 8232
dne 8233
intro 8234
gen 8235
gen 8236
gen 8237
gen 8238
gen 8239
mp 905 8109 8240
intro 8241
mp 602 2680 2680
intro 8243
intro 8244
mp 604 2680 8245
intro 8246
dne 8247
mp 602 8192 8248
intro 8249
mp 604 2680 8203
intro 8251
dne 8252
mp 345 8250 8253
intro 8254
mp 605 2680 2680
intro 8256
intro 8257
mp 607 2680 8258
intro 8259
dne 8260
mp 605 8255 8261
intro 8262
mp 607 2680 7807
intro 8264
dne 8265
mp 332 8263 8266
intro 8267
mp 608 8268 2680
mp 686 2680 8269
intro 8270
gen 8271
mp 610 2680 8272
intro 8273
dne 8274
mp 714 2680 8275
intro 8276
gen 8277
mp 613 2680 8278
intro 8279
dne 8280
intro 8281
gen 8282
gen 8283
gen 8284
gen 8285
mp 619 8242 8286
intro 8287
* 283 1
+ 8289 5
= 8290 200
imp 8291 76
all 8292
imp 8293 76
imp 8294 76
imp 300 8295
imp 8296 76
+ 8289 17
= 8298 200
imp 8299 76
all 8300
imp 8301 76
imp 8302 76
imp 287 8303
imp 8304 76
* 198 200
s 8306
= 333 8307
imp 8308 76
all 8309
imp 8310 76
* 8307 1
+ 8312 99
= 8313 499
imp 8314 76
all 8315
imp 8316 76
imp 8317 76
imp 8311 8318
imp 8319 76
= 7 8307
imp 8321 76
all 8322
imp 8323 76
+ 8312 5
= 8325 499
imp 8326 76
all 8327
imp 8328 76
imp 8329 76
imp 8324 8330
imp 8331 76
imp 8332 5613
imp 8320 8333
* 201 499
s 8335
= 147 8336
imp 8337 76
all 8338
imp 8339 76
* 8336 1
+ 8341 17
= 8342 620
imp 8343 76
all 8344
imp 8345 76
imp 8346 76
imp 8340 8347
imp 8348 76
= 7 8336
imp 8350 76
all 8351
imp 8352 76
+ 8341 5
= 8354 620
imp 8355 76
all 8356
imp 8357 76
imp 8358 76
imp 8353 8359
imp 8360 76
imp 8361 91
imp 8349 8362
all 8363
= 227 380
imp 8365 76
all 8366
imp 8367 76
imp 8368 76
imp 225 8369
imp 8370 76
= 239 380
imp 8372 76
all 8373
imp 8374 76
imp 8375 76
imp 238 8376
imp 8377 76
imp 8378 91
imp 8371 8379
all 8380
all 8381
spec 251 114 2680
spec 8382 253 8383
spec 8364 5 8384
spec 8334 1 8385
* 1 8307
+ 8387 5
= 499 8388
imp 8389 76
all 8390
imp 8391 76
imp 8392 76
imp 8324 8393
imp 8394 76
imp 8395 8332
* 146 499
s 8397
= 7 8398
imp 8399 76
all 8400
imp 8401 76
* 1 8398
+ 8403 5
= 620 8404
imp 8405 76
all 8406
imp 8407 76
imp 8408 76
imp 8402 8409
imp 8410 76
* 8398 1
+ 8412 5
= 8413 620
imp 8414 76
all 8415
imp 8416 76
imp 8417 76
imp 8402 8418
imp 8419 76
imp 8411 8420
all 8421
= 380 260
imp 8423 76
all 8424
imp 8425 76
imp 8426 76
imp 258 8427
imp 8428 76
= 269 380
imp 8430 76
all 8431
imp 8432 76
imp 8433 76
imp 258 8434
imp 8435 76
imp 8429 8436
all 8437
all 8438
spec 280 114 2680
spec 8439 99 8440
spec 8422 17 8441
spec 8396 5 8442
mp 296 8443 2680
mp 8305 8386 8444
spec 8396 1 8442
mp 308 8446 2680
mp 8297 8445 8447
intro 8448
intro 8449
gen 8450
gen 8451
gen 8452
gen 8453
gen 8454
mp 315 8288 8455
intro 8456
mp 258 2680 2680
intro 8458
intro 8459
mp 266 2680 8460
intro 8461
dne 8462
mp 258 2680 8463
mp 264 2680 2680
intro 8465
intro 8466
mp 266 2680 8467
intro 8468
dne 8469
spec 8300 1 2680
* 283 5
+ 8472 17
= 8473 1
subst 5614 114 260 2680 5623
= 8473 42
= 8289 288
spec 59 254 2680
spec 8477 1 8478
refl 269
law 8480
subst 8476 268 259 8479 8481
subst 8474 260 114 8475 8482
mp 270 8471 8483
intro 8484
mp 8302 2680 8485
intro 8486
gen 8487
mp 263 8470 8488
intro 8489
dne 8490
mp 273 8464 8491
intro 8492
intro 8493
gen 8494
gen 8495
gen 8496
gen 8497
mp 281 8457 8498
intro 8499
imp 211 76
all 8501
+ 206 17
= 207 8503
+ 1 114
= 8505 5627
imp 8506 5610
+ 1 200
= 8508 13
= 200 5
imp 8509 8510
all 8511
spec 46 99 2680
spec 8512 17 8513
spec 8507 206 8514
* 201 17
+ 8516 114
= 8517 1
= 499 1
* 201 1
+ 8520 99
+ 8516 99
= 8521 8522
= 8 99
imp 8524 76
all 8525
imp 8526 76
imp 8527 5613
imp 108 8528
spec 189 5 2680
spec 8529 1 8530
= 333 201
imp 8532 76
all 8533
imp 8534 76
= 199 500
imp 8536 76
all 8537
imp 8538 76
+ 1922 99
= 8540 499
+ 8520 114
= 8542 499
imp 8543 174
imp 8541 8544
imp 8539 8545
= 426 621
imp 8547 76
all 8548
imp 8549 76
+ 501 114
= 8551 620
* 500 1
+ 8553 200
= 8554 620
imp 8555 174
imp 8552 8556
imp 8550 8557
all 8558
= 655 827
imp 8560 76
all 8561
imp 8562 76
+ 2956 200
= 8564 380
* 621 1
+ 8566 17
= 8567 380
imp 8568 174
imp 8565 8569
imp 8563 8570
all 8571
all 8572
= 199 368
imp 8574 76
all 8575
imp 8576 76
+ 3214 99
= 8578 367
* 827 1
+ 8580 17
= 8581 367
imp 8582 174
imp 8579 8583
imp 8577 8584
all 8585
all 8586
all 8587
= 207 350
= 210 350
imp 8590 174
imp 8589 8591
imp 205 8592
all 8593
all 8594
all 8595
all 8596
spec 219 200 2680
spec 8597 114 8598
spec 8588 17 8599
spec 8573 99 8600
spec 8559 1 8601
spec 8546 5 8602
mp 8535 8603 2680
mp 211 8604 2680
mp 208 8605 2680
mp 95 8531 8606
= 426 500
imp 8608 76
all 8609
imp 8610 76
= 8517 499
= 8521 499
imp 8613 8527
imp 8612 8614
imp 8611 8615
= 655 621
imp 8617 76
all 8618
imp 8619 76
+ 501 200
= 8621 620
+ 8553 114
= 8623 620
imp 8624 174
imp 8622 8625
imp 8620 8626
all 8627
= 622 827
imp 8629 76
all 8630
imp 8631 76
+ 2956 499
= 8633 380
imp 8634 8569
imp 8632 8635
all 8636
all 8637
spec 8588 99 8599
spec 8638 17 8639
spec 8628 5 8640
spec 8616 1 8641
mp 205 8642 2680
mp 208 8643 2680
mp 211 8644 2680
mp 174 8607 8645
subst 2586 5 1 8646 2687
subst 2585 1 5 8647 2944
refl 8503
law 8649
subst 8523 5 1 8648 8650
= 1 8540
refl 210
law 8653
subst 8652 210 200 2680 8654
subst 8519 210 8503 8651 8655
subst 8518 200 8503 8656 2680
mp 8504 8515 8657
mp 3778 2680 8658
intro 8659
gen 8660
mp 8502 2680 8661
intro 8662
dne 8663
mp 37 2680 8664
intro 8665
gen 8666
mp 230 2680 8667
intro 8668
dne 8669
intro 8670
mp 243 2680 2680
intro 8672
intro 8673
mp 245 2680 8674
intro 8675
dne 8676
mp 243 8671 8677
intro 8678
mp 238 2680 2680
intro 8680
intro 8681
mp 245 2680 8682
intro 8683
dne 8684
mp 238 8679 8685
intro 8686
mp 246 8687 2680
intro 8688
mp 231 2680 2680
intro 8690
intro 8691
mp 233 2680 8692
intro 8693
dne 8694
mp 231 8689 8695
intro 8696
mp 225 2680 2680
intro 8698
intro 8699
mp 233 2680 8700
intro 8701
dne 8702
mp 225 8697 8703
intro 8704
mp 234 8705 2680
intro 8706
intro 8707
gen 8708
gen 8709
gen 8710
gen 8711
mp 252 8500 8712
intro 8713
s 8517
+ 8715 1
= 8716 8517
imp 8717 76
all 8718
imp 8719 76
spec 159 207 2680
+ 8540 1
= 8722 8517
imp 8723 76
all 8724
imp 8725 76
= 8716 8540
imp 8727 76
all 8728
imp 8729 76
+ 7089 200
s 8731
+ 8732 1
* 500 17
+ 8734 114
= 8733 8735
imp 8736 76
all 8737
imp 8738 76
+ 8735 1
= 8740 5
imp 8741 76
all 8742
imp 8743 76
= 8733 5
imp 8745 76
all 8746
imp 8747 76
imp 8744 8748
imp 8739 8749
* 621 114
+ 8751 499
s 8752
+ 8753 1
= 8754 17
imp 8755 76
all 8756
imp 8757 76
= 8754 5
imp 8759 76
all 8760
imp 8761 76
imp 95 8762
imp 8758 8763
all 8764
s 207
spec 112 8766 2680
spec 8765 210 8767
spec 8750 207 8768
+ 8516 201
+ 8770 1
= 8771 8540
imp 8772 76
all 8773
imp 8774 76
= 8716 8770
imp 8776 76
all 8777
imp 8778 76
+ 7089 500
= 8733 8780
imp 8781 76
all 8782
imp 8783 76
+ 8780 1
= 8785 5
imp 8786 76
all 8787
imp 8788 76
imp 8789 8748
imp 8784 8790
+ 206 198
spec 8765 8792 8767
spec 8791 210 8793
+ 8516 198
+ 8795 1
= 8796 8770
imp 8797 76
all 8798
imp 8799 76
= 8716 8795
imp 8801 76
all 8802
imp 8803 76
+ 7089 201
= 8733 8805
imp 8806 76
all 8807
imp 8808 76
+ 8805 1
= 8810 5
imp 8811 76
all 8812
imp 8813 76
imp 8814 8748
imp 8809 8815
+ 206 221
spec 8765 8817 8767
spec 8816 8792 8818
= 8766 8817
= 8715 1
imp 8821 8748
spec 97 8766 2680
spec 8822 8817 8823
= 1 8795
addS 206 99
law 8826
refl 8817
law 8828
subst 8825 8817 8766 8827 8829
mp 8820 8824 8830
mp 8804 8819 8831
+ 8516 1
= 8833 8516
imp 8834 76
all 8835
imp 8836 76
+ 7089 1
= 8838 7089
imp 8839 76
all 8840
imp 8841 76
+ 7089 5
= 8810 8843
imp 8844 76
all 8845
imp 8846 76
imp 6663 8847
imp 8842 8848
+ 8751 1
= 8850 8751
imp 8851 76
all 8852
imp 8853 76
+ 8751 17
+ 8855 1
+ 8751 5
= 8856 8857
imp 8858 76
all 8859
imp 8860 76
imp 95 8861
imp 8854 8862
all 8863
* 827 200
+ 8865 1
= 8866 99
imp 8867 76
all 8868
imp 8869 76
+ 8865 17
+ 8871 1
= 8872 122
imp 8873 76
all 8874
imp 8875 76
imp 95 8876
imp 8870 8877
all 8878
all 8879
spec 131 206 2680
spec 8880 206 8881
spec 8864 221 8882
spec 8849 198 8883
spec 79 206 2680
mp 8837 8884 8885
mp 205 8886 2680
mp 8800 8832 8887
mp 8779 8794 8888
+ 1922 1
= 8890 8540
imp 8891 76
all 8892
imp 8893 76
= 8771 1922
imp 8895 76
all 8896
imp 8897 76
= 8785 8734
imp 8899 76
all 8900
imp 8901 76
+ 8734 1
= 8903 5
imp 8904 76
all 8905
imp 8906 76
imp 8907 8789
imp 8902 8908
+ 8751 621
+ 8910 1
= 8911 17
imp 8912 76
all 8913
imp 8914 76
= 8911 5
imp 8916 76
all 8917
imp 8918 76
imp 95 8919
imp 8915 8920
all 8921
spec 112 8792 2680
spec 8922 209 8923
spec 8909 210 8924
* 201 146
+ 8926 1
= 8927 1922
imp 8928 76
all 8929
imp 8930 76
= 8771 8926
imp 8932 76
all 8933
imp 8934 76
* 500 221
= 8785 8936
imp 8937 76
all 8938
imp 8939 76
+ 8936 1
= 8941 5
imp 8942 76
all 8943
imp 8944 76
imp 8945 8789
imp 8940 8946
* 198 6
spec 8922 8948 8923
spec 8947 209 8949
= 8792 8948
= 8770 1
imp 8952 8789
spec 97 8792 2680
spec 8953 8948 8954
= 1 8926
mulS 198 5
law 8957
refl 8948
law 8959
subst 8956 8948 8792 8958 8960
mp 8951 8955 8961
mp 8935 8950 8962
= 426 201
imp 8964 76
all 8965
imp 8966 76
= 655 500
imp 8968 76
all 8969
imp 8970 76
= 8941 501
imp 8972 76
all 8973
imp 8974 76
imp 7598 8975
imp 8971 8976
* 621 17
+ 8978 1
= 8979 2956
imp 8980 76
all 8981
imp 8982 76
imp 95 8983
imp 5703 8984
all 8985
= 3072 99
imp 8987 76
all 8988
imp 8989 76
* 827 17
+ 8991 1
= 8992 135
imp 8993 76
all 8994
imp 8995 76
imp 95 8996
imp 8990 8997
all 8998
all 8999
spec 144 198 2680
spec 9000 198 9001
spec 8986 6 9002
spec 8977 1 9003
spec 79 198 2680
mp 8967 9004 9005
mp 182 9006 2680
mp 8931 8963 9007
mp 8898 8925 9008
= 210 210
spec 8892 17 2680
mp 9010 9011 8654
intro 9012
mp 8894 9009 9013
mp 8775 8889 9014
mp 8730 8769 9015
= 210 207
= 8540 1
imp 9018 8744
spec 97 210 2680
spec 9019 207 9020
= 1 8517
refl 207
law 9023
subst 9022 207 200 2680 9024
subst 9018 200 207 9025 2680
mp 9017 9021 9026
mp 8726 9016 9027
mp 8720 8721 9028
intro 9029
imp 174 76
spec 196 1 2680
spec 195 5 9032
mp 9031 9033 2680
mp 182 9030 9034
intro 9035
dne 9036
intro 9037
intro 9038
intro 9039
gen 9040
gen 9041
gen 9042
gen 9043
gen 9044
gen 9045
mp 220 8714 9046
intro 9047
imp 2585 76
spec 185 1 2680
spec 184 5 9050
imp 108 76
imp 9052 8527
spec 176 5 2680
spec 9053 1 9054
mp 170 9055 2680
mp 174 9051 9056
imp 5613 108
spec 97 5 2680
spec 9058 1 9059
subst 2585 1 5 2680 2944
mp 91 9060 9061
mp 95 2680 9062
intro 9063
mp 9049 9057 9064
intro 9065
gen 9066
gen 9067
mp 197 9048 9068
intro 9069
= 147 17
imp 9071 76
all 9072
imp 9073 76
spec 159 5 2680
= 199 17
imp 9076 76
all 9077
imp 9078 76
imp 95 6653
imp 9079 9080
all 9081
spec 112 6 2680
spec 9082 1 9083
spec 7600 5 9084
imp 5613 76
imp 9086 7598
imp 108 9087
spec 185 5 2680
spec 9088 1 9089
mp 95 9090 2680
mp 178 9091 2680
mp 182 9085 9092
mp 174 9093 2680
mp 9074 9075 9094
intro 9095
dne 9096
intro 9097
intro 9098
gen 9099
gen 9100
mp 190 9070 9101
intro 9102
spec 168 1 2680
mp 162 9104 2680
= 199 99
imp 9106 76
all 9107
imp 9108 76
spec 9107 1 2680
+ 198 5
= 9111 1
= 1 120
refl 122
law 9114
subst 9113 122 17 2680 9115
subst 5634 17 122 9116 5636
= 9111 115
subst 2586 5 163 2680 2687
+ 316 5627
+ 99 163
+ 114 6
= 1 9122
= 9122 1
+ 99 317
+ 316 5
+ 114 9126
= 9127 1
+ 316 100
+ 114 5
+ 316 9130
= 9131 317
= 115 8505
spec 15 99 2680
spec 9133 1 9134
refl 9129
law 9136
subst 9132 100 5627 9135 9137
+ 114 317
+ 316 115
= 9139 9140
+ 200 8
+ 5 375
= 9142 9143
all 9144
spec 34 99 2680
spec 9145 316 9146
spec 9141 1 9147
subst 9128 9129 9120 9138 9148
= 9122 115
= 6 1
+ 1 316
spec 15 1 2680
spec 14 316 9153
+ 5 316
= 1 9155
= 9155 1
+ 1 0
s 9158
+ 5 0
s 9160
= 9161 163
add0 1
law 9163
refl 9159
law 9165
subst 9162 9158 1 9164 9166
addS 1 0
law 9168
subst 9157 9159 163 9167 9169
refl 9152
law 9171
subst 9156 9152 163 9170 9172
subst 9151 9152 317 9154 9173
refl 9121
law 9175
subst 9150 163 317 9174 9176
subst 9124 9125 9120 9149 9177
subst 9123 9121 9120 9178 9176
+ 316 99
+ 9180 1
+ 316 114
+ 9182 5
= 9183 1
+ 9182 1
= 9185 9140
+ 9126 1
+ 316 8
= 9187 9188
all 9189
spec 23 316 2680
spec 9190 99 9191
spec 9186 1 9192
subst 9184 9129 9120 9138 9193
= 9111 13
= 198 1
+ 99 316
spec 9133 316 9134
+ 114 316
= 1 9199
= 9199 1
+ 99 0
s 9202
+ 114 0
s 9204
= 9205 163
add0 99
law 9207
refl 9203
law 9209
subst 9206 9202 99 9208 9210
addS 99 0
law 9212
subst 9201 9203 221 9211 9213
refl 9197
law 9215
subst 9200 9197 221 9214 9216
subst 9196 9197 9180 9198 9217
refl 333
law 9219
subst 9195 221 9180 9218 9220
subst 9112 9181 9120 9194 9221
subst 9112 9120 9121 9179 9222
subst 9118 163 5 9119 9223
subst 9112 122 17 9117 9224
mp 7591 9110 9225
intro 9226
mp 9109 2680 9227
intro 9228
gen 9229
mp 166 9105 9230
intro 9231
dne 9232
mp 7594 2680 9233
intro 9234
= 99 100
subst 2585 1 0 2680 2944
= 1 9202
+ 17 0
add0 17
law 9240
refl 9239
law 9242
subst 9238 9239 17 9241 9243
subst 9236 0 1 9237 9244
subst 5796 25 5 2680 9245
mp 37 2680 9246
intro 9247
dne 9248
mp 7594 2680 9249
intro 9250
mp 162 9235 9251
intro 9252
dne 9253
mp 7594 2680 9254
intro 9255
gen 9256
mp 94 2680 9257
intro 9258
dne 9259
intro 9260
intro 9261
gen 9262
gen 9263
mp 186 9103 9264
intro 9265
imp 182 76
= 8 146
imp 9268 76
all 9269
imp 9270 76
imp 9267 9271
all 9272
imp 176 9273
all 9274
imp 84 76
= 8 0
imp 9277 76
all 9278
imp 9279 76
imp 9276 9280
all 9281
ind 176
spec 84 1 2680
mp 84 2680 9284
intro 9285
dne 9286
intro 9287
gen 9288
mp 9282 9283 9289
= 25 221
imp 9291 76
all 9292
imp 9293 76
= 8 198
imp 9295 76
all 9296
imp 9297 76
spec 153 1 2680
spec 152 17 9299
= 115 5
imp 9301 76
all 9302
imp 9303 76
imp 9304 76
= 8 114
imp 9306 76
all 9307
imp 9308 76
imp 9305 9309
spec 9310 1 2680
= 199 6
imp 9312 76
all 9313
imp 9314 76
imp 9304 9315
spec 153 17 2680
spec 9316 1 9317
mp 108 9318 2680
subst 6653 163 5 9119 9319
mp 7594 2680 9320
intro 9321
mp 9052 9311 9322
mp 8527 9300 9323
subst 9298 163 5 9119 9324
mp 9294 2680 9325
intro 9326
gen 9327
mp 166 9105 9328
intro 9329
dne 9330
mp 9271 2680 9331
intro 9332
= 8 221
imp 9334 76
all 9335
imp 9336 76
spec 84 6 2680
subst 9337 0 1 9237 9338
mp 9271 2680 9339
intro 9340
mp 162 9333 9341
intro 9342
dne 9343
intro 9344
gen 9345
intro 9346
gen 9347
mp 9275 9290 9348
mp 177 9266 9349
intro 9350
= 163 0
imp 9352 76
= 6 163
imp 9354 76
all 9355
imp 9356 76
imp 9353 9357
imp 168 9358
all 9359
= 0 0
imp 9361 76
= 0 163
imp 9363 76
all 9364
imp 9365 76
imp 9362 9366
ind 168
mp 9361 2680 2947
intro 9369
dne 9370
intro 9371
mp 9367 9368 9372
= 163 163
spec 9355 1 2680
refl 163
law 9376
mp 9374 9375 9377
intro 9378
intro 9379
intro 9380
gen 9381
mp 9360 9373 9382
mp 169 9351 9383
intro 9384
nz 1
law 9386
+ 5 163
= 9388 9160
+ 1 6
= 9390 9158
= 6 0
imp 9391 9392
+ 1 146
= 9394 13
= 146 5
imp 9395 9396
all 9397
spec 46 163 2680
spec 9398 0 9399
spec 9393 5 9400
+ 17 6
= 9402 1
+ 146 5
= 9404 1
= 1 9239
add0 5
law 9407
refl 9160
law 9409
subst 9406 9160 5 9408 9410
subst 9405 5 9160 9411 2680
+ 316 13
= 1 9404
+ 316 17
+ 9415 5
= 9416 1
+ 316 18
= 9418 317
= 25 42
spec 15 5 2680
spec 9420 1 9421
refl 9188
law 9423
subst 9419 8 13 9422 9424
+ 9415 1
+ 316 25
= 9426 9427
spec 9190 5 9191
spec 9428 1 9429
subst 9417 9188 9413 9425 9430
= 9404 13
= 146 1
spec 9420 316 9421
+ 17 316
= 1 9435
= 9435 1
s 9239
= 9438 163
refl 9161
law 9440
subst 9439 9160 5 9408 9441
addS 5 0
law 9443
subst 9437 9161 6 9442 9444
refl 9155
law 9446
subst 9436 9155 6 9445 9447
subst 9433 9155 9126 9434 9448
refl 7
law 9450
subst 9432 6 9126 9449 9451
subst 9405 9187 9413 9431 9452
subst 9414 7 9413 9453 9451
+ 5 317
+ 17 9126
= 9456 1
+ 17 317
= 9458 9427
+ 99 8
+ 5 100
= 9460 9461
all 9462
spec 34 5 2680
spec 9463 316 9464
spec 9459 1 9465
subst 9457 9188 9413 9425 9466
= 9402 25
refl 9388
law 9469
subst 9468 163 317 9174 9470
subst 9403 9455 9413 9467 9471
subst 9403 9413 7 9454 9472
subst 9403 7 9160 9412 9473
mp 9389 9401 9474
mp 9352 9387 9475
mp 76 2680 9476
intro 9477
gen 9478
mp 157 2680 9479
intro 9480
dne 9481
intro 9482
gen 9483
mp 160 9385 9484
intro 9485
= 333 146
imp 9487 76
all 9488
imp 9489 76
spec 9488 1 2680
+ 221 5
= 9492 163
= 1 122
refl 25
law 9495
subst 9494 25 5 2680 9496
subst 2586 5 25 9497 2687
= 9492 1
+ 316 42
s 25
s 122
= 1 9502
= 9502 1
+ 42 316
+ 5 99
+ 9506 316
= 9507 1
+ 1 9415
= 9455 9188
spec 34 1 2680
spec 33 316 9511
spec 9510 17 9512
+ 1 9435
+ 5 9197
= 9515 8
= 100 5627
spec 15 17 2680
spec 9517 316 9518
refl 9514
law 9520
subst 9516 9435 9415 9519 9521
+ 9506 1
= 9523 9461
spec 23 1 2680
spec 22 17 9525
spec 9524 316 9526
subst 9508 9514 9509 9522 9527
subst 9508 9509 9500 9513 9528
s 42
= 1 9507
+ 42 0
s 9532
+ 9506 0
s 9534
= 9535 163
add0 42
law 9537
refl 9533
law 9539
subst 9536 9532 42 9538 9540
addS 42 0
law 9542
subst 9508 9533 9530 9541 9543
refl 9505
law 9545
subst 9531 9505 9530 9544 9546
= 9502 163
spec 9517 1 9518
refl 9501
law 9550
subst 9548 25 42 9549 9551
subst 9504 9530 9505 9547 9552
subst 9504 9505 9500 9529 9553
subst 9503 9501 9500 9554 9551
+ 9180 5
= 9556 1
+ 316 122
= 9558 317
refl 9427
law 9560
subst 9559 25 42 9549 9561
= 9181 9129
spec 9190 17 9191
spec 9563 1 9564
subst 9557 9427 9500 9562 9565
= 9492 13
= 221 1
= 1 9197
= 9197 1
= 9203 163
refl 9438
law 9572
subst 9571 9239 17 9241 9573
addS 17 0
law 9575
subst 9570 9438 146 9574 9576
refl 9435
law 9578
subst 9569 9435 146 9577 9579
subst 9568 9435 9415 9519 9580
refl 147
law 9582
subst 9567 146 9415 9581 9583
subst 9499 9426 9500 9566 9584
subst 9499 9500 9501 9555 9585
subst 9493 25 5 9498 9586
mp 148 9491 9587
intro 9588
mp 9490 2680 9589
intro 9590
gen 9591
mp 94 2680 9592
intro 9593
dne 9594
intro 9595
gen 9596
gen 9597
mp 154 9486 9598
intro 9599
* 200 99
+ 9601 1
= 9602 133
imp 9603 76
all 9604
imp 9605 76
* 499 114
+ 9607 1
= 9608 9601
imp 9609 76
all 9610
imp 9611 76
* 5 99
* 114 1
+ 9613 9614
+ 9601 9615
= 9616 133
spec 9610 9615 2680
* 17 114
+ 9619 57
+ 9607 9620
* 1 99
= 9621 9622
+ 200 5
+ 499 17
= 1 9625
refl 9624
law 9627
subst 9626 9624 114 2680 9628
subst 5614 114 9624 9629 5623
* 9625 5
+ 9619 9631
+ 9607 9632
* 9625 1
= 9633 9634
= 1 9130
refl 100
law 9637
subst 9636 100 17 2680 9638
subst 5634 17 100 9639 5636
= 9633 1
* 1 200
* 99 200
+ 9613 9643
+ 9642 9644
+ 57 9645
* 9624 100
* 9625 9130
= 1 9648
= 9648 1
+ 5 200
* 9651 5627
+ 17 499
+ 5 114
* 9653 9654
= 9655 1
+ 57 9613
+ 9642 9643
+ 9657 9658
* 5 17
+ 9660 9619
* 5 499
* 114 499
+ 9662 9663
+ 9661 9664
= 9665 1
+ 9613 9658
+ 57 9667
+ 9619 9664
+ 9660 9669
+ 9660 1
= 9670 9671
+ 9662 1
+ 9619 9673
+ 9619 1
+ 9662 9675
= 9674 9676
+ 9643 8
+ 9643 1
+ 5 9679
= 9678 9680
all 9681
spec 34 9613 2680
spec 9682 9642 9683
spec 9677 9643 9684
refl 9668
law 9686
subst 9672 9667 9645 9685 9687
+ 9661 1
+ 9660 9675
= 9689 9690
* 17 99
+ 9692 5
+ 9693 1
+ 9692 8
= 9694 9695
all 9696
spec 23 57 2680
spec 9697 9613 9698
spec 9691 9658 9699
subst 9666 9668 9646 9688 9700
* 5 5627
* 200 5627
+ 9702 9703
* 17 9654
* 499 9654
+ 9705 9706
= 9707 1
+ 9657 9703
+ 9661 9706
= 9710 9689
= 9706 1
* 200 1
+ 9713 9601
* 499 5
+ 9715 9607
= 9716 1
+ 9642 9601
+ 9662 9607
= 9719 9673
* 499 1
* 1 499
= 9721 9722
spec 59 200 2680
spec 9723 99 9724
refl 9718
law 9726
subst 9720 9601 9643 9725 9727
+ 1 9607
= 9716 9729
spec 9723 1 9724
refl 9714
law 9732
subst 9730 9713 9642 9731 9733
subst 9717 9718 9658 9728 9734
* 499 8
+ 9715 9721
= 9736 9737
* 620 8
* 620 5
* 620 1
+ 9740 9741
= 9739 9742
all 9743
spec 67 200 2680
spec 9744 1 9745
spec 9738 99 9746
subst 9712 9714 9658 9735 9747
refl 9709
law 9749
subst 9711 9703 9658 9748 9750
+ 1 9706
= 9707 9752
= 9705 1
+ 52 9613
+ 62 9619
+ 1 9619
= 9756 9757
* 1 17
= 63 9759
spec 59 5 2680
spec 9760 1 9761
refl 9755
law 9763
subst 9758 52 57 9762 9764
* 99 8
* 99 1
+ 135 9767
= 9766 9768
all 9769
spec 67 5 2680
spec 9770 1 9771
spec 65 99 9772
subst 9754 9755 9657 9765 9773
refl 9704
law 9775
subst 9753 9702 9657 9774 9776
subst 9708 9709 9659 9751 9777
* 9653 1
+ 63 9721
= 9779 9780
* 122 1
+ 9767 52
= 9782 9783
all 9784
spec 73 5 2680
spec 9785 200 9786
spec 9781 5627 9787
subst 9656 9704 9659 9778 9788
subst 9656 9659 9646 9701 9789
* 9651 100
* 9653 9130
= 9792 9779
refl 9791
law 9794
subst 9793 100 5627 9135 9795
* 1 9130
= 9648 9797
+ 1 499
= 1162 9799
spec 15 200 2680
spec 9800 5 9801
refl 9647
law 9803
subst 9798 9624 9651 9802 9804
subst 9650 9791 9652 9796 9805
subst 9650 9652 9646 9790 9806
subst 9649 9647 9646 9807 9804
+ 9642 9613
+ 57 9809
+ 9643 9810
+ 9662 9619
+ 9660 9812
+ 9663 9813
= 9814 1
+ 9643 9809
+ 57 9816
+ 9663 9812
+ 9660 9818
= 9819 9671
= 9818 1
+ 9643 9613
+ 9642 9822
+ 9663 9619
+ 9662 9824
= 9825 9673
+ 9663 1
+ 1 9663
= 9827 9828
spec 15 9643 2680
spec 9829 9613 9830
refl 9823
law 9832
subst 9826 9822 9644 9831 9833
+ 9663 9673
+ 9662 9827
= 9835 9836
* 200 620
+ 9838 8
+ 9838 1
+ 5 9840
= 9839 9841
all 9842
spec 34 9643 2680
spec 9843 9642 9844
spec 9837 9613 9845
subst 9821 9823 9645 9834 9846
refl 9817
law 9848
subst 9820 9816 9645 9847 9849
+ 9663 9671
+ 9660 9827
= 9851 9852
spec 9843 57 9844
spec 9853 9809 9854
subst 9815 9817 9646 9850 9855
* 9624 1
+ 9613 9857
+ 9643 9858
+ 9663 9632
= 9860 9827
= 9632 1
+ 57 9642
+ 9613 9863
+ 9660 9662
+ 9619 9865
= 9866 1
+ 9613 9642
+ 57 9868
+ 9619 9662
+ 9660 9870
= 9871 9671
= 9675 9757
spec 15 9613 2680
spec 9873 9642 9874
refl 9869
law 9876
subst 9872 9868 9809 9875 9877
+ 9619 9671
= 9879 9690
spec 9682 57 9683
spec 9880 9642 9881
subst 9867 9869 9810 9878 9882
= 9632 9675
= 9631 1
* 9651 1
* 9653 5
= 9887 1
+ 52 9713
+ 62 9715
= 9890 1
+ 57 9713
+ 9660 9715
= 9893 9671
refl 9892
law 9895
subst 9894 9713 9642 9731 9896
+ 1 9715
= 9890 9898
refl 9889
law 9900
subst 9899 52 57 9762 9901
subst 9891 9892 9863 9897 9902
spec 9781 1 9787
subst 9888 9889 9863 9903 9904
= 9631 57
refl 9857
law 9907
subst 9906 9624 9651 9802 9908
subst 9885 9886 9863 9905 9909
refl 9858
law 9911
subst 9884 9857 9863 9910 9912
subst 9862 9864 9810 9883 9913
refl 9859
law 9915
subst 9861 9858 9810 9914 9916
+ 1 9632
= 9633 9918
+ 9601 9858
refl 9920
law 9921
subst 9919 9601 9643 9725 9922
subst 9641 9859 9811 9917 9923
subst 9641 9811 9646 9856 9924
subst 9641 9646 9647 9808 9925
subst 9635 100 17 9640 9926
subst 9623 9624 114 9630 9927
mp 9617 9618 9928
intro 9929
mp 9612 2680 9930
intro 9931
gen 9932
mp 103 2680 9933
intro 9934
dne 9935
mp 9606 2680 9936
intro 9937
gen 9938
mp 118 2680 9939
intro 9940
dne 9941
intro 9942
intro 9943
gen 9944
gen 9945
gen 9946
gen 9947
mp 145 9600 9948
intro 9949
+ 200 99
+ 9951 1
= 9952 120
imp 9953 76
all 9954
imp 9955 76
+ 499 114
+ 9957 1
= 9958 9951
imp 9959 76
all 9960
imp 9961 76
+ 9951 8
= 9963 120
spec 9960 8 2680
+ 9957 18
= 9966 5627
+ 9625 1
= 9966 9968
= 9966 1
+ 99 200
+ 5 9971
+ 1 9972
+ 9624 100
+ 9625 9130
= 1 9975
= 9975 1
+ 9651 5627
+ 9653 9654
= 9979 1
+ 1 9971
+ 5 9981
spec 9463 1 9464
spec 32 9971 9983
+ 200 5627
+ 5 9985
+ 499 9654
+ 17 9987
= 9988 25
= 9987 1
+ 1 9951
+ 5 9957
= 9992 8
spec 9800 99 9801
refl 9991
law 9995
subst 9993 9951 9971 9994 9996
+ 499 8
+ 5 1162
= 9998 9999
+ 620 8
+ 5 3078
= 10001 10002
all 10003
spec 34 200 2680
spec 10004 1 10005
spec 10000 99 10006
subst 9990 9991 9981 9997 10007
refl 9986
law 10009
subst 9989 9985 9981 10008 10010
+ 9653 1
+ 17 1162
= 10012 10013
+ 122 1
= 10015 9460
all 10016
spec 23 5 2680
spec 10017 200 10018
spec 10014 5627 10019
subst 9980 9986 9982 10011 10020
subst 9980 9982 9973 9984 10021
+ 9651 100
+ 9653 9130
= 10024 10012
refl 10023
law 10026
subst 10025 100 5627 9135 10027
+ 1 9130
= 9975 10029
refl 9974
law 10031
subst 10030 9624 9651 9802 10032
subst 9977 10023 9978 10028 10033
subst 9977 9978 9973 10022 10034
subst 9976 9974 9973 10035 10032
+ 9971 13
+ 114 499
+ 5 17
+ 10038 10039
= 10040 1
+ 1 9651
+ 99 10042
+ 5 9653
+ 114 10044
= 10045 1
+ 99 9651
+ 1 10047
+ 114 9653
+ 5 10049
= 10050 8
+ 114 25
+ 17 115
= 10052 10053
spec 9145 5 9146
spec 10054 200 10055
refl 10048
law 10057
subst 10051 10047 9972 10056 10058
+ 114 8
+ 5 115
= 10060 10061
spec 9145 1 9146
spec 10062 9651 10063
subst 10046 10048 9973 10059 10064
+ 200 13
+ 99 10066
+ 499 10039
+ 114 10068
= 10069 115
= 10068 1
+ 1 9624
+ 5 9625
= 10073 8
refl 10072
law 10075
subst 10074 9624 9651 9802 10076
spec 10000 5 10006
subst 10071 10072 10042 10077 10078
refl 10067
law 10080
subst 10070 10066 10042 10079 10081
+ 10038 1
+ 114 1162
= 10083 10084
+ 9624 1
= 10086 9142
all 10087
spec 23 99 2680
spec 10088 200 10089
spec 10085 13 10090
subst 10041 10067 10043 10082 10091
subst 10041 10043 9973 10065 10092
+ 9971 8
+ 10038 18
= 10095 10083
refl 10094
law 10097
subst 10096 8 13 9422 10098
+ 1 18
= 9966 10100
refl 9963
law 10102
subst 10101 9951 9971 9994 10103
subst 9970 10094 10037 10099 10104
subst 9970 10037 9973 10093 10105
subst 9970 9973 9974 10036 10106
subst 9969 100 17 9640 10107
subst 9967 9624 114 9630 10108
mp 9964 9965 10109
intro 10110
mp 9962 2680 10111
intro 10112
gen 10113
mp 103 2680 10114
intro 10115
dne 10116
mp 9956 2680 10117
intro 10118
gen 10119
mp 118 2680 10120
intro 10121
dne 10122
intro 10123
intro 10124
gen 10125
gen 10126
gen 10127
gen 10128
mp 132 9950 10129
intro 10130
= 115 17
imp 10132 76
all 10133
imp 10134 76
= 375 99
imp 10136 76
all 10137
imp 10138 76
= 10060 17
spec 10137 8 2680
+ 200 18
= 10142 1
= 10142 13
+ 200 17
= 1 10145
refl 9130
law 10147
subst 10146 9130 99 2680 10148
subst 5629 99 9130 10149 5631
+ 1 9654
+ 9130 1
+ 10145 5
= 1 10153
= 10153 1
+ 9654 1
+ 17 200
+ 10157 5
= 10158 1
+ 5 8505
spec 32 114 9983
+ 17 9624
= 10162 25
= 375 8508
spec 15 114 2680
spec 10164 1 10165
refl 10061
law 10167
subst 10163 115 8505 10166 10168
+ 10157 1
+ 17 375
= 10170 10171
spec 10017 114 10018
spec 10172 1 10173
subst 10159 10061 10160 10169 10174
subst 10159 10160 10151 10161 10175
= 10153 13
spec 10164 5 10165
refl 10152
law 10179
subst 10177 9130 9654 10178 10180
subst 10155 10156 10151 10176 10181
subst 10154 10152 10151 10182 10180
+ 114 13
+ 200 10039
= 10185 1
+ 5 10145
= 10187 8
refl 10029
law 10189
subst 10188 9130 9654 10178 10190
all 10000
spec 34 114 2680
spec 10192 1 10193
spec 9144 5 10194
subst 10186 10029 10151 10191 10195
= 10142 375
refl 10060
law 10198
subst 10197 8 13 9422 10199
subst 10143 10184 10151 10196 10200
subst 10143 10151 10152 10183 10201
subst 10144 9130 99 10150 10202
subst 10143 100 17 9640 10203
mp 10140 10141 10204
intro 10205
mp 10139 2680 10206
intro 10207
gen 10208
mp 103 2680 10209
intro 10210
dne 10211
mp 10135 2680 10212
intro 10213
gen 10214
mp 103 2680 10215
intro 10216
dne 10217
intro 10218
intro 10219
gen 10220
gen 10221
gen 10222
mp 113 10131 10223
intro 10224
= 9160 1
spec 93 0 2680
= 9239 1
subst 10228 5 1 2680 9408
mp 10226 10227 10229
intro 10230
intro 10231
gen 10232
gen 10233
mp 98 10225 10234
intro 10235
= 9152 163
spec 87 316 2680
= 1 6
subst 10239 163 317 9174 9377
subst 9157 317 163 10240 9154
mp 10237 10238 10241
intro 10242
gen 10243
mp 90 10236 10244
intro 10245
spec 82 1 2680
spec 3 1 2680
mp 3 10247 10248
intro 10249
gen 10250
mp 85 10246 10251
intro 10252
= 9158 1
spec 77 0 2680
mp 10254 10255 9164
intro 10256
gen 10257
mp 80 10253 10258
intro 10259
* 5615 5
= 10261 1
* 1 18
* 5 5615
= 10264 1
+ 9759 57
+ 9613 9660
= 10267 1
+ 63 57
+ 135 9660
+ 135 1
= 10270 10271
spec 59 1 2680
spec 58 5 10273
refl 10269
law 10275
subst 10272 57 52 10274 10276
+ 1 9660
= 10267 10278
spec 58 17 10273
refl 10266
law 10281
subst 10279 9759 63 10280 10282
subst 10268 10269 70 10277 10283
* 5 100
+ 9613 52
= 10285 10286
spec 67 1 2680
spec 66 17 10288
spec 10287 5 10289
subst 10265 10266 70 10284 10290
* 5615 1
* 1 5615
= 10292 10293
spec 59 18 2680
spec 10294 1 10295
subst 10262 10263 70 10291 10296
gen 10297
gen 10298
gen 10299
mp 74 10260 10300
intro 10301
* 17 9388
* 17 163
+ 62 10304
= 10303 10305
imp 65 10306
all 10307
* 5 9158
* 5 0
+ 52 10310
= 10309 10311
ind 65
* 17 9160
= 10314 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 10318 10319
* 17 0
= 1 10321
mul0 5
law 10323
refl 10310
law 10325
subst 10322 10310 0 10324 10326
refl 10317
law 10328
subst 10320 0 10310 10327 10329
= 1 10318
add0 52
law 10332
subst 10331 10317 52 10333 10329
subst 10316 10317 10311 10330 10334
= 10314 63
refl 10309
law 10337
subst 10336 9158 1 9164 10338
subst 10315 52 10311 10335 10339
mp 10312 10313 10340
* 99 9402
= 10342 1
* 17 9
* 99 571
= 10345 1
+ 61 17
* 99 18
+ 10348 99
= 10349 1
+ 64 17
* 99 17
+ 10352 135
+ 10353 99
= 10354 1
+ 63 17
+ 62 10356
+ 135 99
+ 10352 10358
+ 10352 1
= 10359 10360
* 99 6
= 1 10362
mulS 17 1
law 10364
refl 10304
law 10366
subst 10363 10304 10356 10365 10367
refl 10357
law 10369
subst 10361 10356 10304 10368 10370
+ 10353 1
+ 10352 10271
= 10372 10373
+ 696 5
+ 10375 1
+ 696 8
= 10376 10377
all 10378
spec 23 62 2680
spec 10379 63 10380
spec 10374 17 10381
subst 10355 10357 10305 10371 10382
= 10349 5627
refl 10347
law 10385
subst 10384 61 64 2680 10386
subst 10350 10351 10305 10383 10387
mulS 17 8
law 10389
subst 10346 10347 10305 10388 10390
= 10342 9767
addS 5 1
law 10393
refl 10303
law 10395
subst 10392 9388 9 10394 10396
subst 10343 10344 10305 10391 10397
intro 10398
gen 10399
mp 10308 10341 10400
gen 10401
gen 10402
mp 68 10302 10403
intro 10404
* 5 163
* 163 5
= 10406 10407
imp 58 10408
all 10409
* 1 0
= 10411 48
ind 58
= 10310 1
* 0 5
= 1 10415
spec 49 1 2680
refl 48
law 10418
subst 10416 48 0 10417 10419
mul0 1
law 10421
subst 10414 0 48 10420 10422
mp 10412 10413 10423
* 17 6
= 10425 1
+ 52 5
+ 62 17
= 10428 1
+ 57 5
* 6 17
= 1 10431
spec 55 1 2680
spec 54 5 10433
refl 10407
law 10435
subst 10432 10407 10430 10434 10436
= 10428 42
refl 10427
law 10439
subst 10438 52 57 2680 10440
subst 10429 10430 10407 10437 10441
mulS 5 1
law 10443
subst 10426 10427 10407 10442 10444
intro 10445
gen 10446
mp 10410 10424 10447
gen 10448
mp 60 10405 10449
intro 10450
* 6 163
+ 10406 163
= 10452 10453
imp 54 10454
all 10455
* 163 0
+ 10411 0
= 10457 10458
ind 54
* 6 0
= 10461 1
+ 10310 0
= 1 10463
add0 10411
law 10465
refl 10458
law 10467
subst 10464 10458 10411 10466 10468
= 1 10310
refl 10411
law 10471
subst 10470 10411 0 10422 10472
subst 2689 10411 10458 10469 10473
mul0 163
law 10475
subst 10462 0 10458 10474 10476
mp 10459 10460 10477
* 146 6
= 10479 1
+ 51 6
+ 403 146
= 10482 1
+ 53 6
+ 62 5
+ 10485 146
= 10486 1
+ 53 5
s 10488
+ 10485 17
s 10490
= 10491 1
+ 10427 1
s 10493
+ 10428 5
s 10495
= 10496 1
+ 10427 163
+ 10428 6
= 10499 9390
= 1 10425
refl 10406
law 10502
subst 10501 10406 10427 10444 10503
refl 10498
law 10505
subst 10500 10427 10406 10504 10506
= 1 10499
addS 10427 1
law 10509
subst 10508 10498 10494 10510 10506
subst 10497 10498 10453 10507 10511
= 10491 163
+ 10485 1
+ 10319 5
= 10514 10515
+ 10352 5
+ 10517 1
+ 10360 5
= 10518 10519
all 10520
spec 29 52 2680
spec 10521 1 10522
spec 10516 5 10523
refl 10489
law 10525
subst 10513 10488 10493 10524 10526
subst 10492 10494 10453 10512 10527
addS 53 5
law 10529
subst 10487 10489 10453 10528 10530
= 10482 9394
refl 10481
law 10533
subst 10532 51 53 2680 10534
subst 10483 10484 10453 10531 10535
mulS 6 1
law 10537
subst 10480 10481 10453 10536 10538
intro 10539
gen 10540
mp 10456 10478 10541
gen 10542
mp 56 10451 10543
intro 10544
* 0 163
= 10546 0
imp 49 10547
all 10548
* 0 0
= 10550 0
ind 49
mul0 0
law 10553
mp 10551 10552 10554
* 0 6
= 10556 1
+ 48 0
+ 10415 0
= 10559 1
add0 48
law 10561
subst 10560 48 0 2680 10562
mulS 0 1
law 10564
subst 10557 10558 0 10563 10565
intro 10566
gen 10567
mp 10549 10555 10568
mp 50 10545 10569
intro 10570
= 100 25
imp 10572 3778
= 115 8
= 114 5
imp 10574 10575
all 10576
spec 40 17 2680
spec 10577 5 10578
spec 10573 1 10579
= 122 1
= 9506 1
spec 14 5 9153
subst 10582 13 8 10583 2680
subst 10581 42 8 10584 9549
mp 36 10580 10585
intro 10586
gen 10587
gen 10588
gen 10589
mp 47 10571 10590
intro 10591
+ 17 163
= 10593 9388
imp 10594 37
imp 38 10595
all 10596
= 9160 9158
imp 10598 91
ind 38
subst 10228 9158 1 9164 2680
subst 5613 9160 1 10601 9411
intro 10602
mp 10599 10600 10603
= 9501 9
inj 25 8
law 10606
+ 99 6
= 10608 1
subst 10609 9388 9 10394 2680
= 1 10608
addS 17 1
law 10612
refl 10593
law 10614
subst 10611 10593 9501 10613 10615
subst 9504 10593 9 10610 10616
mp 10605 10607 10617
mp 36 2680 10618
intro 10619
intro 10620
gen 10621
mp 10597 10604 10622
gen 10623
gen 10624
mp 41 10592 10625
intro 10626
+ 99 18
= 10628 1
+ 5615 5
= 10630 1
+ 10039 1
+ 17 99
+ 10633 1
+ 17 100
= 10634 10635
spec 10017 17 10018
spec 10636 1 10637
= 10630 13
spec 9517 5 9518
refl 19
law 10641
subst 10639 18 10039 10640 10642
subst 10631 10632 31 10638 10643
= 1 10630
+ 5615 1
+ 99 25
= 10646 10647
= 10152 10060
all 10649
spec 23 17 2680
spec 10650 5 10651
spec 10648 1 10652
subst 10645 19 20 10653 10642
subst 10629 19 31 10644 10654
gen 10655
gen 10656
gen 10657
mp 35 10627 10658
intro 10659
+ 17 13
+ 122 17
= 1 10662
spec 10650 1 10651
spec 10016 5 10664
refl 26
law 10666
subst 10663 26 10661 10665 10667
= 10628 100
refl 20
law 10670
subst 10669 8 13 9422 10671
subst 10629 10661 26 10668 10672
subst 10631 20 26 10673 10653
gen 10674
gen 10675
gen 10676
mp 30 10660 10677
intro 10678
+ 18 163
+ 17 9388
= 10680 10681
imp 21 10682
all 10683
+ 8 0
+ 5 9158
= 10685 10686
ind 21
+ 18 0
= 10689 1
= 18 25
= 1 9160
refl 9158
law 10693
subst 10692 9158 1 9164 10694
subst 10691 1 9158 10695 5626
add0 8
law 10697
subst 10690 8 10686 10696 10698
mp 10687 10688 10699
+ 5615 6
= 10701 1
s 19
s 10630
= 10704 1
s 20
s 10628
= 10707 1
+ 17 9
+ 99 571
= 10710 100
= 1 9402
subst 10712 9388 9 10394 9470
refl 10709
law 10714
subst 10711 9 9388 10713 10715
= 1 10710
addS 17 8
law 10718
subst 10717 10709 10706 10719 10715
subst 10708 10709 10681 10716 10720
= 10704 163
refl 10703
law 10723
subst 10722 19 20 2680 10724
subst 10705 10706 10681 10721 10725
addS 18 1
law 10727
subst 10702 10703 10681 10726 10728
intro 10729
gen 10730
mp 10684 10700 10731
gen 10732
gen 10733
mp 24 10679 10734
intro 10735
+ 163 5
= 9388 10737
imp 14 10738
all 10739
= 9158 2
ind 14
+ 0 5
= 1 10743
refl 2
law 10745
subst 10744 2 1 10248 10746
subst 10226 1 2 10747 9164
mp 10741 10742 10748
= 571 1
s 13
+ 6 17
= 1 10752
spec 11 1 2680
spec 10 5 10754
refl 10737
law 10756
subst 10753 10737 10751 10755 10757
= 571 163
refl 9
law 10760
subst 10759 8 13 2680 10761
subst 10750 10751 10737 10758 10762
subst 9403 9 10737 10763 10394
intro 10764
gen 10765
mp 10740 10749 10766
gen 10767
mp 16 10736 10768
intro 10769
+ 6 163
s 9388
= 10771 10772
imp 10 10773
all 10774
+ 163 0
= 10776 9159
ind 10
+ 6 0
= 10779 1
subst 9354 1 9158 10695 9377
add0 163
law 10782
subst 10780 163 9159 10781 10783
mp 10777 10778 10784
+ 146 6
= 10786 1
s 7
s 9404
= 10789 1
s 9
s 571
= 10792 163
refl 10791
law 10794
subst 10793 9 9388 10713 10795
= 10789 163
refl 10788
law 10798
subst 10797 7 9 2680 10799
subst 10790 10791 10772 10796 10800
addS 6 1
law 10802
subst 10787 10788 10772 10801 10803
intro 10804
gen 10805
mp 10775 10785 10806
gen 10807
mp 12 10770 10808
intro 10809
+ 0 163
= 10811 163
imp 3 10812
all 10813
+ 0 0
= 10815 0
ind 3
add0 0
law 10818
mp 10816 10817 10819
+ 0 6
= 10821 1
s 2
s 10743
= 10824 163
refl 10823
law 10826
subst 10825 2 1 2680 10827
addS 0 1
law 10829
subst 10822 10823 163 10828 10830
intro 10831
gen 10832
mp 10814 10820 10833
mp 4 10810 10834"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n5) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n5) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n5) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n8 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n7)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n16))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n11) → False)) → False) → ((((n11 * n12) + n15) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ n5) + n15) = n7) → False)) → False) → (n13 = 0)) → ((((∀ n15 : Nat, (((n7 + n15) = n5) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n7 + n15) = n5) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n5) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n5) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n5) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n7) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n7) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n7) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n13) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n7) * n1))) + n14)) → False)) → False) → False)) → False) → ((n9 = ((n12 * n13) * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n8 = n9))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n7)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n4))) → False)) → False) → (((∀ n16 : Nat, ((n3 = ((n16 * (Nat.succ ((Nat.succ n11) * n4))) + n14)) → False)) → False) → False)) → False) → ((((((((∀ n16 : Nat, ((((Nat.succ n5) + n16) = n11) → False)) → False) → (n15 = 0)) → ((((∀ n16 : Nat, (((n11 + n16) = n5) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((n11 + n16) = n5) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n5) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ n5) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n5) * n21))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n11) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n11) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n11) * n21))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n16) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n18 * n19) * n15) = n17) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n14 * n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n2) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n14) + n21) = (Nat.succ ((Nat.succ n2) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n2) * n20))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n11)) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n20))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n15 = 0) → (n16 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n15) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n15) → False)) → False) → ((((n15 * n16) + n19) = n14) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n5) + n19) = n11) → False)) → False) → (n17 = 0)) → ((((∀ n19 : Nat, (((n11 + n19) = n5) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n11 + n19) = n5) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n5) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n5) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n5) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n11) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n11) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n11) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n17) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n11) * n1))) + n18)) → False)) → False) → False)) → False) → ((n13 = ((n16 * n17) * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n7 = n8))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n5) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n5)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n5) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n5)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n5) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n5) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n8 = (n10 * n11)))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n7))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n16))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n11)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n11)) ∧ (((n11 * n12) + n15) = n10))))) ∧ ((((∃ n15 : Nat, (((Nat.succ n5) + n15) = n7)) → (n13 = 0)) ∧ ((∃ n15 : Nat, ((n7 + n15) = n5)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n7 + n15) = n5) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n5)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n5) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n5) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n7)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n7) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n7) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n13) = n16))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n7) * n1))) + n14)))) ∧ (n9 = ((n12 * n13) * n14)))))))))))) → (n8 = n9))))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n7)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n6)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n4)))) ∧ (∃ n16 : Nat, (n3 = ((n16 * (Nat.succ ((Nat.succ n11) * n4))) + n14)))) ∧ ((((∃ n16 : Nat, (((Nat.succ n5) + n16) = n11)) → (n15 = 0)) ∧ ((∃ n16 : Nat, ((n11 + n16) = n5)) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n11 + n16) = n5) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n5)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ n5) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n5) * n21))) + n17)))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n11)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n11) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n11) * n21))) + n18)))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n16)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)))))))) ∧ (((n18 * n19) * n15) = n17))))))))))) ∧ (n13 = (n14 * n15)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n6)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n2)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n14) + n21) = (Nat.succ ((Nat.succ n2) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n2) * n20))) + n14)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n11))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n20))) + n15)))))))) ∧ ((((n15 = 0) → (n16 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n15)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n15)) ∧ (((n15 * n16) + n19) = n14))))) ∧ ((((∃ n19 : Nat, (((Nat.succ n5) + n19) = n11)) → (n17 = 0)) ∧ ((∃ n19 : Nat, ((n11 + n19) = n5)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n11 + n19) = n5) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n5)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n5) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n5) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n11)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n11) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n11) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n17) = n20))))))))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n11) * n1))) + n18)))) ∧ (n13 = ((n16 * n17) * n18)))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) → (n7 = n8))))))))))))) :=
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
