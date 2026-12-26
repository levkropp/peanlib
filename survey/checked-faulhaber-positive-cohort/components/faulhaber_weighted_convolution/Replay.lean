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
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
v n7
= 11 12
imp 13 6
all 14
imp 15 6
z
s 17
s 18
+ 19 2
v n1
* 18 21
s 22
= 20 23
imp 24 6
all 25
imp 26 6
v n2
* 2 23
+ 29 18
= 28 30
imp 31 6
all 32
imp 33 6
imp 34 6
imp 27 35
imp 36 6
s 28
+ 38 2
v n16
= 39 40
imp 41 6
all 42
imp 43 6
s 21
+ 45 2
v n3
* 38 47
s 48
= 46 49
imp 50 6
all 51
imp 52 6
v n4
* 2 49
+ 55 21
= 54 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 53 61
imp 62 6
* 38 21
s 64
+ 65 2
s 38
* 67 47
s 68
= 66 69
imp 70 6
all 71
imp 72 6
* 2 69
+ 74 64
= 54 75
imp 76 6
all 77
imp 78 6
imp 79 6
imp 73 80
imp 81 6
imp 63 82
imp 44 83
all 84
all 85
s 12
+ 87 2
v n14
s 89
* 90 21
s 91
= 88 92
imp 93 6
all 94
imp 95 6
* 2 92
+ 97 12
= 28 98
imp 99 6
all 100
imp 101 6
imp 102 6
imp 96 103
imp 104 6
imp 105 6
imp 86 106
imp 107 6
imp 108 6
imp 37 109
imp 110 6
imp 111 6
all 112
imp 113 6
imp 114 6
all 115
imp 116 6
= 39 90
imp 118 6
all 119
imp 120 6
imp 121 83
all 122
all 123
v n12
s 125
s 126
* 127 21
s 128
= 11 129
imp 130 6
all 131
imp 132 6
* 2 129
+ 134 4
= 28 135
imp 136 6
all 137
imp 138 6
imp 139 6
imp 133 140
imp 141 6
imp 142 6
imp 124 143
imp 144 6
imp 145 6
imp 37 146
imp 147 6
imp 148 6
all 149
imp 150 6
imp 151 6
all 152
imp 153 6
= 47 17
= 28 17
imp 155 156
+ 18 2
= 158 54
imp 159 6
all 160
imp 161 6
= 46 0
imp 163 6
all 164
imp 165 6
* 54 47
+ 167 2
= 168 0
imp 169 6
imp 166 170
imp 171 6
imp 172 6
all 173
imp 174 6
imp 162 175
imp 176 6
imp 157 177
imp 178 6
v n11
s 180
s 181
+ 182 2
v n10
= 183 184
imp 185 6
all 186
imp 187 6
= 21 17
imp 188 189
+ 184 2
= 191 181
imp 192 6
all 193
imp 194 6
v n13
+ 196 47
= 197 90
v n19
s 199
= 39 200
imp 201 6
all 202
imp 203 6
imp 204 83
all 205
all 206
v n17
s 208
s 209
* 210 21
s 211
= 3 212
imp 213 6
all 214
imp 215 6
* 2 212
+ 217 0
= 28 218
imp 219 6
all 220
imp 221 6
imp 222 6
imp 216 223
imp 224 6
imp 225 6
imp 207 226
imp 227 6
imp 228 6
imp 37 229
imp 230 6
imp 231 6
all 232
imp 233 6
imp 234 6
all 235
imp 236 6
v n18
= 39 238
imp 239 6
all 240
imp 241 6
imp 242 83
all 243
all 244
s 54
+ 246 2
s 40
* 248 21
s 249
= 247 250
imp 251 6
all 252
imp 253 6
* 2 250
+ 255 54
= 28 256
imp 257 6
all 258
imp 259 6
imp 260 6
imp 254 261
imp 262 6
imp 263 6
imp 245 264
imp 265 6
imp 266 6
imp 37 267
imp 268 6
imp 269 6
all 270
imp 271 6
imp 272 6
all 273
imp 274 6
v n8
= 39 276
imp 277 6
all 278
imp 279 6
imp 280 83
all 281
all 282
s 47
+ 284 2
* 10 21
s 286
= 285 287
imp 288 6
all 289
imp 290 6
* 2 287
+ 292 47
= 28 293
imp 294 6
all 295
imp 296 6
imp 297 6
imp 291 298
imp 299 6
imp 300 6
imp 283 301
imp 302 6
imp 303 6
imp 37 304
imp 305 6
imp 306 6
all 307
imp 308 6
imp 309 6
all 310
imp 311 6
* 21 2
* 313 0
= 314 28
imp 315 6
imp 312 316
imp 317 6
imp 318 6
imp 275 319
imp 320 6
imp 321 6
imp 237 322
imp 323 6
imp 324 6
imp 198 325
imp 326 6
imp 327 6
all 328
imp 329 6
imp 330 6
all 331
imp 332 6
imp 333 6
all 334
imp 335 6
imp 336 6
all 337
imp 338 6
imp 195 339
imp 340 6
imp 190 341
imp 342 6
s 184
* 344 196
s 345
= 46 346
imp 347 6
all 348
imp 349 6
* 2 346
+ 351 21
= 89 352
imp 353 6
all 354
imp 355 6
imp 356 6
imp 350 357
imp 358 6
* 28 21
* 360 2
= 276 361
imp 362 6
imp 359 363
imp 364 6
imp 365 6
imp 343 366
imp 367 6
imp 368 6
imp 179 369
imp 370 6
imp 371 6
imp 154 372
imp 373 6
imp 374 6
imp 117 375
imp 376 6
imp 377 6
all 378
imp 379 6
imp 380 6
all 381
imp 382 6
imp 383 6
all 384
imp 385 6
imp 386 6
all 387
imp 388 6
imp 389 6
all 390
imp 391 6
* 87 184
s 393
= 39 394
imp 395 6
all 396
imp 397 6
* 2 394
+ 399 28
= 180 400
imp 401 6
all 402
imp 403 6
imp 404 6
imp 398 405
imp 406 6
= 11 92
imp 408 6
all 409
imp 410 6
+ 97 4
= 28 412
imp 413 6
all 414
imp 415 6
imp 416 6
imp 411 417
imp 418 6
imp 419 6
imp 86 420
imp 421 6
imp 422 6
imp 37 423
imp 424 6
imp 425 6
all 426
imp 427 6
imp 428 6
all 429
imp 430 6
v n15
s 432
= 39 433
imp 434 6
all 435
imp 436 6
imp 437 83
all 438
all 439
s 196
s 441
* 442 21
s 443
= 3 444
imp 445 6
all 446
imp 447 6
* 2 444
+ 449 0
= 28 450
imp 451 6
all 452
imp 453 6
imp 454 6
imp 448 455
imp 456 6
imp 457 6
imp 440 458
imp 459 6
imp 460 6
imp 37 461
imp 462 6
imp 463 6
all 464
imp 465 6
imp 466 6
all 467
imp 468 6
imp 156 189
= 158 47
imp 471 6
all 472
imp 473 6
= 46 54
imp 475 6
all 476
imp 477 6
* 47 28
+ 479 2
= 480 54
imp 481 6
imp 478 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 474 487
imp 488 6
imp 470 489
imp 490 6
+ 127 2
= 492 180
imp 493 6
all 494
imp 495 6
= 2 17
imp 496 497
+ 180 2
= 499 126
imp 500 6
all 501
imp 502 6
+ 89 47
= 504 433
v n20
s 506
= 39 507
imp 508 6
all 509
imp 510 6
imp 511 83
all 512
all 513
s 238
s 515
* 516 21
s 517
= 3 518
imp 519 6
all 520
imp 521 6
* 2 518
+ 523 0
= 28 524
imp 525 6
all 526
imp 527 6
imp 528 6
imp 522 529
imp 530 6
imp 531 6
imp 514 532
imp 533 6
imp 534 6
imp 37 535
imp 536 6
imp 537 6
all 538
imp 539 6
imp 540 6
all 541
imp 542 6
= 39 199
imp 544 6
all 545
imp 546 6
imp 547 83
all 548
all 549
* 209 21
s 551
= 247 552
imp 553 6
all 554
imp 555 6
* 2 552
+ 557 54
= 28 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 556 563
imp 564 6
imp 565 6
imp 550 566
imp 567 6
imp 568 6
imp 37 569
imp 570 6
imp 571 6
all 572
imp 573 6
imp 574 6
all 575
imp 576 6
* 313 54
= 578 28
imp 579 6
imp 312 580
imp 581 6
imp 582 6
imp 577 583
imp 584 6
imp 585 6
imp 543 586
imp 587 6
imp 588 6
imp 505 589
imp 590 6
imp 591 6
all 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 600 6
all 601
imp 602 6
imp 503 603
imp 604 6
imp 498 605
imp 606 6
= 54 313
imp 608 6
imp 607 609
imp 610 6
imp 611 6
imp 491 612
imp 613 6
imp 614 6
imp 469 615
imp 616 6
imp 617 6
imp 431 618
imp 619 6
imp 620 6
all 621
imp 622 6
imp 623 6
all 624
imp 625 6
imp 626 6
all 627
imp 628 6
imp 629 6
all 630
imp 631 6
* 2 21
= 54 633
imp 634 6
imp 632 635
imp 636 6
imp 637 6
imp 407 638
imp 639 6
imp 640 6
all 641
imp 642 6
imp 643 6
all 644
imp 645 6
= 39 180
imp 647 6
all 648
imp 649 6
imp 650 83
all 651
all 652
v n9
s 654
* 655 21
s 656
= 247 657
imp 658 6
all 659
imp 660 6
* 2 657
+ 662 54
= 28 663
imp 664 6
all 665
imp 666 6
imp 667 6
imp 661 668
imp 669 6
imp 670 6
imp 653 671
imp 672 6
imp 673 6
imp 37 674
imp 675 6
imp 676 6
all 677
imp 678 6
imp 679 6
all 680
imp 681 6
= 39 184
imp 683 6
all 684
imp 685 6
imp 686 83
all 687
all 688
s 276
* 690 21
s 691
= 285 692
imp 693 6
all 694
imp 695 6
* 2 692
+ 697 47
= 28 698
imp 699 6
all 700
imp 701 6
imp 702 6
imp 696 703
imp 704 6
imp 705 6
imp 689 706
imp 707 6
imp 708 6
imp 37 709
imp 710 6
imp 711 6
all 712
imp 713 6
imp 714 6
all 715
imp 716 6
* 47 2
* 21 28
= 718 719
imp 717 720
imp 682 721
imp 646 722
imp 392 723
imp 16 724
imp 9 725
all 726
all 727
all 728
all 729
all 730
all 731
all 732
all 733
all 734
= 39 432
imp 736 6
all 737
imp 738 6
imp 739 83
all 740
all 741
* 441 21
s 743
= 88 744
imp 745 6
all 746
imp 747 6
* 2 744
+ 749 12
= 28 750
imp 751 6
all 752
imp 753 6
imp 754 6
imp 748 755
imp 756 6
imp 757 6
imp 742 758
imp 759 6
imp 760 6
imp 37 761
imp 762 6
imp 763 6
all 764
imp 765 6
imp 766 6
all 767
imp 768 6
s 344
+ 770 2
= 771 184
imp 772 6
all 773
imp 774 6
imp 775 189
= 191 344
imp 777 6
all 778
imp 779 6
= 197 441
= 39 515
imp 782 6
all 783
imp 784 6
imp 785 83
all 786
all 787
s 248
* 789 21
s 790
= 3 791
imp 792 6
all 793
imp 794 6
* 2 791
+ 796 0
= 28 797
imp 798 6
all 799
imp 800 6
imp 801 6
imp 795 802
imp 803 6
imp 804 6
imp 788 805
imp 806 6
imp 807 6
imp 37 808
imp 809 6
imp 810 6
all 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 322
imp 817 6
imp 818 6
imp 781 819
imp 820 6
imp 821 6
all 822
imp 823 6
imp 824 6
all 825
imp 826 6
imp 827 6
all 828
imp 829 6
imp 830 6
all 831
imp 832 6
imp 780 833
imp 834 6
imp 776 835
imp 836 6
* 344 125
s 838
= 46 839
imp 840 6
all 841
imp 842 6
* 2 839
+ 844 21
= 196 845
imp 846 6
all 847
imp 848 6
imp 849 6
imp 843 850
imp 851 6
imp 852 363
imp 853 6
imp 854 6
imp 837 855
imp 856 6
imp 857 6
imp 179 858
imp 859 6
imp 860 6
imp 154 861
imp 862 6
imp 863 6
imp 769 864
imp 865 6
imp 866 6
all 867
imp 868 6
imp 869 6
all 870
imp 871 6
imp 872 6
all 873
imp 874 6
imp 875 6
all 876
imp 877 6
imp 878 6
all 879
imp 880 6
* 1 12
s 882
= 46 883
imp 884 6
all 885
imp 886 6
* 2 883
+ 888 21
= 276 889
imp 890 6
all 891
imp 892 6
imp 893 6
imp 887 894
imp 895 6
= 3 692
imp 897 6
all 898
imp 899 6
+ 697 0
= 28 901
imp 902 6
all 903
imp 904 6
imp 905 6
imp 900 906
imp 907 6
imp 908 6
imp 689 909
imp 910 6
imp 911 6
imp 37 912
imp 913 6
imp 914 6
all 915
imp 916 6
imp 917 6
all 918
imp 919 6
= 39 654
imp 921 6
all 922
imp 923 6
imp 924 83
all 925
all 926
* 87 21
s 928
= 247 929
imp 930 6
all 931
imp 932 6
* 2 929
+ 934 54
= 28 935
imp 936 6
all 937
imp 938 6
imp 939 6
imp 933 940
imp 941 6
imp 942 6
imp 927 943
imp 944 6
imp 945 6
imp 37 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
* 47 21
* 28 2
= 955 956
imp 954 957
imp 920 958
imp 896 959
imp 881 960
imp 9 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
all 969
= 285 54
imp 971 6
all 972
imp 973 6
= 39 208
imp 975 6
all 976
imp 977 6
imp 978 83
all 979
all 980
* 433 21
s 982
= 88 983
imp 984 6
all 985
imp 986 6
* 2 983
+ 988 12
= 28 989
imp 990 6
all 991
imp 992 6
imp 993 6
imp 987 994
imp 995 6
imp 996 6
imp 981 997
imp 998 6
imp 999 6
imp 37 1000
imp 1001 6
imp 1002 6
all 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
= 39 126
imp 1009 6
all 1010
imp 1011 6
imp 1012 83
all 1013
all 1014
* 770 21
s 1016
= 11 1017
imp 1018 6
all 1019
imp 1020 6
* 2 1017
+ 1022 4
= 28 1023
imp 1024 6
all 1025
imp 1026 6
imp 1027 6
imp 1021 1028
imp 1029 6
imp 1030 6
imp 1015 1031
imp 1032 6
imp 1033 6
imp 37 1034
imp 1035 6
imp 1036 6
all 1037
imp 1038 6
imp 1039 6
all 1040
imp 1041 6
= 492 276
imp 1043 6
all 1044
imp 1045 6
imp 1046 189
+ 276 2
= 1048 126
imp 1049 6
all 1050
imp 1051 6
+ 180 47
= 1053 433
= 247 92
imp 1055 6
all 1056
imp 1057 6
+ 97 54
= 28 1059
imp 1060 6
all 1061
imp 1062 6
imp 1063 6
imp 1058 1064
imp 1065 6
imp 1066 6
imp 86 1067
imp 1068 6
imp 1069 6
imp 37 1070
imp 1071 6
imp 1072 6
all 1073
imp 1074 6
imp 1075 6
all 1076
imp 1077 6
imp 1078 319
imp 1079 6
imp 1080 6
imp 543 1081
imp 1082 6
imp 1083 6
imp 1054 1084
imp 1085 6
imp 1086 6
all 1087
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
imp 1052 1098
imp 1099 6
imp 1047 1100
imp 1101 6
* 690 89
s 1103
= 46 1104
imp 1105 6
all 1106
imp 1107 6
* 2 1104
+ 1109 21
= 432 1110
imp 1111 6
all 1112
imp 1113 6
imp 1114 6
imp 1108 1115
imp 1116 6
= 4 361
imp 1118 6
imp 1117 1119
imp 1120 6
imp 1121 6
imp 1102 1122
imp 1123 6
imp 1124 6
imp 179 1125
imp 1126 6
imp 1127 6
imp 1042 1128
imp 1129 6
imp 1130 6
imp 1008 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 6
all 1137
imp 1138 6
imp 1139 6
all 1140
imp 1141 6
imp 1142 6
all 1143
imp 1144 6
imp 1145 6
all 1146
imp 1147 6
* 1 180
s 1149
= 39 1150
imp 1151 6
all 1152
imp 1153 6
* 2 1150
+ 1155 28
= 125 1156
imp 1157 6
all 1158
imp 1159 6
imp 1160 6
imp 1154 1161
imp 1162 6
= 11 983
imp 1164 6
all 1165
imp 1166 6
+ 988 4
= 28 1168
imp 1169 6
all 1170
imp 1171 6
imp 1172 6
imp 1167 1173
imp 1174 6
imp 1175 6
imp 981 1176
imp 1177 6
imp 1178 6
imp 37 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
imp 1184 6
all 1185
imp 1186 6
= 39 441
imp 1188 6
all 1189
imp 1190 6
imp 1191 83
all 1192
all 1193
* 182 21
s 1195
= 3 1196
imp 1197 6
all 1198
imp 1199 6
* 2 1196
+ 1201 0
= 28 1202
imp 1203 6
all 1204
imp 1205 6
imp 1206 6
imp 1200 1207
imp 1208 6
imp 1209 6
imp 1194 1210
imp 1211 6
imp 1212 6
imp 37 1213
imp 1214 6
imp 1215 6
all 1216
imp 1217 6
imp 1218 6
all 1219
imp 1220 6
+ 442 2
= 1222 654
imp 1223 6
all 1224
imp 1225 6
imp 1226 497
+ 654 2
= 1228 441
imp 1229 6
all 1230
imp 1231 6
+ 125 47
= 1233 248
v n21
s 1235
= 39 1236
imp 1237 6
all 1238
imp 1239 6
imp 1240 83
all 1241
all 1242
s 200
* 1244 21
s 1245
= 3 1246
imp 1247 6
all 1248
imp 1249 6
* 2 1246
+ 1251 0
= 28 1252
imp 1253 6
all 1254
imp 1255 6
imp 1256 6
imp 1250 1257
imp 1258 6
imp 1259 6
imp 1243 1260
imp 1261 6
imp 1262 6
imp 37 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1268 6
all 1269
imp 1270 6
= 247 983
imp 1272 6
all 1273
imp 1274 6
+ 988 54
= 28 1276
imp 1277 6
all 1278
imp 1279 6
imp 1280 6
imp 1275 1281
imp 1282 6
imp 1283 6
imp 981 1284
imp 1285 6
imp 1286 6
imp 37 1287
imp 1288 6
imp 1289 6
all 1290
imp 1291 6
imp 1292 6
all 1293
imp 1294 6
imp 1295 583
imp 1296 6
imp 1297 6
imp 1271 1298
imp 1299 6
imp 1300 6
imp 1234 1301
imp 1302 6
imp 1303 6
all 1304
imp 1305 6
imp 1306 6
all 1307
imp 1308 6
imp 1309 6
all 1310
imp 1311 6
imp 1312 6
all 1313
imp 1314 6
imp 1232 1315
imp 1316 6
imp 1227 1317
imp 1318 6
imp 1319 609
imp 1320 6
imp 1321 6
imp 491 1322
imp 1323 6
imp 1324 6
imp 1221 1325
imp 1326 6
imp 1327 6
imp 1187 1328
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
= 28 633
imp 1343 6
imp 1342 1344
imp 1345 6
imp 1346 6
imp 1163 1347
imp 1348 6
imp 1349 6
all 1350
imp 1351 6
imp 1352 6
all 1353
imp 1354 6
* 21 54
* 0 2
= 1356 1357
imp 1355 1358
imp 1148 1359
imp 974 1360
all 1361
all 1362
all 1363
= 158 23
imp 1365 6
all 1366
imp 1367 6
+ 29 17
= 28 1369
imp 1370 6
all 1371
imp 1372 6
imp 1373 6
imp 1368 1374
imp 1375 6
* 1 21
s 1377
= 247 1378
imp 1379 6
all 1380
imp 1381 6
* 2 1378
+ 1383 54
= 28 1384
imp 1385 6
all 1386
imp 1387 6
imp 1388 6
imp 1382 1389
imp 1390 6
= 46 4
imp 1392 6
all 1393
imp 1394 6
* 284 54
s 1396
= 39 1397
imp 1398 6
all 1399
imp 1400 6
* 2 1397
+ 1402 28
= 0 1403
imp 1404 6
all 1405
imp 1406 6
imp 1407 6
imp 1401 1408
imp 1409 6
= 39 1235
imp 1411 6
all 1412
imp 1413 6
imp 1414 83
all 1415
all 1416
* 200 21
s 1418
= 88 1419
imp 1420 6
all 1421
imp 1422 6
* 2 1419
+ 1424 12
= 28 1425
imp 1426 6
all 1427
imp 1428 6
imp 1429 6
imp 1423 1430
imp 1431 6
imp 1432 6
imp 1417 1433
imp 1434 6
imp 1435 6
imp 37 1436
imp 1437 6
imp 1438 6
all 1439
imp 1440 6
imp 1441 6
all 1442
imp 1443 6
+ 789 2
= 1445 276
imp 1446 6
all 1447
imp 1448 6
imp 1449 189
= 1048 248
imp 1451 6
all 1452
imp 1453 6
= 1053 200
v n24
s 1456
= 39 1457
imp 1458 6
all 1459
imp 1460 6
imp 1461 83
all 1462
all 1463
v n22
s 1465
s 1466
* 1467 21
s 1468
= 3 1469
imp 1470 6
all 1471
imp 1472 6
* 2 1469
+ 1474 0
= 28 1475
imp 1476 6
all 1477
imp 1478 6
imp 1479 6
imp 1473 1480
imp 1481 6
imp 1482 6
imp 1464 1483
imp 1484 6
imp 1485 6
imp 37 1486
imp 1487 6
imp 1488 6
all 1489
imp 1490 6
imp 1491 6
all 1492
imp 1493 6
imp 1494 1081
imp 1495 6
imp 1496 6
imp 1455 1497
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
imp 1454 1511
imp 1512 6
imp 1450 1513
imp 1514 6
* 690 238
s 1516
= 46 1517
imp 1518 6
all 1519
imp 1520 6
* 2 1517
+ 1522 21
= 199 1523
imp 1524 6
all 1525
imp 1526 6
imp 1527 6
imp 1521 1528
imp 1529 6
= 0 361
imp 1531 6
imp 1530 1532
imp 1533 6
imp 1534 6
imp 1515 1535
imp 1536 6
imp 1537 6
imp 179 1538
imp 1539 6
imp 1540 6
imp 1042 1541
imp 1542 6
imp 1543 6
imp 1444 1544
imp 1545 6
imp 1546 6
all 1547
imp 1548 6
imp 1549 6
all 1550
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
+ 28 21
s 1562
+ 1563 2
s 284
* 1565 54
s 1566
= 1564 1567
imp 1568 6
all 1569
imp 1570 6
* 2 1567
+ 1572 1562
= 0 1573
imp 1574 6
all 1575
imp 1576 6
imp 1577 6
imp 1571 1578
imp 1579 6
imp 1580 6
imp 1561 1581
imp 1582 6
imp 1583 6
imp 1410 1584
imp 1585 6
imp 1586 6
all 1587
imp 1588 6
imp 1589 6
all 1590
imp 1591 6
imp 1395 1592
all 1593
imp 1594 6
imp 1391 1595
imp 1596 6
imp 1597 6
imp 1376 1598
imp 1599 6
imp 1600 6
all 1601
imp 1602 6
imp 1603 6
all 1604
imp 1605 6
= 285 1378
imp 1607 6
all 1608
imp 1609 6
+ 1383 47
= 28 1611
imp 1612 6
all 1613
imp 1614 6
imp 1615 6
imp 1610 1616
imp 1617 6
* 1 432
s 1619
= 39 1620
imp 1621 6
all 1622
imp 1623 6
* 2 1620
+ 1625 28
= 40 1626
imp 1627 6
all 1628
imp 1629 6
imp 1630 6
imp 1624 1631
imp 1632 6
= 11 1419
imp 1634 6
all 1635
imp 1636 6
+ 1424 4
= 28 1638
imp 1639 6
all 1640
imp 1641 6
imp 1642 6
imp 1637 1643
imp 1644 6
imp 1645 6
imp 1417 1646
imp 1647 6
imp 1648 6
imp 37 1649
imp 1650 6
imp 1651 6
all 1652
imp 1653 6
imp 1654 6
all 1655
imp 1656 6
+ 210 2
= 1658 654
imp 1659 6
all 1660
imp 1661 6
imp 1662 497
= 1228 209
imp 1664 6
all 1665
imp 1666 6
= 1233 507
v n25
s 1669
= 39 1670
imp 1671 6
all 1672
imp 1673 6
imp 1674 83
all 1675
all 1676
v n23
s 1678
s 1679
* 1680 21
s 1681
= 3 1682
imp 1683 6
all 1684
imp 1685 6
* 2 1682
+ 1687 0
= 28 1688
imp 1689 6
all 1690
imp 1691 6
imp 1692 6
imp 1686 1693
imp 1694 6
imp 1695 6
imp 1677 1696
imp 1697 6
imp 1698 6
imp 37 1699
imp 1700 6
imp 1701 6
all 1702
imp 1703 6
imp 1704 6
all 1705
imp 1706 6
imp 1707 1298
imp 1708 6
imp 1709 6
imp 1668 1710
imp 1711 6
imp 1712 6
all 1713
imp 1714 6
imp 1715 6
all 1716
imp 1717 6
imp 1718 6
all 1719
imp 1720 6
imp 1721 6
all 1722
imp 1723 6
imp 1667 1724
imp 1725 6
imp 1663 1726
imp 1727 6
imp 1728 609
imp 1729 6
imp 1730 6
imp 491 1731
imp 1732 6
imp 1733 6
imp 1221 1734
imp 1735 6
imp 1736 6
imp 1657 1737
imp 1738 6
imp 1739 6
all 1740
imp 1741 6
imp 1742 6
all 1743
imp 1744 6
imp 1745 6
all 1746
imp 1747 6
imp 1748 6
all 1749
imp 1750 6
imp 1751 1344
imp 1752 6
imp 1753 6
imp 1633 1754
imp 1755 6
imp 1756 6
all 1757
imp 1758 6
imp 1759 6
all 1760
imp 1761 6
imp 1762 1581
imp 1763 6
imp 1764 6
imp 1410 1765
imp 1766 6
imp 1767 6
all 1768
imp 1769 6
imp 1770 6
all 1771
imp 1772 6
imp 1395 1773
all 1774
imp 1775 6
imp 1618 1776
imp 1777 6
imp 1778 6
imp 1376 1779
imp 1780 6
imp 1781 6
all 1782
imp 1783 6
imp 1784 6
all 1785
imp 1786 6
* 21 47
* 54 2
= 1788 1789
imp 1787 1790
imp 1606 1791
all 1792
all 1793
imp 1364 1794
all 1795
all 1796
all 1797
all 1798
all 1799
all 1800
all 1801
= 285 655
imp 1803 6
all 1804
imp 1805 6
* 284 196
s 1807
= 39 1808
imp 1809 6
all 1810
imp 1811 6
* 2 1808
+ 1813 28
= 89 1814
imp 1815 6
all 1816
imp 1817 6
imp 1818 6
imp 1812 1819
imp 1820 6
* 284 180
s 1822
= 46 1823
imp 1824 6
all 1825
imp 1826 6
* 2 1823
+ 1828 21
= 125 1829
imp 1830 6
all 1831
imp 1832 6
imp 1833 6
imp 1827 1834
imp 1835 6
= 313 17
= 39 344
imp 1838 6
all 1839
imp 1840 6
imp 1841 83
all 1842
all 1843
s 690
* 1845 21
s 1846
= 3 1847
imp 1848 6
all 1849
imp 1850 6
* 2 1847
+ 1852 0
= 28 1853
imp 1854 6
all 1855
imp 1856 6
imp 1857 6
imp 1851 1858
imp 1859 6
imp 1860 6
imp 1844 1861
imp 1862 6
imp 1863 6
imp 37 1864
imp 1865 6
imp 1866 6
all 1867
imp 1868 6
imp 1869 6
all 1870
imp 1871 6
= 247 692
imp 1873 6
all 1874
imp 1875 6
+ 697 54
= 28 1877
imp 1878 6
all 1879
imp 1880 6
imp 1881 6
imp 1876 1882
imp 1883 6
= 46 654
imp 1885 6
all 1886
imp 1887 6
* 1 1678
s 1889
= 39 1890
imp 1891 6
all 1892
imp 1893 6
* 2 1890
+ 1895 28
= 1456 1896
imp 1897 6
all 1898
imp 1899 6
imp 1900 6
imp 1894 1901
imp 1902 6
imp 1903 1754
imp 1904 6
imp 1905 6
all 1906
imp 1907 6
imp 1908 6
all 1909
imp 1910 6
imp 1911 1581
imp 1912 6
imp 1913 6
imp 1410 1914
imp 1915 6
imp 1916 6
all 1917
imp 1918 6
imp 1919 6
all 1920
imp 1921 6
imp 1888 1922
all 1923
imp 1924 6
imp 1884 1925
imp 1926 6
imp 1927 6
imp 1376 1928
imp 1929 6
imp 1930 6
all 1931
imp 1932 6
imp 1933 6
all 1934
imp 1935 6
* 1 1235
s 1937
= 39 1938
imp 1939 6
all 1940
imp 1941 6
* 2 1938
+ 1943 28
= 1465 1944
imp 1945 6
all 1946
imp 1947 6
imp 1948 6
imp 1942 1949
imp 1950 6
imp 1951 1754
imp 1952 6
imp 1953 6
all 1954
imp 1955 6
imp 1956 6
all 1957
imp 1958 6
imp 1959 1581
imp 1960 6
imp 1961 6
imp 1410 1962
imp 1963 6
imp 1964 6
all 1965
imp 1966 6
imp 1967 6
all 1968
imp 1969 6
imp 1888 1970
all 1971
imp 1972 6
imp 705 1973
imp 1974 6
imp 1975 6
imp 1376 1976
imp 1977 6
imp 1978 6
all 1979
imp 1980 6
imp 1981 6
all 1982
imp 1983 6
+ 54 21
+ 28 2
+ 47 1986
= 1985 1987
imp 1988 6
imp 1984 1989
imp 1990 6
imp 1991 6
imp 1936 1992
imp 1993 6
imp 1994 6
imp 1872 1995
imp 1996 6
imp 1997 6
all 1998
imp 1999 6
imp 2000 6
all 2001
imp 2002 6
imp 2003 6
all 2004
imp 2005 6
imp 2006 6
imp 1837 2007
imp 2008 6
imp 1836 2009
imp 1821 2010
imp 1806 2011
all 2012
all 2013
all 2014
* 10 184
s 2016
= 3 2017
imp 2018 6
all 2019
imp 2020 6
* 2 2017
+ 2022 0
= 180 2023
imp 2024 6
all 2025
imp 2026 6
imp 2027 6
imp 2021 2028
imp 2029 6
* 10 276
s 2031
= 247 2032
imp 2033 6
all 2034
imp 2035 6
* 2 2032
+ 2037 54
= 654 2038
imp 2039 6
all 2040
imp 2041 6
imp 2042 6
imp 2036 2043
imp 2044 6
= 3 657
imp 2046 6
all 2047
imp 2048 6
+ 662 0
= 28 2050
imp 2051 6
all 2052
imp 2053 6
imp 2054 6
imp 2049 2055
imp 2056 6
imp 2057 6
imp 653 2058
imp 2059 6
imp 2060 6
imp 37 2061
imp 2062 6
imp 2063 6
all 2064
imp 2065 6
imp 2066 6
all 2067
imp 2068 6
= 247 1847
imp 2070 6
all 2071
imp 2072 6
+ 1852 54
= 28 2074
imp 2075 6
all 2076
imp 2077 6
imp 2078 6
imp 2073 2079
imp 2080 6
= 46 655
imp 2082 6
all 2083
imp 2084 6
* 690 506
s 2086
= 46 2087
imp 2088 6
all 2089
imp 2090 6
* 2 2087
+ 2092 21
= 1235 2093
imp 2094 6
all 2095
imp 2096 6
imp 2097 6
imp 2091 2098
imp 2099 6
imp 2100 1532
imp 2101 6
imp 2102 6
imp 1515 2103
imp 2104 6
imp 2105 6
imp 179 2106
imp 2107 6
imp 2108 6
imp 1042 2109
imp 2110 6
imp 2111 6
imp 1444 2112
imp 2113 6
imp 2114 6
all 2115
imp 2116 6
imp 2117 6
all 2118
imp 2119 6
imp 2120 6
all 2121
imp 2122 6
imp 2123 6
all 2124
imp 2125 6
imp 2126 6
all 2127
imp 2128 6
imp 2129 1581
imp 2130 6
imp 2131 6
imp 1410 2132
imp 2133 6
imp 2134 6
all 2135
imp 2136 6
imp 2137 6
all 2138
imp 2139 6
imp 2085 2140
all 2141
imp 2142 6
imp 2081 2143
imp 2144 6
imp 2145 6
imp 1376 2146
imp 2147 6
imp 2148 6
all 2149
imp 2150 6
imp 2151 6
all 2152
imp 2153 6
= 285 1847
imp 2155 6
all 2156
imp 2157 6
+ 1852 47
= 28 2159
imp 2160 6
all 2161
imp 2162 6
imp 2163 6
imp 2158 2164
imp 2165 6
imp 2085 1592
all 2167
imp 2168 6
imp 2166 2169
imp 2170 6
imp 2171 6
imp 1376 2172
imp 2173 6
imp 2174 6
all 2175
imp 2176 6
imp 2177 6
all 2178
imp 2179 6
* 1 28
+ 2 2181
= 21 2182
imp 2180 2183
imp 2154 2184
imp 2069 2185
imp 2045 2186
imp 2030 2187
imp 2015 2188
imp 16 2189
all 2190
all 2191
all 2192
all 2193
all 2194
all 2195
all 2196
all 2197
all 2198
all 2199
all 2200
imp 1802 2201
imp 970 2202
imp 735 2203"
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 302 234
imp 890 89
all 891
imp 892 89
+ 239 0
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 893 899
imp 900 89
= 736 857
imp 902 89
all 903
imp 904 89
+ 862 112
= 17 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 905 911
imp 912 89
= 7 634
imp 914 89
all 915
imp 916 89
v n18
= 169 918
imp 919 89
all 920
imp 921 89
imp 922 286
all 923
all 924
s 590
+ 926 1
v n16
s 928
* 929 5
s 930
= 927 931
imp 932 89
all 933
imp 934 89
* 1 931
+ 936 590
= 17 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 935 942
imp 943 89
imp 944 89
imp 925 945
imp 946 89
imp 947 89
imp 247 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
v n12
s 957
= 169 958
imp 959 89
all 960
imp 961 89
imp 962 286
all 963
all 964
+ 844 1
v n10
s 967
s 968
* 969 5
s 970
= 966 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 583
= 17 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 984 89
imp 965 985
imp 986 89
imp 987 89
imp 247 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
= 112 0
= 17 0
imp 997 998
= 7 435
imp 1000 89
all 1001
imp 1002 89
* 127 112
+ 1004 1
= 1005 435
imp 1006 89
imp 1003 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 430 1012
imp 1013 89
imp 999 1014
imp 1015 89
v n13
s 1017
+ 1018 1
= 1019 761
imp 1020 89
all 1021
imp 1022 89
= 5 0
imp 1023 1024
+ 761 1
= 1026 1017
imp 1027 89
all 1028
imp 1029 89
v n11
+ 1031 112
= 1032 928
v n21
= 169 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 286
all 1039
all 1040
+ 634 1
v n19
s 1043
* 1044 5
s 1045
= 1042 1046
imp 1047 89
all 1048
imp 1049 89
* 1 1046
+ 1051 435
= 17 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
imp 1059 89
imp 1041 1060
imp 1061 89
imp 1062 89
imp 247 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
= 169 928
imp 1072 89
all 1073
imp 1074 89
imp 1075 286
all 1076
all 1077
v n14
s 1079
* 1080 5
s 1081
= 633 1082
imp 1083 89
all 1084
imp 1085 89
* 1 1082
+ 1087 127
= 17 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1086 1093
imp 1094 89
imp 1095 89
imp 1078 1096
imp 1097 89
imp 1098 89
imp 247 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
= 169 761
imp 1108 89
all 1109
imp 1110 89
imp 1111 286
all 1112
all 1113
* 844 5
s 1115
= 736 1116
imp 1117 89
all 1118
imp 1119 89
* 1 1116
+ 1121 112
= 17 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 1120 1127
imp 1128 89
imp 1129 89
imp 1114 1130
imp 1131 89
imp 1132 89
imp 247 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
* 59 435
= 1142 17
imp 1143 89
imp 1141 1144
imp 1145 89
imp 1146 89
imp 1107 1147
imp 1148 89
imp 1149 89
imp 1071 1150
imp 1151 89
imp 1152 89
imp 1033 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1030 1167
imp 1168 89
imp 1025 1169
imp 1170 89
s 761
v n15
* 1172 1173
s 1174
= 7 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 5
= 928 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
= 435 82
imp 1189 89
imp 1188 1190
imp 1191 89
imp 1192 89
imp 1171 1193
imp 1194 89
imp 1195 89
imp 1016 1196
imp 1197 89
imp 1198 89
imp 996 1199
imp 1200 89
imp 1201 89
imp 956 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
s 18
+ 1220 1
s 369
* 1222 127
s 1223
= 1221 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 18
= 435 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1219 1238
imp 1239 89
imp 1240 89
imp 540 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 917 1249
all 1250
imp 1251 89
imp 913 1252
imp 1253 89
imp 1254 89
imp 901 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
= 633 1116
imp 1264 89
all 1265
imp 1266 89
+ 1121 127
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
= 7 590
imp 1276 89
all 1277
imp 1278 89
v n20
= 169 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 286
all 1285
all 1286
s 918
* 1288 5
s 1289
= 927 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 590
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
imp 247 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
s 1173
+ 1316 1
= 1317 761
imp 1318 89
all 1319
imp 1320 89
imp 1321 1024
= 1026 1173
imp 1323 89
all 1324
imp 1325 89
= 1032 918
v n23
= 169 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 286
all 1333
all 1334
s 1034
* 1336 5
s 1337
= 1042 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 435
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
imp 1351 89
imp 1335 1352
imp 1353 89
imp 1354 89
imp 247 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 1150
imp 1364 89
imp 1365 89
imp 1327 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1326 1380
imp 1381 89
imp 1322 1382
imp 1383 89
v n17
* 1172 1385
s 1386
= 7 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 5
= 918 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 1190
imp 1401 89
imp 1402 89
imp 1384 1403
imp 1404 89
imp 1405 89
imp 1016 1406
imp 1407 89
imp 1408 89
imp 996 1409
imp 1410 89
imp 1411 89
imp 1315 1412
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
imp 1426 89
all 1427
imp 1428 89
imp 1429 1238
imp 1430 89
imp 1431 89
imp 540 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1279 1440
all 1441
imp 1442 89
imp 1275 1443
imp 1444 89
imp 1445 89
imp 901 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
= 169 1173
imp 1455 89
all 1456
imp 1457 89
imp 1458 286
all 1459
all 1460
* 1018 5
s 1462
= 927 1463
imp 1464 89
all 1465
imp 1466 89
* 1 1463
+ 1468 590
= 17 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1467 1474
imp 1475 89
imp 1476 89
imp 1461 1477
imp 1478 89
imp 1479 89
imp 247 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
= 169 1018
imp 1489 89
all 1490
imp 1491 89
imp 1492 286
all 1493
all 1494
s 1031
s 1496
* 1497 5
s 1498
= 966 1499
imp 1500 89
all 1501
imp 1502 89
* 1 1499
+ 1504 583
= 17 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1503 1510
imp 1511 89
imp 1512 89
imp 1495 1513
imp 1514 89
imp 1515 89
imp 247 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
+ 968 1
= 1525 794
imp 1526 89
all 1527
imp 1528 89
imp 1529 1024
+ 794 1
= 1531 967
imp 1532 89
all 1533
imp 1534 89
+ 957 112
= 1536 1017
= 1042 931
imp 1538 89
all 1539
imp 1540 89
+ 936 435
= 17 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1541 1547
imp 1548 89
imp 1549 89
imp 925 1550
imp 1551 89
imp 1552 89
imp 247 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
= 169 1385
imp 1562 89
all 1563
imp 1564 89
imp 1565 286
all 1566
all 1567
* 1316 5
s 1569
= 633 1570
imp 1571 89
all 1572
imp 1573 89
* 1 1570
+ 1575 127
= 17 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1574 1581
imp 1582 89
imp 1583 89
imp 1568 1584
imp 1585 89
imp 1586 89
imp 247 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 1147
imp 1596 89
imp 1597 89
imp 1561 1598
imp 1599 89
imp 1600 89
imp 1537 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1535 1615
imp 1616 89
imp 1530 1617
imp 1618 89
s 794
* 1620 957
s 1621
= 7 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 5
= 1017 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
imp 1635 1190
imp 1636 89
imp 1637 89
imp 1619 1638
imp 1639 89
imp 1640 89
imp 1016 1641
imp 1642 89
imp 1643 89
imp 1524 1644
imp 1645 89
imp 1646 89
imp 1488 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
= 17 8
imp 1665 89
imp 1664 1666
imp 1667 89
imp 1668 89
imp 1454 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1263 1677
all 1678
all 1679
all 1680
all 1681
all 1682
all 1683
= 736 234
imp 1685 89
all 1686
imp 1687 89
+ 239 112
= 17 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1688 1694
imp 1695 89
imp 1696 89
imp 289 1697
imp 1698 89
imp 1699 89
imp 247 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
= 1 51
imp 1708 1709
all 1710
imp 913 89
imp 851 1712
imp 1713 89
imp 1714 89
imp 247 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
= 169 590
imp 1724 89
all 1725
imp 1726 89
imp 1727 286
all 1728
all 1729
* 634 5
s 1731
= 736 1732
imp 1733 89
all 1734
imp 1735 89
* 1 1732
+ 1737 112
= 17 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1736 1743
imp 1744 89
imp 1745 89
imp 1730 1746
imp 1747 89
imp 1748 89
imp 247 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
* 168 1
= 5 1758
imp 1759 89
imp 1757 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1723 1765
all 1766
all 1767
imp 843 315
all 1769
all 1770
= 736 127
imp 1772 89
all 1773
imp 1774 89
= 927 1570
imp 1776 89
all 1777
imp 1778 89
+ 1575 590
= 17 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1786 89
imp 1787 89
imp 1568 1788
imp 1789 89
imp 1790 89
imp 247 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
s 958
+ 1800 1
= 1801 761
imp 1802 89
all 1803
imp 1804 89
imp 1805 1024
= 1026 958
imp 1807 89
all 1808
imp 1809 89
= 1032 1316
s 1280
= 169 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 286
all 1817
all 1818
s 1288
* 1820 5
s 1821
= 1042 1822
imp 1823 89
all 1824
imp 1825 89
* 1 1822
+ 1827 435
= 17 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1826 1833
imp 1834 89
imp 1835 89
imp 1819 1836
imp 1837 89
imp 1838 89
imp 247 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 1150
imp 1848 89
imp 1849 89
imp 1811 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1810 1864
imp 1865 89
imp 1806 1866
imp 1867 89
* 1172 1079
s 1869
= 7 1870
imp 1871 89
all 1872
imp 1873 89
* 1 1870
+ 1875 5
= 1173 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1874 1881
imp 1882 89
= 583 82
imp 1884 89
imp 1883 1885
imp 1886 89
imp 1887 89
imp 1868 1888
imp 1889 89
imp 1890 89
imp 1016 1891
imp 1892 89
imp 1893 89
imp 996 1894
imp 1895 89
imp 1896 89
imp 1799 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
* 634 1031
s 1915
= 169 1916
imp 1917 89
all 1918
imp 1919 89
* 1 1916
+ 1921 17
= 957 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
= 966 1570
imp 1930 89
all 1931
imp 1932 89
+ 1575 583
= 17 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1933 1939
imp 1940 89
imp 1941 89
imp 1568 1942
imp 1943 89
imp 1944 89
imp 247 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
= 1042 1499
imp 1954 89
all 1955
imp 1956 89
+ 1504 435
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 1965 89
imp 1495 1966
imp 1967 89
imp 1968 89
imp 247 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 998 1024
= 7 127
imp 1979 89
all 1980
imp 1981 89
+ 419 1
= 1983 127
imp 1984 89
imp 1982 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 564 1990
imp 1991 89
imp 1978 1992
imp 1993 89
s 1018
+ 1995 1
= 1996 794
imp 1997 89
all 1998
imp 1999 89
imp 2000 191
= 1531 1018
imp 2002 89
all 2003
imp 2004 89
= 1536 929
= 169 1336
imp 2007 89
all 2008
imp 2009 89
imp 2010 286
all 2011
all 2012
s 1044
* 2014 5
s 2015
= 1042 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 435
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
imp 2029 89
imp 2013 2030
imp 2031 89
imp 2032 89
imp 247 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
* 59 127
= 2042 17
imp 2043 89
imp 1141 2044
imp 2045 89
imp 2046 89
imp 1595 2047
imp 2048 89
imp 2049 89
imp 2041 2050
imp 2051 89
imp 2052 89
imp 2006 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2005 2067
imp 2068 89
imp 2001 2069
imp 2070 89
= 127 59
imp 2072 89
imp 2071 2073
imp 2074 89
imp 2075 89
imp 1994 2076
imp 2077 89
imp 2078 89
imp 1977 2079
imp 2080 89
imp 2081 89
imp 1953 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
= 17 64
imp 2097 89
imp 2096 2098
imp 2099 89
imp 2100 89
imp 1929 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
* 5 127
* 435 1
= 2110 2111
imp 2109 2112
imp 1914 2113
imp 1775 2114
all 2115
all 2116
all 2117
= 633 1732
imp 2119 89
all 2120
imp 2121 89
+ 1737 127
= 17 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
= 7 583
imp 2131 89
all 2132
imp 2133 89
= 927 1046
imp 2135 89
all 2136
imp 2137 89
+ 1051 590
= 17 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 89
imp 1041 2147
imp 2148 89
imp 2149 89
imp 247 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
s 929
+ 2159 1
= 2160 761
imp 2161 89
all 2162
imp 2163 89
imp 2164 1024
= 1026 929
imp 2166 89
all 2167
imp 2168 89
= 1032 1044
v n24
s 2171
= 169 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 286
all 2177
all 2178
v n22
s 2180
s 2181
* 2182 5
s 2183
= 1042 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 435
= 17 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
imp 2197 89
imp 2179 2198
imp 2199 89
imp 2200 89
imp 247 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 1150
imp 2210 89
imp 2211 89
imp 2170 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2169 2226
imp 2227 89
imp 2165 2228
imp 2229 89
* 1172 918
s 2231
= 7 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 5
= 1043 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
imp 2245 1190
imp 2246 89
imp 2247 89
imp 2230 2248
imp 2249 89
imp 2250 89
imp 1016 2251
imp 2252 89
imp 2253 89
imp 996 2254
imp 2255 89
imp 2256 89
imp 2158 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 1238
imp 2275 89
imp 2276 89
imp 540 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2134 2285
all 2286
imp 2287 89
imp 2130 2288
imp 2289 89
imp 2290 89
imp 901 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
* 634 1173
s 2300
= 169 2301
imp 2302 89
all 2303
imp 2304 89
* 1 2301
+ 2306 17
= 928 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2305 2312
imp 2313 89
= 966 1046
imp 2315 89
all 2316
imp 2317 89
+ 1051 583
= 17 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2318 2324
imp 2325 89
imp 2326 89
imp 1041 2327
imp 2328 89
imp 2329 89
imp 247 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
s 1385
s 2339
+ 2340 1
= 2341 794
imp 2342 89
all 2343
imp 2344 89
imp 2345 191
= 1531 2339
imp 2347 89
all 2348
imp 2349 89
= 1536 1812
v n25
s 2352
= 169 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 286
all 2358
all 2359
s 1328
s 2361
* 2362 5
s 2363
= 1042 2364
imp 2365 89
all 2366
imp 2367 89
* 1 2364
+ 2369 435
= 17 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2368 2375
imp 2376 89
imp 2377 89
imp 2360 2378
imp 2379 89
imp 2380 89
imp 247 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 2050
imp 2390 89
imp 2391 89
imp 2351 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2350 2406
imp 2407 89
imp 2346 2408
imp 2409 89
imp 2410 2073
imp 2411 89
imp 2412 89
imp 1994 2413
imp 2414 89
imp 2415 89
imp 1977 2416
imp 2417 89
imp 2418 89
imp 2338 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 2098
imp 2434 89
imp 2435 89
imp 2314 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 1238
imp 2445 89
imp 2446 89
imp 540 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2134 2455
all 2456
imp 2457 89
imp 1745 2458
imp 2459 89
imp 2460 89
imp 901 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
* 5 112
* 127 1
= 2470 2471
imp 2469 2472
imp 2299 2473
all 2474
all 2475
imp 2118 2476
all 2477
all 2478
all 2479
all 2480
all 2481
all 2482
all 2483
imp 2484 2484
= 1042 583
imp 2486 89
all 2487
imp 2488 89
= 966 590
imp 2490 89
all 2491
imp 2492 89
= 927 1082
imp 2494 89
all 2495
imp 2496 89
+ 1087 590
= 17 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2497 2503
imp 2504 89
imp 2505 89
imp 1078 2506
imp 2507 89
imp 2508 89
imp 247 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
= 169 1080
imp 2518 89
all 2519
imp 2520 89
imp 2521 286
all 2522
all 2523
* 1800 5
s 2525
= 966 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 583
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
imp 2539 89
imp 2524 2540
imp 2541 89
imp 2542 89
imp 247 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
+ 1497 1
= 2552 967
imp 2553 89
all 2554
imp 2555 89
imp 2556 1024
+ 967 1
= 2558 1496
imp 2559 89
all 2560
imp 2561 89
+ 1017 112
= 2563 1080
= 169 1044
imp 2565 89
all 2566
imp 2567 89
imp 2568 286
all 2569
all 2570
* 2340 5
s 2572
= 1042 2573
imp 2574 89
all 2575
imp 2576 89
* 1 2573
+ 2578 435
= 17 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2577 2584
imp 2585 89
imp 2586 89
imp 2571 2587
imp 2588 89
imp 2589 89
imp 247 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
= 633 931
imp 2599 89
all 2600
imp 2601 89
+ 936 127
= 17 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
imp 2610 89
imp 925 2611
imp 2612 89
imp 2613 89
imp 247 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 1147
imp 2623 89
imp 2624 89
imp 2598 2625
imp 2626 89
imp 2627 89
imp 2564 2628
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
imp 2639 89
all 2640
imp 2641 89
imp 2562 2642
imp 2643 89
imp 2557 2644
imp 2645 89
* 968 1017
s 2647
= 7 2648
imp 2649 89
all 2650
imp 2651 89
* 1 2648
+ 2653 5
= 1079 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2652 2659
imp 2660 89
= 761 82
imp 2662 89
imp 2661 2663
imp 2664 89
imp 2665 89
imp 2646 2666
imp 2667 89
imp 2668 89
imp 1016 2669
imp 2670 89
imp 2671 89
imp 2551 2672
imp 2673 89
imp 2674 89
imp 2517 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
* 926 967
s 2693
= 169 2694
imp 2695 89
all 2696
imp 2697 89
* 1 2694
+ 2699 17
= 1031 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2698 2705
imp 2706 89
= 966 1082
imp 2708 89
all 2709
imp 2710 89
+ 1087 583
= 17 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2711 2717
imp 2718 89
imp 2719 89
imp 1078 2720
imp 2721 89
imp 2722 89
imp 247 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
= 169 1316
imp 2732 89
all 2733
imp 2734 89
imp 2735 286
all 2736
all 2737
* 1995 5
s 2739
= 1042 2740
imp 2741 89
all 2742
imp 2743 89
* 1 2740
+ 2745 435
= 17 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
imp 2753 89
imp 2738 2754
imp 2755 89
imp 2756 89
imp 247 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
= 1801 1031
imp 2766 89
all 2767
imp 2768 89
imp 2769 191
+ 1031 1
= 2771 958
imp 2772 89
all 2773
imp 2774 89
+ 1079 112
= 2776 1316
= 169 1043
imp 2778 89
all 2779
imp 2780 89
imp 2781 286
all 2782
all 2783
* 2339 5
s 2785
= 633 2786
imp 2787 89
all 2788
imp 2789 89
* 1 2786
+ 2791 127
= 17 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2790 2797
imp 2798 89
imp 2799 89
imp 2784 2800
imp 2801 89
imp 2802 89
imp 247 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 2047
imp 2812 89
imp 2813 89
imp 1847 2814
imp 2815 89
imp 2816 89
imp 2777 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2775 2831
imp 2832 89
imp 2770 2833
imp 2834 89
imp 2835 2073
imp 2836 89
imp 2837 89
imp 1994 2838
imp 2839 89
imp 2840 89
imp 2765 2841
imp 2842 89
imp 2843 89
imp 2731 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
= 127 64
imp 2859 89
imp 2858 2860
imp 2861 89
imp 2862 89
imp 2707 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
= 169 1031
imp 2872 89
all 2873
imp 2874 89
imp 2875 286
all 2876
all 2877
* 1620 5
s 2879
= 633 2880
imp 2881 89
all 2882
imp 2883 89
* 1 2880
+ 2885 127
= 17 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2884 2891
imp 2892 89
imp 2893 89
imp 2878 2894
imp 2895 89
imp 2896 89
imp 247 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
= 169 967
imp 2906 89
all 2907
imp 2908 89
imp 2909 286
all 2910
all 2911
* 1172 5
s 2913
= 736 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 112
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 89
imp 2912 2928
imp 2929 89
imp 2930 89
imp 247 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
* 5 17
= 324 2940
imp 2939 2941
imp 2905 2942
imp 2871 2943
imp 2692 2944
imp 2493 2945
imp 2489 2946
all 2947
all 2948
all 2949
all 2950
all 2951
all 2952
all 2953
all 2954
all 2955
imp 2956 2956
+ 969 1
= 2958 967
imp 2959 89
all 2960
imp 2961 89
imp 2962 1024
= 2558 968
imp 2964 89
all 2965
imp 2966 89
= 2563 1018
= 169 1288
imp 2969 89
all 2970
imp 2971 89
imp 2972 286
all 2973
all 2974
* 2159 5
s 2976
= 1042 2977
imp 2978 89
all 2979
imp 2980 89
* 1 2977
+ 2982 435
= 17 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2981 2988
imp 2989 89
imp 2990 89
imp 2975 2991
imp 2992 89
imp 2993 89
imp 247 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 2625
imp 3003 89
imp 3004 89
imp 2968 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 2967 3019
imp 3020 89
imp 2963 3021
imp 3022 89
* 968 957
s 3024
= 7 3025
imp 3026 89
all 3027
imp 3028 89
* 1 3025
+ 3030 5
= 1017 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3029 3036
imp 3037 89
imp 3038 2663
imp 3039 89
imp 3040 89
imp 3023 3041
imp 3042 89
imp 3043 89
imp 1016 3044
imp 3045 89
imp 3046 89
imp 2551 3047
imp 3048 89
imp 3049 89
imp 1488 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
* 634 590
s 3068
= 7 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 5
= 761 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
= 1042 2914
imp 3083 89
all 3084
imp 3085 89
+ 2919 435
= 17 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 3094 89
imp 2912 3095
imp 3096 89
imp 3097 89
imp 247 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
= 169 794
imp 3107 89
all 3108
imp 3109 89
imp 3110 286
all 3111
all 3112
* 926 5
s 3114
= 633 3115
imp 3116 89
all 3117
imp 3118 89
* 1 3115
+ 3120 127
= 17 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
imp 3128 89
imp 3113 3129
imp 3130 89
imp 3131 89
imp 247 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
= 148 70
imp 3140 3141
imp 3106 3142
imp 3082 3143
imp 3067 3144
imp 2489 3145
all 3146
all 3147
all 3148
all 3149
all 3150
all 3151
all 3152
all 3153
imp 3154 3154
imp 2130 89
imp 1730 3156
imp 3157 89
imp 3158 89
imp 247 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 1757 104
imp 3167 3168
all 3169
all 3170
all 3171
= 736 2880
imp 3173 89
all 3174
imp 3175 89
+ 2885 112
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3176 3182
imp 3183 89
imp 3184 89
imp 2878 3185
imp 3186 89
imp 3187 89
imp 247 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
hyp
spec 888 435 3199
* 844 112
+ 5 3201
= 17 3202
* 435 127
= 3204 0
= 1042 2526
imp 3206 89
all 3207
imp 3208 89
+ 2531 435
= 17 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3209 3215
imp 3216 89
imp 3217 89
imp 2524 3218
imp 3219 89
imp 3220 89
imp 247 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
* 958 5
s 3230
= 633 3231
imp 3232 89
all 3233
imp 3234 89
* 1 3231
+ 3236 127
= 17 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3235 3242
imp 3243 89
= 7 1017
imp 3245 89
all 3246
imp 3247 89
* 634 1034
s 3249
= 169 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 17
= 2180 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
= 169 2352
imp 3264 89
all 3265
imp 3266 89
imp 3267 286
all 3268
all 3269
* 2361 5
s 3271
= 966 3272
imp 3273 89
all 3274
imp 3275 89
* 1 3272
+ 3277 583
= 17 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3276 3283
imp 3284 89
imp 3285 89
imp 3270 3286
imp 3287 89
imp 3288 89
imp 247 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
s 1336
+ 3298 1
= 3299 794
imp 3300 89
all 3301
imp 3302 89
imp 3303 191
= 1531 1336
imp 3305 89
all 3306
imp 3307 89
= 1536 2172
v n29
s 3310
= 169 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 286
all 3316
all 3317
v n27
s 3319
s 3320
* 3321 5
s 3322
= 1042 3323
imp 3324 89
all 3325
imp 3326 89
* 1 3323
+ 3328 435
= 17 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3327 3334
imp 3335 89
imp 3336 89
imp 3318 3337
imp 3338 89
imp 3339 89
imp 247 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 2050
imp 3349 89
imp 3350 89
imp 3309 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3308 3365
imp 3366 89
imp 3304 3367
imp 3368 89
imp 3369 2073
imp 3370 89
imp 3371 89
imp 1994 3372
imp 3373 89
imp 3374 89
imp 1977 3375
imp 3376 89
imp 3377 89
imp 3297 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 2098
imp 3393 89
imp 3394 89
imp 3263 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 1238
imp 3404 89
imp 3405 89
imp 540 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3248 3414
all 3415
imp 3416 89
imp 3244 3417
imp 3418 89
imp 3419 89
imp 901 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
= 736 3231
imp 3429 89
all 3430
imp 3431 89
+ 3236 112
= 17 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3432 3438
imp 3439 89
* 634 1043
s 3441
= 169 3442
imp 3443 89
all 3444
imp 3445 89
* 1 3442
+ 3447 17
= 1280 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3446 3453
imp 3454 89
imp 3455 3395
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 1238
imp 3464 89
imp 3465 89
imp 540 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3248 3474
all 3475
imp 3476 89
imp 3440 3477
imp 3478 89
imp 3479 89
imp 901 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
+ 761 5
+ 590 25
= 3489 3490
imp 3491 89
imp 3488 3492
imp 3493 89
imp 3494 89
imp 3428 3495
imp 3496 89
imp 3497 89
imp 3229 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3205 3510
imp 3511 89
* 926 127
+ 17 3513
= 112 3514
* 1172 435
+ 112 3516
= 127 3517
* 1620 583
+ 127 3519
= 435 3520
= 7 1173
imp 3522 89
all 3523
imp 3524 89
= 169 3319
imp 3526 89
all 3527
imp 3528 89
imp 3529 286
all 3530
all 3531
* 2353 5
s 3533
= 927 3534
imp 3535 89
all 3536
imp 3537 89
* 1 3534
+ 3539 590
= 17 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3538 3545
imp 3546 89
imp 3547 89
imp 3532 3548
imp 3549 89
imp 3550 89
imp 247 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
+ 2182 1
= 3560 761
imp 3561 89
all 3562
imp 3563 89
imp 3564 1024
= 1026 2181
imp 3566 89
all 3567
imp 3568 89
= 1032 2353
v n30
s 3571
= 169 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 286
all 3577
all 3578
v n28
s 3580
s 3581
* 3582 5
s 3583
= 1042 3584
imp 3585 89
all 3586
imp 3587 89
* 1 3584
+ 3589 435
= 17 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3588 3595
imp 3596 89
imp 3597 89
imp 3579 3598
imp 3599 89
imp 3600 89
imp 247 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 1150
imp 3610 89
imp 3611 89
imp 3570 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3569 3626
imp 3627 89
imp 3565 3628
imp 3629 89
v n26
* 1172 3631
s 3632
= 7 3633
imp 3634 89
all 3635
imp 3636 89
* 1 3633
+ 3638 5
= 3319 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3637 3644
imp 3645 89
imp 3646 1190
imp 3647 89
imp 3648 89
imp 3630 3649
imp 3650 89
imp 3651 89
imp 1016 3652
imp 3653 89
imp 3654 89
imp 996 3655
imp 3656 89
imp 3657 89
imp 3559 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 1238
imp 3676 89
imp 3677 89
imp 540 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3525 3686
all 3687
imp 3688 89
imp 1095 3689
imp 3690 89
imp 3691 89
imp 901 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
= 169 2180
imp 3701 89
all 3702
imp 3703 89
imp 3704 286
all 3705
all 3706
* 1812 5
s 3708
= 927 3709
imp 3710 89
all 3711
imp 3712 89
* 1 3709
+ 3714 590
= 17 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3713 3720
imp 3721 89
imp 3722 89
imp 3707 3723
imp 3724 89
imp 3725 89
imp 247 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
= 966 2016
imp 3735 89
all 3736
imp 3737 89
+ 2021 583
= 17 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3738 3744
imp 3745 89
imp 3746 89
imp 2013 3747
imp 3748 89
imp 3749 89
imp 247 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
= 2341 1385
imp 3759 89
all 3760
imp 3761 89
imp 3762 1024
+ 1385 1
= 3764 2339
imp 3765 89
all 3766
imp 3767 89
+ 1280 112
= 3769 1812
= 633 3272
imp 3771 89
all 3772
imp 3773 89
+ 3277 127
= 17 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3774 3780
imp 3781 89
imp 3782 89
imp 3270 3783
imp 3784 89
imp 3785 89
imp 247 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 1147
imp 3795 89
imp 3796 89
imp 2389 3797
imp 3798 89
imp 3799 89
imp 3770 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3768 3814
imp 3815 89
imp 3763 3816
imp 3817 89
* 2339 1034
s 3819
= 7 3820
imp 3821 89
all 3822
imp 3823 89
* 1 3820
+ 3825 5
= 2180 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3824 3831
imp 3832 89
imp 3833 1190
imp 3834 89
imp 3835 89
imp 3818 3836
imp 3837 89
imp 3838 89
imp 1016 3839
imp 3840 89
imp 3841 89
imp 3758 3842
imp 3843 89
imp 3844 89
imp 3734 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
= 590 8
imp 3863 89
imp 3862 3864
imp 3865 89
imp 3866 89
imp 3700 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
+ 1172 1
= 3875 2526
imp 3876 89
all 3877
imp 3878 89
+ 2531 761
= 17 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3879 3885
imp 3886 89
= 7 1018
imp 3888 89
all 3889
imp 3890 89
= 927 3272
imp 3892 89
all 3893
imp 3894 89
+ 3277 590
= 17 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3895 3901
imp 3902 89
imp 3903 89
imp 3270 3904
imp 3905 89
imp 3906 89
imp 247 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
s 1812
+ 3916 1
= 3917 761
imp 3918 89
all 3919
imp 3920 89
imp 3921 1024
= 1026 1812
imp 3923 89
all 3924
imp 3925 89
= 1032 2361
= 169 3581
imp 3928 89
all 3929
imp 3930 89
imp 3931 286
all 3932
all 3933
s 3631
s 3935
* 3936 5
s 3937
= 1042 3938
imp 3939 89
all 3940
imp 3941 89
* 1 3938
+ 3943 435
= 17 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3942 3949
imp 3950 89
imp 3951 89
imp 3934 3952
imp 3953 89
imp 3954 89
imp 247 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 1150
imp 3964 89
imp 3965 89
imp 3927 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3926 3980
imp 3981 89
imp 3922 3982
imp 3983 89
* 1172 2171
s 3985
= 7 3986
imp 3987 89
all 3988
imp 3989 89
* 1 3986
+ 3991 5
= 2352 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3990 3997
imp 3998 89
imp 3999 1190
imp 4000 89
imp 4001 89
imp 3984 4002
imp 4003 89
imp 4004 89
imp 1016 4005
imp 4006 89
imp 4007 89
imp 996 4008
imp 4009 89
imp 4010 89
imp 3915 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 1238
imp 4029 89
imp 4030 89
imp 540 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 3891 4039
all 4040
imp 4041 89
imp 3887 4042
imp 4043 89
imp 4044 89
imp 901 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
= 736 2740
imp 4054 89
all 4055
imp 4056 89
+ 2745 112
= 17 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4057 4063
imp 4064 89
= 7 1080
imp 4066 89
all 4067
imp 4068 89
= 169 3631
imp 4070 89
all 4071
imp 4072 89
imp 4073 286
all 4074
all 4075
* 2172 5
s 4077
= 927 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 590
= 17 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
imp 4091 89
imp 4076 4092
imp 4093 89
imp 4094 89
imp 247 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
= 3299 761
imp 4104 89
all 4105
imp 4106 89
imp 4107 1024
= 1026 1336
imp 4109 89
all 4110
imp 4111 89
= 1032 2172
imp 3348 1150
imp 4114 89
imp 4115 89
imp 4113 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4112 4130
imp 4131 89
imp 4108 4132
imp 4133 89
* 1172 2352
s 4135
= 7 4136
imp 4137 89
all 4138
imp 4139 89
* 1 4136
+ 4141 5
= 3631 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4140 4147
imp 4148 89
imp 4149 1190
imp 4150 89
imp 4151 89
imp 4134 4152
imp 4153 89
imp 4154 89
imp 1016 4155
imp 4156 89
imp 4157 89
imp 996 4158
imp 4159 89
imp 4160 89
imp 4103 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 1238
imp 4179 89
imp 4180 89
imp 540 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4069 4189
all 4190
imp 4191 89
imp 4065 4192
imp 4193 89
imp 4194 89
imp 901 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
= 7 928
imp 4204 89
all 4205
imp 4206 89
= 169 3580
imp 4208 89
all 4209
imp 4210 89
imp 4211 286
all 4212
all 4213
* 3935 5
s 4215
= 927 4216
imp 4217 89
all 4218
imp 4219 89
* 1 4216
+ 4221 590
= 17 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4220 4227
imp 4228 89
imp 4229 89
imp 4214 4230
imp 4231 89
imp 4232 89
imp 247 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
+ 2362 1
= 4242 761
imp 4243 89
all 4244
imp 4245 89
imp 4246 1024
= 1026 2361
imp 4248 89
all 4249
imp 4250 89
= 1032 3935
v n31
s 4253
= 169 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 286
all 4259
all 4260
s 3311
* 4262 5
s 4263
= 1042 4264
imp 4265 89
all 4266
imp 4267 89
* 1 4264
+ 4269 435
= 17 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4268 4275
imp 4276 89
imp 4277 89
imp 4261 4278
imp 4279 89
imp 4280 89
imp 247 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 1150
imp 4290 89
imp 4291 89
imp 4252 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4251 4306
imp 4307 89
imp 4247 4308
imp 4309 89
* 1172 3319
s 4311
= 7 4312
imp 4313 89
all 4314
imp 4315 89
* 1 4312
+ 4317 5
= 3580 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4316 4323
imp 4324 89
imp 4325 1190
imp 4326 89
imp 4327 89
imp 4310 4328
imp 4329 89
imp 4330 89
imp 1016 4331
imp 4332 89
imp 4333 89
imp 996 4334
imp 4335 89
imp 4336 89
imp 4241 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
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
imp 4354 1238
imp 4355 89
imp 4356 89
imp 540 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4207 4365
all 4366
imp 4367 89
imp 1583 4368
imp 4369 89
imp 4370 89
imp 901 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
= 927 1338
imp 4380 89
all 4381
imp 4382 89
+ 1343 590
= 17 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4383 4389
imp 4390 89
imp 4391 89
imp 1335 4392
imp 4393 89
imp 4394 89
imp 247 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
= 169 2181
imp 4404 89
all 4405
imp 4406 89
imp 4407 286
all 4408
all 4409
* 3916 5
s 4411
= 966 4412
imp 4413 89
all 4414
imp 4415 89
* 1 4412
+ 4417 583
= 17 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4416 4423
imp 4424 89
imp 4425 89
imp 4410 4426
imp 4427 89
imp 4428 89
imp 247 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
+ 1820 1
= 4438 918
imp 4439 89
all 4440
imp 4441 89
imp 4442 1024
+ 918 1
= 4444 1288
imp 4445 89
all 4446
imp 4447 89
+ 1034 112
= 4449 1336
= 169 3935
imp 4451 89
all 4452
imp 4453 89
imp 4454 286
all 4455
all 4456
s 2172
* 4458 5
s 4459
= 1042 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 435
= 17 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
imp 4473 89
imp 4457 4474
imp 4475 89
imp 4476 89
imp 247 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
= 633 4078
imp 4486 89
all 4487
imp 4488 89
+ 4083 127
= 17 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4489 4495
imp 4496 89
imp 4497 89
imp 4076 4498
imp 4499 89
imp 4500 89
imp 247 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 1147
imp 4510 89
imp 4511 89
imp 4485 4512
imp 4513 89
imp 4514 89
imp 4450 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4448 4529
imp 4530 89
imp 4443 4531
imp 4532 89
* 1288 2180
s 4534
= 7 4535
imp 4536 89
all 4537
imp 4538 89
* 1 4535
+ 4540 5
= 1328 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4539 4546
imp 4547 89
imp 4548 1190
imp 4549 89
imp 4550 89
imp 4533 4551
imp 4552 89
imp 4553 89
imp 1016 4554
imp 4555 89
imp 4556 89
imp 4437 4557
imp 4558 89
imp 4559 89
imp 4403 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 1666
imp 4578 89
imp 4579 89
imp 4379 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4203 4588
imp 917 3686
all 4590
imp 4591 89
imp 913 4592
imp 4593 89
imp 4594 89
imp 901 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
= 169 3310
imp 4604 89
all 4605
imp 4606 89
imp 4607 286
all 4608
all 4609
* 3320 5
s 4611
= 927 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 590
= 17 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
imp 4625 89
imp 4610 4626
imp 4627 89
imp 4628 89
imp 247 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
+ 4458 1
= 4638 761
imp 4639 89
all 4640
imp 4641 89
imp 4642 1024
= 1026 2172
imp 4644 89
all 4645
imp 4646 89
= 1032 3320
v n32
s 4649
= 169 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 286
all 4655
all 4656
s 3572
* 4658 5
s 4659
= 1042 4660
imp 4661 89
all 4662
imp 4663 89
* 1 4660
+ 4665 435
= 17 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4664 4671
imp 4672 89
imp 4673 89
imp 4657 4674
imp 4675 89
imp 4676 89
imp 247 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 1150
imp 4686 89
imp 4687 89
imp 4648 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4647 4702
imp 4703 89
imp 4643 4704
imp 4705 89
* 1172 3580
s 4707
= 7 4708
imp 4709 89
all 4710
imp 4711 89
* 1 4708
+ 4713 5
= 3310 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4712 4719
imp 4720 89
imp 4721 1190
imp 4722 89
imp 4723 89
imp 4706 4724
imp 4725 89
imp 4726 89
imp 1016 4727
imp 4728 89
imp 4729 89
imp 996 4730
imp 4731 89
imp 4732 89
imp 4637 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 1238
imp 4751 89
imp 4752 89
imp 540 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 1279 4761
all 4762
imp 4763 89
imp 1275 4764
imp 4765 89
imp 4766 89
imp 901 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
= 169 2171
imp 4776 89
all 4777
imp 4778 89
imp 4779 286
all 4780
all 4781
* 2181 5
s 4783
= 927 4784
imp 4785 89
all 4786
imp 4787 89
* 1 4784
+ 4789 590
= 17 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4788 4795
imp 4796 89
imp 4797 89
imp 4782 4798
imp 4799 89
imp 4800 89
imp 247 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
+ 2014 1
= 4810 794
imp 4811 89
all 4812
imp 4813 89
imp 4814 1024
= 1531 1044
imp 4816 89
all 4817
imp 4818 89
= 1536 2181
= 169 3320
imp 4821 89
all 4822
imp 4823 89
imp 4824 286
all 4825
all 4826
s 2353
* 4828 5
s 4829
= 1042 4830
imp 4831 89
all 4832
imp 4833 89
* 1 4830
+ 4835 435
= 17 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4834 4841
imp 4842 89
imp 4843 89
imp 4827 4844
imp 4845 89
imp 4846 89
imp 247 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 1598
imp 4856 89
imp 4857 89
imp 4820 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4819 4872
imp 4873 89
imp 4815 4874
imp 4875 89
* 1620 1328
s 4877
= 7 4878
imp 4879 89
all 4880
imp 4881 89
* 1 4878
+ 4883 5
= 2171 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4882 4889
imp 4890 89
imp 4891 1190
imp 4892 89
imp 4893 89
imp 4876 4894
imp 4895 89
imp 4896 89
imp 1016 4897
imp 4898 89
imp 4899 89
imp 1524 4900
imp 4901 89
imp 4902 89
imp 4809 4903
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
imp 4917 89
all 4918
imp 4919 89
imp 4920 1666
imp 4921 89
imp 4922 89
imp 4775 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4603 4931
all 4932
imp 1171 4328
imp 4934 89
imp 4935 89
imp 1016 4936
imp 4937 89
imp 4938 89
imp 996 4939
imp 4940 89
imp 4941 89
imp 4241 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 1238
imp 4960 89
imp 4961 89
imp 540 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 917 4970
all 4971
imp 4972 89
imp 913 4973
imp 4974 89
imp 4975 89
imp 901 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
= 169 3571
imp 4985 89
all 4986
imp 4987 89
imp 4988 286
all 4989
all 4990
* 3581 5
s 4992
= 927 4993
imp 4994 89
all 4995
imp 4996 89
* 1 4993
+ 4998 590
= 17 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4997 5004
imp 5005 89
imp 5006 89
imp 4991 5007
imp 5008 89
imp 5009 89
imp 247 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
* 1172 3310
s 5019
= 7 5020
imp 5021 89
all 5022
imp 5023 89
* 1 5020
+ 5025 5
= 3571 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
imp 5024 5031
imp 5032 89
imp 5033 1190
imp 5034 89
imp 5035 89
imp 1384 5036
imp 5037 89
imp 5038 89
imp 1016 5039
imp 5040 89
imp 5041 89
imp 996 5042
imp 5043 89
imp 5044 89
imp 5018 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 1238
imp 5063 89
imp 5064 89
imp 540 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 1279 5073
all 5074
imp 5075 89
imp 1275 5076
imp 5077 89
imp 5078 89
imp 901 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
* 1620 2171
s 5088
= 7 5089
imp 5090 89
all 5091
imp 5092 89
* 1 5089
+ 5094 5
= 2352 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 5093 5100
imp 5101 89
imp 5102 1190
imp 5103 89
imp 5104 89
imp 1619 5105
imp 5106 89
imp 5107 89
imp 1016 5108
imp 5109 89
imp 5110 89
imp 1524 5111
imp 5112 89
imp 5113 89
imp 3915 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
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
imp 5131 1666
imp 5132 89
imp 5133 89
imp 5087 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 4984 5142
all 5143
all 5144
imp 1171 4724
imp 5146 89
imp 5147 89
imp 1016 5148
imp 5149 89
imp 5150 89
imp 996 5151
imp 5152 89
imp 5153 89
imp 956 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 1238
imp 5172 89
imp 5173 89
imp 540 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 917 5182
all 5183
imp 5184 89
imp 913 5185
imp 5186 89
imp 5187 89
imp 901 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
* 1172 3571
s 5197
= 7 5198
imp 5199 89
all 5200
imp 5201 89
* 1 5198
+ 5203 5
= 4253 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5202 5209
imp 5210 89
imp 5211 1190
imp 5212 89
imp 5213 89
imp 1384 5214
imp 5215 89
imp 5216 89
imp 1016 5217
imp 5218 89
imp 5219 89
imp 996 5220
imp 5221 89
imp 5222 89
imp 1315 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 1238
imp 5241 89
imp 5242 89
imp 540 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 1279 5251
all 5252
imp 5253 89
imp 1275 5254
imp 5255 89
imp 5256 89
imp 901 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
* 1620 2352
s 5266
= 7 5267
imp 5268 89
all 5269
imp 5270 89
* 1 5267
+ 5272 5
= 3631 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5271 5278
imp 5279 89
imp 5280 1190
imp 5281 89
imp 5282 89
imp 1619 5283
imp 5284 89
imp 5285 89
imp 1016 5286
imp 5287 89
imp 5288 89
imp 1524 5289
imp 5290 89
imp 5291 89
imp 1488 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 1666
imp 5310 89
imp 5311 89
imp 5265 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5196 5320
all 5321
all 5322
all 5323
= 3571 1181
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 1179 5329
imp 5330 89
imp 5331 1190
imp 5332 89
imp 5333 89
imp 1171 5334
imp 5335 89
imp 5336 89
imp 1016 5337
imp 5338 89
imp 5339 89
imp 996 5340
imp 5341 89
imp 5342 89
imp 956 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 1238
imp 5361 89
imp 5362 89
imp 540 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 917 5371
all 5372
imp 5373 89
imp 913 5374
imp 5375 89
imp 5376 89
imp 901 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
= 4649 1393
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 1391 5390
imp 5391 89
imp 5392 1190
imp 5393 89
imp 5394 89
imp 1384 5395
imp 5396 89
imp 5397 89
imp 1016 5398
imp 5399 89
imp 5400 89
imp 996 5401
imp 5402 89
imp 5403 89
imp 1315 5404
imp 5405 89
imp 5406 89
all 5407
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
imp 5421 1238
imp 5422 89
imp 5423 89
imp 540 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 1279 5432
all 5433
imp 5434 89
imp 1275 5435
imp 5436 89
imp 5437 89
imp 901 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
= 3319 1628
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 1626 5451
imp 5452 89
imp 5453 1190
imp 5454 89
imp 5455 89
imp 1619 5456
imp 5457 89
imp 5458 89
imp 1016 5459
imp 5460 89
imp 5461 89
imp 1524 5462
imp 5463 89
imp 5464 89
imp 1488 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 1666
imp 5483 89
imp 5484 89
imp 5446 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5385 5493
all 5494
all 5495
all 5496
all 5497
spec 1683 1079 3199
spec 5498 1017 5499
spec 5324 967 5500
spec 5145 1620 5501
spec 4933 794 5502
spec 4589 435 5503
mp 4053 5504 3199
* 968 590
+ 435 5506
= 583 5507
* 1496 761
+ 583 5509
= 590 5510
= 7 1385
imp 5512 89
all 5513
imp 5514 89
imp 4706 3649
imp 5516 89
imp 5517 89
imp 1016 5518
imp 5519 89
imp 5520 89
imp 996 5521
imp 5522 89
imp 5523 89
imp 4637 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 1238
imp 5542 89
imp 5543 89
imp 540 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5515 5552
all 5553
imp 5554 89
imp 2610 5555
imp 5556 89
imp 5557 89
imp 901 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
= 169 2361
imp 5567 89
all 5568
imp 5569 89
imp 5570 286
all 5571
all 5572
* 3298 5
s 5574
= 966 5575
imp 5576 89
all 5577
imp 5578 89
* 1 5575
+ 5580 583
= 17 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
imp 5588 89
imp 5573 5589
imp 5590 89
imp 5591 89
imp 247 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
= 4810 1043
imp 5601 89
all 5602
imp 5603 89
imp 5604 1024
+ 1043 1
= 5606 1044
imp 5607 89
all 5608
imp 5609 89
+ 2180 112
= 5611 2181
= 633 3534
imp 5613 89
all 5614
imp 5615 89
+ 3539 127
= 17 5617
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 5616 5622
imp 5623 89
imp 5624 89
imp 3532 5625
imp 5626 89
imp 5627 89
imp 247 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 1147
imp 5637 89
imp 5638 89
imp 4855 5639
imp 5640 89
imp 5641 89
imp 5612 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5610 5656
imp 5657 89
imp 5605 5658
imp 5659 89
* 1044 1034
s 5661
= 7 5662
imp 5663 89
all 5664
imp 5665 89
* 1 5662
+ 5667 5
= 2180 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5666 5673
imp 5674 89
imp 5675 1190
imp 5676 89
imp 5677 89
imp 5660 5678
imp 5679 89
imp 5680 89
imp 1016 5681
imp 5682 89
imp 5683 89
imp 5600 5684
imp 5685 89
imp 5686 89
imp 4809 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
= 761 8
imp 5705 89
imp 5704 5706
imp 5707 89
imp 5708 89
imp 5566 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
+ 1620 1
s 1080
* 5718 5
s 5719
= 5717 5720
imp 5721 89
all 5722
imp 5723 89
* 1 5720
+ 5725 794
= 17 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5724 5731
imp 5732 89
= 7 1316
imp 5734 89
all 5735
imp 5736 89
imp 3630 4002
imp 5738 89
imp 5739 89
imp 1016 5740
imp 5741 89
imp 5742 89
imp 996 5743
imp 5744 89
imp 5745 89
imp 3559 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 1238
imp 5764 89
imp 5765 89
imp 540 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5737 5774
all 5775
imp 5776 89
imp 5733 5777
imp 5778 89
imp 5779 89
imp 901 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
s 1316
* 5789 5
s 5790
= 736 5791
imp 5792 89
all 5793
imp 5794 89
* 1 5791
+ 5796 112
= 17 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5795 5802
imp 5803 89
= 7 929
imp 5805 89
all 5806
imp 5807 89
imp 4310 4152
imp 5809 89
imp 5810 89
imp 1016 5811
imp 5812 89
imp 5813 89
imp 996 5814
imp 5815 89
imp 5816 89
imp 4241 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 1238
imp 5835 89
imp 5836 89
imp 540 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5808 5845
all 5846
imp 5847 89
imp 5804 5848
imp 5849 89
imp 5850 89
imp 901 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
= 7 918
imp 5860 89
all 5861
imp 5862 89
+ 4828 1
= 5864 761
imp 5865 89
all 5866
imp 5867 89
imp 5868 1024
= 1026 2353
imp 5870 89
all 5871
imp 5872 89
= 1032 3581
v n33
s 5875
= 169 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 286
all 5881
all 5882
s 4254
* 5884 5
s 5885
= 1042 5886
imp 5887 89
all 5888
imp 5889 89
* 1 5886
+ 5891 435
= 17 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5890 5897
imp 5898 89
imp 5899 89
imp 5883 5900
imp 5901 89
imp 5902 89
imp 247 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 1150
imp 5912 89
imp 5913 89
imp 5874 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5873 5928
imp 5929 89
imp 5869 5930
imp 5931 89
imp 5932 4328
imp 5933 89
imp 5934 89
imp 1016 5935
imp 5936 89
imp 5937 89
imp 996 5938
imp 5939 89
imp 5940 89
imp 5018 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 1238
imp 5959 89
imp 5960 89
imp 540 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5863 5969
all 5970
imp 5971 89
imp 2799 5972
imp 5973 89
imp 5974 89
imp 901 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
= 966 2184
imp 5984 89
all 5985
imp 5986 89
+ 2189 583
= 17 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5987 5993
imp 5994 89
imp 5995 89
imp 2179 5996
imp 5997 89
imp 5998 89
imp 247 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
= 3917 1280
imp 6008 89
all 6009
imp 6010 89
imp 6011 1024
+ 1280 1
= 6013 1812
imp 6014 89
all 6015
imp 6016 89
+ 1328 112
= 6018 2361
= 633 4216
imp 6020 89
all 6021
imp 6022 89
+ 4221 127
= 17 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6023 6029
imp 6030 89
imp 6031 89
imp 4214 6032
imp 6033 89
imp 6034 89
imp 247 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 1147
imp 6044 89
imp 6045 89
imp 3963 6046
imp 6047 89
imp 6048 89
imp 6019 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6017 6063
imp 6064 89
imp 6012 6065
imp 6066 89
* 1812 2180
s 6068
= 7 6069
imp 6070 89
all 6071
imp 6072 89
* 1 6069
+ 6074 5
= 1328 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6073 6080
imp 6081 89
imp 6082 1190
imp 6083 89
imp 6084 89
imp 6067 6085
imp 6086 89
imp 6087 89
imp 1016 6088
imp 6089 89
imp 6090 89
imp 6007 6091
imp 6092 89
imp 6093 89
imp 3915 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 1666
imp 6112 89
imp 6113 89
imp 5983 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 5859 6122
imp 917 5552
all 6124
imp 6125 89
imp 913 6126
imp 6127 89
imp 6128 89
imp 901 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
= 169 4253
imp 6138 89
all 6139
imp 6140 89
imp 6141 286
all 6142
all 6143
* 3311 5
s 6145
= 927 6146
imp 6147 89
all 6148
imp 6149 89
* 1 6146
+ 6151 590
= 17 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6150 6157
imp 6158 89
imp 6159 89
imp 6144 6160
imp 6161 89
imp 6162 89
imp 247 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
+ 3936 1
= 6172 761
imp 6173 89
all 6174
imp 6175 89
imp 6176 1024
= 1026 3935
imp 6178 89
all 6179
imp 6180 89
= 1032 3311
v n34
s 6183
= 169 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 286
all 6189
all 6190
s 4650
* 6192 5
s 6193
= 1042 6194
imp 6195 89
all 6196
imp 6197 89
* 1 6194
+ 6199 435
= 17 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6198 6205
imp 6206 89
imp 6207 89
imp 6191 6208
imp 6209 89
imp 6210 89
imp 247 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 1150
imp 6220 89
imp 6221 89
imp 6182 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6181 6236
imp 6237 89
imp 6177 6238
imp 6239 89
imp 6240 4724
imp 6241 89
imp 6242 89
imp 1016 6243
imp 6244 89
imp 6245 89
imp 996 6246
imp 6247 89
imp 6248 89
imp 6171 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 1238
imp 6267 89
imp 6268 89
imp 540 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 1279 6277
all 6278
imp 6279 89
imp 1275 6280
imp 6281 89
imp 6282 89
imp 901 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 3303 1024
imp 3348 1598
imp 6293 89
imp 6294 89
imp 3309 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 3308 6309
imp 6310 89
imp 6292 6311
imp 6312 89
imp 6313 4894
imp 6314 89
imp 6315 89
imp 1016 6316
imp 6317 89
imp 6318 89
imp 1524 6319
imp 6320 89
imp 6321 89
imp 4103 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 1666
imp 6340 89
imp 6341 89
imp 6291 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6137 6350
all 6351
imp 5018 4942
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 1238
imp 6370 89
imp 6371 89
imp 540 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 917 6380
all 6381
imp 6382 89
imp 913 6383
imp 6384 89
imp 6385 89
imp 901 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
= 169 4649
imp 6395 89
all 6396
imp 6397 89
imp 6398 286
all 6399
all 6400
* 3572 5
s 6402
= 927 6403
imp 6404 89
all 6405
imp 6406 89
* 1 6403
+ 6408 590
= 17 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6407 6414
imp 6415 89
imp 6416 89
imp 6401 6417
imp 6418 89
imp 6419 89
imp 247 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 5045
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 1238
imp 6446 89
imp 6447 89
imp 540 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 1279 6456
all 6457
imp 6458 89
imp 1275 6459
imp 6460 89
imp 6461 89
imp 901 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 3559 5114
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 1666
imp 6488 89
imp 6489 89
imp 6470 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6394 6498
all 6499
all 6500
spec 5324 957 5500
spec 6501 1496 6502
spec 6352 1031 6503
spec 6123 583 6504
mp 5788 6505 3199
* 958 794
+ 590 6507
= 761 6508
* 1018 967
+ 761 6510
= 794 6511
= 761 193
imp 6513 89
all 6514
= 590 0
imp 6516 89
spec 198 590 3199
= 0 590
= 302 761
imp 6520 89
all 6521
imp 6522 89
= 0 1
imp 6524 89
imp 315 6525
spec 189 0 3199
spec 6526 590 6527
= 1525 931
imp 6529 89
all 6530
imp 6531 89
+ 936 967
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6532 6538
imp 6539 89
imp 6540 89
imp 925 6541
imp 6542 89
imp 6543 89
imp 247 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
= 736 2786
imp 6553 89
all 6554
imp 6555 89
+ 2791 112
= 17 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6556 6562
imp 6563 89
imp 6564 89
imp 2784 6565
imp 6566 89
imp 6567 89
imp 247 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 315
spec 1770 1017 3199
spec 6577 590 6578
mp 6552 6579 3199
mp 6523 6528 6580
= 1 761
refl 590
law 6583
subst 6582 590 0 3199 6584
mp 6519 6581 6585
intro 6586
mp 6517 6518 6587
* 1080 1031
+ 794 6589
= 967 6590
* 967 193
* 6590 193
= 6592 6593
* 1031 193
* 1316 957
+ 967 6596
* 6597 193
= 6595 6598
= 1031 6597
imp 6599 6600
* 957 193
= 6602 221
= 957 5
imp 6603 6604
all 6605
spec 229 967 3199
spec 6606 6590 6607
spec 6601 1 6608
* 1031 1
* 6597 1
= 6610 6611
* 1031 794
= 6613 1
+ 127 112
* 6615 761
* 6590 761
+ 435 127
* 6618 794
= 6619 1
* 127 761
* 112 761
+ 6621 6622
* 435 794
* 127 794
+ 6624 6625
= 6626 1
* 1031 583
* 1031 1017
+ 6628 6629
* 957 590
* 957 1079
+ 6631 6632
= 6633 1
+ 1017 583
* 1031 6635
+ 1079 590
* 957 6637
= 6638 1
+ 590 435
+ 957 6640
* 1031 6641
+ 761 583
+ 1017 6643
* 957 6644
= 6645 1
* 1031 435
* 1031 957
+ 6647 6648
* 1031 590
+ 6649 6650
* 957 583
* 957 1017
+ 6652 6653
* 957 761
+ 6654 6655
= 6656 1
* 17 761
* 5 761
+ 6658 6659
* 1080 761
* 1031 6661
+ 6660 6662
* 112 794
* 17 794
+ 6664 6665
* 1316 794
* 957 6667
+ 6666 6668
= 6669 1
+ 18 6589
* 6671 761
+ 1 6596
* 6673 794
* 6597 794
= 6674 6675
+ 112 17
= 1 6677
= 1 967
refl 794
law 6680
subst 6679 794 18 3199 6681
refl 18
law 6683
subst 6678 18 794 6682 6684
refl 6617
law 6686
subst 6676 794 18 6685 6687
* 761 1031
* 1031 1079
* 761 6690
+ 6689 6691
+ 6658 6692
+ 6659 6693
+ 6677 6596
* 6695 794
= 1 6696
= 6696 1
+ 1031 6690
+ 17 6699
+ 5 6700
* 6701 761
* 957 1173
+ 957 6703
+ 112 6704
+ 17 6705
* 6706 794
= 6707 1
* 6700 761
+ 6659 6709
* 6705 794
+ 6665 6711
+ 6665 1
= 6712 6713
= 6711 1
* 6699 761
+ 6658 6716
* 6704 794
+ 6664 6718
+ 6664 1
= 6719 6720
= 6718 1
* 1031 761
* 6690 761
+ 6723 6724
* 957 794
* 6703 794
+ 6726 6727
= 6728 1
+ 6689 6724
* 794 957
+ 6731 6727
+ 6731 1
= 6732 6733
= 6727 1
* 761 1079
* 1031 6736
* 794 1173
* 957 6738
= 6739 1
* 6689 1079
* 6731 1
* 957 1
* 794 6743
= 6742 6744
* 967 5
* 6746 1
* 967 59
= 6747 6748
all 6749
spec 86 761 3199
spec 6750 1031 6751
spec 6745 1079 6752
* 6723 1079
* 6726 1173
* 1 1173
= 6755 6756
* 1 957
= 6743 6758
spec 66 1031 3199
spec 6759 761 6760
refl 6754
law 6762
subst 6757 6723 6689 6761 6763
= 1 6755
* 6726 1
* 794 1
* 957 6767
= 6766 6768
* 1017 5
* 6770 1
* 1017 59
= 6771 6772
all 6773
spec 86 1031 3199
spec 6774 761 6775
spec 6769 1079 6776
subst 6765 6754 6737 6777 6763
subst 6740 6754 6741 6764 6778
subst 6740 6741 6691 6753 6779
* 1079 761
* 1031 6781
* 1173 794
* 957 6783
= 6784 6743
* 1173 1
= 6786 6756
spec 66 1079 3199
spec 6787 761 6788
refl 6782
law 6790
subst 6785 6781 6736 6789 6791
* 6703 1
* 957 6786
= 6793 6794
spec 6774 1079 6775
spec 6795 761 6796
subst 6735 6782 6737 6792 6797
subst 6735 6737 6691 6780 6798
refl 6730
law 6800
subst 6734 6724 6691 6799 6801
+ 1 6727
= 6728 6803
refl 6725
law 6805
subst 6804 6723 6689 6761 6806
subst 6729 6730 6692 6802 6807
* 6704 1
+ 6743 6793
= 6809 6810
+ 1017 5
* 6812 1
* 1017 1
+ 6814 59
= 6813 6815
all 6816
spec 80 1031 3199
spec 6817 6690 6818
spec 6811 761 6819
subst 6722 6725 6692 6808 6820
refl 6717
law 6822
subst 6721 6716 6692 6821 6823
* 6705 1
+ 324 6809
= 6825 6826
+ 127 5
* 6828 1
+ 2471 59
= 6829 6830
all 6831
spec 80 17 3199
spec 6832 6699 6833
spec 6827 761 6834
subst 6715 6717 6693 6824 6835
refl 6710
law 6837
subst 6714 6709 6693 6836 6838
* 6706 1
+ 70 6825
= 6840 6841
* 135 1
+ 324 59
= 6843 6844
all 6845
spec 80 5 3199
spec 6846 6700 6847
spec 6842 761 6848
subst 6708 6710 6694 6839 6849
* 1 794
= 6696 6851
= 6695 1
+ 5 17
+ 6854 6699
+ 17 112
+ 6856 1
+ 17 113
= 6857 6858
+ 112 8
= 159 6860
all 6861
spec 23 5 3199
spec 6862 17 6863
spec 6859 6699 6864
+ 6854 6589
+ 6856 6596
= 6867 6857
= 6596 1
+ 51 1079
* 6870 1031
+ 51 1173
* 6872 957
= 6873 1
* 51 1031
* 1079 1031
+ 6875 6876
* 51 957
* 1173 957
+ 6878 6879
= 6880 1
+ 1031 6876
+ 957 6879
+ 957 1
= 6883 6884
spec 6787 1031 6788
refl 6882
law 6887
subst 6885 6876 6690 6886 6888
+ 1 6879
= 6880 6890
spec 56 1031 3199
refl 6877
law 6893
subst 6891 6875 1031 6892 6894
subst 6881 6882 6699 6889 6895
* 6872 1
+ 55 6786
= 6897 6898
+ 51 5
* 6900 1
+ 55 59
= 6901 6902
all 6903
spec 80 51 3199
spec 6904 1079 6905
spec 6899 1031 6906
subst 6874 6877 6699 6896 6907
= 6596 6758
= 1316 1
+ 1079 51
+ 1173 1
+ 1 1173
= 6912 6913
spec 15 1079 3199
spec 6914 51 6915
+ 1173 51
= 1 6917
= 6917 1
+ 1079 0
s 6920
+ 1173 0
s 6922
= 6923 193
add0 1079
law 6925
refl 6921
law 6927
subst 6924 6920 1079 6926 6928
addS 1079 0
law 6930
subst 6919 6921 1080 6929 6931
refl 6911
law 6933
subst 6918 6911 1080 6932 6934
subst 6910 6911 6870 6916 6935
refl 6589
law 6937
subst 6909 1080 6870 6936 6938
subst 6869 6871 6699 6908 6939
refl 6866
law 6941
subst 6868 6589 6699 6940 6942
= 6695 6673
+ 1 112
= 113 6945
spec 15 17 3199
spec 6946 5 6947
refl 6671
law 6949
subst 6944 18 6854 6948 6950
subst 6853 6866 6855 6943 6951
subst 6853 6855 6701 6865 6952
refl 6672
law 6954
subst 6852 6671 6701 6953 6955
subst 6698 6702 6694 6850 6956
subst 6697 6672 6694 6957 6955
+ 6659 6658
+ 6959 6692
+ 6665 6664
+ 6961 1
+ 6665 6720
= 6962 6963
* 112 967
+ 6965 5
+ 6966 1
+ 6965 8
= 6967 6968
all 6969
spec 23 6659 3199
spec 6970 6658 6971
spec 6964 6692 6972
+ 6959 6662
+ 6961 6668
= 6975 6962
= 6668 1
+ 761 6736
* 1031 6978
+ 794 6738
* 957 6980
= 6981 1
+ 6723 6737
+ 6726 6739
= 6984 1
+ 6689 6737
+ 6731 6739
= 6987 6733
refl 6986
law 6989
subst 6988 6737 6691 6780 6990
+ 1 6739
= 6984 6992
refl 6983
law 6994
subst 6993 6723 6689 6761 6995
subst 6985 6986 6692 6991 6996
* 957 1531
+ 6726 6743
= 6998 6999
* 1017 8
+ 6770 6814
= 7001 7002
all 7003
spec 74 1031 3199
spec 7004 761 7005
spec 7000 6736 7006
subst 6982 6983 6692 6997 7007
= 6668 6743
= 6667 1
* 6870 761
* 6872 794
= 7012 1
* 51 761
+ 7014 6781
* 51 794
+ 7016 6783
= 7017 1
+ 761 6781
+ 794 6783
= 7020 1531
refl 7019
law 7022
subst 7021 6781 6736 6789 7023
+ 1 6783
= 7017 7025
spec 56 761 3199
refl 7015
law 7028
subst 7026 7014 761 7027 7029
subst 7018 7019 6978 7024 7030
spec 6899 761 6906
subst 7013 7015 6978 7031 7032
= 6667 6851
refl 6661
law 7035
subst 7034 1080 6870 6936 7036
subst 7010 7011 6978 7033 7037
refl 6662
law 7039
subst 7009 6661 6978 7038 7040
subst 6977 6979 6692 7008 7041
refl 6974
law 7043
subst 6976 6662 6692 7042 7044
+ 1 6668
= 6669 7046
+ 1 6664
= 6720 7048
spec 15 6658 3199
spec 7049 6659 7050
refl 6663
law 7052
subst 7047 6660 6959 7051 7053
subst 6670 6974 6960 7045 7054
subst 6670 6960 6694 6973 7055
subst 6670 6694 6672 6958 7056
subst 6670 6672 6617 6688 7057
+ 1 6653
+ 7059 6655
= 7060 6669
= 1 6652
= 1 6664
= 3875 2786
imp 7064 89
all 7065
imp 7066 89
+ 2791 761
= 17 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7067 7073
imp 7074 89
* 634 2171
s 7076
= 169 7077
imp 7078 89
all 7079
imp 7080 89
* 1 7077
+ 7082 17
= 2352 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7081 7088
imp 7089 89
= 966 4993
imp 7091 89
all 7092
imp 7093 89
+ 4998 583
= 17 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7094 7100
imp 7101 89
imp 7102 89
imp 4991 7103
imp 7104 89
imp 7105 89
imp 247 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
= 6172 794
imp 7115 89
all 7116
imp 7117 89
imp 7118 191
= 1531 3935
imp 7120 89
all 7121
imp 7122 89
= 1536 3311
imp 6219 2050
imp 7125 89
imp 7126 89
imp 7124 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7123 7141
imp 7142 89
imp 7119 7143
imp 7144 89
imp 7145 2073
imp 7146 89
imp 7147 89
imp 1994 7148
imp 7149 89
imp 7150 89
imp 1977 7151
imp 7152 89
imp 7153 89
imp 7114 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 2098
imp 7169 89
imp 7170 89
imp 7090 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 1238
imp 7180 89
imp 7181 89
imp 540 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 5863 7190
all 7191
imp 7192 89
imp 7075 7193
imp 7194 89
imp 7195 89
imp 901 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
= 1042 2786
imp 7205 89
all 7206
imp 7207 89
+ 2791 435
= 17 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7208 7214
imp 7215 89
imp 7216 5972
imp 7217 89
imp 7218 89
imp 901 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
= 966 1290
imp 7228 89
all 7229
imp 7230 89
+ 1295 583
= 17 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 7231 7237
imp 7238 89
= 7 1043
imp 7240 89
all 7241
imp 7242 89
imp 7243 6277
all 7244
imp 7245 89
imp 7239 7246
imp 7247 89
imp 7248 89
imp 901 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
= 736 1290
imp 7258 89
all 7259
imp 7260 89
+ 1295 112
= 17 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7261 7267
imp 7268 89
* 634 2352
s 7270
= 169 7271
imp 7272 89
all 7273
imp 7274 89
* 1 7271
+ 7276 17
= 3631 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7275 7282
imp 7283 89
= 966 6146
imp 7285 89
all 7286
imp 7287 89
+ 6151 583
= 17 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7288 7294
imp 7295 89
imp 7296 89
imp 6144 7297
imp 7298 89
imp 7299 89
imp 247 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
+ 3321 1
= 7309 794
imp 7310 89
all 7311
imp 7312 89
imp 7313 191
= 1531 3320
imp 7315 89
all 7316
imp 7317 89
= 1536 3572
v n35
s 7320
= 169 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 286
all 7326
all 7327
s 5876
* 7329 5
s 7330
= 1042 7331
imp 7332 89
all 7333
imp 7334 89
* 1 7331
+ 7336 435
= 17 7337
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 7335 7342
imp 7343 89
imp 7344 89
imp 7328 7345
imp 7346 89
imp 7347 89
imp 247 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 2050
imp 7357 89
imp 7358 89
imp 7319 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7318 7373
imp 7374 89
imp 7314 7375
imp 7376 89
imp 7377 2073
imp 7378 89
imp 7379 89
imp 1994 7380
imp 7381 89
imp 7382 89
imp 1977 7383
imp 7384 89
imp 7385 89
imp 7308 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 2098
imp 7401 89
imp 7402 89
imp 7284 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 1238
imp 7412 89
imp 7413 89
imp 540 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7243 7422
all 7423
imp 7424 89
imp 7269 7425
imp 7426 89
imp 7427 89
imp 901 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
= 6664 6743
imp 7436 7437
imp 7257 7438
= 633 1046
imp 7440 89
all 7441
imp 7442 89
+ 1051 127
= 17 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7443 7449
imp 7450 89
= 7 1280
imp 7452 89
all 7453
imp 7454 89
= 7309 761
imp 7456 89
all 7457
imp 7458 89
imp 7459 1024
= 1026 3320
imp 7461 89
all 7462
imp 7463 89
= 1032 3572
imp 7356 1150
imp 7466 89
imp 7467 89
imp 7465 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7464 7482
imp 7483 89
imp 7460 7484
imp 7485 89
imp 7486 5036
imp 7487 89
imp 7488 89
imp 1016 7489
imp 7490 89
imp 7491 89
imp 996 7492
imp 7493 89
imp 7494 89
imp 6428 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 1238
imp 7513 89
imp 7514 89
imp 540 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7455 7523
all 7524
imp 7525 89
imp 7451 7526
imp 7527 89
imp 7528 89
imp 901 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
= 736 1046
imp 7538 89
all 7539
imp 7540 89
+ 1051 112
= 17 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
* 634 3631
s 7550
= 169 7551
imp 7552 89
all 7553
imp 7554 89
* 1 7551
+ 7556 17
= 3319 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7555 7562
imp 7563 89
= 966 6403
imp 7565 89
all 7566
imp 7567 89
+ 6408 583
= 17 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7568 7574
imp 7575 89
imp 7576 89
imp 6401 7577
imp 7578 89
imp 7579 89
imp 247 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
+ 3582 1
= 7589 794
imp 7590 89
all 7591
imp 7592 89
imp 7593 191
= 1531 3581
imp 7595 89
all 7596
imp 7597 89
= 1536 4254
v n36
s 7600
= 169 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 286
all 7606
all 7607
s 6184
* 7609 5
s 7610
= 1042 7611
imp 7612 89
all 7613
imp 7614 89
* 1 7611
+ 7616 435
= 17 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7615 7622
imp 7623 89
imp 7624 89
imp 7608 7625
imp 7626 89
imp 7627 89
imp 247 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 2050
imp 7637 89
imp 7638 89
imp 7599 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7598 7653
imp 7654 89
imp 7594 7655
imp 7656 89
imp 7657 2073
imp 7658 89
imp 7659 89
imp 1994 7660
imp 7661 89
imp 7662 89
imp 1977 7663
imp 7664 89
imp 7665 89
imp 7588 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 2098
imp 7681 89
imp 7682 89
imp 7564 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 1238
imp 7692 89
imp 7693 89
imp 540 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7455 7702
all 7703
imp 7704 89
imp 7549 7705
imp 7706 89
imp 7707 89
imp 901 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
* 5 967
= 7717 6814
imp 7716 7718
imp 7537 7719
all 7720
= 736 918
imp 7722 89
all 7723
imp 7724 89
imp 4149 1885
imp 7726 89
imp 7727 89
imp 4310 7728
imp 7729 89
imp 7730 89
imp 1016 7731
imp 7732 89
imp 7733 89
imp 996 7734
imp 7735 89
imp 7736 89
imp 4241 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
* 634 2180
s 7755
= 169 7756
imp 7757 89
all 7758
imp 7759 89
* 1 7756
+ 7761 17
= 1328 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7760 7767
imp 7768 89
= 966 4216
imp 7770 89
all 7771
imp 7772 89
+ 4221 583
= 17 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7773 7779
imp 7780 89
imp 7781 89
imp 4214 7782
imp 7783 89
imp 7784 89
imp 247 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
= 4638 794
imp 7794 89
all 7795
imp 7796 89
imp 7797 191
= 1531 2172
imp 7799 89
all 7800
imp 7801 89
= 1536 3320
imp 4685 2050
imp 7804 89
imp 7805 89
imp 7803 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7802 7820
imp 7821 89
imp 7798 7822
imp 7823 89
imp 7824 2073
imp 7825 89
imp 7826 89
imp 1994 7827
imp 7828 89
imp 7829 89
imp 1977 7830
imp 7831 89
imp 7832 89
imp 7793 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 2098
imp 7848 89
imp 7849 89
imp 7769 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
* 5 1031
* 1079 1
= 7859 7860
imp 7858 7861
imp 7754 7862
imp 7725 7863
all 7864
all 7865
all 7866
imp 3646 1885
imp 7868 89
imp 7869 89
imp 4706 7870
imp 7871 89
imp 7872 89
imp 1016 7873
imp 7874 89
imp 7875 89
imp 996 7876
imp 7877 89
imp 7878 89
imp 4637 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
* 634 1328
s 7897
= 169 7898
imp 7899 89
all 7900
imp 7901 89
* 1 7898
+ 7903 17
= 2171 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7902 7909
imp 7910 89
= 966 4612
imp 7912 89
all 7913
imp 7914 89
+ 4617 583
= 17 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7915 7921
imp 7922 89
imp 7923 89
imp 4610 7924
imp 7925 89
imp 7926 89
imp 247 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
= 5864 794
imp 7936 89
all 7937
imp 7938 89
imp 7939 191
= 1531 2353
imp 7941 89
all 7942
imp 7943 89
= 1536 3581
imp 5911 2050
imp 7946 89
imp 7947 89
imp 7945 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7944 7962
imp 7963 89
imp 7940 7964
imp 7965 89
imp 7966 2073
imp 7967 89
imp 7968 89
imp 1994 7969
imp 7970 89
imp 7971 89
imp 1977 7972
imp 7973 89
imp 7974 89
imp 7935 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 2098
imp 7990 89
imp 7991 89
imp 7911 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
* 5 957
= 8001 6786
imp 8000 8002
imp 7896 8003
imp 1775 8004
all 8005
all 8006
all 8007
= 169 5875
imp 8009 89
all 8010
imp 8011 89
imp 8012 286
all 8013
all 8014
* 4254 5
s 8016
= 927 8017
imp 8018 89
all 8019
imp 8020 89
* 1 8017
+ 8022 590
= 17 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8021 8028
imp 8029 89
imp 8030 89
imp 8015 8031
imp 8032 89
imp 8033 89
imp 247 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
= 7589 761
imp 8043 89
all 8044
imp 8045 89
imp 8046 1024
= 1026 3581
imp 8048 89
all 8049
imp 8050 89
= 1032 4254
imp 7636 1150
imp 8053 89
imp 8054 89
imp 8052 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8051 8069
imp 8070 89
imp 8047 8071
imp 8072 89
imp 8073 5214
imp 8074 89
imp 8075 89
imp 1016 8076
imp 8077 89
imp 8078 89
imp 996 8079
imp 8080 89
imp 8081 89
imp 8042 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 1238
imp 8100 89
imp 8101 89
imp 540 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 2134 8110
all 8111
imp 8112 89
imp 2130 8113
imp 8114 89
imp 8115 89
imp 901 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
* 634 3319
s 8125
= 169 8126
imp 8127 89
all 8128
imp 8129 89
* 1 8126
+ 8131 17
= 3580 8132
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 8130 8137
imp 8138 89
= 966 8017
imp 8140 89
all 8141
imp 8142 89
+ 8022 583
= 17 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8143 8149
imp 8150 89
imp 8151 89
imp 8015 8152
imp 8153 89
imp 8154 89
imp 247 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
+ 4262 1
= 8164 794
imp 8165 89
all 8166
imp 8167 89
imp 8168 191
= 1531 3311
imp 8170 89
all 8171
imp 8172 89
= 1536 4650
v n37
s 8175
= 169 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 286
all 8181
all 8182
s 7321
* 8184 5
s 8185
= 1042 8186
imp 8187 89
all 8188
imp 8189 89
* 1 8186
+ 8191 435
= 17 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8190 8197
imp 8198 89
imp 8199 89
imp 8183 8200
imp 8201 89
imp 8202 89
imp 247 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 2050
imp 8212 89
imp 8213 89
imp 8174 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8173 8228
imp 8229 89
imp 8169 8230
imp 8231 89
imp 8232 2073
imp 8233 89
imp 8234 89
imp 1994 8235
imp 8236 89
imp 8237 89
imp 1977 8238
imp 8239 89
imp 8240 89
imp 8163 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 2098
imp 8256 89
imp 8257 89
imp 8139 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 1238
imp 8267 89
imp 8268 89
imp 540 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 2134 8277
all 8278
imp 8279 89
imp 1745 8280
imp 8281 89
imp 8282 89
imp 901 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 7861
imp 8124 8292
all 8293
all 8294
imp 8008 8295
imp 4325 1885
imp 8297 89
imp 8298 89
imp 5932 8299
imp 8300 89
imp 8301 89
imp 1016 8302
imp 8303 89
imp 8304 89
imp 996 8305
imp 8306 89
imp 8307 89
imp 5018 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
* 928 1
= 2110 8326
imp 7179 8327
imp 8325 8328
imp 1775 8329
all 8330
all 8331
all 8332
= 169 6183
imp 8334 89
all 8335
imp 8336 89
imp 8337 286
all 8338
all 8339
* 4650 5
s 8341
= 927 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 590
= 17 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
imp 8355 89
imp 8340 8356
imp 8357 89
imp 8358 89
imp 247 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
= 8164 761
imp 8368 89
all 8369
imp 8370 89
imp 8371 1024
= 1026 3311
imp 8373 89
all 8374
imp 8375 89
= 1032 4650
imp 8211 1150
imp 8378 89
imp 8379 89
imp 8377 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8376 8394
imp 8395 89
imp 8372 8396
imp 8397 89
* 1172 4253
s 8399
= 7 8400
imp 8401 89
all 8402
imp 8403 89
* 1 8400
+ 8405 5
= 4649 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
imp 8413 1190
imp 8414 89
imp 8415 89
imp 8398 8416
imp 8417 89
imp 8418 89
imp 1016 8419
imp 8420 89
imp 8421 89
imp 996 8422
imp 8423 89
imp 8424 89
imp 8367 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 1238
imp 8443 89
imp 8444 89
imp 540 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 2134 8453
all 8454
imp 8455 89
imp 2130 8456
imp 8457 89
imp 8458 89
imp 901 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
* 634 3580
s 8468
= 169 8469
imp 8470 89
all 8471
imp 8472 89
* 1 8469
+ 8474 17
= 3310 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8473 8480
imp 8481 89
= 966 8342
imp 8483 89
all 8484
imp 8485 89
+ 8347 583
= 17 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8486 8492
imp 8493 89
imp 8494 89
imp 8340 8495
imp 8496 89
imp 8497 89
imp 247 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
+ 4658 1
= 8507 794
imp 8508 89
all 8509
imp 8510 89
imp 8511 191
= 1531 3572
imp 8513 89
all 8514
imp 8515 89
= 1536 5876
v n38
s 8518
= 169 8519
imp 8520 89
all 8521
imp 8522 89
imp 8523 286
all 8524
all 8525
s 7601
* 8527 5
s 8528
= 1042 8529
imp 8530 89
all 8531
imp 8532 89
* 1 8529
+ 8534 435
= 17 8535
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
imp 8533 8540
imp 8541 89
imp 8542 89
imp 8526 8543
imp 8544 89
imp 8545 89
imp 247 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 2050
imp 8555 89
imp 8556 89
imp 8517 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8516 8571
imp 8572 89
imp 8512 8573
imp 8574 89
imp 8575 2073
imp 8576 89
imp 8577 89
imp 1994 8578
imp 8579 89
imp 8580 89
imp 1977 8581
imp 8582 89
imp 8583 89
imp 8506 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 2098
imp 8599 89
imp 8600 89
imp 8482 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 1238
imp 8610 89
imp 8611 89
imp 540 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 2134 8620
all 8621
imp 8622 89
imp 1745 8623
imp 8624 89
imp 8625 89
imp 901 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
= 2470 6786
imp 8634 8635
imp 8467 8636
all 8637
all 8638
imp 8333 8639
all 8640
imp 4721 1885
imp 8642 89
imp 8643 89
imp 6240 8644
imp 8645 89
imp 8646 89
imp 1016 8647
imp 8648 89
imp 8649 89
imp 996 8650
imp 8651 89
imp 8652 89
imp 6171 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 7411 2112
imp 8670 8671
imp 1775 8672
all 8673
all 8674
all 8675
= 169 7320
imp 8677 89
all 8678
imp 8679 89
imp 8680 286
all 8681
all 8682
* 5876 5
s 8684
= 927 8685
imp 8686 89
all 8687
imp 8688 89
* 1 8685
+ 8690 590
= 17 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8689 8696
imp 8697 89
imp 8698 89
imp 8683 8699
imp 8700 89
imp 8701 89
imp 247 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
= 8507 761
imp 8711 89
all 8712
imp 8713 89
imp 8714 1024
= 1026 3572
imp 8716 89
all 8717
imp 8718 89
= 1032 5876
imp 8554 1150
imp 8721 89
imp 8722 89
imp 8720 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8719 8737
imp 8738 89
imp 8715 8739
imp 8740 89
* 1172 4649
s 8742
= 7 8743
imp 8744 89
all 8745
imp 8746 89
* 1 8743
+ 8748 5
= 5875 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8747 8754
imp 8755 89
imp 8756 1190
imp 8757 89
imp 8758 89
imp 8741 8759
imp 8760 89
imp 8761 89
imp 1016 8762
imp 8763 89
imp 8764 89
imp 996 8765
imp 8766 89
imp 8767 89
imp 8710 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 1238
imp 8786 89
imp 8787 89
imp 540 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 2134 8796
all 8797
imp 8798 89
imp 2130 8799
imp 8800 89
imp 8801 89
imp 901 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
* 634 3310
s 8811
= 169 8812
imp 8813 89
all 8814
imp 8815 89
* 1 8812
+ 8817 17
= 3571 8818
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
imp 8816 8823
imp 8824 89
= 966 8685
imp 8826 89
all 8827
imp 8828 89
+ 8690 583
= 17 8830
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
imp 8829 8835
imp 8836 89
imp 8837 89
imp 8683 8838
imp 8839 89
imp 8840 89
imp 247 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
+ 5884 1
= 8850 794
imp 8851 89
all 8852
imp 8853 89
imp 8854 191
= 1531 4254
imp 8856 89
all 8857
imp 8858 89
= 1536 6184
v n39
s 8861
= 169 8862
imp 8863 89
all 8864
imp 8865 89
imp 8866 286
all 8867
all 8868
s 8176
* 8870 5
s 8871
= 1042 8872
imp 8873 89
all 8874
imp 8875 89
* 1 8872
+ 8877 435
= 17 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8876 8883
imp 8884 89
imp 8885 89
imp 8869 8886
imp 8887 89
imp 8888 89
imp 247 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 2050
imp 8898 89
imp 8899 89
imp 8860 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8859 8914
imp 8915 89
imp 8855 8916
imp 8917 89
imp 8918 2073
imp 8919 89
imp 8920 89
imp 1994 8921
imp 8922 89
imp 8923 89
imp 1977 8924
imp 8925 89
imp 8926 89
imp 8849 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 2098
imp 8942 89
imp 8943 89
imp 8825 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 1238
imp 8953 89
imp 8954 89
imp 540 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 2134 8963
all 8964
imp 8965 89
imp 1745 8966
imp 8967 89
imp 8968 89
imp 901 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 2472
imp 8810 8978
all 8979
all 8980
imp 8676 8981
all 8982
all 8983
imp 5033 1885
imp 8985 89
imp 8986 89
imp 1868 8987
imp 8988 89
imp 8989 89
imp 1016 8990
imp 8991 89
imp 8992 89
imp 996 8993
imp 8994 89
imp 8995 89
imp 6428 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 7564 2101
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9021 2112
imp 9013 9022
imp 1775 9023
all 9024
all 9025
all 9026
= 169 7600
imp 9028 89
all 9029
imp 9030 89
imp 9031 286
all 9032
all 9033
* 6184 5
s 9035
= 927 9036
imp 9037 89
all 9038
imp 9039 89
* 1 9036
+ 9041 590
= 17 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 9040 9047
imp 9048 89
imp 9049 89
imp 9034 9050
imp 9051 89
imp 9052 89
imp 247 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
* 1172 5875
s 9062
= 7 9063
imp 9064 89
all 9065
imp 9066 89
* 1 9063
+ 9068 5
= 6183 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9067 9074
imp 9075 89
imp 9076 1190
imp 9077 89
imp 9078 89
imp 2230 9079
imp 9080 89
imp 9081 89
imp 1016 9082
imp 9083 89
imp 9084 89
imp 996 9085
imp 9086 89
imp 9087 89
imp 9061 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 1238
imp 9106 89
imp 9107 89
imp 540 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 2134 9116
all 9117
imp 9118 89
imp 2130 9119
imp 9120 89
imp 9121 89
imp 901 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
* 634 3571
s 9131
= 169 9132
imp 9133 89
all 9134
imp 9135 89
* 1 9132
+ 9137 17
= 4253 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9136 9143
imp 9144 89
imp 9145 2436
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 1238
imp 9154 89
imp 9155 89
imp 540 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 2134 9164
all 9165
imp 9166 89
imp 1745 9167
imp 9168 89
imp 9169 89
imp 901 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 2472
imp 9130 9179
all 9180
all 9181
imp 9027 9182
all 9183
all 9184
all 9185
imp 5211 1885
imp 9187 89
imp 9188 89
imp 1868 9189
imp 9190 89
imp 9191 89
imp 1016 9192
imp 9193 89
imp 9194 89
imp 996 9195
imp 9196 89
imp 9197 89
imp 1799 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 8139 2101
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 2112
imp 9215 9224
imp 1775 9225
all 9226
all 9227
all 9228
* 1172 6183
s 9230
= 7 9231
imp 9232 89
all 9233
imp 9234 89
* 1 9231
+ 9236 5
= 7320 9237
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
imp 9235 9242
imp 9243 89
imp 9244 1190
imp 9245 89
imp 9246 89
imp 2230 9247
imp 9248 89
imp 9249 89
imp 1016 9250
imp 9251 89
imp 9252 89
imp 996 9253
imp 9254 89
imp 9255 89
imp 2158 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 1238
imp 9274 89
imp 9275 89
imp 540 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 2134 9284
all 9285
imp 9286 89
imp 2130 9287
imp 9288 89
imp 9289 89
imp 901 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
* 634 4253
s 9299
= 169 9300
imp 9301 89
all 9302
imp 9303 89
* 1 9300
+ 9305 17
= 4649 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9304 9311
imp 9312 89
imp 9313 2436
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 1238
imp 9322 89
imp 9323 89
imp 540 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 2134 9332
all 9333
imp 9334 89
imp 1745 9335
imp 9336 89
imp 9337 89
imp 901 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 2472
imp 9298 9347
all 9348
all 9349
imp 9229 9350
all 9351
all 9352
all 9353
all 9354
= 4649 1876
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 1874 9360
imp 9361 89
imp 9362 1885
imp 9363 89
imp 9364 89
imp 1868 9365
imp 9366 89
imp 9367 89
imp 1016 9368
imp 9369 89
imp 9370 89
imp 996 9371
imp 9372 89
imp 9373 89
imp 1799 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
= 3310 1922
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 1920 9396
imp 9397 89
imp 9398 2101
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9406 2112
imp 9391 9407
imp 1775 9408
all 9409
all 9410
all 9411
= 7600 2238
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 2236 9417
imp 9418 89
imp 9419 1190
imp 9420 89
imp 9421 89
imp 2230 9422
imp 9423 89
imp 9424 89
imp 1016 9425
imp 9426 89
imp 9427 89
imp 996 9428
imp 9429 89
imp 9430 89
imp 2158 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 1238
imp 9449 89
imp 9450 89
imp 540 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 2134 9459
all 9460
imp 9461 89
imp 2130 9462
imp 9463 89
imp 9464 89
imp 901 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
= 5875 2307
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
imp 2305 9478
imp 9479 89
imp 9480 2436
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 1238
imp 9489 89
imp 9490 89
imp 540 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 2134 9499
all 9500
imp 9501 89
imp 1745 9502
imp 9503 89
imp 9504 89
imp 901 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 2472
imp 9473 9514
all 9515
all 9516
imp 9412 9517
all 9518
all 9519
all 9520
all 9521
all 9522
mp 2484 3199 3199
spec 2483 1385 9524
spec 9523 928 9525
spec 9355 1173 9526
spec 9186 1079 9527
spec 8984 1031 9528
spec 8641 761 9529
spec 8296 1079 9530
+ 1080 1
= 9532 3709
imp 9533 89
all 9534
imp 9535 89
+ 3714 1079
= 17 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 9536 9542
imp 9543 89
imp 9544 89
imp 3707 9545
imp 9546 89
imp 9547 89
imp 247 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
+ 2339 1
= 9557 1338
imp 9558 89
all 9559
imp 9560 89
+ 1343 1385
= 17 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9561 9567
imp 9568 89
imp 9569 89
imp 1335 9570
imp 9571 89
imp 9572 89
imp 247 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
+ 1288 1
= 9582 1043
imp 9583 89
all 9584
imp 9585 89
= 633 1043
imp 9587 89
all 9588
imp 9589 89
+ 1044 1
= 9591 1280
imp 9592 89
all 9593
imp 9594 89
imp 7797 1024
imp 4685 1598
imp 9597 89
imp 9598 89
imp 7803 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 7802 9613
imp 9614 89
imp 9596 9615
imp 9616 89
* 1620 3631
s 9618
= 7 9619
imp 9620 89
all 9621
imp 9622 89
* 1 9619
+ 9624 5
= 3319 9625
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
imp 9623 9630
imp 9631 89
= 590 82
imp 9633 89
imp 9632 9634
imp 9635 89
imp 9636 89
imp 9617 9637
imp 9638 89
imp 9639 89
imp 1016 9640
imp 9641 89
imp 9642 89
imp 1524 9643
imp 9644 89
imp 9645 89
imp 4637 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
* 844 1328
s 9664
= 169 9665
imp 9666 89
all 9667
imp 9668 89
* 1 9665
+ 9670 17
= 2171 9671
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 9669 9676
imp 9677 89
= 5864 967
imp 9679 89
all 9680
imp 9681 89
imp 9682 191
= 2558 2353
imp 9684 89
all 9685
imp 9686 89
= 2563 3581
imp 2622 2047
imp 9689 89
imp 9690 89
imp 5911 9691
imp 9692 89
imp 9693 89
imp 9688 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9687 9708
imp 9709 89
imp 9683 9710
imp 9711 89
imp 9712 2073
imp 9713 89
imp 9714 89
imp 1994 9715
imp 9716 89
imp 9717 89
imp 3229 9718
imp 9719 89
imp 9720 89
imp 7935 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
= 112 64
imp 9736 89
imp 9735 9737
imp 9738 89
imp 9739 89
imp 9678 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
= 9582 4784
imp 9749 89
all 9750
imp 9751 89
+ 4789 918
= 17 9753
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 9752 9758
imp 9759 89
imp 9760 89
imp 4782 9761
imp 9762 89
imp 9763 89
imp 247 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
= 736 1338
imp 9773 89
all 9774
imp 9775 89
+ 1343 112
= 17 9777
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
imp 9776 9782
imp 9783 89
imp 9784 89
imp 1335 9785
imp 9786 89
imp 9787 89
imp 247 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
* 1173 5
= 70 9797
imp 9796 9798
imp 9772 9799
imp 9748 9800
imp 9663 9801
imp 9595 9802
imp 9590 9803
= 1042 1280
imp 9805 89
all 9806
imp 9807 89
+ 1812 1
= 9809 1034
imp 9810 89
all 9811
imp 9812 89
imp 9682 1024
imp 5911 2625
imp 9815 89
imp 9816 89
imp 9688 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9687 9831
imp 9832 89
imp 9814 9833
imp 9834 89
* 968 3319
s 9836
= 7 9837
imp 9838 89
all 9839
imp 9840 89
* 1 9837
+ 9842 5
= 3580 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 9841 9848
imp 9849 89
imp 9850 2663
imp 9851 89
imp 9852 89
imp 9835 9853
imp 9854 89
imp 9855 89
imp 1016 9856
imp 9857 89
imp 9858 89
imp 2551 9859
imp 9860 89
imp 9861 89
imp 5018 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
* 926 2171
s 9880
= 169 9881
imp 9882 89
all 9883
imp 9884 89
* 1 9881
+ 9886 17
= 2352 9887
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
imp 9885 9892
imp 9893 89
= 6172 1031
imp 9895 89
all 9896
imp 9897 89
imp 9898 191
= 2771 3935
imp 9900 89
all 9901
imp 9902 89
= 2776 3311
imp 6219 2814
imp 9905 89
imp 9906 89
imp 9904 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9903 9921
imp 9922 89
imp 9899 9923
imp 9924 89
imp 9925 2073
imp 9926 89
imp 9927 89
imp 1994 9928
imp 9929 89
imp 9930 89
imp 2765 9931
imp 9932 89
imp 9933 89
imp 7114 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 2860
imp 9949 89
imp 9950 89
imp 9894 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
= 736 4784
imp 9960 89
all 9961
imp 9962 89
+ 4789 112
= 17 9964
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 9963 9969
imp 9970 89
imp 9971 89
imp 4782 9972
imp 9973 89
imp 9974 89
imp 247 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 2941
imp 3794 9984
imp 9959 9985
imp 9879 9986
imp 9813 9987
imp 9808 9988
all 9989
= 966 1034
imp 9991 89
all 9992
imp 9993 89
+ 1336 1
= 9995 2180
imp 9996 89
all 9997
imp 9998 89
= 966 2740
imp 10000 89
all 10001
imp 10002 89
+ 2745 583
= 17 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10003 10009
imp 10010 89
imp 10011 89
imp 2738 10012
imp 10013 89
imp 10014 89
imp 247 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 9898 1024
imp 2811 1147
imp 10025 89
imp 10026 89
imp 6219 10027
imp 10028 89
imp 10029 89
imp 9904 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 9903 10044
imp 10045 89
imp 10024 10046
imp 10047 89
* 1496 3580
s 10049
= 7 10050
imp 10051 89
all 10052
imp 10053 89
* 1 10050
+ 10055 5
= 3310 10056
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10054 10061
imp 10062 89
= 794 82
imp 10064 89
imp 10063 10065
imp 10066 89
imp 10067 89
imp 10048 10068
imp 10069 89
imp 10070 89
imp 1016 10071
imp 10072 89
imp 10073 89
imp 10023 10074
imp 10075 89
imp 10076 89
imp 6171 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
= 169 4136
imp 10095 89
all 10096
imp 10097 89
+ 4141 17
= 3631 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 10098 10104
imp 10105 89
= 169 929
imp 10107 89
all 10108
imp 10109 89
imp 10110 286
all 10111
all 10112
= 1042 5720
imp 10114 89
all 10115
imp 10116 89
+ 5725 435
= 17 10118
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 10117 10123
imp 10124 89
imp 10125 89
imp 10113 10126
imp 10127 89
imp 10128 89
imp 247 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
= 7309 957
imp 10138 89
all 10139
imp 10140 89
imp 10141 191
= 6884 3320
imp 10143 89
all 10144
imp 10145 89
+ 1173 112
= 10147 3572
= 633 1290
imp 10149 89
all 10150
imp 10151 89
+ 1295 127
= 17 10153
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 10152 10158
imp 10159 89
imp 10160 89
imp 1287 10161
imp 10162 89
imp 10163 89
imp 247 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 2047
imp 10173 89
imp 10174 89
imp 7356 10175
imp 10176 89
imp 10177 89
imp 10148 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10146 10192
imp 10193 89
imp 10142 10194
imp 10195 89
imp 10196 2073
imp 10197 89
imp 10198 89
imp 1994 10199
imp 10200 89
imp 10201 89
imp 10137 10202
imp 10203 89
imp 10204 89
imp 7308 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 2860
imp 10220 89
imp 10221 89
imp 10106 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
= 736 3272
imp 10231 89
all 10232
imp 10233 89
+ 3277 112
= 17 10235
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
imp 10234 10240
imp 10241 89
imp 10242 89
imp 3270 10243
imp 10244 89
imp 10245 89
imp 247 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
= 2471 2940
imp 10254 10255
imp 4509 10256
imp 10230 10257
imp 10094 10258
imp 9999 10259
imp 9994 10260
all 10261
all 10262
= 927 2180
imp 10264 89
all 10265
imp 10266 89
+ 2181 1
= 10268 1328
imp 10269 89
all 10270
imp 10271 89
= 966 5720
imp 10273 89
all 10274
imp 10275 89
+ 5725 583
= 17 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 10276 10282
imp 10283 89
imp 10284 89
imp 10113 10285
imp 10286 89
imp 10287 89
imp 247 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10141 1024
imp 10172 1147
imp 10298 89
imp 10299 89
imp 7356 10300
imp 10301 89
imp 10302 89
imp 10148 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 10146 10317
imp 10318 89
imp 10297 10319
imp 10320 89
* 958 3310
s 10322
= 7 10323
imp 10324 89
all 10325
imp 10326 89
* 1 10323
+ 10328 5
= 3571 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 10327 10334
imp 10335 89
imp 10336 2663
imp 10337 89
imp 10338 89
imp 10321 10339
imp 10340 89
imp 10341 89
imp 1016 10342
imp 10343 89
imp 10344 89
imp 10296 10345
imp 10346 89
imp 10347 89
imp 6428 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
= 169 9619
imp 10366 89
all 10367
imp 10368 89
+ 9624 17
= 3319 10370
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
imp 10369 10375
imp 10376 89
= 169 2339
imp 10378 89
all 10379
imp 10380 89
imp 10381 286
all 10382
all 10383
= 1042 5791
imp 10385 89
all 10386
imp 10387 89
+ 5796 435
= 17 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 10388 10394
imp 10395 89
imp 10396 89
imp 10384 10397
imp 10398 89
imp 10399 89
imp 247 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
= 7589 1017
imp 10409 89
all 10410
imp 10411 89
imp 10412 191
+ 1017 1
= 10414 3581
imp 10415 89
all 10416
imp 10417 89
+ 928 112
= 10419 4254
imp 7451 89
imp 1041 10421
imp 10422 89
imp 10423 89
imp 247 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10432 2047
imp 10433 89
imp 10434 89
imp 7636 10435
imp 10436 89
imp 10437 89
imp 10420 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10418 10452
imp 10453 89
imp 10413 10454
imp 10455 89
imp 10456 2073
imp 10457 89
imp 10458 89
imp 1994 10459
imp 10460 89
imp 10461 89
imp 10408 10462
imp 10463 89
imp 10464 89
imp 7588 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 2860
imp 10480 89
imp 10481 89
imp 10377 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
= 736 4078
imp 10491 89
all 10492
imp 10493 89
+ 4083 112
= 17 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10494 10500
imp 10501 89
imp 10502 89
imp 4076 10503
imp 10504 89
imp 10505 89
imp 247 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 2941
imp 5636 10515
imp 10490 10516
imp 10365 10517
imp 10272 10518
imp 10267 10519
all 10520
all 10521
all 10522
= 1042 1328
imp 10524 89
all 10525
imp 10526 89
+ 2361 1
= 10528 2171
imp 10529 89
all 10530
imp 10531 89
= 7589 967
imp 10533 89
all 10534
imp 10535 89
imp 10536 1024
= 2558 3581
imp 10538 89
all 10539
imp 10540 89
= 2563 4254
imp 7636 2625
imp 10543 89
imp 10544 89
imp 10542 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10541 10559
imp 10560 89
imp 10537 10561
imp 10562 89
* 968 3571
s 10564
= 7 10565
imp 10566 89
all 10567
imp 10568 89
* 1 10565
+ 10570 5
= 4253 10571
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
imp 10569 10576
imp 10577 89
imp 10578 2663
imp 10579 89
imp 10580 89
imp 10563 10581
imp 10582 89
imp 10583 89
imp 1016 10584
imp 10585 89
imp 10586 89
imp 2551 10587
imp 10588 89
imp 10589 89
imp 8042 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
* 926 3319
s 10608
= 169 10609
imp 10610 89
all 10611
imp 10612 89
* 1 10609
+ 10614 17
= 3580 10615
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10613 10620
imp 10621 89
= 8164 1031
imp 10623 89
all 10624
imp 10625 89
imp 10626 191
= 2771 3311
imp 10628 89
all 10629
imp 10630 89
= 2776 4650
imp 8211 2814
imp 10633 89
imp 10634 89
imp 10632 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10631 10649
imp 10650 89
imp 10627 10651
imp 10652 89
imp 10653 2073
imp 10654 89
imp 10655 89
imp 1994 10656
imp 10657 89
imp 10658 89
imp 2765 10659
imp 10660 89
imp 10661 89
imp 8163 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 2860
imp 10677 89
imp 10678 89
imp 10622 10679
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
= 736 3534
imp 10688 89
all 10689
imp 10690 89
+ 3539 112
= 17 10692
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
imp 10691 10697
imp 10698 89
imp 10699 89
imp 3532 10700
imp 10701 89
imp 10702 89
imp 247 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 2941
imp 6043 10712
imp 10687 10713
imp 10607 10714
imp 10532 10715
imp 10527 10716
all 10717
all 10718
all 10719
all 10720
= 966 2352
imp 10722 89
all 10723
imp 10724 89
* 968 4253
s 10726
= 7 10727
imp 10728 89
all 10729
imp 10730 89
* 1 10727
+ 10732 5
= 4649 10733
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
imp 10731 10738
imp 10739 89
imp 10740 2663
imp 10741 89
imp 10742 89
imp 2646 10743
imp 10744 89
imp 10745 89
imp 1016 10746
imp 10747 89
imp 10748 89
imp 2551 10749
imp 10750 89
imp 10751 89
imp 8367 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
* 926 3580
s 10770
= 169 10771
imp 10772 89
all 10773
imp 10774 89
* 1 10771
+ 10776 17
= 3310 10777
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
imp 10775 10782
imp 10783 89
imp 10784 2863
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
= 633 4612
imp 10793 89
all 10794
imp 10795 89
+ 4617 127
= 17 10797
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 10796 10802
imp 10803 89
imp 10804 89
imp 4610 10805
imp 10806 89
imp 10807 89
imp 247 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 10816 2942
imp 10792 10817
imp 10769 10818
imp 10725 10819
imp 2489 10820
all 10821
all 10822
all 10823
all 10824
all 10825
* 968 4649
s 10827
= 7 10828
imp 10829 89
all 10830
imp 10831 89
* 1 10828
+ 10833 5
= 5875 10834
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10832 10839
imp 10840 89
imp 10841 2663
imp 10842 89
imp 10843 89
imp 2646 10844
imp 10845 89
imp 10846 89
imp 1016 10847
imp 10848 89
imp 10849 89
imp 2551 10850
imp 10851 89
imp 10852 89
imp 2517 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
* 926 3310
s 10871
= 169 10872
imp 10873 89
all 10874
imp 10875 89
* 1 10872
+ 10877 17
= 3571 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 10876 10883
imp 10884 89
imp 10885 2863
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 2943
imp 10870 10894
imp 2493 10895
imp 2489 10896
all 10897
all 10898
all 10899
all 10900
all 10901
all 10902
= 6183 2654
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 2652 10908
imp 10909 89
imp 10910 2663
imp 10911 89
imp 10912 89
imp 2646 10913
imp 10914 89
imp 10915 89
imp 1016 10916
imp 10917 89
imp 10918 89
imp 2551 10919
imp 10920 89
imp 10921 89
imp 2517 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
= 4253 2700
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 2698 10944
imp 10945 89
imp 10946 2863
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 2943
imp 10939 10955
imp 2493 10956
imp 2489 10957
all 10958
all 10959
all 10960
all 10961
all 10962
all 10963
all 10964
mp 2956 3199 3199
spec 2955 1280 10966
spec 10965 1043 10967
spec 10903 918 10968
spec 10826 1385 10969
spec 10721 17 10970
spec 10523 5 10971
spec 10263 1 10972
spec 9990 1079 10973
spec 9804 1031 10974
mp 7725 10975 3199
mp 9586 10976 3199
mp 7754 10977 3199
mp 7858 10978 3199
mp 9581 10979 3199
mp 9556 10980 3199
intro 10981
intro 10982
intro 10983
gen 10984
gen 10985
gen 10986
mp 7867 9531 10987
spec 7721 17 10988
spec 7439 435 10989
mp 7227 10990 3199
mp 7204 10991 3199
refl 6658
law 10993
subst 7063 6658 6647 10992 10994
refl 6647
law 10996
subst 7062 6647 6658 10995 10997
+ 6720 6655
= 10999 6669
= 1 6653
= 1 6665
+ 1496 1
= 11003 2786
imp 11004 89
all 11005
imp 11006 89
+ 2791 1031
= 17 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11007 11013
imp 11014 89
imp 11015 89
imp 2784 11016
imp 11017 89
imp 11018 89
imp 247 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
= 9532 1290
imp 11028 89
all 11029
imp 11030 89
+ 1295 1079
= 17 11032
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
imp 11031 11037
imp 11038 89
imp 11039 89
imp 1287 11040
imp 11041 89
imp 11042 89
imp 247 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
* 1316 1385
s 11052
= 1019 11053
imp 11054 89
all 11055
imp 11056 89
* 1 11053
+ 11058 1017
= 918 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 11057 11064
imp 11065 89
imp 6082 1885
imp 11067 89
imp 11068 89
imp 6067 11069
imp 11070 89
imp 11071 89
imp 1016 11072
imp 11073 89
imp 11074 89
imp 6007 11075
imp 11076 89
imp 11077 89
imp 3915 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
= 1317 928
imp 11096 89
all 11097
imp 11098 89
+ 929 1
= 11100 1385
imp 11101 89
all 11102
imp 11103 89
= 966 2364
imp 11105 89
all 11106
imp 11107 89
+ 2369 583
= 17 11109
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 11108 11114
imp 11115 89
imp 11116 89
imp 2360 11117
imp 11118 89
imp 11119 89
imp 247 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
= 3299 1034
imp 11129 89
all 11130
imp 11131 89
imp 11132 1024
+ 1034 1
= 11134 1336
imp 11135 89
all 11136
imp 11137 89
+ 2171 112
= 11139 2172
imp 10816 1147
imp 11141 89
imp 11142 89
imp 3348 11143
imp 11144 89
imp 11145 89
imp 11140 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 11138 11160
imp 11161 89
imp 11133 11162
imp 11163 89
* 1336 1328
s 11165
= 7 11166
imp 11167 89
all 11168
imp 11169 89
* 1 11166
+ 11171 5
= 2171 11172
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
imp 11170 11177
imp 11178 89
imp 11179 9634
imp 11180 89
imp 11181 89
imp 11164 11182
imp 11183 89
imp 11184 89
imp 1016 11185
imp 11186 89
imp 11187 89
imp 11128 11188
imp 11189 89
imp 11190 89
imp 4103 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
* 929 918
s 11209
= 7 11210
imp 11211 89
all 11212
imp 11213 89
* 1 11210
+ 11215 5
= 1043 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 11214 11221
imp 11222 89
= 1317 1046
imp 11224 89
all 11225
imp 11226 89
+ 1051 1173
= 17 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11227 11233
imp 11234 89
imp 11235 89
imp 1041 11236
imp 11237 89
imp 11238 89
imp 247 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
+ 958 1
= 11248 1290
imp 11249 89
all 11250
imp 11251 89
+ 1295 957
= 17 11253
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 11252 11258
imp 11259 89
imp 11260 89
imp 1287 11261
imp 11262 89
imp 11263 89
imp 247 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
= 6665 6743
imp 11272 11273
imp 11247 11274
imp 11223 11275
imp 11208 11276
imp 11104 11277
= 9557 918
imp 11279 89
all 11280
imp 11281 89
= 966 4460
imp 11283 89
all 11284
imp 11285 89
+ 4465 583
= 17 11287
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
imp 11286 11292
imp 11293 89
imp 11294 89
imp 4457 11295
imp 11296 89
imp 11297 89
imp 247 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
= 3560 2180
imp 11307 89
all 11308
imp 11309 89
imp 11310 1024
+ 2180 1
= 11312 2181
imp 11313 89
all 11314
imp 11315 89
+ 2352 112
= 11317 2353
= 633 4993
imp 11319 89
all 11320
imp 11321 89
+ 4998 127
= 17 11323
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 11322 11328
imp 11329 89
imp 11330 89
imp 4991 11331
imp 11332 89
imp 11333 89
imp 247 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
imp 11342 1147
imp 11343 89
imp 11344 89
imp 3609 11345
imp 11346 89
imp 11347 89
imp 11318 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11316 11362
imp 11363 89
imp 11311 11364
imp 11365 89
* 2181 2171
s 11367
= 7 11368
imp 11369 89
all 11370
imp 11371 89
* 1 11368
+ 11373 5
= 2352 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 11372 11379
imp 11380 89
imp 11381 2663
imp 11382 89
imp 11383 89
imp 11366 11384
imp 11385 89
imp 11386 89
imp 1016 11387
imp 11388 89
imp 11389 89
imp 11306 11390
imp 11391 89
imp 11392 89
imp 3559 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
* 2339 1043
s 11411
= 7 11412
imp 11413 89
all 11414
imp 11415 89
* 1 11412
+ 11417 5
= 1280 11418
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 11416 11423
imp 11424 89
= 11100 3709
imp 11426 89
all 11427
imp 11428 89
+ 3714 928
= 17 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 11429 11435
imp 11436 89
imp 11437 89
imp 3707 11438
imp 11439 89
imp 11440 89
imp 247 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
= 148 6814
imp 10432 11450
imp 11449 11451
imp 11425 11452
imp 11410 11453
imp 11282 11454
all 11455
= 966 4830
imp 11457 89
all 11458
imp 11459 89
+ 4835 583
= 17 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11460 11466
imp 11467 89
imp 11468 89
imp 4827 11469
imp 11470 89
imp 11471 89
imp 247 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
= 4242 1328
imp 11481 89
all 11482
imp 11483 89
imp 11484 1024
+ 1328 1
= 11486 2361
imp 11487 89
all 11488
imp 11489 89
+ 3631 112
= 11491 3935
= 633 6146
imp 11493 89
all 11494
imp 11495 89
+ 6151 127
= 17 11497
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 11496 11502
imp 11503 89
imp 11504 89
imp 6144 11505
imp 11506 89
imp 11507 89
imp 247 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 1147
imp 11517 89
imp 11518 89
imp 4289 11519
imp 11520 89
imp 11521 89
imp 11492 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11490 11536
imp 11537 89
imp 11485 11538
imp 11539 89
* 2361 2352
s 11541
= 7 11542
imp 11543 89
all 11544
imp 11545 89
* 1 11542
+ 11547 5
= 3631 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11546 11553
imp 11554 89
imp 11555 10065
imp 11556 89
imp 11557 89
imp 11540 11558
imp 11559 89
imp 11560 89
imp 1016 11561
imp 11562 89
imp 11563 89
imp 11480 11564
imp 11565 89
imp 11566 89
imp 4241 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
* 1288 1280
s 11585
= 7 11586
imp 11587 89
all 11588
imp 11589 89
* 1 11586
+ 11591 5
= 1034 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 11590 11597
imp 11598 89
= 633 3709
imp 11600 89
all 11601
imp 11602 89
+ 3714 127
= 17 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11603 11609
imp 11610 89
imp 11611 89
imp 3707 11612
imp 11613 89
imp 11614 89
imp 247 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
* 127 5
= 11624 70
imp 11623 11625
imp 1363 11626
imp 11599 11627
imp 11584 11628
imp 9586 11629
all 11630
all 11631
= 966 3938
imp 11633 89
all 11634
imp 11635 89
+ 3943 583
= 17 11637
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
imp 11636 11642
imp 11643 89
imp 11644 89
imp 3934 11645
imp 11646 89
imp 11647 89
imp 247 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
= 4638 2171
imp 11657 89
all 11658
imp 11659 89
imp 11660 1024
+ 2171 1
= 11662 2172
imp 11663 89
all 11664
imp 11665 89
+ 3319 112
= 11667 3320
= 633 6403
imp 11669 89
all 11670
imp 11671 89
+ 6408 127
= 17 11673
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
imp 11672 11678
imp 11679 89
imp 11680 89
imp 6401 11681
imp 11682 89
imp 11683 89
imp 247 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11692 1147
imp 11693 89
imp 11694 89
imp 4685 11695
imp 11696 89
imp 11697 89
imp 11668 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 11666 11712
imp 11713 89
imp 11661 11714
imp 11715 89
* 2172 3631
s 11717
= 7 11718
imp 11719 89
all 11720
imp 11721 89
* 1 11718
+ 11723 5
= 3319 11724
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 11722 11729
imp 11730 89
imp 11731 2663
imp 11732 89
imp 11733 89
imp 11716 11734
imp 11735 89
imp 11736 89
imp 1016 11737
imp 11738 89
imp 11739 89
imp 11656 11740
imp 11741 89
imp 11742 89
imp 4637 11743
imp 11744 89
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
= 1042 4784
imp 11761 89
all 11762
imp 11763 89
+ 4789 435
= 17 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 11764 11770
imp 11771 89
imp 11772 89
imp 4782 11773
imp 11774 89
imp 11775 89
imp 247 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
= 633 1338
imp 11785 89
all 11786
imp 11787 89
+ 1343 127
= 17 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11788 11794
imp 11795 89
imp 11796 89
imp 1335 11797
imp 11798 89
imp 11799 89
imp 247 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 3141
imp 11784 11809
imp 5675 11810
imp 11760 11811
imp 9595 11812
all 11813
all 11814
all 11815
= 1042 1034
imp 11817 89
all 11818
imp 11819 89
imp 3023 9853
imp 11821 89
imp 11822 89
imp 1016 11823
imp 11824 89
imp 11825 89
imp 2551 11826
imp 11827 89
imp 11828 89
imp 5018 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
= 7 7756
imp 11847 89
all 11848
imp 11849 89
+ 7761 5
= 1328 11851
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
imp 11850 11856
imp 11857 89
= 1042 3272
imp 11859 89
all 11860
imp 11861 89
+ 3277 435
= 17 11863
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 11862 11868
imp 11869 89
imp 11870 89
imp 3270 11871
imp 11872 89
imp 11873 89
imp 247 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 3142
imp 11858 11883
imp 11846 11884
imp 11820 11885
all 11886
all 11887
all 11888
all 11889
* 968 3580
s 11891
= 7 11892
imp 11893 89
all 11894
imp 11895 89
* 1 11892
+ 11897 5
= 3310 11898
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
imp 11896 11903
imp 11904 89
imp 11905 2663
imp 11906 89
imp 11907 89
imp 3023 11908
imp 11909 89
imp 11910 89
imp 1016 11911
imp 11912 89
imp 11913 89
imp 2551 11914
imp 11915 89
imp 11916 89
imp 1488 11917
imp 11918 89
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
= 7 7898
imp 11935 89
all 11936
imp 11937 89
+ 7903 5
= 2171 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 11938 11944
imp 11945 89
imp 11946 3143
imp 11934 11947
imp 2489 11948
all 11949
all 11950
all 11951
all 11952
all 11953
= 3571 3031
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 3029 11959
imp 11960 89
imp 11961 2663
imp 11962 89
imp 11963 89
imp 3023 11964
imp 11965 89
imp 11966 89
imp 1016 11967
imp 11968 89
imp 11969 89
imp 2551 11970
imp 11971 89
imp 11972 89
imp 1488 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
= 2352 3075
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 3073 11995
imp 11996 89
imp 11997 3143
imp 11990 11998
imp 2489 11999
all 12000
all 12001
all 12002
all 12003
all 12004
all 12005
mp 3154 3199 3199
spec 3153 1385 12007
spec 12006 928 12008
spec 11954 1173 12009
spec 11890 1079 12010
spec 11816 5 12011
spec 11632 1031 12012
spec 11456 761 12013
spec 11278 957 12014
mp 11099 12015 3199
mp 11095 12016 3199
mp 11066 12017 3199
mp 11051 12018 3199
mp 11027 12019 3199
refl 6659
law 12021
subst 11002 6659 6648 12020 12022
refl 6648
law 12024
subst 11001 6648 6659 12023 12025
+ 6666 6743
= 12027 6669
* 2339 1031
s 12029
+ 12030 1
= 12031 2573
imp 12032 89
all 12033
imp 12034 89
+ 2578 12029
= 17 12036
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 12035 12041
imp 12042 89
imp 12043 89
imp 2571 12044
imp 12045 89
imp 12046 89
imp 247 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
= 1525 2573
imp 12056 89
all 12057
imp 12058 89
+ 2578 967
= 17 12060
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
imp 12059 12065
imp 12066 89
imp 12067 89
imp 2571 12068
imp 12069 89
imp 12070 89
imp 247 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
= 11003 1822
imp 12080 89
all 12081
imp 12082 89
+ 1827 1031
= 17 12084
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
imp 12083 12089
imp 12090 89
imp 12091 89
imp 1819 12092
imp 12093 89
imp 12094 89
imp 247 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
= 736 1822
imp 12104 89
all 12105
imp 12106 89
+ 1827 112
= 17 12108
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
imp 12107 12113
imp 12114 89
imp 12115 89
imp 1819 12116
imp 12117 89
imp 12118 89
imp 247 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
= 761 1
imp 12127 12128
imp 12103 12129
= 633 2016
imp 12131 89
all 12132
imp 12133 89
+ 2021 127
= 17 12135
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 12134 12140
imp 12141 89
imp 12142 89
imp 2013 12143
imp 12144 89
imp 12145 89
imp 247 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
= 736 2016
imp 12155 89
all 12156
imp 12157 89
+ 2021 112
= 17 12159
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 12158 12164
imp 12165 89
imp 12166 89
imp 2013 12167
imp 12168 89
imp 12169 89
imp 247 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 104
imp 12154 12179
all 12180
spec 3171 1080 3199
spec 12181 590 12182
spec 12130 6661 12183
mp 12079 12184 3199
imp 7269 89
imp 1287 12186
imp 12187 89
imp 12188 89
imp 247 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
* 1288 112
s 12198
+ 12199 1
= 12200 1822
imp 12201 89
all 12202
imp 12203 89
+ 1827 12198
= 17 12205
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 12204 12210
imp 12211 89
imp 12212 89
imp 1819 12213
imp 12214 89
imp 12215 89
imp 247 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12197 12224
spec 884 1079 3199
spec 12225 761 12226
mp 11027 12227 3199
mp 12055 12185 12228
subst 6582 590 6661 12229 6584
subst 12028 6661 590 12230 7053
subst 11000 6659 6648 12026 12231
subst 7061 6658 6647 10998 12232
subst 6657 6663 6617 7058 12233
* 435 1031
* 590 1031
+ 12236 6648
+ 12235 12237
= 1 6656
+ 12235 6648
+ 12240 12236
* 583 957
+ 12242 6653
* 761 957
+ 12243 12244
= 12245 1
+ 6648 12236
+ 12235 12247
+ 6653 12244
+ 12242 12249
+ 12242 1
= 12250 12251
+ 6653 1
= 12253 7059
spec 15 6648 3199
spec 12254 12236 12255
refl 12248
law 12257
subst 12252 12247 12237 12256 12258
+ 12243 1
+ 12242 12253
= 12260 12261
* 590 1017
+ 12263 5
+ 12264 1
+ 12263 8
= 12265 12266
all 12267
spec 23 12235 3199
spec 12268 6648 12269
spec 12262 12236 12270
subst 12246 12248 12238 12259 12271
+ 12240 6650
+ 12243 6655
= 12274 12260
spec 6759 590 6760
refl 12273
law 12277
subst 12275 6650 12236 12276 12278
+ 1 6655
= 6656 12280
= 6654 7059
spec 6759 435 6760
refl 6649
law 12284
subst 12282 6647 12235 12283 12285
refl 6651
law 12287
subst 12281 6649 12240 12286 12288
subst 6657 12273 12241 12279 12289
subst 6657 12241 12238 12272 12290
subst 12239 6651 12238 12291 12288
+ 590 957
+ 435 12293
* 1031 12294
+ 761 1017
+ 583 12296
* 957 12297
= 12298 1
* 1031 12293
+ 6647 12300
* 957 12296
+ 6652 12302
= 12303 1
+ 12235 12300
+ 12242 12302
= 12306 12251
= 12302 1
+ 6650 6648
+ 6655 6653
= 12310 7059
refl 12309
law 12312
subst 12311 6650 12236 12276 12313
* 957 1026
+ 6655 6743
= 12315 12316
spec 7004 590 7005
spec 12317 957 12318
subst 12308 12309 12237 12314 12319
refl 12305
law 12321
subst 12307 12300 12237 12320 12322
+ 1 12302
= 12303 12324
refl 12301
law 12326
subst 12325 6647 12235 12283 12327
subst 12304 12305 12238 12323 12328
+ 583 1
* 957 12330
+ 6652 6743
= 12331 12332
spec 7004 435 7005
spec 12333 12293 12334
subst 12299 12301 12238 12329 12335
= 6645 6743
= 6644 1
+ 435 590
+ 957 12339
+ 583 761
+ 1017 12341
= 12342 1
+ 957 590
+ 435 12344
+ 1017 761
+ 583 12346
= 12347 12330
+ 1 1017
= 10414 12349
spec 15 957 3199
spec 12350 590 12351
refl 12345
law 12353
subst 12348 12344 12293 12352 12354
+ 1017 12330
+ 583 10414
= 12356 12357
+ 1079 8
+ 1079 1
+ 5 12360
= 12359 12361
all 12362
spec 34 957 3199
spec 12363 435 12364
spec 12358 590 12365
subst 12343 12345 12294 12355 12366
= 6644 10414
+ 1 761
= 1026 12369
spec 15 590 3199
spec 12370 435 12371
refl 6641
law 12373
subst 12368 6640 12339 12372 12374
subst 12338 12340 12294 12367 12375
refl 6642
law 12377
subst 12337 6641 12294 12376 12378
subst 6646 12295 12238 12336 12379
subst 6646 12238 6651 12292 12380
subst 6646 6651 6617 12234 12381
= 6743 6645
= 1 6637
refl 6635
law 12385
subst 12384 6635 6641 3199 12386
subst 12383 6641 6635 12387 12378
subst 6639 6642 6617 12382 12388
* 583 1031
+ 12390 6629
= 1 6638
+ 583 1017
* 1031 12393
+ 590 1079
* 957 12395
= 12396 1
+ 1 6632
= 6633 12398
spec 6759 583 6760
refl 6630
law 12401
subst 12399 6628 12390 12400 12402
+ 590 1
* 957 12404
+ 6631 6743
= 12405 12406
spec 7004 583 7005
spec 12407 1017 12408
subst 12397 6630 12391 12403 12409
= 6638 6743
+ 1 1079
= 12360 12412
spec 15 1017 3199
spec 12413 583 12414
refl 6636
law 12416
subst 12411 6635 12393 12415 12417
subst 6639 12394 12391 12410 12418
subst 12392 6636 12391 12419 12417
subst 6634 12391 6636 12420 12403
subst 6634 6636 6617 12389 12421
+ 1 6625
= 12423 6633
= 1 6624
= 5717 2786
imp 12426 89
all 12427
imp 12428 89
+ 2791 794
= 17 12430
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
imp 12429 12435
imp 12436 89
imp 7564 7171
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 1238
imp 12446 89
imp 12447 89
imp 540 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 5863 12456
all 12457
imp 12458 89
imp 12437 12459
imp 12460 89
imp 12461 89
imp 901 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
= 927 2786
imp 12471 89
all 12472
imp 12473 89
+ 2791 590
= 17 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12474 12480
imp 12481 89
imp 5932 5036
imp 12483 89
imp 12484 89
imp 1016 12485
imp 12486 89
imp 12487 89
imp 996 12488
imp 12489 89
imp 12490 89
imp 5018 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12508 1238
imp 12509 89
imp 12510 89
imp 540 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
imp 5863 12519
all 12520
imp 12521 89
imp 12482 12522
imp 12523 89
imp 12524 89
imp 901 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
= 3875 1290
imp 12534 89
all 12535
imp 12536 89
+ 1295 761
= 17 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12537 12543
imp 12544 89
imp 6240 5214
imp 12546 89
imp 12547 89
imp 1016 12548
imp 12549 89
imp 12550 89
imp 996 12551
imp 12552 89
imp 12553 89
imp 6171 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 12571 1238
imp 12572 89
imp 12573 89
imp 540 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 7243 12582
all 12583
imp 12584 89
imp 12545 12585
imp 12586 89
imp 12587 89
imp 901 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 8139 7403
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12604 1238
imp 12605 89
imp 12606 89
imp 540 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 7243 12615
all 12616
imp 12617 89
imp 7269 12618
imp 12619 89
imp 12620 89
imp 901 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
= 6624 6743
imp 12629 12630
imp 12596 12631
imp 7486 8416
imp 12633 89
imp 12634 89
imp 1016 12635
imp 12636 89
imp 12637 89
imp 996 12638
imp 12639 89
imp 12640 89
imp 6428 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12658 1238
imp 12659 89
imp 12660 89
imp 540 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 7455 12669
all 12670
imp 12671 89
imp 7451 12672
imp 12673 89
imp 12674 89
imp 901 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 8482 7683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 1238
imp 12692 89
imp 12693 89
imp 540 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
all 12700
imp 12701 89
imp 7455 12702
all 12703
imp 12704 89
imp 7549 12705
imp 12706 89
imp 12707 89
imp 901 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 7718
imp 12683 12717
all 12718
imp 4310 8299
imp 12720 89
imp 12721 89
imp 1016 12722
imp 12723 89
imp 12724 89
imp 996 12725
imp 12726 89
imp 12727 89
imp 4241 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 7090 7850
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 7861
imp 12745 12754
imp 7725 12755
all 12756
all 12757
all 12758
imp 4706 8644
imp 12760 89
imp 12761 89
imp 1016 12762
imp 12763 89
imp 12764 89
imp 996 12765
imp 12766 89
imp 12767 89
imp 4637 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 7284 7992
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 12793 8002
imp 12785 12794
imp 1775 12795
all 12796
all 12797
all 12798
imp 8073 8759
imp 12800 89
imp 12801 89
imp 1016 12802
imp 12803 89
imp 12804 89
imp 996 12805
imp 12806 89
imp 12807 89
imp 8042 12808
imp 12809 89
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 12825 1238
imp 12826 89
imp 12827 89
imp 540 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 2134 12836
all 12837
imp 12838 89
imp 2130 12839
imp 12840 89
imp 12841 89
imp 901 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 8825 8258
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 1238
imp 12859 89
imp 12860 89
imp 540 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 2134 12869
all 12870
imp 12871 89
imp 1745 12872
imp 12873 89
imp 12874 89
imp 901 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 12883 7861
imp 12850 12884
all 12885
all 12886
imp 12799 12887
imp 5932 8987
imp 12889 89
imp 12890 89
imp 1016 12891
imp 12892 89
imp 12893 89
imp 996 12894
imp 12895 89
imp 12896 89
imp 5018 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12445 8327
imp 12914 12915
imp 1775 12916
all 12917
all 12918
all 12919
imp 8398 9079
imp 12921 89
imp 12922 89
imp 1016 12923
imp 12924 89
imp 12925 89
imp 996 12926
imp 12927 89
imp 12928 89
imp 8367 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 12946 1238
imp 12947 89
imp 12948 89
imp 540 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 2134 12957
all 12958
imp 12959 89
imp 2130 12960
imp 12961 89
imp 12962 89
imp 901 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 9145 8601
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 1238
imp 12980 89
imp 12981 89
imp 540 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 2134 12990
all 12991
imp 12992 89
imp 1745 12993
imp 12994 89
imp 12995 89
imp 901 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 8635
imp 12971 13005
all 13006
all 13007
imp 12920 13008
all 13009
imp 6240 9189
imp 13011 89
imp 13012 89
imp 1016 13013
imp 13014 89
imp 13015 89
imp 996 13016
imp 13017 89
imp 13018 89
imp 6171 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 12604 2112
imp 13036 13037
imp 1775 13038
all 13039
all 13040
all 13041
imp 8741 9247
imp 13043 89
imp 13044 89
imp 1016 13045
imp 13046 89
imp 13047 89
imp 996 13048
imp 13049 89
imp 13050 89
imp 8710 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 13068 1238
imp 13069 89
imp 13070 89
imp 540 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 2134 13079
all 13080
imp 13081 89
imp 2130 13082
imp 13083 89
imp 13084 89
imp 901 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 9313 8944
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 1238
imp 13102 89
imp 13103 89
imp 540 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 2134 13112
all 13113
imp 13114 89
imp 1745 13115
imp 13116 89
imp 13117 89
imp 901 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13126 2472
imp 13093 13127
all 13128
all 13129
imp 13042 13130
all 13131
all 13132
imp 8413 1885
imp 13134 89
imp 13135 89
imp 1868 13136
imp 13137 89
imp 13138 89
imp 1016 13139
imp 13140 89
imp 13141 89
imp 996 13142
imp 13143 89
imp 13144 89
imp 6428 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 8482 2101
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 13170 2112
imp 13162 13171
imp 1775 13172
all 13173
all 13174
all 13175
* 1172 7320
s 13177
= 7 13178
imp 13179 89
all 13180
imp 13181 89
* 1 13178
+ 13183 5
= 7600 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13182 13189
imp 13190 89
imp 13191 1190
imp 13192 89
imp 13193 89
imp 2230 13194
imp 13195 89
imp 13196 89
imp 1016 13197
imp 13198 89
imp 13199 89
imp 996 13200
imp 13201 89
imp 13202 89
imp 9061 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
imp 13220 1238
imp 13221 89
imp 13222 89
imp 540 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
imp 2134 13231
all 13232
imp 13233 89
imp 2130 13234
imp 13235 89
imp 13236 89
imp 901 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
* 634 4649
s 13246
= 169 13247
imp 13248 89
all 13249
imp 13250 89
* 1 13247
+ 13252 17
= 5875 13253
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
imp 13251 13258
imp 13259 89
imp 13260 2436
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 1238
imp 13269 89
imp 13270 89
imp 540 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 2134 13279
all 13280
imp 13281 89
imp 1745 13282
imp 13283 89
imp 13284 89
imp 901 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13293 2472
imp 13245 13294
all 13295
all 13296
imp 13176 13297
all 13298
all 13299
all 13300
imp 8756 1885
imp 13302 89
imp 13303 89
imp 1868 13304
imp 13305 89
imp 13306 89
imp 1016 13307
imp 13308 89
imp 13309 89
imp 996 13310
imp 13311 89
imp 13312 89
imp 1799 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 8825 2101
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 13338 2112
imp 13330 13339
imp 1775 13340
all 13341
all 13342
all 13343
* 1172 7600
s 13345
= 7 13346
imp 13347 89
all 13348
imp 13349 89
* 1 13346
+ 13351 5
= 8175 13352
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 13350 13357
imp 13358 89
imp 13359 1190
imp 13360 89
imp 13361 89
imp 2230 13362
imp 13363 89
imp 13364 89
imp 1016 13365
imp 13366 89
imp 13367 89
imp 996 13368
imp 13369 89
imp 13370 89
imp 2158 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
imp 13388 1238
imp 13389 89
imp 13390 89
imp 540 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 2134 13399
all 13400
imp 13401 89
imp 2130 13402
imp 13403 89
imp 13404 89
imp 901 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
* 634 5875
s 13414
= 169 13415
imp 13416 89
all 13417
imp 13418 89
* 1 13415
+ 13420 17
= 6183 13421
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 13419 13426
imp 13427 89
imp 13428 2436
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
imp 13436 1238
imp 13437 89
imp 13438 89
imp 540 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 2134 13447
all 13448
imp 13449 89
imp 1745 13450
imp 13451 89
imp 13452 89
imp 901 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
imp 13461 2472
imp 13413 13462
all 13463
all 13464
imp 13344 13465
all 13466
all 13467
all 13468
all 13469
= 6183 1876
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 1874 13475
imp 13476 89
imp 13477 1885
imp 13478 89
imp 13479 89
imp 1868 13480
imp 13481 89
imp 13482 89
imp 1016 13483
imp 13484 89
imp 13485 89
imp 996 13486
imp 13487 89
imp 13488 89
imp 1799 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
= 4253 1922
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 1920 13511
imp 13512 89
imp 13513 2101
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13521 2112
imp 13506 13522
imp 1775 13523
all 13524
all 13525
all 13526
= 8518 2238
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
imp 2236 13532
imp 13533 89
imp 13534 1190
imp 13535 89
imp 13536 89
imp 2230 13537
imp 13538 89
imp 13539 89
imp 1016 13540
imp 13541 89
imp 13542 89
imp 996 13543
imp 13544 89
imp 13545 89
imp 2158 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13563 1238
imp 13564 89
imp 13565 89
imp 540 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 2134 13574
all 13575
imp 13576 89
imp 2130 13577
imp 13578 89
imp 13579 89
imp 901 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
= 7320 2307
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
imp 2305 13593
imp 13594 89
imp 13595 2436
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
imp 13603 1238
imp 13604 89
imp 13605 89
imp 540 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 2134 13614
all 13615
imp 13616 89
imp 1745 13617
imp 13618 89
imp 13619 89
imp 901 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 2472
imp 13588 13629
all 13630
all 13631
imp 13527 13632
all 13633
all 13634
all 13635
all 13636
all 13637
spec 2483 1043 9524
spec 13638 918 13639
spec 13470 1173 13640
spec 13301 1079 13641
spec 13133 1031 13642
spec 13010 761 13643
spec 12888 1079 13644
* 1620 3580
s 13646
= 7 13647
imp 13648 89
all 13649
imp 13650 89
* 1 13647
+ 13652 5
= 3310 13653
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
imp 13651 13658
imp 13659 89
imp 13660 9634
imp 13661 89
imp 13662 89
imp 9617 13663
imp 13664 89
imp 13665 89
imp 1016 13666
imp 13667 89
imp 13668 89
imp 1524 13669
imp 13670 89
imp 13671 89
imp 4637 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
* 844 2352
s 13690
= 169 13691
imp 13692 89
all 13693
imp 13694 89
* 1 13691
+ 13696 17
= 3631 13697
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
imp 13695 13702
imp 13703 89
imp 13704 9740
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13712 9800
imp 13689 13713
imp 9595 13714
imp 9590 13715
* 968 3310
s 13717
= 7 13718
imp 13719 89
all 13720
imp 13721 89
* 1 13718
+ 13723 5
= 3571 13724
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 13722 13729
imp 13730 89
imp 13731 2663
imp 13732 89
imp 13733 89
imp 9835 13734
imp 13735 89
imp 13736 89
imp 1016 13737
imp 13738 89
imp 13739 89
imp 2551 13740
imp 13741 89
imp 13742 89
imp 5018 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
* 926 3631
s 13761
= 169 13762
imp 13763 89
all 13764
imp 13765 89
* 1 13762
+ 13767 17
= 3319 13768
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 13766 13773
imp 13774 89
imp 13775 9951
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 9985
imp 13760 13784
imp 9813 13785
imp 9808 13786
all 13787
* 1496 3571
s 13789
= 7 13790
imp 13791 89
all 13792
imp 13793 89
* 1 13790
+ 13795 5
= 4253 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13794 13801
imp 13802 89
imp 13803 10065
imp 13804 89
imp 13805 89
imp 10048 13806
imp 13807 89
imp 13808 89
imp 1016 13809
imp 13810 89
imp 13811 89
imp 10023 13812
imp 13813 89
imp 13814 89
imp 6171 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
= 169 4312
imp 13833 89
all 13834
imp 13835 89
+ 4317 17
= 3580 13837
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 13836 13842
imp 13843 89
imp 13844 10222
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 10257
imp 13832 13853
imp 9999 13854
imp 9994 13855
all 13856
all 13857
* 958 4253
s 13859
= 7 13860
imp 13861 89
all 13862
imp 13863 89
* 1 13860
+ 13865 5
= 4649 13866
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 13864 13871
imp 13872 89
imp 13873 2663
imp 13874 89
imp 13875 89
imp 10321 13876
imp 13877 89
imp 13878 89
imp 1016 13879
imp 13880 89
imp 13881 89
imp 10296 13882
imp 13883 89
imp 13884 89
imp 6428 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
= 169 13647
imp 13903 89
all 13904
imp 13905 89
+ 13652 17
= 3310 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13906 13912
imp 13913 89
imp 13914 10482
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 10516
imp 13902 13923
imp 10272 13924
imp 10267 13925
all 13926
all 13927
all 13928
imp 10563 10844
imp 13930 89
imp 13931 89
imp 1016 13932
imp 13933 89
imp 13934 89
imp 2551 13935
imp 13936 89
imp 13937 89
imp 8042 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 10885 10679
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 13963 10713
imp 13955 13964
imp 10532 13965
imp 10527 13966
all 13967
all 13968
all 13969
all 13970
* 968 5875
s 13972
= 7 13973
imp 13974 89
all 13975
imp 13976 89
* 1 13973
+ 13978 5
= 6183 13979
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
imp 13977 13984
imp 13985 89
imp 13986 2663
imp 13987 89
imp 13988 89
imp 2646 13989
imp 13990 89
imp 13991 89
imp 1016 13992
imp 13993 89
imp 13994 89
imp 2551 13995
imp 13996 89
imp 13997 89
imp 8367 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
* 926 3571
s 14016
= 169 14017
imp 14018 89
all 14019
imp 14020 89
* 1 14017
+ 14022 17
= 4253 14023
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
imp 14021 14028
imp 14029 89
imp 14030 2863
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 14038 10817
imp 14015 14039
imp 10725 14040
imp 2489 14041
all 14042
all 14043
all 14044
all 14045
all 14046
* 968 6183
s 14048
= 7 14049
imp 14050 89
all 14051
imp 14052 89
* 1 14049
+ 14054 5
= 7320 14055
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 14053 14060
imp 14061 89
imp 14062 2663
imp 14063 89
imp 14064 89
imp 2646 14065
imp 14066 89
imp 14067 89
imp 1016 14068
imp 14069 89
imp 14070 89
imp 2551 14071
imp 14072 89
imp 14073 89
imp 2517 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
* 926 4253
s 14092
= 169 14093
imp 14094 89
all 14095
imp 14096 89
* 1 14093
+ 14098 17
= 4649 14099
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 14097 14104
imp 14105 89
imp 14106 2863
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
imp 14114 2943
imp 14091 14115
imp 2493 14116
imp 2489 14117
all 14118
all 14119
all 14120
all 14121
all 14122
all 14123
= 7600 2654
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
imp 2652 14129
imp 14130 89
imp 14131 2663
imp 14132 89
imp 14133 89
imp 2646 14134
imp 14135 89
imp 14136 89
imp 1016 14137
imp 14138 89
imp 14139 89
imp 2551 14140
imp 14141 89
imp 14142 89
imp 2517 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
= 5875 2700
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
imp 2698 14165
imp 14166 89
imp 14167 2863
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 14175 2943
imp 14160 14176
imp 2493 14177
imp 2489 14178
all 14179
all 14180
all 14181
all 14182
all 14183
all 14184
all 14185
spec 2955 2180 10966
spec 14186 1034 14187
spec 14124 918 14188
spec 14047 1385 14189
spec 13971 17 14190
spec 13929 5 14191
spec 13858 1 14192
spec 13788 1079 14193
spec 13716 1031 14194
mp 7725 14195 3199
mp 9586 14196 3199
mp 12745 14197 3199
mp 12753 14198 3199
mp 9581 14199 3199
mp 9556 14200 3199
intro 14201
intro 14202
intro 14203
gen 14204
gen 14205
gen 14206
mp 12759 13645 14207
spec 12719 127 14208
spec 12632 583 14209
mp 12533 14210 3199
mp 12470 14211 3199
refl 6621
law 14213
subst 12425 6621 6628 14212 14214
+ 6631 1
= 14216 6633
= 1 6625
* 1316 1043
s 14219
= 9532 14220
imp 14221 89
all 14222
imp 14223 89
* 1 14220
+ 14225 1079
= 1280 14226
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
imp 14224 14231
imp 14232 89
* 1812 2171
s 14234
= 7 14235
imp 14236 89
all 14237
imp 14238 89
* 1 14235
+ 14240 5
= 2352 14241
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 14239 14246
imp 14247 89
imp 14248 2663
imp 14249 89
imp 14250 89
imp 6067 14251
imp 14252 89
imp 14253 89
imp 1016 14254
imp 14255 89
imp 14256 89
imp 6007 14257
imp 14258 89
imp 14259 89
imp 3915 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
* 1336 2352
s 14278
= 7 14279
imp 14280 89
all 14281
imp 14282 89
* 1 14279
+ 14284 5
= 3631 14285
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
imp 14283 14290
imp 14291 89
imp 14292 10065
imp 14293 89
imp 14294 89
imp 11164 14295
imp 14296 89
imp 14297 89
imp 1016 14298
imp 14299 89
imp 14300 89
imp 11128 14301
imp 14302 89
imp 14303 89
imp 4103 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
* 929 1280
s 14322
= 7 14323
imp 14324 89
all 14325
imp 14326 89
* 1 14323
+ 14328 5
= 1034 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14327 14334
imp 14335 89
= 6625 6743
imp 11272 14337
imp 11247 14338
imp 14336 14339
imp 14321 14340
imp 11104 14341
* 2181 3631
s 14343
= 7 14344
imp 14345 89
all 14346
imp 14347 89
* 1 14344
+ 14349 5
= 3319 14350
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 14348 14355
imp 14356 89
= 967 82
imp 14358 89
imp 14357 14359
imp 14360 89
imp 14361 89
imp 11366 14362
imp 14363 89
imp 14364 89
imp 1016 14365
imp 14366 89
imp 14367 89
imp 11306 14368
imp 14369 89
imp 14370 89
imp 3559 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
* 435 5
= 14389 6814
imp 10432 14390
imp 11449 14391
imp 3833 14392
imp 14388 14393
imp 11282 14394
all 14395
* 2361 3319
s 14397
= 7 14398
imp 14399 89
all 14400
imp 14401 89
* 1 14398
+ 14403 5
= 3580 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
imp 14402 14409
imp 14410 89
= 1031 82
imp 14412 89
imp 14411 14413
imp 14414 89
imp 14415 89
imp 11540 14416
imp 14417 89
imp 14418 89
imp 1016 14419
imp 14420 89
imp 14421 89
imp 11480 14422
imp 14423 89
imp 14424 89
imp 4241 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
* 583 5
= 14443 70
imp 11623 14444
imp 1363 14445
imp 4548 14446
imp 14442 14447
imp 9586 14448
all 14449
all 14450
* 2172 3580
s 14452
= 7 14453
imp 14454 89
all 14455
imp 14456 89
* 1 14453
+ 14458 5
= 3310 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 14457 14464
imp 14465 89
imp 14466 2663
imp 14467 89
imp 14468 89
imp 11716 14469
imp 14470 89
imp 14471 89
imp 1016 14472
imp 14473 89
imp 14474 89
imp 11656 14475
imp 14476 89
imp 14477 89
imp 4637 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
* 1044 1328
s 14496
= 7 14497
imp 14498 89
all 14499
imp 14500 89
* 1 14497
+ 14502 5
= 2171 14503
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
imp 14501 14508
imp 14509 89
imp 14510 11810
imp 14495 14511
imp 9595 14512
all 14513
all 14514
all 14515
imp 3023 13734
imp 14517 89
imp 14518 89
imp 1016 14519
imp 14520 89
imp 14521 89
imp 2551 14522
imp 14523 89
imp 14524 89
imp 5018 14525
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
= 7 7077
imp 14543 89
all 14544
imp 14545 89
+ 7082 5
= 2352 14547
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 14546 14552
imp 14553 89
imp 14554 11883
imp 14542 14555
imp 11820 14556
all 14557
all 14558
all 14559
all 14560
imp 3023 10581
imp 14562 89
imp 14563 89
imp 1016 14564
imp 14565 89
imp 14566 89
imp 2551 14567
imp 14568 89
imp 14569 89
imp 1488 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
= 7 7271
imp 14588 89
all 14589
imp 14590 89
+ 7276 5
= 3631 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14591 14597
imp 14598 89
imp 14599 3143
imp 14587 14600
imp 2489 14601
all 14602
all 14603
all 14604
all 14605
all 14606
= 4649 3031
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
imp 3029 14612
imp 14613 89
imp 14614 2663
imp 14615 89
imp 14616 89
imp 3023 14617
imp 14618 89
imp 14619 89
imp 1016 14620
imp 14621 89
imp 14622 89
imp 2551 14623
imp 14624 89
imp 14625 89
imp 1488 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
= 3319 3075
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 3073 14648
imp 14649 89
imp 14650 3143
imp 14643 14651
imp 2489 14652
all 14653
all 14654
all 14655
all 14656
all 14657
all 14658
spec 3153 1043 12007
spec 14659 918 14660
spec 14607 1173 14661
spec 14561 1079 14662
spec 14516 112 14663
spec 14451 1031 14664
spec 14396 761 14665
spec 14342 1017 14666
mp 11099 14667 3199
mp 14277 14668 3199
mp 14233 14669 3199
mp 11051 14670 3199
mp 11027 14671 3199
refl 6622
law 14673
subst 14218 6622 6629 14672 14674
subst 14217 6629 6622 14675 12402
subst 12424 6628 6621 14215 14676
subst 6627 6630 6617 12422 14677
+ 6622 6621
= 1 6626
+ 6624 1
+ 1 6624
= 14681 14682
spec 15 6621 3199
spec 14683 6622 14684
refl 6623
law 14686
subst 14680 6623 14679 14685 14687
+ 112 127
* 14689 761
+ 127 435
* 14691 1
+ 2471 2111
= 14692 14693
* 546 1
+ 2111 59
= 14695 14696
all 14697
spec 80 112 3199
spec 14698 127 14699
spec 14694 761 14700
= 6619 6851
+ 435 1
+ 1 435
= 14703 14704
spec 15 127 3199
spec 14705 112 14706
refl 6616
law 14708
subst 14702 6615 14689 14707 14709
subst 6620 14690 14679 14701 14710
subst 6620 14679 6623 14688 14711
subst 6620 6623 6617 14678 14712
= 6851 6619
= 1 1031
refl 967
law 14716
subst 14715 967 6615 3199 14717
subst 14714 6615 967 14718 14709
subst 6614 6616 6617 14713 14719
subst 6612 761 193 3199 14720
mp 6594 6609 14721
mp 6591 3199 14722
intro 14723
gen 14724
mp 6515 6588 14725
intro 14726
dne 14727
intro 14728
mp 5705 3199 3199
intro 14730
intro 14731
mp 5707 3199 14732
intro 14733
dne 14734
mp 5705 14729 14735
intro 14736
mp 5704 3199 3199
intro 14738
intro 14739
mp 5707 3199 14740
intro 14741
dne 14742
mp 5704 14737 14743
intro 14744
mp 5708 3199 3199
intro 14746
intro 14747
mp 5710 3199 14748
intro 14749
dne 14750
mp 5708 14745 14751
intro 14752
mp 5566 3199 3199
intro 14754
intro 14755
mp 5710 3199 14756
intro 14757
dne 14758
mp 5566 14753 14759
intro 14760
mp 5711 14761 3199
mp 6512 3199 14762
intro 14763
gen 14764
mp 5713 3199 14765
intro 14766
dne 14767
mp 6509 3199 14768
intro 14769
gen 14770
mp 5716 6506 14771
intro 14772
dne 14773
intro 14774
mp 3863 3199 3199
intro 14776
intro 14777
mp 3865 3199 14778
intro 14779
dne 14780
mp 3863 14775 14781
intro 14782
mp 3862 3199 3199
intro 14784
intro 14785
mp 3865 3199 14786
intro 14787
dne 14788
mp 3862 14783 14789
intro 14790
mp 3866 3199 3199
intro 14792
intro 14793
mp 3868 3199 14794
intro 14795
dne 14796
mp 3866 14791 14797
intro 14798
mp 3700 3199 3199
intro 14800
intro 14801
mp 3868 3199 14802
intro 14803
dne 14804
mp 3700 14799 14805
intro 14806
mp 3869 14807 3199
mp 5511 3199 14808
intro 14809
gen 14810
mp 3871 3199 14811
intro 14812
dne 14813
mp 5508 3199 14814
intro 14815
gen 14816
mp 3874 5505 14817
intro 14818
dne 14819
intro 14820
mp 3491 3199 3199
intro 14822
intro 14823
mp 3493 3199 14824
intro 14825
dne 14826
mp 3491 14821 14827
intro 14828
mp 3488 3199 3199
intro 14830
intro 14831
mp 3493 3199 14832
intro 14833
dne 14834
mp 3488 14829 14835
intro 14836
mp 3494 3199 3199
intro 14838
intro 14839
mp 3496 3199 14840
intro 14841
dne 14842
mp 3494 14837 14843
intro 14844
mp 3428 3199 3199
intro 14846
intro 14847
mp 3496 3199 14848
intro 14849
dne 14850
mp 3428 14845 14851
intro 14852
mp 3497 3199 3199
intro 14854
intro 14855
mp 3499 3199 14856
intro 14857
dne 14858
mp 3497 14853 14859
intro 14860
mp 3229 3199 3199
intro 14862
intro 14863
mp 3499 3199 14864
intro 14865
dne 14866
mp 3229 14861 14867
intro 14868
mp 3500 14869 3199
mp 3521 3199 14870
intro 14871
gen 14872
mp 3502 3199 14873
intro 14874
dne 14875
mp 3518 3199 14876
intro 14877
gen 14878
mp 3505 3199 14879
intro 14880
dne 14881
mp 3515 3199 14882
intro 14883
gen 14884
mp 3508 3199 14885
intro 14886
dne 14887
intro 14888
mp 3509 3199 3199
intro 14890
intro 14891
mp 3511 3199 14892
intro 14893
dne 14894
mp 3509 14889 14895
intro 14896
mp 3205 3199 3199
intro 14898
intro 14899
mp 3511 3199 14900
intro 14901
dne 14902
mp 3205 14897 14903
intro 14904
* 926 794
s 14906
= 1042 14907
imp 14908 89
all 14909
imp 14910 89
* 1 14907
+ 14912 435
= 967 14913
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
imp 14911 14918
imp 14919 89
* 926 1031
s 14921
= 966 14922
imp 14923 89
all 14924
imp 14925 89
* 1 14922
+ 14927 583
= 957 14928
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 14926 14933
imp 14934 89
= 927 926
imp 14936 89
all 14937
imp 14938 89
= 3875 1172
imp 14940 89
all 14941
imp 14942 89
* 1172 957
s 14944
= 927 14945
imp 14946 89
all 14947
imp 14948 89
* 1 14945
+ 14950 590
= 1017 14951
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
imp 14949 14956
imp 14957 89
* 1172 967
s 14959
= 7 14960
imp 14961 89
all 14962
imp 14963 89
* 1 14960
+ 14965 5
= 1031 14966
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
imp 14964 14971
imp 14972 89
* 583 1
= 14974 0
= 633 1463
imp 14976 89
all 14977
imp 14978 89
+ 1468 127
= 17 14980
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 14979 14985
imp 14986 89
= 7 1079
imp 14988 89
all 14989
imp 14990 89
= 966 4078
imp 14992 89
all 14993
imp 14994 89
+ 4083 583
= 17 14996
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
imp 14995 15001
imp 15002 89
imp 15003 89
imp 4076 15004
imp 15005 89
imp 15006 89
imp 247 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
= 3560 794
imp 15016 89
all 15017
imp 15018 89
imp 15019 191
= 1531 2181
imp 15021 89
all 15022
imp 15023 89
= 1536 2353
imp 3609 2050
imp 15026 89
imp 15027 89
imp 15025 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15024 15042
imp 15043 89
imp 15020 15044
imp 15045 89
imp 15046 2073
imp 15047 89
imp 15048 89
imp 1994 15049
imp 15050 89
imp 15051 89
imp 1977 15052
imp 15053 89
imp 15054 89
imp 15015 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 15069 2098
imp 15070 89
imp 15071 89
imp 7769 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 15080 1238
imp 15081 89
imp 15082 89
imp 540 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 14991 15091
all 15092
imp 15093 89
imp 14987 15094
imp 15095 89
imp 15096 89
imp 901 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
= 736 1463
imp 15106 89
all 15107
imp 15108 89
+ 1468 112
= 17 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 15109 15115
imp 15116 89
* 634 1280
s 15118
= 169 15119
imp 15120 89
all 15121
imp 15122 89
* 1 15119
+ 15124 17
= 1034 15125
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
imp 15123 15130
imp 15131 89
imp 15132 15072
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 1238
imp 15141 89
imp 15142 89
imp 540 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 14991 15151
all 15152
imp 15153 89
imp 15117 15154
imp 15155 89
imp 15156 89
imp 901 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
+ 794 5
+ 112 25
= 15166 15167
imp 15168 89
imp 15165 15169
imp 15170 89
imp 15171 89
imp 15105 15172
imp 15173 89
imp 15174 89
imp 2765 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 14975 15187
imp 15188 89
imp 14973 15189
imp 14958 15190
imp 14943 15191
= 5717 1620
imp 15193 89
all 15194
imp 15195 89
* 1620 1017
s 15197
= 169 15198
imp 15199 89
all 15200
imp 15201 89
* 1 15198
+ 15203 17
= 1079 15204
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
imp 15202 15209
imp 15210 89
* 1620 1031
s 15212
= 7 15213
imp 15214 89
all 15215
imp 15216 89
* 1 15213
+ 15218 5
= 957 15219
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 15217 15224
imp 15225 89
= 59 0
= 966 3534
imp 15228 89
all 15229
imp 15230 89
+ 3539 583
= 17 15232
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 15231 15237
imp 15238 89
imp 15239 89
imp 3532 15240
imp 15241 89
imp 15242 89
imp 247 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
= 4242 794
imp 15252 89
all 15253
imp 15254 89
imp 15255 191
= 1531 2361
imp 15257 89
all 15258
imp 15259 89
= 1536 3935
imp 4289 2050
imp 15262 89
imp 15263 89
imp 15261 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15260 15278
imp 15279 89
imp 15256 15280
imp 15281 89
imp 15282 2073
imp 15283 89
imp 15284 89
imp 1994 15285
imp 15286 89
imp 15287 89
imp 1977 15288
imp 15289 89
imp 15290 89
imp 15251 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 15305 2098
imp 15306 89
imp 15307 89
imp 7911 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 15316 1238
imp 15317 89
imp 15318 89
imp 540 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
all 15325
imp 15326 89
imp 3525 15327
all 15328
imp 15329 89
imp 1095 15330
imp 15331 89
imp 15332 89
imp 901 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
= 736 1082
imp 15342 89
all 15343
imp 15344 89
+ 1087 112
= 17 15346
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 15345 15351
imp 15352 89
imp 3263 15308
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 1238
imp 15362 89
imp 15363 89
imp 540 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
all 15370
imp 15371 89
imp 3525 15372
all 15373
imp 15374 89
imp 15353 15375
imp 15376 89
imp 15377 89
imp 901 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
= 6828 15167
imp 15387 89
imp 15386 15388
imp 15389 89
imp 15390 89
imp 15341 15391
imp 15392 89
imp 15393 89
imp 10137 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
imp 15227 15406
imp 15407 89
imp 15226 15408
imp 15211 15409
imp 15196 15410
all 15411
= 736 968
imp 15413 89
all 15414
imp 15415 89
* 369 1079
s 15417
= 169 15418
imp 15419 89
all 15420
imp 15421 89
* 1 15418
+ 15423 17
= 1173 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 15422 15429
imp 15430 89
* 369 957
s 15432
= 7 15433
imp 15434 89
all 15435
imp 15436 89
* 1 15433
+ 15438 5
= 1017 15439
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
imp 15437 15444
imp 15445 89
= 169 968
imp 15447 89
all 15448
imp 15449 89
imp 15450 286
all 15451
all 15452
s 1172
* 15454 5
s 15455
= 1042 15456
imp 15457 89
all 15458
imp 15459 89
* 1 15456
+ 15461 435
= 17 15462
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
imp 15460 15467
imp 15468 89
imp 15469 89
imp 15453 15470
imp 15471 89
imp 15472 89
imp 247 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
= 633 2914
imp 15482 89
all 15483
imp 15484 89
+ 2919 127
= 17 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
imp 15485 15491
imp 15492 89
= 7 794
imp 15494 89
all 15495
imp 15496 89
imp 7090 2436
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
imp 15505 1238
imp 15506 89
imp 15507 89
imp 540 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15497 15516
all 15517
imp 15518 89
imp 15493 15519
imp 15520 89
imp 15521 89
imp 901 15522
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 7769 2436
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 15538 1238
imp 15539 89
imp 15540 89
imp 540 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 15497 15549
all 15550
imp 15551 89
imp 2927 15552
imp 15553 89
imp 15554 89
imp 901 15555
imp 15556 89
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
imp 15563 15388
imp 15564 89
imp 15565 89
imp 15530 15566
imp 15567 89
imp 15568 89
imp 15481 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 15227 15581
imp 15582 89
imp 15446 15583
imp 15431 15584
imp 15416 15585
all 15586
all 15587
spec 15588 583 3199
spec 15412 435 15589
spec 15192 127 15590
spec 92 844 3199
mp 14939 15591 15592
mp 14935 15593 3199
mp 14920 15594 3199
mp 3512 14905 15595
mp 3203 3199 15596
intro 15597
gen 15598
mp 3198 3200 15599
intro 15600
dne 15601
intro 15602
intro 15603
intro 15604
intro 15605
intro 15606
intro 15607
intro 15608
gen 15609
gen 15610
gen 15611
gen 15612
gen 15613
gen 15614
gen 15615
gen 15616
gen 15617
gen 15618
gen 15619
intro 15620
intro 15621
intro 15622
intro 15623
= 169 926
imp 15625 89
all 15626
imp 15627 89
imp 15628 286
all 15629
all 15630
s 634
* 15632 5
s 15633
= 633 15634
imp 15635 89
all 15636
imp 15637 89
* 1 15634
+ 15639 127
= 17 15640
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 15638 15645
imp 15646 89
imp 15647 89
imp 15631 15648
imp 15649 89
imp 15650 89
imp 247 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
= 736 15634
imp 15660 89
all 15661
imp 15662 89
+ 15639 112
= 17 15664
imp 15665 89
all 15666
imp 15667 89
imp 15668 89
imp 15663 15669
imp 15670 89
imp 15671 89
imp 15631 15672
imp 15673 89
imp 15674 89
imp 247 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15683 104
imp 15659 15684
all 15685
all 15686
imp 3171 15687
all 15688
= 633 234
imp 15690 89
all 15691
imp 15692 89
+ 239 127
= 17 15694
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 15693 15699
imp 15700 89
imp 15701 89
imp 289 15702
imp 15703 89
imp 15704 89
imp 247 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 1708 104
imp 15713 15714
all 15715
all 15716
ind 3171
= 17 1
= 1 5
spec 1710 1 3199
mp 1708 15721 3199
refl 1
law 15723
subst 15720 1 51 15722 15724
spec 1710 5 3199
mp 15713 15726 3199
subst 15719 51 1 15725 15727
intro 15728
intro 15729
gen 15730
gen 15731
mp 15717 15718 15732
= 17 374
imp 15734 89
imp 1141 15735
imp 15736 89
imp 15737 89
all 15738
= 169 1172
imp 15740 89
all 15741
imp 15742 89
imp 15743 286
all 15744
all 15745
s 844
* 15747 5
s 15748
= 736 15749
imp 15750 89
all 15751
imp 15752 89
* 1 15749
+ 15754 112
= 17 15755
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
imp 15753 15760
imp 15761 89
imp 15762 89
imp 15746 15763
imp 15764 89
imp 15765 89
imp 247 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
= 736 3115
imp 15775 89
all 15776
imp 15777 89
+ 3120 112
= 17 15779
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
imp 15778 15784
imp 15785 89
imp 15786 89
imp 3113 15787
imp 15788 89
imp 15789 89
imp 247 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
= 5 642
imp 15799 89
imp 15798 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 15774 15805
spec 1767 17 3199
spec 15806 5 15807
mp 15659 15808 3199
= 17 642
imp 15810 89
imp 15798 15811
imp 15812 89
imp 15813 89
all 15814
= 633 15749
imp 15816 89
all 15817
imp 15818 89
+ 15754 127
= 17 15820
imp 15821 89
all 15822
imp 15823 89
imp 15824 89
imp 15819 15825
imp 15826 89
imp 15827 89
imp 15746 15828
imp 15829 89
imp 15830 89
imp 247 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
= 169 1620
imp 15840 89
all 15841
imp 15842 89
imp 15843 286
all 15844
all 15845
s 926
* 15847 5
s 15848
= 736 15849
imp 15850 89
all 15851
imp 15852 89
* 1 15849
+ 15854 112
= 17 15855
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
imp 15853 15860
imp 15861 89
imp 15862 89
imp 15846 15863
imp 15864 89
imp 15865 89
imp 247 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
* 634 1
= 5 15875
imp 15876 89
imp 2939 15877
imp 15878 89
imp 15879 89
all 15880
imp 15881 89
imp 15874 15882
spec 1767 112 3199
spec 15883 5 15884
mp 15839 15885 3199
= 112 17
= 127 1
* 634 17
= 15889 1
= 1 112
mp 15810 3199 3199
intro 15892
intro 15893
mp 15812 3199 15894
intro 15895
dne 15896
refl 17
law 15898
subst 15891 17 642 15897 15899
= 15889 15875
imp 2939 15719
imp 3106 15902
imp 3196 104
imp 2905 15904
all 15905
spec 15906 5 3199
spec 15903 1 15907
= 112 639
imp 15909 89
imp 3140 15910
mp 3140 3199 3199
intro 15912
intro 15913
mp 15911 3199 15914
intro 15915
dne 15916
mp 3140 15908 15917
mp 15798 3199 3199
intro 15919
intro 15920
mp 15812 3199 15921
intro 15922
dne 15923
mp 15798 15918 15924
refl 639
law 15926
subst 15901 5 1 15925 15927
subst 15890 642 17 15900 15928
mp 15909 3199 3199
intro 15930
intro 15931
mp 15911 3199 15932
intro 15933
dne 15934
subst 15888 639 17 15929 15935
mp 15887 3199 15936
intro 15937
gen 15938
mp 15815 15886 15939
intro 15940
dne 15941
mp 37 3199 15942
intro 15943
gen 15944
mp 15739 15809 15945
intro 15946
dne 15947
intro 15948
intro 15949
gen 15950
gen 15951
intro 15952
gen 15953
mp 15689 15733 15954
mp 3172 15624 15955
intro 15956
intro 3199
mp 3155 15957 15958
intro 15959
mp 2957 15960 15958
intro 15961
mp 2485 15962 15958
intro 15963
imp 1723 315
all 15965
imp 1770 15966
all 15967
imp 1708 315
all 15969
ind 1770
spec 306 0 3199
subst 315 51 1 15725 15972
intro 15973
gen 15974
mp 15970 15971 15975
= 5 374
imp 15977 89
imp 1141 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 15683 15983
spec 1767 5 3199
spec 15984 1 15985
mp 1723 15986 3199
= 1 17
refl 5
law 15989
subst 15988 5 1758 3199 15990
= 302 369
imp 15992 89
all 15993
imp 15994 89
= 302 632
imp 15996 89
all 15997
imp 15998 89
= 302 639
imp 16000 89
all 16001
imp 16002 89
imp 315 16003
imp 15999 16004
spec 322 168 3199
spec 16005 1 16006
spec 306 17 3199
mp 15995 16007 16008
imp 1141 315
spec 16010 1 3199
mp 1757 16011 3199
mp 315 16009 16012
subst 315 1758 5 15991 16013
intro 16014
mp 1759 3199 3199
intro 16016
intro 16017
mp 1761 3199 16018
intro 16019
dne 16020
mp 1759 16015 16021
intro 16022
mp 1757 3199 3199
intro 16024
intro 16025
mp 1761 3199 16026
intro 16027
dne 16028
mp 1757 16023 16029
intro 16030
mp 1762 16031 3199
mp 311 3199 16032
intro 16033
gen 16034
mp 1764 15987 16035
intro 16036
dne 16037
intro 16038
gen 16039
intro 16040
gen 16041
mp 15968 15976 16042
mp 1771 15964 16043
intro 16044
imp 15739 89
= 112 642
imp 16047 89
imp 15798 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
s 15889
= 7 16054
imp 16055 89
all 16056
imp 16057 89
* 1 16054
+ 16059 5
= 112 16060
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
imp 16058 16065
imp 16066 89
imp 16067 89
all 16068
= 435 259
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
imp 257 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
all 16079
spec 406 5 3199
spec 16080 1 16081
spec 404 112 16082
= 127 15875
imp 16084 89
imp 2939 16085
imp 16086 89
imp 16087 89
all 16088
imp 16089 89
spec 16088 1 3199
= 127 240
imp 16092 89
all 16093
imp 16094 89
imp 16095 89
imp 238 16096
imp 16097 89
= 583 259
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 257 16103
imp 16104 89
= 583 278
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
imp 276 16110
imp 16111 89
imp 16105 16112
imp 1111 16113
all 16114
all 16115
= 169 1116
imp 16117 89
all 16118
imp 16119 89
+ 1121 17
= 127 16121
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 16120 16126
imp 16127 89
imp 16128 89
imp 16116 16129
imp 16130 89
imp 16131 89
imp 16098 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
spec 15796 17 3199
* 51 17
s 16139
= 232 16140
imp 16141 89
all 16142
imp 16143 89
* 1 16140
+ 16145 51
= 112 16146
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
imp 16144 16151
imp 16152 89
* 270 127
s 16154
= 269 16155
imp 16156 89
all 16157
imp 16158 89
* 1 16155
+ 16160 267
= 435 16161
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 16159 16166
imp 16167 89
imp 818 16168
imp 1727 16169
all 16170
all 16171
imp 16172 16068
imp 16173 89
imp 16174 89
imp 16153 16175
imp 16176 89
spec 16135 5 3199
mp 16153 3199 3199
= 736 1172
imp 16180 89
all 16181
imp 16182 89
= 7 455
imp 16184 89
all 16185
imp 16186 89
* 1 455
+ 16188 5
= 583 16189
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 16187 16194
imp 16195 89
* 369 5
s 16197
+ 16198 1
* 1222 435
s 16200
= 16199 16201
imp 16202 89
all 16203
imp 16204 89
* 1 16201
+ 16206 16197
= 583 16207
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 16205 16212
imp 16213 89
imp 16196 16214
imp 16183 16215
* 270 583
s 16217
= 269 16218
imp 16219 89
all 16220
imp 16221 89
* 1 16218
+ 16223 267
= 590 16224
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
imp 16222 16229
imp 16230 89
imp 599 16231
imp 15843 16232
all 16233
spec 16234 5 3199
spec 16216 1 16235
= 12404 926
imp 16237 89
all 16238
imp 16239 89
= 736 761
imp 16241 89
all 16242
imp 16243 89
= 1026 5
imp 16245 89
all 16246
imp 16247 89
= 736 5
imp 16249 89
all 16250
imp 16251 89
imp 16248 16252
imp 16244 16253
= 633 17
imp 16255 89
all 16256
imp 16257 89
= 633 5
imp 16259 89
all 16260
imp 16261 89
imp 108 16262
imp 16258 16263
all 16264
spec 125 6 3199
spec 16265 583 16266
spec 16254 844 16267
mp 1727 16268 3199
spec 102 583 3199
mp 16240 16269 16270
mp 15628 16236 16271
mp 818 16272 3199
intro 16273
intro 16274
gen 16275
gen 16276
mp 16172 3199 16277
mp 16067 16278 3199
intro 16279
mp 16174 16179 16280
intro 16281
mp 16177 16178 16282
intro 16283
mp 16137 16138 16284
intro 16285
mp 15798 3199 16286
+ 1732 1
* 15632 17
s 16289
= 16288 16290
imp 16291 89
all 16292
imp 16293 89
* 1 16290
+ 16295 1731
= 112 16296
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 16294 16301
imp 16302 89
= 633 16290
imp 16304 89
all 16305
imp 16306 89
+ 16295 127
= 112 16308
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
imp 16307 16313
imp 16314 89
* 15747 112
s 16316
= 1042 16317
imp 16318 89
all 16319
imp 16320 89
* 1 16317
+ 16322 435
= 127 16323
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
imp 16321 16328
imp 16329 89
= 7 16317
imp 16331 89
all 16332
imp 16333 89
+ 16322 5
= 127 16335
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
imp 16334 16340
imp 16341 89
imp 16342 15888
imp 16330 16343
* 15847 127
s 16345
= 169 16346
imp 16347 89
all 16348
imp 16349 89
* 1 16346
+ 16351 17
= 435 16352
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
imp 16350 16357
imp 16358 89
= 7 16346
imp 16360 89
all 16361
imp 16362 89
+ 16351 5
= 435 16364
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 16363 16369
imp 16370 89
imp 16371 104
imp 16359 16372
all 16373
= 169 455
imp 16375 89
all 16376
imp 16377 89
+ 16188 17
= 583 16379
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
imp 16378 16384
imp 16385 89
imp 16196 104
imp 16386 16387
all 16388
all 16389
= 590 533
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
imp 531 16395
imp 16396 89
= 590 688
imp 16398 89
all 16399
imp 16400 89
imp 16401 89
imp 687 16402
imp 16403 89
imp 16404 104
imp 16397 16405
all 16406
all 16407
all 16408
spec 701 17 3199
spec 16409 5 16410
spec 16390 632 16411
spec 16374 112 16412
spec 16344 642 16413
mp 16315 16414 3199
= 1042 634
imp 16416 89
all 16417
imp 16418 89
= 966 844
imp 16420 89
all 16421
imp 16422 89
s 3201
= 7 16424
imp 16425 89
all 16426
imp 16427 89
* 1 16424
+ 16429 5
= 127 16430
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
imp 16428 16435
imp 16436 89
+ 1116 1
= 16438 16317
imp 16439 89
all 16440
imp 16441 89
+ 16322 1115
= 127 16443
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
imp 16442 16448
imp 16449 89
imp 16437 16450
imp 16423 16451
imp 15628 16169
all 16453
spec 16454 127 3199
spec 16452 1 16455
spec 92 632 3199
mp 16419 16456 16457
mp 16067 16458 3199
mp 16303 16415 16459
mp 16047 16287 16460
intro 16461
mp 16050 16091 16462
intro 16463
mp 16090 3199 16464
intro 16465
gen 16466
mp 16069 16083 16467
intro 16468
dne 16469
intro 16470
mp 913 3199 3199
intro 16472
intro 16473
mp 1713 3199 16474
intro 16475
dne 16476
mp 913 16471 16477
intro 16478
mp 851 3199 3199
intro 16480
intro 16481
mp 1713 3199 16482
intro 16483
dne 16484
mp 851 16479 16485
intro 16486
mp 1714 3199 3199
intro 16488
intro 16489
mp 1716 3199 16490
intro 16491
dne 16492
mp 1714 16487 16493
intro 16494
mp 247 3199 3199
intro 16496
intro 16497
mp 1716 3199 16498
intro 16499
dne 16500
mp 247 16495 16501
intro 16502
mp 1717 16503 3199
mp 16053 3199 16504
intro 16505
gen 16506
mp 1719 3199 16507
intro 16508
dne 16509
mp 16046 3199 16510
intro 16511
gen 16512
mp 1722 3199 16513
intro 16514
dne 16515
intro 16516
gen 16517
gen 16518
mp 1768 16045 16519
intro 16520
= 5 51
= 17 51
= 633 16140
imp 16524 89
all 16525
imp 16526 89
+ 16145 127
= 112 16528
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 16527 16533
imp 16534 89
= 7 16140
imp 16536 89
all 16537
imp 16538 89
+ 16145 5
= 112 16540
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
imp 16539 16545
imp 16546 89
= 112 1
imp 16547 16548
imp 16535 16549
* 51 112
s 16551
= 169 16552
imp 16553 89
all 16554
imp 16555 89
* 1 16552
+ 16557 17
= 127 16558
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
imp 16556 16563
imp 16564 89
= 7 16552
imp 16566 89
all 16567
imp 16568 89
+ 16557 5
= 127 16570
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
imp 16569 16575
imp 16576 89
imp 16577 104
imp 16565 16578
all 16579
= 583 533
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 531 16585
imp 16586 89
= 583 688
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
imp 687 16592
imp 16593 89
imp 16594 104
imp 16587 16595
all 16596
all 16597
all 16598
spec 701 5 3199
spec 16599 1 16600
spec 699 0 16601
spec 16580 17 16602
spec 16550 51 16603
mp 1696 16604 3199
mp 247 16605 3199
intro 16606
mp 1696 3199 3199
intro 16608
intro 16609
mp 1698 3199 16610
intro 16611
dne 16612
mp 1696 16607 16613
intro 16614
mp 289 3199 3199
intro 16616
intro 16617
mp 1698 3199 16618
intro 16619
dne 16620
mp 289 16615 16621
intro 16622
mp 1699 3199 3199
intro 16624
intro 16625
mp 1701 3199 16626
intro 16627
dne 16628
mp 1699 16623 16629
intro 16630
mp 1701 3199 16498
intro 16632
dne 16633
mp 247 16631 16634
intro 16635
mp 1702 16636 3199
mp 16523 3199 16637
intro 16638
gen 16639
mp 1704 3199 16640
intro 16641
dne 16642
mp 16522 3199 16643
intro 16644
gen 16645
mp 1707 3199 16646
intro 16647
dne 16648
intro 16649
gen 16650
mp 1711 16521 16651
intro 16652
= 7 761
imp 16654 89
all 16655
imp 16656 89
= 11100 761
imp 16658 89
all 16659
imp 16660 89
imp 16661 1024
= 1026 928
imp 16663 89
all 16664
imp 16665 89
= 1032 1043
imp 11784 1150
imp 16668 89
imp 16669 89
imp 16667 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
all 16682
imp 16683 89
imp 16666 16684
imp 16685 89
imp 16662 16686
imp 16687 89
imp 16688 2248
imp 16689 89
imp 16690 89
imp 1016 16691
imp 16692 89
imp 16693 89
imp 996 16694
imp 16695 89
imp 16696 89
imp 2158 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 16714 1238
imp 16715 89
imp 16716 89
imp 540 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16657 16725
all 16726
imp 16727 89
imp 3128 16728
imp 16729 89
imp 16730 89
imp 901 16731
imp 16732 89
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
all 16737
imp 16738 89
= 11003 967
imp 16740 89
all 16741
imp 16742 89
imp 16743 1024
= 2558 1031
imp 16745 89
all 16746
imp 16747 89
= 2563 1079
imp 7216 89
imp 2784 16750
imp 16751 89
imp 16752 89
imp 247 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 2625
imp 16762 89
imp 16763 89
imp 16749 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 16748 16778
imp 16779 89
imp 16744 16780
imp 16781 89
imp 2661 1190
imp 16783 89
imp 16784 89
imp 16782 16785
imp 16786 89
imp 16787 89
imp 1016 16788
imp 16789 89
imp 16790 89
imp 2551 16791
imp 16792 89
imp 16793 89
imp 2517 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
= 112 8
imp 16812 89
imp 16811 16813
imp 16814 89
imp 16815 89
imp 16739 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
= 9557 761
imp 16825 89
all 16826
imp 16827 89
imp 16828 1024
= 1026 1385
imp 16830 89
all 16831
imp 16832 89
= 1032 1280
imp 11882 1150
imp 16835 89
imp 16836 89
imp 16834 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
all 16849
imp 16850 89
imp 16833 16851
imp 16852 89
imp 16829 16853
imp 16854 89
* 1172 1043
s 16856
= 7 16857
imp 16858 89
all 16859
imp 16860 89
* 1 16857
+ 16862 5
= 1280 16863
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 16861 16868
imp 16869 89
imp 16870 1190
imp 16871 89
imp 16872 89
imp 16855 16873
imp 16874 89
imp 16875 89
imp 1016 16876
imp 16877 89
imp 16878 89
imp 996 16879
imp 16880 89
imp 16881 89
imp 3734 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16899 1238
imp 16900 89
imp 16901 89
imp 540 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
imp 15497 16910
all 16911
imp 16912 89
imp 15493 16913
imp 16914 89
imp 16915 89
imp 901 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
= 11248 1031
imp 16925 89
all 16926
imp 16927 89
imp 16928 1024
= 2771 957
imp 16930 89
all 16931
imp 16932 89
= 2776 1173
= 1042 1290
imp 16935 89
all 16936
imp 16937 89
+ 1295 435
= 17 16939
imp 16940 89
all 16941
imp 16942 89
imp 16943 89
imp 16938 16944
imp 16945 89
imp 16946 89
imp 1287 16947
imp 16948 89
imp 16949 89
imp 247 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
imp 16958 10027
imp 16959 89
imp 16960 89
imp 16934 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 16933 16975
imp 16976 89
imp 16929 16977
imp 16978 89
* 1496 1079
s 16980
= 7 16981
imp 16982 89
all 16983
imp 16984 89
* 1 16981
+ 16986 5
= 1173 16987
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 16985 16992
imp 16993 89
imp 16994 1190
imp 16995 89
imp 16996 89
imp 16979 16997
imp 16998 89
imp 16999 89
imp 1016 17000
imp 17001 89
imp 17002 89
imp 10023 17003
imp 17004 89
imp 17005 89
imp 1799 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
= 127 8
imp 17024 89
imp 17023 17025
imp 17026 89
imp 17027 89
imp 16924 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
= 169 16424
imp 17037 89
all 17038
imp 17039 89
+ 16429 17
= 127 17041
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
imp 17040 17046
imp 17047 89
= 1221 16317
imp 17049 89
all 17050
imp 17051 89
+ 16322 18
= 127 17053
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
imp 17052 17058
imp 17059 89
imp 17060 89
imp 17023 17061
imp 17062 89
imp 17063 89
imp 17048 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
imp 17069 89
all 17070
= 633 632
imp 17072 89
all 17073
imp 17074 89
spec 1250 112 3199
spec 92 369 3199
mp 17075 17076 17077
= 7 967
imp 17079 89
all 17080
imp 17081 89
= 9582 761
imp 17083 89
all 17084
imp 17085 89
imp 17086 1024
= 1026 918
imp 17088 89
all 17089
imp 17090 89
= 1032 1034
= 1042 4078
imp 17093 89
all 17094
imp 17095 89
+ 4083 435
= 17 17097
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
imp 17096 17102
imp 17103 89
imp 17104 89
imp 4076 17105
imp 17106 89
imp 17107 89
imp 247 17108
imp 17109 89
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 1150
imp 17117 89
imp 17118 89
imp 17092 17119
imp 17120 89
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 17091 17133
imp 17134 89
imp 17087 17135
imp 17136 89
* 1172 1280
s 17138
= 7 17139
imp 17140 89
all 17141
imp 17142 89
* 1 17139
+ 17144 5
= 1034 17145
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
imp 17143 17150
imp 17151 89
imp 17152 1190
imp 17153 89
imp 17154 89
imp 17137 17155
imp 17156 89
imp 17157 89
imp 1016 17158
imp 17159 89
imp 17160 89
imp 996 17161
imp 17162 89
imp 17163 89
imp 4403 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 17181 1238
imp 17182 89
imp 17183 89
imp 540 17184
imp 17185 89
imp 17186 89
all 17187
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
imp 17082 17192
all 17193
imp 17194 89
imp 2893 17195
imp 17196 89
imp 17197 89
imp 901 17198
imp 17199 89
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
= 1019 957
imp 17207 89
all 17208
imp 17209 89
imp 17210 1024
= 6884 1017
imp 17212 89
all 17213
imp 17214 89
= 10147 928
imp 1071 10300
imp 17217 89
imp 17218 89
imp 17216 17219
imp 17220 89
imp 17221 89
all 17222
imp 17223 89
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 17215 17233
imp 17234 89
imp 17211 17235
imp 17236 89
* 958 1173
s 17238
= 7 17239
imp 17240 89
all 17241
imp 17242 89
* 1 17239
+ 17244 5
= 928 17245
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
imp 17243 17250
imp 17251 89
imp 17252 1190
imp 17253 89
imp 17254 89
imp 17237 17255
imp 17256 89
imp 17257 89
imp 1016 17258
imp 17259 89
imp 17260 89
imp 10296 17261
imp 17262 89
imp 17263 89
imp 956 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
all 17279
imp 17280 89
= 435 8
imp 17282 89
imp 17281 17283
imp 17284 89
imp 17285 89
imp 17206 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
* 968 5
s 17295
= 633 17296
imp 17297 89
all 17298
imp 17299 89
* 1 17296
+ 17301 127
= 17 17302
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
imp 17300 17307
imp 17308 89
= 7 1031
imp 17310 89
all 17311
imp 17312 89
= 9591 761
imp 17314 89
all 17315
imp 17316 89
imp 17317 1024
= 1026 1043
imp 17319 89
all 17320
imp 17321 89
= 1032 2180
= 1042 3534
imp 17324 89
all 17325
imp 17326 89
+ 3539 435
= 17 17328
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 17327 17333
imp 17334 89
imp 17335 89
imp 3532 17336
imp 17337 89
imp 17338 89
imp 247 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
imp 17347 1150
imp 17348 89
imp 17349 89
imp 17323 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 17322 17364
imp 17365 89
imp 17318 17366
imp 17367 89
* 1172 1034
s 17369
= 7 17370
imp 17371 89
all 17372
imp 17373 89
* 1 17370
+ 17375 5
= 2180 17376
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
imp 17374 17381
imp 17382 89
imp 17383 1190
imp 17384 89
imp 17385 89
imp 17368 17386
imp 17387 89
imp 17388 89
imp 1016 17389
imp 17390 89
imp 17391 89
imp 996 17392
imp 17393 89
imp 17394 89
imp 4809 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
all 17410
imp 17411 89
imp 17412 1238
imp 17413 89
imp 17414 89
imp 540 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
all 17421
imp 17422 89
imp 17313 17423
all 17424
imp 17425 89
imp 17309 17426
imp 17427 89
imp 17428 89
imp 901 17429
imp 17430 89
imp 17431 89
all 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 12482 89
imp 2784 17438
imp 17439 89
imp 17440 89
imp 247 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
= 966 5791
imp 17450 89
all 17451
imp 17452 89
+ 5796 583
= 17 17454
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
imp 17453 17459
imp 17460 89
imp 17461 89
imp 10384 17462
imp 17463 89
imp 17464 89
imp 247 17465
imp 17466 89
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
= 9532 1017
imp 17474 89
all 17475
imp 17476 89
imp 17477 1024
= 10414 1079
imp 17479 89
all 17480
imp 17481 89
= 10419 1385
= 1042 3709
imp 17484 89
all 17485
imp 17486 89
+ 3714 435
= 17 17488
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
imp 17487 17493
imp 17494 89
imp 17495 89
imp 3707 17496
imp 17497 89
imp 17498 89
imp 247 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
imp 10432 1147
imp 17508 89
imp 17509 89
imp 17507 17510
imp 17511 89
imp 17512 89
imp 17483 17513
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
all 17525
imp 17526 89
imp 17482 17527
imp 17528 89
imp 17478 17529
imp 17530 89
* 1018 928
s 17532
= 7 17533
imp 17534 89
all 17535
imp 17536 89
* 1 17533
+ 17538 5
= 1385 17539
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 17537 17544
imp 17545 89
imp 17546 1190
imp 17547 89
imp 17548 89
imp 17531 17549
imp 17550 89
imp 17551 89
imp 1016 17552
imp 17553 89
imp 17554 89
imp 17473 17555
imp 17556 89
imp 17557 89
imp 17449 17558
imp 17559 89
imp 17560 89
all 17561
imp 17562 89
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
all 17573
imp 17574 89
= 583 8
imp 17576 89
imp 17575 17577
imp 17578 89
imp 17579 89
imp 17437 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
all 17586
imp 17587 89
= 1042 2880
imp 17589 89
all 17590
imp 17591 89
+ 2885 435
= 17 17593
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
imp 17592 17598
imp 17599 89
imp 17600 17195
imp 17601 89
imp 17602 89
imp 901 17603
imp 17604 89
imp 17605 89
all 17606
imp 17607 89
imp 17608 89
all 17609
imp 17610 89
= 435 25
imp 17612 89
imp 17281 17613
imp 17614 89
imp 17615 89
imp 17611 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
spec 17586 5 3199
spec 17619 1 3199
= 435 894
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
imp 893 17628
imp 17629 89
= 435 15779
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
imp 15778 17635
imp 17636 89
= 761 533
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
imp 531 17642
imp 17643 89
= 761 1230
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
imp 1228 17649
imp 17650 89
imp 17651 89
imp 16714 17652
imp 17653 89
imp 17654 89
imp 17644 17655
imp 17656 89
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 16657 17663
all 17664
imp 17665 89
imp 17637 17666
imp 17667 89
imp 17668 89
imp 17630 17669
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
spec 16922 112 3199
= 302 16552
imp 17676 89
all 17677
imp 17678 89
+ 16557 0
= 127 17680
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 17679 17685
imp 17686 89
* 369 583
s 17688
= 169 17689
imp 17690 89
all 17691
imp 17692 89
* 1 17689
+ 17694 17
= 590 17695
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
imp 17693 17700
imp 17701 89
* 1222 583
s 17703
= 1221 17704
imp 17705 89
all 17706
imp 17707 89
* 1 17704
+ 17709 18
= 590 17710
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
imp 17708 17715
imp 17716 89
imp 17717 89
imp 1429 17718
imp 17719 89
imp 17720 89
imp 17702 17721
imp 17722 89
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
all 17727
imp 17728 89
imp 1279 17729
all 17730
imp 17731 89
imp 17048 17732
imp 17733 89
imp 17734 89
imp 17687 17735
imp 17736 89
spec 17672 17 3199
mp 17687 3199 3199
mp 17048 3199 3199
= 7 926
imp 17741 89
all 17742
imp 17743 89
= 7 1172
imp 17745 89
all 17746
imp 17747 89
* 369 590
s 17749
= 169 17750
imp 17751 89
all 17752
imp 17753 89
* 1 17750
+ 17755 17
= 761 17756
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
imp 17754 17761
imp 17762 89
* 1222 590
s 17764
= 1221 17765
imp 17766 89
all 17767
imp 17768 89
* 1 17765
+ 17770 18
= 761 17771
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
imp 17769 17776
imp 17777 89
imp 17778 89
imp 16714 17779
imp 17780 89
imp 17781 89
imp 17763 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
all 17788
imp 17789 89
imp 17748 17790
spec 17791 1 3199
imp 16248 186
imp 1111 17793
= 736 17
imp 17795 89
all 17796
imp 17797 89
imp 108 16252
imp 17798 17799
all 17800
spec 125 193 3199
spec 17801 583 17802
spec 17794 844 17803
mp 1279 17804 3199
mp 16240 17805 16270
mp 17744 17792 17806
intro 17807
gen 17808
mp 17731 17740 17809
intro 17810
mp 17734 17739 17811
intro 17812
mp 17737 17738 17813
intro 17814
mp 17674 17675 17815
intro 17816
mp 16924 3199 17817
mp 17023 3199 3199
= 966 16346
imp 17820 89
all 17821
imp 17822 89
+ 16351 583
= 435 17824
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
imp 17823 17829
imp 17830 89
= 435 1
imp 16371 17832
imp 17831 17833
* 15454 435
s 17835
= 169 17836
imp 17837 89
all 17838
imp 17839 89
* 1 17836
+ 17841 17
= 583 17842
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
imp 17840 17847
imp 17848 89
= 7 17836
imp 17850 89
all 17851
imp 17852 89
+ 17841 5
= 583 17854
imp 17855 89
all 17856
imp 17857 89
imp 17858 89
imp 17853 17859
imp 17860 89
imp 17861 104
imp 17849 17862
all 17863
= 7 17689
imp 17865 89
all 17866
imp 17867 89
+ 17694 5
= 590 17869
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
imp 17868 17874
imp 17875 89
imp 17876 104
imp 17702 17877
all 17878
all 17879
= 761 688
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
imp 687 17885
imp 17886 89
imp 17887 104
imp 17644 17888
all 17889
all 17890
all 17891
spec 701 112 3199
spec 17892 17 17893
spec 17880 634 17894
spec 17864 127 17895
spec 17834 8 17896
mp 16330 17897 3199
mp 17060 17898 3199
mp 17024 17819 17899
intro 17900
mp 17027 17818 17901
intro 17902
mp 17030 17623 17903
intro 17904
mp 17621 17622 17905
intro 17906
intro 17907
mp 17060 3199 3199
intro 17909
intro 17910
mp 17062 3199 17911
intro 17912
dne 17913
mp 17060 17908 17914
intro 17915
intro 17819
intro 17917
mp 17062 3199 17918
intro 17919
dne 17920
mp 17023 17916 17921
intro 17922
mp 17063 3199 3199
intro 17924
intro 17925
mp 17065 3199 17926
intro 17927
dne 17928
mp 17063 17923 17929
intro 17930
intro 17740
intro 17932
mp 17065 3199 17933
intro 17934
dne 17935
mp 17048 17931 17936
intro 17937
mp 17066 17938 3199
mp 17588 3199 17939
intro 17940
gen 17941
mp 17068 3199 17942
intro 17943
dne 17944
mp 17294 3199 17945
intro 17946
gen 17947
mp 17071 17078 17948
intro 17949
dne 17950
intro 17951
mp 1251 3199 3199
intro 17953
intro 17954
mp 1253 3199 17955
intro 17956
dne 17957
mp 1251 17952 17958
intro 17959
mp 1253 3199 16474
intro 17961
dne 17962
mp 913 17960 17963
intro 17964
mp 1254 3199 3199
intro 17966
intro 17967
mp 1256 3199 17968
intro 17969
dne 17970
mp 1254 17965 17971
intro 17972
mp 901 3199 3199
intro 17974
intro 17975
mp 1256 3199 17976
intro 17977
dne 17978
mp 901 17973 17979
intro 17980
mp 1257 17981 3199
mp 17036 3199 17982
intro 17983
gen 17984
mp 1259 3199 17985
intro 17986
dne 17987
mp 16824 3199 17988
intro 17989
gen 17990
mp 1262 3199 17991
intro 17992
dne 17993
intro 17994
gen 17995
gen 17996
gen 17997
gen 17998
gen 17999
gen 18000
mp 1684 16653 18001
intro 18002
imp 1723 89
all 18004
imp 18005 89
imp 888 18006
all 18007
imp 1708 89
all 18009
imp 18010 89
ind 888
spec 18009 51 3199
mp 301 18013 3199
intro 18014
mp 18011 18012 18015
imp 15683 89
all 18017
imp 18018 89
spec 18017 58 3199
* 634 112
s 18021
+ 18022 1
= 18023 15634
imp 18024 89
all 18025
imp 18026 89
+ 15639 18021
= 17 18028
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
imp 18027 18033
imp 18034 89
imp 18035 89
imp 15631 18036
imp 18037 89
imp 18038 89
imp 247 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
imp 1757 18047
spec 884 5 3199
spec 18048 1 18049
mp 843 18050 3199
mp 882 18020 18051
intro 18052
mp 18019 3199 18053
intro 18054
gen 18055
mp 887 3199 18056
intro 18057
dne 18058
intro 18059
gen 18060
mp 18008 18016 18061
mp 889 18003 18062
intro 18063
* 634 127
s 18065
+ 18066 1
= 18067 15634
imp 18068 89
all 18069
imp 18070 89
+ 15639 18065
= 17 18072
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 18071 18077
imp 18078 89
imp 18079 89
imp 15631 18080
imp 18081 89
imp 18082 89
imp 247 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
all 18089
imp 18090 89
* 844 435
s 18092
+ 18093 1
= 18094 15749
imp 18095 89
all 18096
imp 18097 89
+ 15754 18092
= 17 18099
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
imp 18098 18104
imp 18105 89
imp 18106 89
imp 15746 18107
imp 18108 89
imp 18109 89
imp 247 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
= 7 452
imp 18119 89
all 18120
imp 18121 89
* 1 452
+ 18123 5
= 583 18124
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
imp 18122 18129
imp 18130 89
imp 18131 266
imp 15743 18132
all 18133
all 18134
imp 18135 89
imp 18106 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
all 18142
imp 599 266
imp 15843 18144
all 18145
all 18146
imp 18147 89
imp 15862 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
imp 18153 89
all 18154
imp 18155 89
* 369 17
= 794 763
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
imp 760 18162
imp 18163 89
imp 18164 266
imp 754 18165
all 18166
all 18167
imp 18168 89
imp 750 18169
imp 18170 89
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
all 18177
all 18178
spec 786 5 3199
spec 18179 1 18180
spec 784 369 18181
spec 18156 18157 18182
* 926 583
s 18184
+ 18185 1
= 18186 15849
imp 18187 89
all 18188
imp 18189 89
+ 15854 18184
= 17 18191
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
imp 18190 18196
imp 18197 89
imp 18198 89
imp 15846 18199
imp 18200 89
imp 18201 89
imp 247 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
all 18208
imp 18209 89
* 1172 590
s 18211
+ 18212 1
= 18213 15456
imp 18214 89
all 18215
imp 18216 89
+ 15461 18211
= 17 18218
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
imp 18217 18223
imp 18224 89
imp 18225 89
imp 15453 18226
imp 18227 89
imp 18228 89
imp 247 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
= 112 240
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
imp 238 18242
imp 18243 89
= 435 278
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
imp 276 18249
imp 18250 89
imp 16076 18251
imp 15843 18252
all 18253
all 18254
= 112 18191
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
imp 18190 18260
imp 18261 89
imp 18262 89
imp 18255 18263
imp 18264 89
imp 18265 89
imp 18244 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
spec 18235 5 3199
spec 18269 1 3199
= 232 16552
imp 18274 89
all 18275
imp 18276 89
+ 16557 51
= 127 18278
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
imp 18277 18283
imp 18284 89
= 302 844
imp 18286 89
all 18287
imp 18288 89
= 302 926
imp 18290 89
all 18291
imp 18292 89
* 51 127
s 18294
= 7 18295
imp 18296 89
all 18297
imp 18298 89
* 1 18295
+ 18300 5
= 435 18301
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
imp 18299 18306
imp 18307 89
imp 18308 16547
imp 18293 18309
spec 18134 0 3199
spec 18310 51 18311
spec 306 435 3199
mp 18289 18312 18313
mp 18285 18314 3199
mp 247 3199 18315
= 5 590
imp 18317 89
* 270 435
s 18319
= 269 18320
imp 18321 89
all 18322
imp 18323 89
* 1 18320
+ 18325 267
= 583 18326
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
imp 18324 18331
imp 18332 89
+ 270 1
= 18334 1172
imp 18335 89
all 18336
imp 18337 89
+ 1222 1
= 18339 1620
imp 18340 89
all 18341
imp 18342 89
= 7 17704
imp 18344 89
all 18345
imp 18346 89
+ 17709 5
= 590 18348
imp 18349 89
all 18350
imp 18351 89
imp 18352 89
imp 18347 18353
imp 18354 89
= 7 1224
imp 18356 89
all 18357
imp 18358 89
+ 1229 5
= 435 18360
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
imp 18359 18365
imp 18366 89
imp 18355 18367
imp 18343 18368
imp 770 18131
imp 15450 18370
all 18371
spec 18372 6 3199
spec 18369 58 18373
= 18339 6
imp 18375 89
all 18376
imp 18377 89
imp 16252 18378
spec 175 6 3199
spec 18379 590 18380
mp 1111 18381 3199
mp 18338 18374 18382
= 736 794
imp 18384 89
all 18385
imp 18386 89
= 16199 17704
imp 18388 89
all 18389
imp 18390 89
+ 17709 16197
= 590 18392
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
imp 18391 18397
imp 18398 89
imp 17876 18399
imp 18387 18400
* 270 590
s 18402
= 269 18403
imp 18404 89
all 18405
imp 18406 89
* 1 18403
+ 18408 267
= 761 18409
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
imp 18407 18414
imp 18415 89
imp 770 18416
imp 2909 18417
all 18418
spec 18419 5 3199
spec 18401 1 18420
mp 1111 18421 3199
all 18372
= 169 1496
imp 18424 89
all 18425
imp 18426 89
imp 18427 804
all 18428
all 18429
= 736 1620
imp 18431 89
all 18432
imp 18433 89
imp 695 17876
imp 18434 18435
imp 18430 18436
* 168 794
s 18438
= 7 18439
imp 18440 89
all 18441
imp 18442 89
* 1 18439
+ 18444 5
= 967 18445
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
imp 18443 18450
imp 18451 89
imp 18452 770
imp 962 18453
all 18454
all 18455
imp 18131 770
imp 15450 18457
imp 18456 18458
all 18459
* 168 967
s 18461
= 7 18462
imp 18463 89
all 18464
imp 18465 89
* 1 18462
+ 18467 5
= 1031 18468
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
imp 18466 18473
imp 18474 89
imp 18475 803
imp 582 18476
all 18477
all 18478
imp 599 803
imp 811 18480
imp 18479 18481
all 18482
all 18483
* 168 1031
s 18485
= 7 18486
imp 18487 89
all 18488
imp 18489 89
* 1 18486
+ 18491 5
= 957 18492
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
imp 18490 18497
imp 18498 89
= 967 592
imp 18500 89
all 18501
imp 18502 89
imp 18503 89
imp 589 18504
imp 18505 89
imp 18499 18506
imp 582 18507
all 18508
all 18509
= 761 714
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
imp 712 18515
imp 18516 89
imp 18517 18452
imp 811 18518
imp 18510 18519
all 18520
all 18521
all 18522
* 168 957
s 18524
= 7 18525
imp 18526 89
all 18527
imp 18528 89
* 1 18525
+ 18530 5
= 1017 18531
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
imp 18529 18536
imp 18537 89
imp 18538 599
imp 582 18539
all 18540
all 18541
imp 818 18475
imp 811 18543
imp 18542 18544
all 18545
all 18546
all 18547
all 18548
= 1079 796
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
imp 793 18554
imp 18555 89
imp 18556 599
imp 582 18557
all 18558
all 18559
= 957 592
imp 18561 89
all 18562
imp 18563 89
imp 18564 89
imp 589 18565
imp 18566 89
imp 818 18567
imp 811 18568
imp 18560 18569
all 18570
all 18571
all 18572
all 18573
all 18574
spec 827 435 3199
spec 18575 127 18576
spec 18549 112 18577
spec 18523 17 18578
spec 18484 926 18579
spec 18460 5 18580
spec 18437 1 18581
mp 18423 18582 3199
mp 15743 18583 3199
mp 266 18584 3199
mp 18131 18422 18585
mp 18333 18383 18586
intro 18587
= 25 761
imp 18589 89
all 18590
imp 18591 89
imp 15719 89
imp 18593 16252
imp 121 18594
spec 210 5 3199
spec 18595 590 18596
= 736 6
imp 18598 89
all 18599
imp 18600 89
imp 18601 121
spec 338 5 3199
spec 18602 590 18603
mp 15743 18604 3199
mp 18592 18597 18605
mp 18318 18606 3199
mp 1111 18588 18607
mp 285 3199 18608
intro 18609
* 6 17
s 18611
+ 18612 1
s 6
* 18614 127
s 18615
= 18613 18616
imp 18617 89
all 18618
imp 18619 89
* 1 18616
+ 18621 18611
= 435 18622
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
imp 18620 18627
imp 18628 89
subst 15988 5 590 3199 15990
+ 2880 1
s 1620
* 18632 127
s 18633
= 18631 18634
imp 18635 89
all 18636
imp 18637 89
* 1 18634
+ 18639 2879
= 435 18640
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 18638 18645
imp 18646 89
* 1172 112
s 18648
= 7 18649
imp 18650 89
all 18651
imp 18652 89
* 1 18649
+ 18654 5
= 127 18655
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
imp 18653 18660
imp 18661 89
= 927 18649
imp 18663 89
all 18664
imp 18665 89
+ 18654 590
= 127 18667
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
imp 18666 18672
imp 18673 89
* 1620 127
s 18675
= 3875 18676
imp 18677 89
all 18678
imp 18679 89
* 1 18676
+ 18681 761
= 435 18682
imp 18683 89
all 18684
imp 18685 89
imp 18686 89
imp 18680 18687
imp 18688 89
= 7 18676
imp 18690 89
all 18691
imp 18692 89
+ 18681 5
= 435 18694
imp 18695 89
all 18696
imp 18697 89
imp 18698 89
imp 18693 18699
imp 18700 89
= 590 1
imp 18701 18702
imp 18689 18703
* 968 435
s 18705
= 169 18706
imp 18707 89
all 18708
imp 18709 89
* 1 18706
+ 18711 17
= 583 18712
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
imp 18710 18717
imp 18718 89
= 7 18706
imp 18720 89
all 18721
imp 18722 89
+ 18711 5
= 583 18724
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
imp 18723 18729
imp 18730 89
imp 18731 104
imp 18719 18732
all 18733
spec 17880 590 17894
spec 18734 583 18735
spec 18704 1 18736
s 3516
= 927 18738
imp 18739 89
all 18740
imp 18741 89
* 1 18738
+ 18743 590
= 583 18744
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
imp 18742 18749
imp 18750 89
s 3519
= 7 18752
imp 18753 89
all 18754
imp 18755 89
* 1 18752
+ 18757 5
= 590 18758
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
imp 18756 18763
imp 18764 89
imp 18765 18701
imp 15196 18766
spec 18372 590 3199
spec 18767 583 18768
spec 92 926 3199
mp 14943 18769 18770
mp 18751 18771 3199
mp 18674 18737 18772
= 169 496
imp 18774 89
all 18775
imp 18776 89
* 1 496
+ 18778 17
= 435 18779
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
imp 18777 18784
imp 18785 89
subst 18786 5 590 3199 3199
mp 18662 18773 18787
subst 18647 583 1 18788 3199
subst 18629 590 5 18630 18789
mp 285 3199 18790
intro 18791
mp 18318 18610 18792
intro 18793
dne 18794
intro 18795
intro 18796
gen 18797
gen 18798
mp 15746 3199 18799
mp 18106 18800 3199
intro 18801
mp 18109 18316 18802
intro 18803
mp 18112 18273 18804
intro 18805
mp 18271 18272 18806
intro 18807
intro 18808
mp 18135 3199 3199
intro 18810
intro 18811
mp 18137 3199 18812
intro 18813
dne 18814
mp 18135 18809 18815
intro 18816
mp 18106 3199 3199
intro 18818
intro 18819
mp 18137 3199 18820
intro 18821
dne 18822
mp 18106 18817 18823
intro 18824
mp 18138 18825 3199
mp 18237 3199 18826
intro 18827
gen 18828
mp 18140 3199 18829
intro 18830
dne 18831
mp 18210 3199 18832
intro 18833
gen 18834
mp 18143 18183 18835
intro 18836
dne 18837
intro 18838
mp 750 3199 3199
intro 18840
intro 18841
mp 833 3199 18842
intro 18843
dne 18844
mp 750 18839 18845
intro 18846
mp 831 3199 3199
intro 18848
intro 18849
mp 833 3199 18850
intro 18851
dne 18852
mp 831 18847 18853
intro 18854
mp 834 3199 3199
intro 18856
intro 18857
mp 836 3199 18858
intro 18859
dne 18860
mp 834 18855 18861
intro 18862
mp 836 3199 16498
intro 18864
dne 18865
mp 247 18863 18866
intro 18867
mp 837 18868 3199
mp 18118 3199 18869
intro 18870
gen 18871
mp 839 3199 18872
intro 18873
dne 18874
mp 18091 3199 18875
intro 18876
gen 18877
mp 842 3199 18878
intro 18879
dne 18880
intro 18881
gen 18882
gen 18883
mp 885 18064 18884
intro 18885
= 7 17750
imp 18887 89
all 18888
imp 18889 89
+ 17755 5
= 761 18891
imp 18892 89
all 18893
imp 18894 89
imp 18895 89
imp 18890 18896
imp 18897 89
imp 18898 89
all 18899
imp 803 89
all 18901
imp 18902 89
= 967 259
imp 18904 89
all 18905
imp 18906 89
imp 18907 89
imp 257 18908
imp 18909 89
imp 18910 89
all 18911
imp 18912 89
all 18913
spec 406 583 3199
spec 18914 435 18915
spec 18903 5 18916
* 632 761
s 18918
= 7 18919
imp 18920 89
all 18921
imp 18922 89
* 1 18919
+ 18924 5
= 794 18925
imp 18926 89
all 18927
imp 18928 89
imp 18929 89
imp 18923 18930
imp 18931 89
* 632 583
s 18933
= 169 18934
imp 18935 89
all 18936
imp 18937 89
* 1 18934
+ 18939 17
= 590 18940
imp 18941 89
all 18942
imp 18943 89
imp 18944 89
imp 18938 18945
imp 18946 89
= 7 18934
imp 18948 89
all 18949
imp 18950 89
+ 18939 5
= 590 18952
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
imp 18951 18957
imp 18958 89
imp 18959 104
imp 18947 18960
= 169 3069
imp 18962 89
all 18963
imp 18964 89
+ 3074 17
= 761 18966
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
imp 18965 18971
imp 18972 89
imp 3082 104
imp 18973 18974
all 18975
* 369 761
s 18977
= 169 18978
imp 18979 89
all 18980
imp 18981 89
* 1 18978
+ 18983 17
= 794 18984
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
imp 18982 18989
imp 18990 89
= 7 18978
imp 18992 89
all 18993
imp 18994 89
+ 18983 5
= 794 18996
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
imp 18995 19001
imp 19002 89
imp 19003 104
imp 18991 19004
all 19005
all 19006
= 967 533
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
imp 531 19012
imp 19013 89
= 967 688
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
imp 687 19019
imp 19020 89
imp 19021 104
imp 19014 19022
all 19023
all 19024
all 19025
spec 701 435 3199
spec 19026 127 19027
spec 19007 17 19028
spec 18976 1 19029
spec 18961 5 19030
= 633 435
imp 19032 89
all 19033
imp 19034 89
imp 18932 18959
imp 19035 19036
imp 754 18453
all 19038
spec 19039 17 3199
spec 19037 1 19040
mp 1775 19041 3199
mp 18898 19042 3199
mp 16196 19031 19043
mp 16386 19044 3199
subst 18932 1 5 19045 3199
mp 17763 3199 19046
intro 19047
gen 19048
mp 18900 18917 19049
intro 19050
dne 19051
intro 19052
intro 19053
intro 19054
gen 19055
gen 19056
gen 19057
gen 19058
gen 19059
gen 19060
gen 19061
mp 828 18886 19062
intro 19063
imp 434 354
imp 315 19065
all 19066
+ 435 17
+ 19068 1
= 19069 5
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
imp 19067 19074
imp 19075 89
imp 19076 89
imp 315 19077
imp 19078 89
imp 19079 89
all 19080
+ 583 112
+ 19082 1
= 19083 5
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
imp 357 19088
imp 19089 89
imp 19090 89
imp 315 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
spec 367 113 3199
spec 19096 5 19097
imp 803 266
imp 1727 19099
all 19100
all 19101
imp 19102 89
imp 2130 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
all 19109
imp 19110 89
imp 770 721
imp 754 19112
all 19113
all 19114
imp 19115 89
all 19116
= 14703 5
imp 19118 89
all 19119
imp 19120 89
= 8 435
imp 19122 89
all 19123
imp 19124 89
imp 19125 354
imp 315 19126
all 19127
= 12330 5
imp 19129 89
all 19130
imp 19131 89
imp 803 721
imp 1727 19133
all 19134
all 19135
imp 19136 89
all 19137
imp 19138 89
imp 19132 19139
imp 19128 19140
imp 315 19141
= 12404 5
imp 19143 89
all 19144
imp 19145 89
imp 18452 721
imp 582 19147
all 19148
all 19149
imp 19150 89
all 19151
imp 19152 89
imp 19146 19153
imp 357 19154
imp 315 19155
all 19156
= 1031 592
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
imp 589 19162
imp 19163 89
imp 19164 721
imp 582 19165
all 19166
all 19167
imp 19168 89
all 19169
imp 19170 89
imp 16248 19171
imp 357 19172
imp 315 19173
all 19174
all 19175
spec 734 127 3199
spec 19176 112 19177
spec 19157 17 19178
spec 19142 1 19179
mp 315 19180 3199
mp 19067 19181 3199
= 14703 19068
imp 19183 89
all 19184
imp 19185 89
= 12330 19082
imp 19187 89
all 19188
imp 19189 89
imp 19087 19132
imp 19190 19191
= 12404 17
imp 19193 89
all 19194
imp 19195 89
imp 108 19146
imp 19196 19197
all 19198
spec 125 127 3199
spec 19199 6828 19200
spec 19192 1 19201
= 6828 6828
spec 19184 5 3199
refl 6828
law 19205
mp 19203 19204 19206
intro 19207
mp 19186 19202 19208
mp 19073 19209 3199
mp 19121 19182 19210
= 1042 1116
imp 19212 89
all 19213
imp 19214 89
+ 1121 435
= 17 19216
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
imp 19215 19221
imp 19222 89
imp 18452 266
imp 1111 19224
all 19225
all 19226
imp 19227 89
imp 19223 19228
imp 19229 89
imp 19230 89
all 19231
imp 19232 89
imp 19233 89
all 19234
imp 19235 89
= 633 18022
imp 19237 89
all 19238
imp 19239 89
* 1 18022
+ 19241 127
= 5 19242
imp 19243 89
all 19244
imp 19245 89
imp 19246 89
imp 19240 19247
imp 19248 89
= 127 18124
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
imp 18122 19254
imp 19255 89
= 112 18124
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 18122 19261
imp 19262 89
imp 19256 19263
imp 1727 19264
all 19265
all 19266
imp 19267 89
imp 19249 19268
imp 19269 89
imp 19270 89
all 19271
imp 19125 487
imp 315 19273
all 19274
= 8 583
imp 19276 89
all 19277
imp 19278 89
imp 19279 568
imp 315 19280
all 19281
* 844 127
s 19283
= 169 19284
imp 19285 89
all 19286
imp 19287 89
* 1 19284
+ 19289 17
= 5 19290
imp 19291 89
all 19292
imp 19293 89
imp 19294 89
imp 19288 19295
imp 19296 89
= 435 592
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
imp 589 19302
imp 19303 89
imp 19304 606
imp 1111 19305
all 19306
all 19307
imp 19308 89
imp 19297 19309
imp 19310 89
imp 19311 89
all 19312
imp 19313 89
imp 350 19314
imp 19282 19315
imp 564 19316
imp 350 439
imp 315 19318
all 19319
= 5 16379
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
imp 16378 19325
imp 19326 89
= 583 763
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
imp 760 19332
imp 19333 89
= 112 763
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
imp 760 19339
imp 19340 89
imp 19334 19341
imp 582 19342
all 19343
all 19344
imp 19345 89
imp 19327 19346
imp 19347 89
imp 19348 89
all 19349
imp 19350 89
imp 434 19351
imp 19320 19352
imp 430 19353
all 19354
spec 622 1 3199
spec 621 5 19356
spec 19355 112 19357
spec 19317 17 19358
mp 311 19359 3199
mp 19275 19360 3199
= 19083 17
imp 19362 89
all 19363
imp 19364 89
= 113 19082
imp 19366 89
all 19367
imp 19368 89
+ 590 127
= 128 19370
imp 19371 89
all 19372
imp 19373 89
+ 19370 1
= 19375 5
imp 19376 89
all 19377
imp 19378 89
imp 19379 706
imp 19374 19380
= 14703 17
imp 19382 89
all 19383
imp 19384 89
imp 108 19121
imp 19385 19386
all 19387
spec 125 17 3199
spec 19388 19068 19389
spec 19381 5 19390
+ 17 435
= 19392 19068
spec 19367 435 3199
spec 6946 435 6947
mp 19393 19394 19395
intro 19396
mp 19369 19391 19397
mp 19365 19398 3199
mp 117 19361 19399
= 966 3115
imp 19401 89
all 19402
imp 19403 89
+ 3120 583
= 17 19405
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
imp 19404 19410
imp 19411 89
imp 18475 266
imp 3110 19413
all 19414
all 19415
imp 19416 89
imp 19412 19417
imp 19418 89
imp 19419 89
all 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
spec 19423 1 3199
imp 803 19263
imp 1727 19427
all 19428
all 19429
imp 19430 89
imp 19249 19431
imp 19432 89
spec 19231 17 3199
mp 19249 3199 3199
= 435 17869
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
imp 17868 19440
imp 19441 89
= 127 17869
imp 19443 89
all 19444
imp 19445 89
imp 19446 89
imp 17868 19447
imp 19448 89
imp 19442 19449
imp 16244 19450
= 435 763
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
imp 760 19456
imp 19457 89
imp 19334 19458
imp 3110 19459
all 19460
spec 19461 5 3199
spec 19451 1 19462
mp 1727 19463 3199
* 369 794
s 19465
= 7 19466
imp 19467 89
all 19468
imp 19469 89
* 1 19466
+ 19471 5
= 967 19472
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
imp 19470 19477
imp 19478 89
imp 19479 19442
imp 16244 19480
imp 18475 19334
imp 3110 19482
all 19483
spec 19484 5 3199
spec 19481 1 19485
mp 1727 19486 3199
mp 803 19487 3199
mp 19256 19464 19488
intro 19489
intro 19490
gen 19491
gen 19492
mp 19430 19435 19493
intro 19494
mp 19433 19434 19495
intro 19496
mp 19233 19426 19497
intro 19498
intro 19499
mp 19267 3199 3199
intro 19501
intro 19502
mp 19269 3199 19503
intro 19504
dne 19505
mp 19267 19500 19506
intro 19507
intro 19435
intro 19509
mp 19269 3199 19510
intro 19511
dne 19512
mp 19249 19508 19513
intro 19514
mp 19270 19515 3199
mp 19425 3199 19516
intro 19517
gen 19518
mp 19272 19400 19519
intro 19520
dne 19521
mp 19236 3199 19522
intro 19523
gen 19524
mp 19117 19211 19525
intro 19526
dne 19527
intro 19528
mp 19073 3199 3199
intro 19530
intro 19531
mp 19075 3199 19532
intro 19533
dne 19534
mp 19073 19529 19535
intro 19536
mp 19067 3199 3199
intro 19538
intro 19539
mp 19075 3199 19540
intro 19541
dne 19542
mp 19067 19537 19543
intro 19544
mp 19076 3199 3199
intro 19546
intro 19547
mp 19078 3199 19548
intro 19549
dne 19550
mp 19076 19545 19551
intro 19552
mp 315 3199 3199
intro 19554
intro 19555
mp 19078 3199 19556
intro 19557
dne 19558
mp 315 19553 19559
intro 19560
mp 19079 19561 3199
mp 19111 3199 19562
intro 19563
gen 19564
mp 19081 19098 19565
intro 19566
dne 19567
gen 19568
gen 19569
gen 19570
gen 19571
mp 787 19064 19572
intro 19573
= 169 127
imp 19575 89
all 19576
imp 19577 89
imp 770 19263
imp 19578 19579
all 19580
all 19581
imp 19582 89
all 19583
imp 19584 89
imp 350 19585
all 19586
= 25 17
imp 19588 89
all 19589
imp 19590 89
spec 19586 5 3199
spec 92 5 3199
mp 19591 19592 19593
intro 19594
= 169 632
imp 19596 89
all 19597
imp 19598 89
imp 19599 19579
all 19600
all 19601
imp 19602 89
all 19603
imp 19604 89
imp 494 19605
imp 19586 19606
all 19607
= 2 17
imp 19609 89
all 19610
imp 19611 89
imp 251 722
all 19613
all 19614
imp 19615 89
all 19616
imp 19617 89
imp 19612 19618
ind 19586
= 0 259
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
imp 257 19625
imp 19626 89
imp 18131 19627
imp 251 19628
all 19629
all 19630
spec 19616 0 3199
= 169 17
imp 19633 89
all 19634
imp 19635 89
spec 181 5 3199
= 736 0
imp 19638 89
all 19639
imp 19640 89
imp 97 16252
imp 19641 19642
spec 16265 0 16266
spec 19643 5 19644
mp 251 19645 3199
spec 97 5 3199
mp 19612 19646 19647
mp 19636 19637 19648
intro 19649
dne 19650
intro 19651
intro 19652
gen 19653
gen 19654
mp 19631 19632 19655
intro 19656
intro 19657
mp 19619 19620 19658
mp 350 3199 3199
= 169 634
imp 19661 89
all 19662
imp 19663 89
imp 803 606
imp 19664 19665
all 19666
all 19667
imp 19668 89
all 19669
imp 19670 89
imp 17876 89
all 19672
imp 770 89
all 19674
imp 19675 89
= 794 259
imp 19677 89
all 19678
imp 19679 89
imp 19680 89
imp 257 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
all 19686
spec 406 435 3199
spec 19687 127 19688
spec 19676 5 19689
imp 18452 19341
imp 848 19691
all 19692
all 19693
imp 19694 89
all 19695
imp 19696 89
* 632 435
s 19698
= 169 19699
imp 19700 89
all 19701
imp 19702 89
* 1 19699
+ 19704 17
= 5 19705
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
imp 19703 19710
imp 19711 89
imp 19458 19341
imp 754 19713
all 19714
all 19715
imp 19716 89
imp 19712 19717
imp 19718 89
imp 19719 89
all 19720
= 302 435
imp 19722 89
all 19723
imp 19724 89
= 59 583
imp 19726 89
all 19727
imp 19728 89
imp 19125 19729
imp 315 19730
all 19731
* 634 583
s 19733
= 169 19734
imp 19735 89
all 19736
imp 19737 89
* 1 19734
+ 19739 17
= 5 19740
imp 19741 89
all 19742
imp 19743 89
imp 19744 89
imp 19738 19745
imp 19746 89
= 583 796
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
imp 793 19752
imp 19753 89
= 112 796
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
imp 793 19759
imp 19760 89
imp 19754 19761
imp 1727 19762
all 19763
all 19764
imp 19765 89
imp 19747 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
imp 19125 19771
imp 19732 19772
imp 19725 19773
= 302 583
imp 19775 89
all 19776
imp 19777 89
= 59 590
imp 19779 89
all 19780
imp 19781 89
imp 350 19782
imp 315 19783
all 19784
= 5 17756
imp 19786 89
all 19787
imp 19788 89
imp 19789 89
imp 17754 19790
imp 19791 89
= 590 18445
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
imp 18443 19797
imp 19798 89
= 112 18445
imp 19800 89
all 19801
imp 19802 89
imp 19803 89
imp 18443 19804
imp 19805 89
imp 19799 19806
imp 582 19807
all 19808
all 19809
imp 19810 89
imp 19792 19811
imp 19812 89
imp 19813 89
all 19814
imp 19815 89
imp 19279 19816
imp 19785 19817
imp 19778 19818
all 19819
= 761 592
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
imp 589 19825
imp 19826 89
imp 19827 606
imp 582 19828
all 19829
all 19830
imp 19831 89
imp 578 19832
imp 19833 89
imp 19834 89
all 19835
imp 19836 89
imp 350 19837
imp 571 19838
imp 564 19839
all 19840
all 19841
spec 622 5 3199
spec 19842 112 19843
spec 19820 17 19844
spec 19774 1 19845
mp 430 19846 3199
= 8 590
imp 19848 89
all 19849
imp 19850 89
imp 19851 19729
imp 315 19852
spec 19853 1 3199
mp 315 19854 3199
= 128 583
imp 19856 89
all 19857
imp 19858 89
= 25 435
imp 19860 89
all 19861
imp 19862 89
imp 19121 108
imp 19863 19864
spec 125 1 3199
spec 124 112 19866
spec 19865 435 19867
mp 434 19868 3199
mp 19859 19869 3199
mp 19279 19855 19870
intro 19871
intro 19872
gen 19873
mp 442 19847 19874
= 12404 127
imp 19876 89
all 19877
imp 19878 89
imp 16248 108
imp 18592 19880
spec 124 583 19866
spec 19881 112 19882
* 632 590
s 19884
= 7 19885
imp 19886 89
all 19887
imp 19888 89
* 1 19885
+ 19890 5
= 761 19891
imp 19892 89
all 19893
imp 19894 89
imp 19895 89
imp 19889 19896
imp 19897 89
= 8 761
imp 19899 89
all 19900
imp 19901 89
imp 19898 19902
= 8 794
imp 19904 89
all 19905
imp 19906 89
imp 803 19907
all 19908
= 8 967
imp 19910 89
all 19911
imp 19912 89
imp 18910 19913
all 19914
all 19915
spec 627 583 3199
spec 19916 435 19917
spec 19909 17 19918
spec 19903 1 19919
mp 17876 19920 3199
mp 19851 19883 19921
mp 19879 19922 3199
mp 434 19875 19923
imp 18475 19761
imp 15628 19925
all 19926
all 19927
imp 19928 89
all 19929
imp 19930 89
spec 19929 1 3199
= 5 435
imp 19933 89
= 736 590
imp 19935 89
all 19936
imp 19937 89
= 583 18996
imp 19939 89
all 19940
imp 19941 89
imp 19942 89
imp 18995 19943
imp 19944 89
= 127 18996
imp 19946 89
all 19947
imp 19948 89
imp 19949 89
imp 18995 19950
imp 19951 89
imp 19945 19952
imp 19938 19953
= 435 18445
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
imp 18443 19959
imp 19960 89
imp 19799 19961
imp 1111 19962
all 19963
spec 19964 5 3199
spec 19954 1 19965
mp 754 19966 3199
* 369 967
s 19968
= 7 19969
imp 19970 89
all 19971
imp 19972 89
* 1 19969
+ 19974 5
= 1031 19975
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
imp 19973 19980
imp 19981 89
imp 19982 19945
imp 19938 19983
imp 18499 19799
imp 1111 19985
all 19986
spec 19987 5 3199
spec 19984 1 19988
mp 754 19989 3199
mp 18452 19990 3199
mp 19458 19967 19991
intro 19992
= 25 583
imp 19994 89
all 19995
imp 19996 89
spec 18595 435 18596
spec 18602 435 18603
mp 848 19999 3199
mp 19997 19998 20000
mp 19934 20001 3199
mp 754 19993 20002
mp 19341 3199 20003
intro 20004
* 6 761
s 20006
= 169 20007
imp 20008 89
all 20009
imp 20010 89
* 1 20007
+ 20012 17
= 127 20013
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
imp 20011 20018
imp 20019 89
subst 15988 5 435 3199 15990
* 844 794
s 20022
= 7 20023
imp 20024 89
all 20025
imp 20026 89
* 1 20023
+ 20028 5
= 967 20029
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
imp 20027 20034
imp 20035 89
* 926 761
s 20037
= 7 20038
imp 20039 89
all 20040
imp 20041 89
* 1 20038
+ 20043 5
= 127 20044
imp 20045 89
all 20046
imp 20047 89
imp 20048 89
imp 20042 20049
imp 20050 89
= 633 20023
imp 20052 89
all 20053
imp 20054 89
+ 20028 127
= 967 20056
imp 20057 89
all 20058
imp 20059 89
imp 20060 89
imp 20055 20061
imp 20062 89
= 1042 2694
imp 20064 89
all 20065
imp 20066 89
+ 2699 435
= 1031 20068
imp 20069 89
all 20070
imp 20071 89
imp 20072 89
imp 20067 20073
imp 20074 89
= 7 2694
imp 20076 89
all 20077
imp 20078 89
+ 2699 5
= 1031 20080
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
imp 20079 20085
imp 20086 89
imp 20087 15888
imp 20075 20088
* 1172 1031
s 20090
= 169 20091
imp 20092 89
all 20093
imp 20094 89
* 1 20091
+ 20096 17
= 957 20097
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
imp 20095 20102
imp 20103 89
= 7 20091
imp 20105 89
all 20106
imp 20107 89
+ 20096 5
= 957 20109
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
imp 20108 20114
imp 20115 89
imp 20116 104
imp 20104 20117
all 20118
= 169 15433
imp 20120 89
all 20121
imp 20122 89
+ 15438 17
= 1017 20124
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
imp 20123 20129
imp 20130 89
imp 15446 104
imp 20131 20132
all 20133
all 20134
= 1079 533
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
imp 531 20140
imp 20141 89
= 1079 688
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
imp 687 20147
imp 20148 89
imp 20149 104
imp 20142 20150
all 20151
all 20152
all 20153
spec 701 794 3199
spec 20154 761 20155
spec 20135 435 20156
spec 20119 112 20157
spec 20089 1 20158
mp 20063 20159 3199
mp 20036 20160 3199
subst 20051 112 1 20161 3199
intro 20162
* 6 967
s 20164
= 169 20165
imp 20166 89
all 20167
imp 20168 89
* 1 20165
+ 20170 17
= 1031 20171
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
imp 20169 20176
imp 20177 89
= 1 583
refl 435
law 20180
subst 20179 435 5 20021 20181
subst 20178 5 435 20182 3199
mp 20036 20163 20183
subst 20020 435 5 20021 20184
mp 19341 3199 20185
intro 20186
mp 19934 20005 20187
intro 20188
dne 20189
intro 20190
intro 20191
gen 20192
gen 20193
mp 19694 19932 20194
intro 20195
intro 20196
mp 19716 3199 3199
intro 20198
intro 20199
mp 19718 3199 20200
intro 20201
dne 20202
mp 19716 20197 20203
intro 20204
mp 19712 3199 3199
intro 20206
intro 20207
mp 19718 3199 20208
intro 20209
dne 20210
mp 19712 20205 20211
intro 20212
mp 19719 20213 3199
mp 19931 3199 20214
intro 20215
gen 20216
mp 19721 19924 20217
intro 20218
dne 20219
mp 19697 3199 20220
intro 20221
gen 20222
mp 19673 19690 20223
intro 20224
dne 20225
mp 19671 3199 20226
intro 20227
gen 20228
mp 19584 19660 20229
intro 20230
dne 20231
intro 20232
= 25 168
imp 20234 89
all 20235
imp 20236 89
imp 186 108
imp 20237 20238
spec 124 193 19866
spec 20239 17 20240
spec 102 1 3199
mp 102 20241 20242
mp 494 20243 3199
mp 350 20233 20244
intro 20245
intro 20246
gen 20247
mp 19608 19659 20248
mp 19587 19595 20249
intro 20250
intro 20251
intro 20252
gen 20253
gen 20254
gen 20255
gen 20256
mp 735 19574 20257
intro 20258
+ 541 5
= 20260 435
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
imp 687 20265
imp 20266 89
+ 541 17
= 20268 435
imp 20269 89
all 20270
imp 20271 89
imp 20272 89
imp 531 20273
imp 20274 89
= 736 19699
imp 20276 89
all 20277
imp 20278 89
* 19699 1
+ 20280 112
= 20281 583
imp 20282 89
all 20283
imp 20284 89
imp 20285 89
imp 20279 20286
imp 20287 89
= 7 19699
imp 20289 89
all 20290
imp 20291 89
+ 20280 5
= 20293 583
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
imp 20292 20298
imp 20299 89
imp 20300 15719
imp 20288 20301
* 19734 1
+ 20303 17
= 20304 590
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
imp 19738 20309
imp 20310 89
= 7 19734
imp 20312 89
all 20313
imp 20314 89
+ 20303 5
= 20316 590
imp 20317 89
all 20318
imp 20319 89
imp 20320 89
imp 20315 20321
imp 20322 89
imp 20323 104
imp 20311 20324
all 20325
= 658 761
imp 20327 89
all 20328
imp 20329 89
imp 20330 89
imp 657 20331
imp 20332 89
= 375 761
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
imp 373 20338
imp 20339 89
imp 20340 104
imp 20333 20341
all 20342
all 20343
spec 677 127 3199
spec 20344 252 20345
spec 20326 5 20346
spec 20302 1 20347
+ 19704 5
= 583 20349
imp 20350 89
all 20351
imp 20352 89
imp 20353 89
imp 20292 20354
imp 20355 89
imp 20356 20300
* 585 1
+ 20358 5
= 20359 590
imp 20360 89
all 20361
imp 20362 89
imp 20363 89
imp 589 20364
imp 20365 89
imp 599 20366
all 20367
= 761 259
imp 20369 89
all 20370
imp 20371 89
imp 20372 89
imp 257 20373
imp 20374 89
= 389 761
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
imp 257 20380
imp 20381 89
imp 20375 20382
all 20383
all 20384
spec 682 127 3199
spec 20385 112 20386
spec 20368 17 20387
spec 20357 5 20388
mp 540 20389 3199
mp 20275 20348 20390
spec 20357 1 20388
mp 695 20392 3199
mp 20267 20391 20393
intro 20394
intro 20395
gen 20396
gen 20397
gen 20398
gen 20399
gen 20400
mp 702 20259 20401
intro 20402
mp 257 3199 3199
intro 20404
intro 20405
mp 265 3199 20406
intro 20407
dne 20408
mp 257 3199 20409
mp 263 3199 3199
intro 20411
intro 20412
mp 265 3199 20413
intro 20414
dne 20415
spec 20270 1 3199
* 499 5
+ 20418 17
= 20419 1
= 1 435
refl 127
law 20422
subst 20421 127 259 3199 20423
= 20419 42
= 541 532
spec 66 253 3199
spec 20426 1 20427
refl 389
law 20429
subst 20425 388 258 20428 20430
subst 20420 259 127 20424 20431
mp 390 20417 20432
intro 20433
mp 20272 3199 20434
intro 20435
gen 20436
mp 262 20416 20437
intro 20438
dne 20439
mp 393 20410 20440
intro 20441
intro 20442
gen 20443
gen 20444
gen 20445
gen 20446
mp 683 20403 20447
intro 20448
imp 644 89
all 20450
+ 639 17
= 640 20452
+ 1 127
= 20454 6945
= 127 112
imp 20455 20456
= 14704 13
= 435 5
imp 20458 20459
all 20460
spec 46 112 3199
spec 20461 17 20462
spec 20457 639 20463
+ 15889 127
= 20465 1
= 583 1
+ 15875 112
+ 15889 112
= 20468 20469
imp 350 15719
imp 121 20471
spec 214 5 3199
spec 20472 1 20473
= 736 634
imp 20475 89
all 20476
imp 20477 89
= 633 844
imp 20479 89
all 20480
imp 20481 89
+ 1731 112
= 20483 583
+ 15875 127
= 20485 583
imp 20486 204
imp 20484 20487
imp 20482 20488
= 1042 926
imp 20490 89
all 20491
imp 20492 89
+ 1115 127
= 20494 590
* 844 1
+ 20496 435
= 20497 590
imp 20498 204
imp 20495 20499
imp 20493 20500
all 20501
= 966 1172
imp 20503 89
all 20504
imp 20505 89
+ 3114 435
= 20507 761
* 926 1
+ 20509 17
= 20510 761
imp 20511 204
imp 20508 20512
imp 20506 20513
all 20514
all 20515
= 633 1620
imp 20517 89
all 20518
imp 20519 89
+ 2913 112
= 20521 794
* 1172 1
+ 20523 17
= 20524 794
imp 20525 204
imp 20522 20526
imp 20520 20527
all 20528
all 20529
all 20530
= 640 967
= 643 967
imp 20533 204
imp 20532 20534
imp 638 20535
all 20536
all 20537
all 20538
all 20539
spec 652 435 3199
spec 20540 127 20541
spec 20531 17 20542
spec 20516 112 20543
spec 20502 1 20544
spec 20489 5 20545
mp 20478 20546 3199
mp 644 20547 3199
mp 641 20548 3199
mp 108 20474 20549
= 1042 844
imp 20551 89
all 20552
imp 20553 89
= 20465 583
= 20468 583
imp 20556 350
imp 20555 20557
imp 20554 20558
= 966 926
imp 20560 89
all 20561
imp 20562 89
+ 1115 435
= 20564 590
+ 20496 127
= 20566 590
imp 20567 204
imp 20565 20568
imp 20563 20569
all 20570
= 927 1172
imp 20572 89
all 20573
imp 20574 89
+ 3114 583
= 20576 761
imp 20577 20512
imp 20575 20578
all 20579
all 20580
spec 20531 112 20542
spec 20581 17 20582
spec 20571 5 20583
spec 20559 1 20584
mp 638 20585 3199
mp 641 20586 3199
mp 644 20587 3199
mp 204 20550 20588
subst 15988 5 1 20589 15990
subst 15720 1 5 20590 15724
refl 20452
law 20592
subst 20470 5 1 20591 20593
= 1 20483
refl 643
law 20596
subst 20595 643 435 3199 20597
subst 20467 643 20452 20594 20598
subst 20466 435 20452 20599 3199
mp 20453 20464 20600
mp 15887 3199 20601
intro 20602
gen 20603
mp 20451 3199 20604
intro 20605
dne 20606
mp 37 3199 20607
intro 20608
gen 20609
mp 661 3199 20610
intro 20611
dne 20612
intro 20613
mp 669 3199 3199
intro 20615
intro 20616
mp 671 3199 20617
intro 20618
dne 20619
mp 669 20614 20620
intro 20621
mp 373 3199 3199
intro 20623
intro 20624
mp 671 3199 20625
intro 20626
dne 20627
mp 373 20622 20628
intro 20629
mp 672 20630 3199
intro 20631
mp 662 3199 3199
intro 20633
intro 20634
mp 664 3199 20635
intro 20636
dne 20637
mp 662 20632 20638
intro 20639
mp 657 3199 3199
intro 20641
intro 20642
mp 664 3199 20643
intro 20644
dne 20645
mp 657 20640 20646
intro 20647
mp 665 20648 3199
intro 20649
intro 20650
gen 20651
gen 20652
gen 20653
gen 20654
mp 678 20449 20655
intro 20656
s 20465
+ 20658 1
= 20659 20465
imp 20660 89
all 20661
imp 20662 89
spec 181 640 3199
+ 20483 1
= 20665 20465
imp 20666 89
all 20667
imp 20668 89
= 20659 20483
imp 20670 89
all 20671
imp 20672 89
+ 3201 435
s 20674
+ 20675 1
* 844 17
+ 20677 127
= 20676 20678
imp 20679 89
all 20680
imp 20681 89
+ 20678 1
= 20683 5
imp 20684 89
all 20685
imp 20686 89
= 20676 5
imp 20688 89
all 20689
imp 20690 89
imp 20687 20691
imp 20682 20692
+ 3513 583
s 20694
+ 20695 1
= 20696 17
imp 20697 89
all 20698
imp 20699 89
= 20696 5
imp 20701 89
all 20702
imp 20703 89
imp 108 20704
imp 20700 20705
all 20706
s 640
spec 125 20708 3199
spec 20707 643 20709
spec 20693 640 20710
+ 15889 634
+ 20712 1
= 20713 20483
imp 20714 89
all 20715
imp 20716 89
= 20659 20712
imp 20718 89
all 20719
imp 20720 89
+ 3201 844
= 20676 20722
imp 20723 89
all 20724
imp 20725 89
+ 20722 1
= 20727 5
imp 20728 89
all 20729
imp 20730 89
imp 20731 20691
imp 20726 20732
+ 639 632
spec 20707 20734 20709
spec 20733 643 20735
+ 15889 632
+ 20737 1
= 20738 20712
imp 20739 89
all 20740
imp 20741 89
= 20659 20737
imp 20743 89
all 20744
imp 20745 89
+ 3201 634
= 20676 20747
imp 20748 89
all 20749
imp 20750 89
+ 20747 1
= 20752 5
imp 20753 89
all 20754
imp 20755 89
imp 20756 20691
imp 20751 20757
+ 639 369
spec 20707 20759 20709
spec 20758 20734 20760
= 20708 20759
= 20658 1
imp 20763 20691
spec 110 20708 3199
spec 20764 20759 20765
= 1 20737
addS 639 112
law 20768
refl 20759
law 20770
subst 20767 20759 20708 20769 20771
mp 20762 20766 20772
mp 20746 20761 20773
+ 15889 1
= 20775 15889
imp 20776 89
all 20777
imp 20778 89
+ 3201 1
= 20780 3201
imp 20781 89
all 20782
imp 20783 89
= 1042 5
imp 20785 89
all 20786
imp 20787 89
+ 3201 5
= 20752 20789
imp 20790 89
all 20791
imp 20792 89
imp 20788 20793
imp 20784 20794
+ 3513 1
= 20796 3513
imp 20797 89
all 20798
imp 20799 89
+ 3513 17
+ 20801 1
+ 3513 5
= 20802 20803
imp 20804 89
all 20805
imp 20806 89
imp 108 20807
imp 20800 20808
all 20809
+ 3516 1
= 20811 112
imp 20812 89
all 20813
imp 20814 89
+ 3516 17
+ 20816 1
= 20817 135
imp 20818 89
all 20819
imp 20820 89
imp 108 20821
imp 20815 20822
all 20823
all 20824
spec 144 639 3199
spec 20825 639 20826
spec 20810 369 20827
spec 20795 632 20828
spec 92 639 3199
mp 20779 20829 20830
mp 638 20831 3199
mp 20742 20774 20832
mp 20721 20736 20833
+ 1731 1
= 20835 20483
imp 20836 89
all 20837
imp 20838 89
= 20713 1731
imp 20840 89
all 20841
imp 20842 89
= 20727 20677
imp 20844 89
all 20845
imp 20846 89
+ 20677 1
= 20848 5
imp 20849 89
all 20850
imp 20851 89
imp 20852 20731
imp 20847 20853
+ 3513 926
+ 20855 1
= 20856 17
imp 20857 89
all 20858
imp 20859 89
= 20856 5
imp 20861 89
all 20862
imp 20863 89
imp 108 20864
imp 20860 20865
all 20866
spec 125 20734 3199
spec 20867 642 20868
spec 20854 643 20869
* 634 168
+ 20871 1
= 20872 1731
imp 20873 89
all 20874
imp 20875 89
= 20713 20871
imp 20877 89
all 20878
imp 20879 89
* 844 369
= 20727 20881
imp 20882 89
all 20883
imp 20884 89
+ 20881 1
= 20886 5
imp 20887 89
all 20888
imp 20889 89
imp 20890 20731
imp 20885 20891
* 632 6
spec 20867 20893 20868
spec 20892 642 20894
= 20734 20893
= 20712 1
imp 20897 20731
spec 110 20734 3199
spec 20898 20893 20899
= 1 20871
mulS 632 5
law 20902
refl 20893
law 20904
subst 20901 20893 20734 20903 20905
mp 20896 20900 20906
mp 20880 20895 20907
= 20886 1115
imp 20909 89
all 20910
imp 20911 89
imp 16252 20912
imp 16423 20913
* 926 17
+ 20915 1
= 20916 3114
imp 20917 89
all 20918
imp 20919 89
imp 108 20920
imp 14939 20921
all 20922
= 3875 112
imp 20924 89
all 20925
imp 20926 89
* 1172 17
+ 20928 1
= 20929 148
imp 20930 89
all 20931
imp 20932 89
imp 108 20933
imp 20927 20934
all 20935
all 20936
spec 157 632 3199
spec 20937 632 20938
spec 20923 6 20939
spec 20914 1 20940
mp 16419 20941 16457
mp 186 20942 3199
mp 20876 20908 20943
mp 20843 20870 20944
= 643 643
spec 20837 17 3199
mp 20946 20947 20597
intro 20948
mp 20839 20945 20949
mp 20717 20834 20950
mp 20673 20711 20951
= 643 640
= 20483 1
imp 20954 20687
spec 110 643 3199
spec 20955 640 20956
= 1 20465
refl 640
law 20959
subst 20958 640 435 3199 20960
subst 20954 435 640 20961 3199
mp 20953 20957 20962
mp 20669 20952 20963
mp 20663 20664 20964
intro 20965
imp 204 89
spec 630 1 3199
spec 629 5 20968
mp 20967 20969 3199
mp 186 20966 20970
intro 20971
dne 20972
intro 20973
intro 20974
intro 20975
gen 20976
gen 20977
gen 20978
gen 20979
gen 20980
gen 20981
mp 653 20657 20982
intro 20983
imp 15720 89
spec 210 1 3199
spec 209 5 20986
imp 358 350
spec 206 5 3199
spec 20988 1 20989
mp 200 20990 3199
mp 204 20987 20991
imp 15719 121
spec 110 5 3199
spec 20993 1 20994
subst 15720 1 5 3199 15724
mp 104 20995 20996
mp 108 3199 20997
intro 20998
mp 20985 20992 20999
intro 21000
gen 21001
gen 21002
mp 631 20984 21003
intro 21004
+ 5 258
= 21006 127
spec 19861 258 3199
* 5 499
+ 17 21009
= 21010 1
= 25 42
spec 15 5 3199
spec 21012 258 21013
subst 21011 259 127 20424 21014
mp 21007 21008 21015
intro 21016
mp 19863 3199 21017
intro 21018
gen 21019
mp 262 20416 21020
intro 21021
dne 21022
intro 21023
gen 21024
gen 21025
gen 21026
gen 21027
mp 628 21005 21028
intro 21029
* 6 435
s 21031
* 21032 1
* 19699 17
s 21034
= 21033 21035
imp 21036 89
all 21037
imp 21038 89
imp 1982 21039
all 21040
imp 21041 89
all 21042
imp 204 439
imp 315 21044
all 21045
* 6 583
s 21047
* 21048 1
* 17689 17
s 21050
= 21049 21051
imp 21052 89
all 21053
imp 21054 89
imp 494 21055
all 21056
imp 21057 89
all 21058
imp 21059 89
imp 21046 21060
imp 430 21061
spec 513 17 3199
spec 21062 5 21063
mp 564 21064 3199
mp 571 21065 3199
+ 19704 112
= 5 21067
imp 21068 89
all 21069
imp 21070 89
imp 21071 89
imp 20279 21072
imp 21073 89
imp 770 19341
imp 754 21075
all 21076
all 21077
imp 21078 89
imp 21074 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
s 20418
* 498 435
+ 21086 17
* 21085 21087
+ 435 21088
= 21089 533
imp 21090 89
all 21091
imp 21092 89
imp 21093 89
imp 531 21094
imp 21095 89
* 19734 112
s 21097
* 19733 590
+ 21099 127
* 21098 21100
+ 590 21101
= 21102 592
imp 21103 89
all 21104
imp 21105 89
imp 21106 89
imp 589 21107
imp 21108 89
imp 599 21109
imp 582 21110
all 21111
all 21112
imp 21113 89
imp 21096 21114
imp 21115 89
s 388
* 252 127
+ 21118 5
* 21117 21119
+ 127 21120
spec 21082 21121 3199
= 25 498
imp 21123 89
all 21124
imp 21125 89
imp 121 18601
spec 175 5 3199
spec 21127 252 21128
= 128 498
imp 21130 89
all 21131
imp 21132 89
= 25 127
imp 21134 89
all 21135
imp 21136 89
= 113 435
imp 21138 89
all 21139
imp 21140 89
imp 19121 121
imp 21141 21142
= 128 17
imp 21144 89
all 21145
imp 21146 89
imp 108 706
imp 21147 21148
all 21149
spec 125 5 3199
spec 21150 112 21151
spec 21143 252 21152
mp 21137 21153 3199
+ 18294 1
= 21155 498
imp 21156 89
all 21157
imp 21158 89
= 128 18294
imp 21160 89
all 21161
imp 21162 89
* 51 435
= 14703 21164
imp 21165 89
all 21166
imp 21167 89
+ 21164 1
= 21169 5
imp 21170 89
all 21171
imp 21172 89
imp 21173 19121
imp 21168 21174
= 12330 17
imp 21176 89
all 21177
imp 21178 89
imp 108 19132
imp 21179 21180
all 21181
spec 125 112 3199
spec 21182 16551 21183
spec 21175 252 21184
= 112 16551
imp 15888 19121
spec 110 112 3199
spec 21187 16551 21188
= 1 18294
spec 56 112 3199
refl 16551
law 21192
subst 21190 16551 112 21191 21193
mp 21186 21189 21194
mp 21163 21185 21195
= 128 127
imp 21197 89
all 21198
imp 21199 89
= 21169 639
imp 21201 89
all 21202
imp 21203 89
imp 19121 21204
imp 15999 21205
= 302 634
imp 21207 89
all 21208
imp 21209 89
+ 16139 1
= 21211 1731
imp 21212 89
all 21213
imp 21214 89
imp 108 21215
imp 21210 21216
all 21217
= 21211 148
imp 21219 89
all 21220
imp 21221 89
imp 108 21222
imp 564 21223
all 21224
all 21225
spec 157 51 3199
spec 21226 168 21227
spec 21218 112 21228
spec 21206 112 21229
mp 15995 21230 16008
spec 92 112 3199
mp 21200 21231 21232
mp 21159 21196 21233
mp 21133 21154 21234
mp 21126 21129 21235
mp 531 3199 21236
* 1 21119
+ 21238 127
* 21239 253
+ 21240 5
= 21121 21241
spec 21091 21239 3199
s 541
* 21244 21087
+ 435 21245
* 1 21087
+ 21247 435
* 21248 499
+ 21249 17
= 21246 21250
s 20280
* 19698 583
+ 21253 5
* 21252 21254
+ 583 21255
* 1 21254
+ 21257 583
* 21258 19699
+ 21259 5
= 21256 21260
all 21261
s 20303
* 19733 17
+ 21264 5
* 21263 21265
+ 17 21266
* 1 21265
+ 21268 17
* 21269 19734
+ 21270 5
= 21267 21271
all 21272
all 21273
spec 526 252 3199
spec 21274 127 21275
spec 21262 5 21276
spec 21251 1 21277
mp 21242 21243 21278
intro 21279
mp 21093 21237 21280
intro 21281
mp 21096 3199 21282
= 20358 21101
imp 21284 89
all 21285
imp 21286 89
* 17750 1
= 21288 5
imp 21289 89
all 21290
imp 21291 89
= 3489 17756
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
imp 17754 21297
imp 21298 89
imp 21292 21299
imp 17763 21300
+ 21253 112
* 21035 21302
= 169 18919
imp 21304 89
all 21305
imp 21306 89
+ 18924 17
= 794 21308
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
imp 21307 21313
imp 21314 89
* 18919 1
= 21316 5
imp 21317 89
all 21318
imp 21319 89
= 15166 21308
imp 21321 89
all 21322
imp 21323 89
imp 21324 89
imp 21307 21325
imp 21326 89
imp 21320 21327
imp 21315 21328
all 21329
= 169 19466
imp 21331 89
all 21332
imp 21333 89
+ 19471 17
= 967 21335
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
imp 21334 21340
imp 21341 89
* 19466 1
= 21343 5
imp 21344 89
all 21345
imp 21346 89
+ 967 5
= 21348 21335
imp 21349 89
all 21350
imp 21351 89
imp 21352 89
imp 21334 21353
imp 21354 89
imp 21347 21355
imp 21342 21356
all 21357
all 21358
= 1031 533
imp 21360 89
all 21361
imp 21362 89
imp 21363 89
imp 531 21364
imp 21365 89
+ 1031 5
= 21367 533
imp 21368 89
all 21369
imp 21370 89
imp 21371 89
imp 531 21372
imp 21373 89
imp 545 21374
imp 21366 21375
all 21376
all 21377
all 21378
spec 559 583 3199
spec 21379 435 21380
spec 21359 5 21381
spec 21330 1 21382
spec 21301 21303 21383
mp 599 21384 3199
= 20358 21098
imp 21386 89
all 21387
imp 21388 89
* 844 590
s 21390
* 21391 127
s 21392
= 21288 21393
imp 21394 89
all 21395
imp 21396 89
* 21393 5
= 21288 21398
imp 21399 89
all 21400
imp 21401 89
imp 21397 21402
= 21316 17
imp 21404 89
all 21405
imp 21406 89
= 21316 69
imp 21408 89
all 21409
imp 21410 89
imp 21407 21411
all 21412
spec 335 21032 3199
spec 21413 21035 21414
spec 21403 21302 21415
* 6 590
s 21417
* 21418 1
= 21419 21393
imp 21420 89
all 21421
imp 21422 89
imp 2134 21423
spec 21424 5 3199
mp 582 21425 3199
mp 21389 21416 21426
mp 21287 21385 21427
intro 21428
intro 21429
gen 21430
gen 21431
mp 21113 21283 21432
intro 21433
mp 21116 21122 21434
intro 21435
mp 21084 3199 21436
intro 21437
gen 21438
mp 21043 21066 21439
intro 21440
dne 21441
intro 21442
intro 21443
intro 21444
gen 21445
gen 21446
gen 21447
gen 21448
mp 623 21030 21449
intro 21450
mp 531 3199 3199
intro 21452
intro 21453
mp 539 3199 21454
intro 21455
dne 21456
mp 531 3199 21457
mp 537 3199 3199
intro 21459
intro 21460
mp 539 3199 21461
intro 21462
dne 21463
+ 583 17
= 21465 21067
imp 21466 89
all 21467
imp 21468 89
= 20280 17
imp 21470 89
all 21471
+ 590 112
+ 19739 127
= 21473 21474
imp 21475 89
all 21476
imp 21477 89
* 8 19699
+ 21479 112
= 21465 21480
spec 21476 8 3199
* 18 19734
+ 21483 127
= 6945 21484
* 5 19699
+ 21486 112
= 1 590
refl 583
law 21489
subst 21488 583 21487 3199 21490
* 17 19734
+ 21492 127
+ 21493 1
= 21494 21484
* 19734 5
= 1 21496
refl 20280
law 21498
subst 21497 20280 17 3199 21499
subst 15891 17 20280 21500 15899
+ 21493 21496
= 21502 1
* 127 435
* 1 21504
* 1 435
* 5 21504
* 5 435
+ 21508 112
+ 21507 21509
+ 5 21510
+ 21506 21511
+ 21505 21512
+ 1 21513
= 1 21484
= 21484 1
+ 21507 21508
+ 5 21517
+ 21506 21518
+ 21505 21519
+ 1 21520
+ 21521 112
* 435 583
* 5 21523
* 5 583
* 17 21523
* 17 583
+ 21526 21527
+ 17 21528
+ 21525 21529
+ 21524 21530
+ 5 21531
+ 21532 127
= 21533 1
+ 21520 112
+ 1 21535
+ 21531 127
+ 5 21537
= 21538 8
= 21537 1
+ 21519 112
+ 21505 21541
+ 21530 127
+ 21524 21543
+ 21524 1
= 21544 21545
= 21543 1
+ 21518 112
+ 21506 21548
+ 21529 127
+ 21525 21550
+ 21525 1
= 21551 21552
= 21550 1
+ 21517 112
+ 5 21555
+ 21528 127
+ 17 21557
= 21558 25
+ 21528 1
+ 21527 1
+ 21526 21561
= 21560 21562
* 583 590
* 112 21564
+ 21565 5
+ 21566 1
+ 21565 8
= 21567 21568
all 21569
spec 23 21507 3199
spec 21570 21508 21571
spec 21563 112 21572
refl 21556
law 21574
subst 21559 21555 21510 21573 21575
+ 21529 1
+ 17 21560
= 21577 21578
spec 6862 21517 6863
spec 21579 112 21580
subst 21554 21556 21511 21576 21581
refl 21549
law 21583
subst 21553 21548 21511 21582 21584
+ 21530 1
+ 21525 21577
= 21586 21587
* 17 590
+ 21589 5
+ 21590 1
+ 21589 8
= 21591 21592
all 21593
spec 23 21506 3199
spec 21594 21518 21595
spec 21588 112 21596
subst 21547 21549 21512 21585 21597
refl 21542
law 21599
subst 21546 21541 21512 21598 21600
+ 21531 1
+ 21524 21586
= 21602 21603
* 17 21564
+ 21605 5
+ 21606 1
+ 21605 8
= 21607 21608
all 21609
spec 23 21505 3199
spec 21610 21519 21611
spec 21604 112 21612
subst 21540 21542 21513 21601 21613
refl 21536
law 21615
subst 21539 21535 21513 21614 21616
+ 21532 1
+ 5 21602
= 21618 21619
spec 23 1 3199
spec 22 21520 21621
spec 21620 112 21622
subst 21534 21536 21514 21617 21623
= 21484 20454
= 21483 1
+ 21504 435
+ 51 21627
* 13 21628
+ 21523 583
+ 51 21630
* 6854 21631
= 21632 1
+ 21505 21506
+ 1 21634
+ 21635 21518
+ 21524 21525
+ 5 21637
+ 21638 21529
= 21639 1
+ 21634 21518
+ 1 21641
+ 21637 21529
+ 5 21643
= 21644 8
+ 21637 1
+ 21524 21552
= 21646 21647
spec 21610 21506 21611
spec 21648 21518 21649
refl 21642
law 21651
subst 21645 21641 21520 21650 21652
+ 21638 1
+ 5 21646
= 21654 21655
spec 22 21634 21621
spec 21656 21518 21657
subst 21640 21642 21521 21653 21658
* 1 21628
* 5 21628
+ 21660 21661
* 5 21631
* 17 21631
+ 21663 21664
= 21665 1
+ 21635 21661
+ 21638 21664
= 21668 21654
= 21664 1
* 5 51
* 5 21627
+ 21671 21672
* 17 51
* 17 21630
+ 21674 21675
= 21676 1
+ 5 21672
+ 17 21675
= 21679 25
+ 21523 1
* 17 21681
+ 21526 70
= 21682 21683
* 112 8
+ 148 324
= 21685 21686
all 21687
spec 74 5 3199
spec 21688 21504 21689
spec 21684 435 21690
refl 21678
law 21692
subst 21680 21672 21517 21691 21693
+ 1 21675
= 21676 21695
spec 53 5 3199
refl 21673
law 21698
subst 21696 21671 5 21697 21699
subst 21677 21678 21518 21694 21700
* 17 302
+ 21674 70
= 21702 21703
spec 21688 51 21689
spec 21704 21627 21705
subst 21670 21673 21518 21701 21706
refl 21667
law 21708
subst 21669 21661 21518 21707 21709
+ 1 21664
= 21665 21711
= 21663 1
* 1 21627
+ 52 21714
* 5 21630
+ 21671 21716
= 21717 1
+ 1 21714
+ 5 21716
= 21720 8
* 5 21681
+ 21524 59
= 21722 21723
spec 74 1 3199
spec 73 21504 21725
spec 21724 435 21726
refl 21719
law 21728
subst 21721 21714 21634 21727 21729
+ 1 21716
= 21717 21731
spec 53 1 3199
refl 21715
law 21734
subst 21732 52 1 21733 21735
subst 21718 21719 21635 21730 21736
* 5 302
+ 21671 59
= 21738 21739
spec 73 51 21725
spec 21740 21627 21741
subst 21713 21715 21635 21737 21742
refl 21662
law 21744
subst 21712 21660 21635 21743 21745
subst 21666 21667 21636 21710 21746
* 6854 1
+ 59 70
= 21748 21749
spec 80 1 3199
spec 79 5 21751
spec 21750 21628 21752
subst 21633 21662 21636 21747 21753
subst 21633 21636 21521 21659 21754
* 13 19699
* 6854 19734
= 21757 21748
= 19734 1
+ 21627 51
+ 21630 51
= 21761 1
+ 51 435
+ 21504 21763
+ 21523 302
+ 51 21681
= 21765 21766
+ 21564 8
+ 21564 1
+ 5 21769
= 21768 21770
all 21771
spec 34 21504 3199
spec 21772 51 21773
spec 21767 435 21774
+ 435 51
+ 21504 21776
+ 583 51
+ 21523 21778
= 21779 21681
+ 1 583
= 12330 21781
spec 15 435 3199
spec 21782 51 21783
refl 21777
law 21785
subst 21780 21776 21763 21784 21786
+ 21630 1
+ 21523 12330
= 21788 21789
+ 21564 5
+ 21791 1
= 21792 21768
all 21793
spec 23 21504 3199
spec 21794 435 21795
spec 21790 51 21796
subst 21762 21777 21764 21787 21797
subst 21762 21764 21628 21775 21798
s 21627
= 1 21761
+ 21627 0
s 21802
+ 21630 0
s 21804
= 21805 193
add0 21627
law 21807
refl 21803
law 21809
subst 21806 21802 21627 21808 21810
addS 21627 0
law 21812
subst 21762 21803 21800 21811 21813
refl 21760
law 21815
subst 21801 21760 21800 21814 21816
= 19734 193
= 19733 1
+ 51 127
* 21820 435
* 21763 583
= 21822 1
+ 435 21504
spec 21782 21504 21783
+ 21164 21504
* 51 583
+ 21827 21523
+ 1 21523
= 21828 21829
spec 56 435 3199
refl 21826
law 21832
subst 21830 21164 435 21831 21833
* 21763 1
+ 55 2111
= 21835 21836
spec 6904 127 6905
spec 21837 435 21838
subst 21823 21826 21824 21834 21839
subst 21823 21824 21627 21825 21840
* 1 583
= 19733 21842
= 634 1
+ 127 51
spec 14705 51 14706
= 1 21776
= 21776 1
+ 127 0
s 21849
+ 435 0
s 21851
= 21852 193
add0 127
law 21854
refl 21850
law 21856
subst 21853 21849 127 21855 21857
addS 127 0
law 21859
subst 21848 21850 632 21858 21860
refl 21845
law 21862
subst 21847 21845 632 21861 21863
subst 21844 21845 21820 21846 21864
refl 19698
law 21866
subst 21843 632 21820 21865 21867
subst 21819 21821 21627 21841 21868
refl 19699
law 21870
subst 21818 19698 21627 21869 21871
subst 21759 21800 21760 21817 21872
subst 21759 21760 21628 21799 21873
refl 21756
law 21875
subst 21758 19699 21628 21874 21876
= 21483 19739
spec 21012 1 21013
refl 21479
law 21880
subst 21878 8 13 21879 21881
subst 21626 21756 21629 21877 21882
subst 21626 21629 21521 21755 21883
refl 21480
law 21885
subst 21625 21479 21521 21884 21886
subst 21516 21522 21514 21624 21887
subst 21515 21480 21514 21888 21886
+ 21511 21635
+ 21527 127
+ 21526 21891
+ 17 21892
+ 21893 21638
= 21894 1
+ 21506 21510
+ 21505 21896
+ 1 21897
+ 5 21898
+ 21525 21892
+ 21524 21900
+ 5 21901
+ 17 21902
= 21903 1
+ 5 21897
+ 1 21905
+ 17 21901
+ 5 21907
= 21908 8
= 21907 1
+ 5 21896
+ 21505 21911
+ 17 21900
+ 21524 21913
= 21914 21545
+ 17 21552
+ 21525 25
= 21916 21917
+ 5 113
= 6860 21919
all 21920
spec 34 5 3199
spec 21921 21506 21922
spec 21918 21510 21923
refl 21912
law 21925
subst 21915 21911 21512 21924 21926
+ 17 21545
+ 21524 25
= 21928 21929
spec 21921 21505 21922
spec 21930 21896 21931
subst 21910 21912 21513 21927 21932
refl 21906
law 21934
subst 21909 21905 21513 21933 21935
spec 21921 1 21922
spec 32 21897 21937
subst 21904 21906 21514 21936 21938
+ 21510 21635
+ 5 21940
+ 21892 21638
+ 17 21942
= 21943 25
= 21942 1
+ 21506 21509
+ 21505 21946
+ 1 21947
+ 21507 21948
+ 21525 21891
+ 21524 21950
+ 5 21951
+ 21526 21952
= 21953 1
+ 21507 21947
+ 1 21955
+ 21526 21951
+ 5 21957
= 21958 8
= 21957 1
+ 21507 21946
+ 21505 21961
+ 21526 21950
+ 21524 21963
= 21964 21545
+ 21526 21552
+ 21526 1
+ 21525 21967
= 21966 21968
+ 21565 1
+ 5 21970
= 21568 21971
all 21972
spec 34 21507 3199
spec 21973 21506 21974
spec 21969 21509 21975
refl 21962
law 21977
subst 21965 21961 21896 21976 21978
+ 21526 21545
+ 21524 21967
= 21980 21981
spec 21973 21505 21974
spec 21982 21946 21983
subst 21960 21962 21897 21979 21984
refl 21956
law 21986
subst 21959 21955 21897 21985 21987
+ 21526 8
+ 5 21967
= 21989 21990
spec 21973 1 21974
spec 21991 21947 21992
subst 21954 21956 21898 21988 21993
+ 21509 21635
+ 21507 21995
+ 21891 21638
+ 21526 21997
= 21998 21967
= 21997 1
+ 21506 112
+ 21505 22001
+ 1 22002
+ 21508 22003
+ 21525 127
+ 21524 22005
+ 5 22006
+ 21527 22007
= 22008 1
+ 21508 22002
+ 1 22010
+ 21527 22006
+ 5 22012
= 22013 8
= 22012 1
+ 21508 22001
+ 21505 22016
+ 21527 22005
+ 21524 22018
= 22019 21545
+ 21527 21552
+ 21525 21561
= 22021 22022
* 112 590
+ 22024 8
+ 22024 1
+ 5 22026
= 22025 22027
all 22028
spec 34 21508 3199
spec 22029 21506 22030
spec 22023 112 22031
refl 22017
law 22033
subst 22020 22016 21946 22032 22034
+ 21527 21545
+ 21524 21561
= 22036 22037
spec 22029 21505 22030
spec 22038 22001 22039
subst 22015 22017 21947 22035 22040
refl 22011
law 22042
subst 22014 22010 21947 22041 22043
+ 21527 8
+ 5 21561
= 22045 22046
spec 22029 1 22030
spec 22047 22002 22048
subst 22009 22011 21948 22044 22049
+ 112 21635
+ 21508 22051
+ 127 21638
+ 21527 22053
= 22054 21561
= 22053 1
+ 112 21634
+ 1 22057
+ 127 21637
+ 5 22059
= 22060 8
= 22059 1
+ 112 21506
+ 21505 22063
+ 127 21525
+ 21524 22065
= 22066 21545
= 128 20454
spec 15 112 3199
spec 22068 21506 22069
refl 22064
law 22071
subst 22067 22063 22001 22070 22072
+ 127 21545
+ 21524 128
= 22074 22075
+ 435 8
+ 5 14703
= 22077 22078
all 22079
spec 34 112 3199
spec 22080 21505 22081
spec 22076 21506 22082
subst 22062 22064 22002 22073 22083
refl 22058
law 22085
subst 22061 22057 22002 22084 22086
+ 127 8
+ 5 128
= 22088 22089
spec 22080 1 22081
spec 22090 21634 22091
subst 22056 22058 22003 22087 22092
refl 22052
law 22094
subst 22055 22051 22003 22093 22095
+ 21891 1
+ 21527 128
= 22097 22098
+ 22024 5
+ 22100 1
= 22101 22025
all 22102
spec 23 21508 3199
spec 22103 112 22104
spec 22099 21635 22105
subst 22000 22052 22004 22096 22106
subst 22000 22004 21948 22050 22107
refl 21996
law 22109
subst 21999 21995 21948 22108 22110
+ 21892 1
+ 21526 22097
= 22112 22113
spec 21570 21509 21571
spec 22114 21635 22115
subst 21945 21996 21949 22111 22116
subst 21945 21949 21898 21994 22117
refl 21941
law 22119
subst 21944 21940 21898 22118 22120
+ 21893 1
+ 17 22112
= 22122 22123
spec 6862 21510 6863
spec 22124 21635 22125
subst 21895 21941 21899 22121 22126
subst 21895 21899 21514 21939 22127
+ 21511 20280
+ 21893 21496
= 22130 22122
= 21496 1
* 21628 1
* 21631 5
= 22134 1
* 21627 1
+ 55 22136
* 21630 5
+ 233 22138
= 22139 1
+ 1 22136
+ 5 22138
= 22142 8
= 22138 1
* 21504 1
+ 22145 2111
* 21523 5
+ 22147 14443
= 22148 1
+ 21505 2111
+ 21524 14443
= 22151 21545
= 14974 21842
spec 66 435 3199
spec 22153 1 22154
refl 22150
law 22156
subst 22152 2111 21506 22155 22157
+ 1 14443
= 22148 22159
= 22147 1
* 127 21506
* 435 21525
= 22163 1
* 1 127
* 22165 435
* 21508 1
* 5 2111
= 22167 22168
spec 86 1 3199
spec 85 127 22170
spec 22169 435 22171
* 2471 435
* 14389 583
= 22174 21842
= 2111 21506
spec 66 127 3199
spec 22176 1 22177
refl 22173
law 22179
subst 22175 2471 22165 22178 22180
= 1 22174
* 14389 1
* 435 59
= 22183 22184
* 14443 1
* 583 59
= 22186 22187
all 22188
spec 86 127 3199
spec 22189 1 22190
spec 22185 435 22191
subst 22182 22173 22162 22192 22180
subst 22164 22173 22166 22181 22193
subst 22164 22166 21505 22172 22194
* 127 2111
* 435 14443
= 22197 2111
refl 22196
law 22199
subst 22198 2111 21506 22155 22200
* 21523 1
* 435 14974
= 22202 22203
spec 22189 435 22190
spec 22204 1 22205
subst 22161 22196 22162 22201 22206
subst 22161 22162 21505 22195 22207
refl 22146
law 22209
subst 22160 22145 21505 22208 22210
subst 22149 22150 21634 22158 22211
* 21630 1
+ 22202 14974
= 22213 22214
* 21791 1
* 21564 1
+ 22217 59
= 22216 22218
all 22219
spec 80 21504 3199
spec 22220 435 22221
spec 22215 1 22222
subst 22144 22146 21634 22212 22223
refl 22141
law 22225
subst 22143 22136 21634 22224 22226
+ 1 22138
= 22139 22228
spec 56 1 3199
refl 22137
law 22231
subst 22229 55 1 22230 22232
subst 22140 22141 21635 22227 22233
* 21631 1
+ 55 22213
= 22235 22236
spec 6904 21627 6905
spec 22237 1 22238
subst 22135 22137 21635 22234 22239
= 21496 64
subst 22241 19699 21628 21874 21499
subst 22132 22133 21635 22240 22242
refl 22129
law 22244
subst 22131 20280 21635 22243 22245
+ 1 21496
= 21502 22247
= 21493 1
= 21493 20454
= 21492 1
= 21492 70
refl 21486
law 22253
subst 22252 19699 21628 21874 22254
subst 22251 21661 21518 21707 22255
refl 21487
law 22257
subst 22250 21486 21518 22256 22258
subst 22249 21548 21511 21582 22259
+ 21487 20280
refl 22261
law 22262
subst 22248 21487 21511 22260 22263
subst 21503 22129 21890 22246 22264
subst 21503 21890 21514 22128 22265
subst 21503 21514 21480 21889 22266
subst 21495 20280 17 21501 22267
subst 21485 21487 583 21491 22268
mp 21481 21482 22269
intro 22270
mp 21478 3199 22271
intro 22272
gen 22273
mp 21472 3199 22274
intro 22275
dne 22276
mp 21469 3199 22277
intro 22278
gen 22279
mp 536 21464 22280
intro 22281
dne 22282
mp 550 21458 22283
intro 22284
intro 22285
intro 22286
gen 22287
gen 22288
gen 22289
gen 22290
gen 22291
mp 560 21451 22292
intro 22293
+ 1004 17
* 737 22295
+ 112 22296
= 22297 1
* 1 2470
* 17 112
* 1 22300
* 112 112
* 17 22302
* 1 22303
+ 17 22300
+ 5 22305
+ 22304 22306
+ 22301 22307
+ 22299 22308
+ 64 22309
* 5 22295
+ 22311 112
* 22312 632
+ 22313 17
= 1 22314
= 22314 1
+ 22304 22305
+ 22301 22317
+ 22299 22318
+ 64 22319
+ 22320 5
* 17 127
* 5 22322
* 112 127
* 5 22324
* 127 127
* 112 22326
* 5 22327
+ 112 22324
+ 22328 22329
+ 22325 22330
+ 22323 22331
+ 2940 22332
+ 22333 17
= 22334 1
+ 22319 5
+ 64 22336
+ 22332 17
+ 2940 22338
+ 2940 1
= 22339 22340
= 22338 1
+ 22318 5
+ 22299 22343
+ 22331 17
+ 22323 22345
+ 22323 1
= 22346 22347
= 22345 1
+ 22317 5
+ 22301 22350
+ 22330 17
+ 22325 22352
+ 22325 1
= 22353 22354
= 22352 1
+ 22305 5
+ 22304 22357
+ 22329 17
+ 22328 22359
+ 22328 1
= 22360 22361
= 22359 1
+ 5 22300
+ 17 22364
= 15167 6858
all 22090
spec 34 17 3199
spec 22367 5 22368
spec 22366 22300 22369
+ 22300 5
+ 17 22371
+ 22324 17
+ 112 22373
= 22374 113
+ 22324 1
+ 1 22324
= 22376 22377
spec 15 22300 3199
spec 22378 5 22379
refl 22372
law 22381
subst 22375 22371 22364 22380 22382
+ 22329 1
+ 112 22376
= 22384 22385
+ 6828 1
= 22387 22088
all 22388
spec 23 17 3199
spec 22389 22300 22390
spec 22386 5 22391
subst 22363 22372 22365 22383 22392
subst 22363 22365 22306 22370 22393
refl 22358
law 22395
subst 22362 22357 22306 22394 22396
+ 22330 1
+ 22328 22384
= 22398 22399
* 435 435
* 127 22401
* 17 22402
+ 22403 5
+ 22404 1
+ 22403 8
= 22405 22406
all 22407
spec 23 22304 3199
spec 22408 22305 22409
spec 22400 5 22410
subst 22356 22358 22307 22397 22411
refl 22351
law 22413
subst 22355 22350 22307 22412 22414
+ 22331 1
+ 22325 22398
= 22416 22417
* 17 21504
+ 22419 5
+ 22420 1
+ 22419 8
= 22421 22422
all 22423
spec 23 22301 3199
spec 22424 22317 22425
spec 22418 5 22426
subst 22349 22351 22308 22415 22427
refl 22344
law 22429
subst 22348 22343 22308 22428 22430
+ 22332 1
+ 22323 22416
= 22432 22433
* 112 435
* 17 22435
+ 22436 5
+ 22437 1
+ 22436 8
= 22438 22439
all 22440
spec 23 22299 3199
spec 22441 22318 22442
spec 22434 5 22443
subst 22342 22344 22309 22431 22444
refl 22337
law 22446
subst 22341 22336 22309 22445 22447
+ 22333 1
+ 2940 22432
= 22449 22450
+ 22371 1
+ 22300 8
= 22452 22453
all 22454
spec 23 64 3199
spec 22455 22319 22456
spec 22451 5 22457
subst 22335 22337 22310 22448 22458
= 22314 42
= 22313 1
+ 22301 17
+ 64 22462
+ 51 112
* 22463 22464
+ 22325 112
+ 2940 22466
* 22467 21820
= 22468 1
+ 64 22299
+ 22470 22318
+ 2940 22323
+ 22472 1
+ 2940 22347
= 22473 22474
spec 22455 22299 22456
spec 22475 22318 22476
* 64 22464
* 22462 22464
+ 22478 22479
* 2940 21820
* 22466 21820
+ 22481 22482
= 22483 1
+ 22470 22479
+ 22472 22482
= 22486 22473
= 22482 1
+ 22301 22304
+ 22489 22305
+ 22325 22328
+ 22491 1
+ 22325 22361
= 22492 22493
spec 22424 22304 22425
spec 22494 22305 22495
* 22301 22464
* 17 22464
+ 22497 22498
* 22325 21820
* 112 21820
+ 22500 22501
= 22502 1
+ 22489 22498
+ 22491 22501
= 22505 22492
= 22501 1
+ 21674 22300
* 112 51
+ 22509 22324
= 22510 22377
spec 53 17 3199
refl 22508
law 22513
subst 22511 21674 17 22512 22514
* 112 302
+ 22509 324
= 22516 22517
* 127 8
+ 11624 2471
= 22519 22520
all 22521
spec 74 17 3199
spec 22522 51 22523
spec 22518 112 22524
subst 22507 22508 22305 22515 22525
refl 22504
law 22527
subst 22506 22498 22305 22526 22528
+ 1 22501
= 22502 22530
= 22500 1
* 22301 51
* 22301 112
+ 22533 22534
* 22325 51
* 22325 127
+ 22536 22537
= 22538 1
+ 22301 22534
+ 22325 22537
= 22541 22354
= 22537 1
* 22300 112
* 1 22544
* 22324 127
* 5 22546
= 22547 59
* 22324 1
* 112 2471
= 22549 22550
* 11624 1
* 127 59
= 22552 22553
all 22554
spec 86 17 3199
spec 22555 112 22556
spec 22551 112 22557
refl 22545
law 22559
subst 22548 22544 22303 22558 22560
* 22325 1
* 5 22549
= 22562 22563
spec 85 22300 22170
spec 22564 112 22565
subst 22543 22545 22304 22561 22566
refl 22540
law 22568
subst 22542 22534 22304 22567 22569
+ 1 22537
= 22538 22571
spec 53 22301 3199
refl 22535
law 22574
subst 22572 22533 22301 22573 22575
subst 22539 22540 22489 22570 22576
* 22325 302
+ 22536 22562
= 22578 22579
* 22419 8
* 22419 5
* 22419 1
+ 22582 22583
= 22581 22584
all 22585
spec 74 22301 3199
spec 22586 51 22587
spec 22580 112 22588
subst 22532 22535 22489 22577 22589
refl 22499
law 22591
subst 22531 22497 22489 22590 22592
subst 22503 22504 22490 22529 22593
* 22466 1
+ 22562 324
= 22595 22596
* 22420 1
+ 22583 59
= 22598 22599
all 22600
spec 80 22301 3199
spec 22601 17 22602
spec 22597 22464 22603
subst 22488 22499 22490 22594 22604
subst 22488 22490 22318 22496 22605
refl 22485
law 22607
subst 22487 22479 22318 22606 22608
+ 1 22482
= 22483 22610
= 22481 1
* 64 51
* 64 112
+ 22613 22614
* 2940 51
* 2940 127
+ 22616 22617
= 22618 1
+ 64 22614
+ 2940 22617
= 22621 22340
* 2940 1
* 5 70
= 22623 22624
spec 85 5 22170
spec 22625 112 22626
refl 22620
law 22628
subst 22622 22614 22299 22627 22629
+ 1 22617
= 22618 22631
spec 53 64 3199
refl 22615
law 22634
subst 22632 22613 64 22633 22635
subst 22619 22620 22470 22630 22636
* 2940 302
+ 22616 22623
= 22638 22639
* 22300 8
* 22300 5
* 22300 1
+ 22642 22643
= 22641 22644
all 22645
spec 74 64 3199
spec 22646 51 22647
spec 22640 112 22648
subst 22612 22615 22470 22637 22649
refl 22480
law 22651
subst 22611 22478 22470 22650 22652
subst 22484 22485 22471 22609 22653
* 22467 1
+ 22623 22595
= 22655 22656
* 22371 1
+ 22643 59
= 22658 22659
all 22660
spec 80 64 3199
spec 22661 22462 22662
spec 22657 22464 22663
subst 22469 22480 22471 22654 22664
subst 22469 22471 22320 22477 22665
* 22463 369
* 22467 632
= 22668 22655
= 632 1
+ 112 51
spec 22068 51 22069
= 1 21845
= 21845 1
+ 112 0
s 22675
= 21850 193
add0 112
law 22678
refl 22676
law 22680
subst 22677 22675 112 22679 22681
addS 112 0
law 22683
subst 22674 22676 369 22682 22684
refl 22671
law 22686
subst 22673 22671 369 22685 22687
subst 22670 22671 22464 22672 22688
refl 22667
law 22690
subst 22669 369 22464 22689 22691
* 1 632
= 22313 22693
= 22312 1
+ 64 22301
+ 22696 17
+ 2940 22325
+ 22698 1
+ 2940 22354
= 22699 22700
spec 22455 22301 22456
spec 22701 17 22702
= 22312 6945
= 22311 1
* 1 22364
* 5 25
+ 2940 59
= 22707 22708
spec 73 5 21725
spec 22709 22300 22710
= 22311 59
= 22295 1
= 22295 42
= 2471 22165
spec 66 112 3199
spec 22715 17 22716
refl 516
law 22718
subst 22714 419 22300 22717 22719
subst 22713 22371 22364 22380 22720
refl 519
law 22722
subst 22712 516 22364 22721 22723
subst 22705 22706 22696 22711 22724
refl 520
law 22726
subst 22704 519 22696 22725 22727
subst 22695 22697 22463 22703 22728
refl 521
law 22730
subst 22694 520 22463 22729 22731
subst 22461 22667 22465 22692 22732
subst 22461 22465 22320 22666 22733
refl 522
law 22735
subst 22460 521 22320 22734 22736
subst 22316 22321 22310 22459 22737
subst 22315 522 22310 22738 22736
+ 22304 22364
+ 22301 22740
+ 22299 22741
+ 64 22742
+ 17 22743
+ 17 22324
+ 22328 22745
+ 22325 22746
+ 22323 22747
+ 2940 22748
+ 112 22749
= 22750 1
+ 17 22742
+ 64 22752
+ 112 22748
+ 2940 22754
= 22755 22340
= 22754 1
+ 17 22741
+ 22299 22758
+ 112 22747
+ 22323 22760
= 22761 22347
= 22760 1
+ 17 22740
+ 22301 22764
+ 112 22746
+ 22325 22766
= 22767 22354
= 22766 1
+ 22304 22365
+ 112 22745
+ 22328 22771
= 22772 22361
refl 22770
law 22774
subst 22773 22365 22306 22370 22775
+ 112 22361
+ 22328 113
= 22777 22778
spec 22367 22304 22368
spec 22779 22364 22780
subst 22769 22770 22307 22776 22781
refl 22765
law 22783
subst 22768 22764 22307 22782 22784
+ 112 22354
+ 22325 113
= 22786 22787
spec 22367 22301 22368
spec 22788 22740 22789
subst 22763 22765 22308 22785 22790
refl 22759
law 22792
subst 22762 22758 22308 22791 22793
+ 112 22347
+ 22323 113
= 22795 22796
spec 22367 22299 22368
spec 22797 22741 22798
subst 22757 22759 22309 22794 22799
refl 22753
law 22801
subst 22756 22752 22309 22800 22802
+ 112 22340
+ 2940 113
= 22804 22805
spec 22367 64 22368
spec 22806 22742 22807
subst 22751 22753 22310 22803 22808
= 22297 113
= 22296 1
* 1 112
+ 1 22812
+ 51 22813
* 22814 22364
+ 5 2110
+ 51 22816
* 22817 22745
= 22818 1
+ 22299 22489
+ 64 22820
+ 22364 22821
+ 22323 22491
+ 2940 22823
+ 22745 22824
= 22825 1
+ 22304 22300
+ 22301 22827
+ 22299 22828
+ 64 22829
+ 5 22830
+ 22328 22324
+ 22325 22832
+ 22323 22833
+ 2940 22834
+ 17 22835
= 22836 1
+ 5 22829
+ 64 22838
+ 17 22834
+ 2940 22840
= 22841 22340
= 22840 1
+ 5 22828
+ 22299 22844
+ 17 22833
+ 22323 22846
= 22847 22347
= 22846 1
+ 5 22827
+ 22301 22850
+ 17 22832
+ 22325 22852
= 22853 22354
+ 17 22361
+ 22328 25
= 22855 22856
spec 21921 22304 21922
spec 22857 22300 22858
refl 22851
law 22860
subst 22854 22850 22740 22859 22861
+ 17 22354
+ 22325 25
= 22863 22864
spec 21921 22301 21922
spec 22865 22827 22866
subst 22849 22851 22741 22862 22867
refl 22845
law 22869
subst 22848 22844 22741 22868 22870
+ 17 22347
+ 22323 25
= 22872 22873
spec 21921 22299 21922
spec 22874 22828 22875
subst 22843 22845 22742 22871 22876
refl 22839
law 22878
subst 22842 22838 22742 22877 22879
+ 17 22340
+ 2940 25
= 22881 22882
spec 21921 64 21922
spec 22883 22829 22884
subst 22837 22839 22743 22880 22885
+ 22300 22821
+ 5 22887
+ 22324 22824
+ 17 22889
= 22890 25
= 22889 1
+ 22300 22820
+ 64 22893
+ 22324 22823
+ 2940 22895
= 22896 22340
= 22895 1
+ 22300 22489
+ 22299 22899
+ 22324 22491
+ 22323 22901
= 22902 22347
= 22901 1
+ 22300 22304
+ 22301 22905
+ 22324 22328
+ 22325 22907
= 22908 22354
spec 22378 22304 22379
refl 22906
law 22911
subst 22909 22905 22827 22910 22912
+ 22324 22354
+ 22325 22376
= 22914 22915
+ 21504 8
+ 21504 1
+ 5 22918
= 22917 22919
all 22920
spec 34 22300 3199
spec 22921 22301 22922
spec 22916 22304 22923
subst 22904 22906 22828 22913 22924
refl 22900
law 22926
subst 22903 22899 22828 22925 22927
+ 22324 22347
+ 22323 22376
= 22929 22930
spec 22921 22299 22922
spec 22931 22489 22932
subst 22898 22900 22829 22928 22933
refl 22894
law 22935
subst 22897 22893 22829 22934 22936
+ 22324 22340
+ 2940 22376
= 22938 22939
spec 22921 64 22922
spec 22940 22820 22941
subst 22892 22894 22830 22937 22942
refl 22888
law 22944
subst 22891 22887 22830 22943 22945
+ 22745 1
+ 17 22376
= 22947 22948
spec 6862 22300 6863
spec 22949 22821 22950
subst 22826 22888 22831 22946 22951
subst 22826 22831 22743 22886 22952
* 51 22364
* 22813 22364
+ 22954 22955
* 51 22745
* 22816 22745
+ 22957 22958
= 22959 1
+ 22364 22955
+ 22745 22958
= 22962 22947
= 22958 1
+ 22299 22304
+ 22696 22965
+ 22323 22328
+ 22698 22967
= 22968 1
+ 22301 22965
+ 64 22970
+ 22325 22967
+ 2940 22972
= 22973 22340
+ 22325 22347
+ 22323 22354
= 22975 22976
+ 22419 1
+ 5 22978
= 22422 22979
all 22980
spec 34 22301 3199
spec 22981 22299 22982
spec 22977 22304 22983
refl 22971
law 22985
subst 22974 22970 22820 22984 22986
spec 22701 22965 22702
subst 22969 22971 22821 22987 22988
* 22812 22364
+ 22706 22990
* 5 22745
* 2110 22745
+ 22992 22993
= 22994 1
+ 22696 22990
+ 22698 22993
= 22997 22699
= 22993 1
* 22812 5
* 22812 22300
+ 23000 23001
* 2110 17
* 2110 22324
+ 23003 23004
= 23005 1
+ 22299 23001
+ 22323 23004
= 23008 22347
= 23004 1
* 112 22300
* 1 23011
* 127 22324
* 5 23013
= 23014 59
= 23013 1
* 419 112
* 1004 127
= 23018 22165
refl 23017
law 23020
subst 23019 419 22300 22717 23021
= 1 23018
* 1004 1
* 127 324
= 23024 23025
all 22185
spec 86 112 3199
spec 23027 17 23028
spec 23026 112 23029
subst 23023 23017 23011 23030 23021
subst 23016 23017 22544 23022 23031
subst 23016 22544 22303 22558 23032
refl 23012
law 23034
subst 23015 23011 22303 23033 23035
* 2110 1
* 5 2471
= 23037 23038
spec 85 112 22170
spec 23039 22300 23040
subst 23010 23012 22304 23036 23041
refl 23007
law 23043
subst 23009 23001 22304 23042 23044
+ 1 23004
= 23005 23046
= 23003 1
* 1 148
* 5 146
= 23050 59
spec 22715 5 22716
refl 23049
law 23053
subst 23051 148 2470 23052 23054
spec 23039 5 23040
subst 23048 23049 22299 23055 23056
refl 23002
law 23058
subst 23047 23000 22299 23057 23059
subst 23006 23007 22965 23045 23060
* 2110 25
+ 23003 23037
= 23062 23063
* 17 435
* 23065 8
* 23065 5
* 23065 1
+ 23067 23068
= 23066 23069
all 23070
spec 74 22812 3199
spec 23071 5 23072
spec 23064 22300 23073
subst 22999 23002 22965 23061 23074
refl 22996
law 23076
subst 22998 22990 22965 23075 23077
+ 1 22993
= 22994 23079
refl 22991
law 23081
subst 23080 22706 22696 22711 23082
subst 22995 22996 22966 23078 23083
* 22816 1
+ 59 23037
= 23085 23086
spec 79 22812 21751
spec 23087 22364 23088
subst 22964 22991 22966 23084 23089
subst 22964 22966 22821 22989 23090
refl 22961
law 23092
subst 22963 22955 22821 23091 23093
+ 1 22958
= 22959 23095
= 22957 1
* 51 22300
+ 233 23098
* 51 22324
+ 16139 23100
= 23101 1
+ 5 23098
+ 17 23100
= 23104 25
spec 56 22300 3199
refl 23103
law 23107
subst 23105 23098 22300 23106 23108
+ 1 23100
= 23101 23110
spec 56 5 3199
refl 23099
law 23113
subst 23111 233 5 23112 23114
subst 23102 23103 22364 23109 23115
* 51 25
+ 16139 55
= 23117 23118
* 51 8
+ 233 55
= 23120 23121
all 23122
spec 74 51 3199
spec 23123 5 23124
spec 23119 22300 23125
subst 23097 23099 22364 23116 23126
refl 22956
law 23128
subst 23096 22954 22364 23127 23129
subst 22960 22961 22822 23094 23130
* 22817 1
+ 55 23085
= 23132 23133
spec 6904 22813 6905
spec 23134 22364 23135
subst 22819 22956 22822 23131 23136
subst 22819 22822 22743 22953 23137
* 22814 516
* 22817 22295
= 23140 23132
refl 23139
law 23142
subst 23141 516 22364 22721 23143
* 1 22295
= 22296 23145
= 737 1
+ 22813 51
+ 22816 51
= 23149 1
+ 51 22812
+ 1 23151
+ 5 302
+ 51 8
= 23153 23154
spec 34 1 3199
spec 33 51 23156
spec 23155 22812 23157
+ 22812 51
+ 1 23159
+ 2110 51
+ 5 23161
= 23162 8
+ 2110 1
+ 1 2110
= 23164 23165
spec 15 22812 3199
spec 23166 51 23167
refl 23160
law 23169
subst 23163 23159 23151 23168 23170
+ 22816 1
+ 5 23164
= 23172 23173
spec 22 22812 21621
spec 23174 51 23175
subst 23150 23160 23152 23171 23176
subst 23150 23152 22814 23158 23177
s 22813
= 1 23149
+ 22813 0
s 23181
+ 22816 0
s 23183
= 23184 193
add0 22813
law 23186
refl 23182
law 23188
subst 23185 23181 22813 23187 23189
addS 22813 0
law 23191
subst 23150 23182 23179 23190 23192
refl 23148
law 23194
subst 23180 23148 23179 23193 23195
= 737 193
= 639 1
* 22464 1
* 21820 5
= 23200 1
+ 55 324
+ 233 11624
= 23203 1
+ 1 324
+ 5 11624
= 23206 8
spec 22715 1 22716
refl 23205
law 23209
subst 23207 324 22812 23208 23210
+ 1 11624
= 23203 23212
refl 23202
law 23214
subst 23213 55 1 22230 23215
subst 23204 23205 22813 23211 23216
* 21820 1
+ 55 2471
= 23218 23219
spec 6904 112 6905
spec 23220 1 23221
subst 23201 23202 22813 23217 23222
= 639 64
refl 374
law 23225
subst 23224 369 22464 22689 23226
subst 23198 23199 22813 23223 23227
refl 515
law 23229
subst 23197 374 22813 23228 23230
subst 23147 23179 23148 23196 23231
subst 23147 23148 22814 23178 23232
refl 517
law 23234
subst 23146 515 22814 23233 23235
subst 22811 23139 22815 23144 23236
subst 22811 22815 22743 23138 23237
refl 518
law 23239
subst 22810 517 22743 23238 23240
subst 22298 22744 22310 22809 23241
subst 22298 22310 522 22739 23242
gen 23243
gen 23244
gen 23245
gen 23246
mp 527 22294 23247
intro 23248
imp 494 21039
all 23250
imp 23251 89
all 23252
imp 23253 89
imp 204 23254
all 23255
spec 23255 1 3199
spec 92 1 3199
mp 92 23257 23258
intro 23259
imp 373 21039
all 23261
imp 23262 89
all 23263
imp 23264 89
imp 450 23265
imp 23255 23266
all 23267
= 7 0
imp 23269 89
all 23270
imp 23271 89
imp 23272 505
all 23273
imp 23274 89
all 23275
imp 23276 89
imp 97 23277
ind 23255
* 6 112
s 23280
* 23281 1
* 253 0
s 23283
= 23282 23284
imp 23285 89
all 23286
imp 23287 89
imp 23272 23288
all 23289
spec 23275 0 3199
spec 181 1 3199
imp 97 186
imp 251 23293
spec 17801 0 17802
spec 23294 1 23295
mp 23272 23296 3199
spec 97 1 3199
mp 97 23297 23298
mp 180 23292 23299
intro 23300
dne 23301
intro 23302
gen 23303
mp 23290 23291 23304
intro 23305
intro 23306
mp 23278 23279 23307
spec 20239 5 20240
mp 102 23309 20242
mp 450 23310 3199
mp 204 3199 23311
= 7 632
imp 23313 89
all 23314
imp 23315 89
* 19734 17
s 23317
= 21049 23318
imp 23319 89
all 23320
imp 23321 89
imp 23316 23322
all 23323
imp 23324 89
all 23325
imp 23326 89
* 455 5
= 23328 21252
imp 23329 89
all 23330
imp 23331 89
imp 23332 89
all 23333
= 113 112
imp 23335 89
all 23336
imp 23337 89
* 585 5
= 23339 21263
imp 23340 89
all 23341
imp 23342 89
imp 23343 89
all 23344
imp 23345 89
imp 1982 23346
imp 21200 23347
imp 19732 23348
imp 19725 23349
imp 19279 19782
imp 315 23351
all 23352
* 756 5
s 21288
= 23354 23355
imp 23356 89
all 23357
imp 23358 89
imp 23359 89
all 23360
imp 23361 89
imp 450 23362
imp 19863 23363
imp 23353 23364
imp 19778 23365
all 23366
= 302 590
imp 23368 89
all 23369
imp 23370 89
= 59 761
imp 23372 89
all 23373
imp 23374 89
imp 434 23375
imp 315 23376
all 23377
* 789 5
* 18978 1
s 23380
= 23379 23381
imp 23382 89
all 23383
imp 23384 89
imp 23385 89
all 23386
imp 23387 89
imp 450 23388
imp 446 23389
imp 23378 23390
imp 23371 23391
all 23392
all 23393
spec 471 112 3199
spec 23394 17 23395
spec 23367 17 23396
spec 23350 5 23397
mp 430 23398 3199
mp 442 23399 3199
spec 92 17 3199
mp 23338 23400 23401
mp 811 23402 3199
* 21391 17
s 23404
= 21419 23405
imp 23406 89
all 23407
imp 23408 89
imp 917 23409
all 23410
imp 23411 89
all 23412
imp 23413 89
= 7 844
imp 23415 89
all 23416
imp 23417 89
* 20007 1
* 20038 17
s 23420
= 23419 23421
imp 23422 89
all 23423
imp 23424 89
imp 23418 23425
all 23426
imp 23427 89
all 23428
imp 23429 89
* 127 23405
+ 23431 17
* 21391 23432
s 23433
= 21419 23434
imp 23435 89
all 23436
imp 23437 89
imp 917 23438
all 23439
* 17 21252
+ 23441 1
spec 23428 23442 3199
* 789 1
= 23444 5
imp 23445 89
all 23446
imp 23447 89
s 21496
* 21098 23449
* 112 23449
+ 23451 5
* 19734 23452
s 23453
= 1 23434
* 21391 1
s 23456
* 127 23457
+ 23458 1
* 21391 23459
s 23460
* 21393 23457
= 23461 23462
* 20038 1
s 23464
* 5 23465
+ 23466 1
* 20038 23467
s 23468
* 20038 5
s 23470
* 23471 23465
= 23469 23472
all 23473
spec 482 19734 3199
spec 23474 112 23475
spec 23463 5 23476
refl 23454
law 23478
subst 23455 23454 23450 23477 23479
= 1 127
imp 23481 89
* 21393 23405
= 21419 23483
imp 23484 89
all 23485
imp 23486 89
* 20038 435
s 23488
= 23444 23489
imp 23490 89
all 23491
imp 23492 89
* 23489 5
= 23444 23494
imp 23495 89
all 23496
imp 23497 89
imp 23493 23498
= 21343 17
imp 23500 89
all 23501
imp 23502 89
= 21343 69
imp 23504 89
all 23505
imp 23506 89
imp 23503 23507
all 23508
* 193 583
s 23510
spec 335 23511 3199
spec 23509 21098 23512
spec 23499 23449 23513
= 23419 23489
imp 23515 89
all 23516
imp 23517 89
imp 2134 23518
spec 23519 1 3199
spec 209 127 20986
spec 338 1 3199
spec 337 127 23522
mp 917 23523 3199
mp 19125 23521 23524
mp 23482 23525 3199
mp 1003 23520 23526
mp 21423 23514 23527
mp 23487 3199 23528
intro 23529
* 20038 112
s 23531
* 23489 23532
= 23419 23533
imp 23534 89
all 23535
imp 23536 89
subst 15720 1 127 3199 15724
* 844 761
s 23539
* 23540 1
= 23541 5
imp 23542 89
all 23543
imp 23544 89
* 23449 21098
= 1 23483
* 21393 1
* 1 21393
= 23548 23549
spec 66 21098 3199
spec 23550 23449 23551
refl 23450
law 23553
subst 23547 23450 23546 23552 23554
* 3069 1
= 23556 23405
imp 23557 89
all 23558
imp 23559 89
= 23541 23532
imp 23561 89
all 23562
imp 23563 89
* 23532 5
= 23541 23565
imp 23566 89
all 23567
imp 23568 89
imp 23564 23569
* 14907 1
= 23571 17
imp 23572 89
all 23573
imp 23574 89
= 23571 69
imp 23576 89
all 23577
imp 23578 89
imp 23575 23579
all 23580
spec 335 18934 3199
spec 23581 23449 23582
spec 23570 21098 23583
* 18934 17
= 23585 23449
spec 23558 17 3199
mp 23586 23587 3199
intro 23588
mp 23560 23584 23589
subst 23545 23546 23450 23555 23590
subst 23537 127 1 23538 23591
mp 23487 3199 23592
intro 23593
mp 23482 23530 23594
intro 23595
dne 23596
subst 23448 23450 23454 23480 23597
intro 23598
gen 23599
mp 23440 23443 23600
intro 23601
mp 23430 3199 23602
intro 23603
gen 23604
mp 23331 3199 23605
intro 23606
dne 23607
mp 23414 3199 23608
intro 23609
gen 23610
mp 23334 23403 23611
intro 23612
dne 23613
mp 23327 3199 23614
intro 23615
gen 23616
mp 23253 23312 23617
intro 23618
dne 23619
intro 23620
intro 23621
gen 23622
mp 23268 23308 23623
mp 23256 23260 23624
intro 23625
intro 23626
gen 23627
gen 23628
mp 514 23249 23629
intro 23630
s 148
* 17 23632
+ 23633 5
* 112 23634
s 23635
= 23636 1
* 17 17
* 5 23638
* 1 23639
* 1 17
+ 23641 2940
+ 23640 23642
+ 51 23643
s 419
* 23645 23632
= 1 23646
= 23646 1
+ 51 2940
+ 51 23641
* 23649 23650
+ 51 22300
+ 51 2470
* 23652 23653
= 23654 1
+ 23640 2940
+ 23650 23656
* 5 22303
+ 23658 22300
+ 23653 23659
= 23660 1
+ 23641 23656
+ 51 23662
+ 2470 23659
+ 51 23664
= 23665 302
+ 23658 1
+ 2470 23667
+ 2470 1
+ 23658 23669
= 23668 23670
+ 22322 8
+ 22322 1
+ 5 23673
= 23672 23674
all 23675
spec 34 23641 3199
spec 23676 23640 23677
spec 23671 2940 23678
refl 23663
law 23680
subst 23666 23662 23643 23679 23681
+ 23653 1
+ 51 23669
= 23683 23684
+ 6900 1
= 23686 23154
all 23687
spec 23 51 3199
spec 23688 23641 23689
spec 23685 23656 23690
subst 23661 23663 23644 23682 23691
* 51 23650
* 2940 23650
+ 23693 23694
* 51 23653
* 22300 23653
+ 23696 23697
= 23698 1
+ 23650 23694
+ 23653 23697
= 23701 23683
= 23697 1
+ 2940 23640
+ 22300 1
+ 1 22300
= 23705 23706
spec 15 2940 3199
spec 23707 23640 23708
* 2940 23641
+ 22616 23710
* 22300 51
* 22300 2470
+ 23712 23713
= 23714 1
+ 2940 23710
+ 22300 23713
= 23717 23705
= 23713 1
* 1 23638
* 5 23720
* 5 22302
* 17 23722
= 23723 1
* 64 23638
spec 22625 23638 22626
* 59 23638
* 69 22302
* 1 22302
= 23728 23729
= 70 23641
spec 66 5 3199
spec 23731 1 23732
refl 23727
law 23734
subst 23730 59 64 23733 23735
= 1 23728
* 148 1
* 112 59
= 23738 23739
all 23740
spec 86 5 3199
spec 23741 1 23742
spec 84 23638 23743
subst 23737 23727 23721 23744 23735
subst 23724 23727 23725 23736 23745
subst 23724 23725 23640 23726 23746
* 17 23641
* 5 23748
* 112 2470
* 17 23750
= 23751 70
= 23750 1
* 23641 17
* 2470 1
* 5 324
= 23755 23756
spec 85 17 22170
spec 23757 17 23758
* 70 17
* 148 112
= 23761 22812
= 324 22812
spec 66 17 3199
spec 23763 1 23764
refl 23760
law 23766
subst 23762 70 23641 23765 23767
= 1 23761
spec 22555 1 22556
spec 23740 17 23770
subst 23769 23760 23748 23771 23767
subst 23753 23760 23754 23768 23772
subst 23753 23754 23720 23759 23773
refl 23749
law 23775
subst 23752 23748 23720 23774 23776
* 17 324
= 22643 23778
spec 23741 17 23742
spec 23779 23641 23780
subst 23719 23749 23721 23777 23781
subst 23719 23721 23640 23747 23782
refl 23716
law 23784
subst 23718 23710 23640 23783 23785
+ 1 23713
= 23714 23787
spec 53 2940 3199
refl 23711
law 23790
subst 23788 22616 2940 23789 23791
subst 23715 23716 23704 23786 23792
* 22300 302
+ 23712 22643
= 23794 23795
* 22324 8
* 22324 5
+ 23798 22549
= 23797 23799
all 23800
spec 74 2940 3199
spec 23801 51 23802
spec 23796 23641 23803
subst 23703 23711 23704 23793 23804
subst 23703 23704 23656 23709 23805
refl 23700
law 23807
subst 23702 23694 23656 23806 23808
+ 1 23697
= 23698 23810
= 23696 1
* 51 51
* 51 23641
+ 23813 23814
* 51 2470
+ 23813 23816
= 23817 1
+ 51 23814
+ 51 23816
= 23820 302
spec 56 23641 3199
refl 23819
law 23823
subst 23821 23814 23641 23822 23824
+ 1 23816
= 23817 23826
spec 56 51 3199
refl 23815
law 23829
subst 23827 23813 51 23828 23830
subst 23818 23819 23650 23825 23831
* 51 302
+ 23813 55
= 23833 23834
spec 23123 51 23124
spec 23835 23641 23836
subst 23812 23815 23650 23832 23837
refl 23695
law 23839
subst 23811 23693 23650 23838 23840
subst 23699 23700 23657 23809 23841
* 23652 1
+ 55 22643
= 23843 23844
spec 6904 2940 6905
spec 23845 23650 23846
subst 23655 23695 23657 23842 23847
subst 23655 23657 23644 23692 23848
* 23649 473
* 23652 23632
= 23851 23843
= 23632 1
+ 23641 51
+ 1 2470
= 23669 23855
spec 15 23641 3199
spec 23856 51 23857
s 23641
+ 2470 51
= 1 23860
= 23860 1
+ 23641 0
s 23863
+ 2470 0
s 23865
= 23866 193
add0 23641
law 23868
refl 23864
law 23870
subst 23867 23863 23641 23869 23871
addS 23641 0
law 23873
subst 23862 23864 23859 23872 23874
refl 23854
law 23876
subst 23861 23854 23859 23875 23877
= 23632 193
refl 473
law 23880
subst 23879 70 23641 23765 23881
subst 23853 23859 23854 23878 23882
subst 23853 23854 23650 23858 23883
refl 23850
law 23885
subst 23852 473 23650 23884 23886
* 1 23632
= 23646 23888
= 23645 1
+ 2940 51
spec 23707 51 23708
s 2940
+ 22300 51
= 1 23894
= 23894 1
+ 2940 0
s 23897
+ 22300 0
s 23899
= 23900 193
add0 2940
law 23902
refl 23898
law 23904
subst 23901 23897 2940 23903 23905
addS 2940 0
law 23907
subst 23896 23898 23893 23906 23908
refl 23891
law 23910
subst 23895 23891 23893 23909 23911
= 23645 193
spec 23763 5 23764
refl 478
law 23915
subst 23913 69 2940 23914 23916
subst 23890 23893 23891 23912 23917
subst 23890 23891 23649 23892 23918
refl 479
law 23920
subst 23889 478 23649 23919 23921
subst 23648 23850 23651 23887 23922
subst 23648 23651 23644 23849 23923
subst 23647 479 23644 23924 23921
+ 23643 51
+ 2470 22300
+ 23658 23927
+ 23928 51
= 23929 1
+ 51 23642
+ 23640 23931
+ 23658 302
+ 51 23667
= 23933 23934
* 17 22327
+ 23936 8
+ 23936 1
+ 5 23938
= 23937 23939
all 23940
spec 34 23640 3199
spec 23941 51 23942
spec 23935 23642 23943
+ 23642 51
+ 23640 23945
+ 23927 51
+ 23658 23947
= 23948 23667
= 23947 1
+ 23641 23649
+ 2470 302
= 23952 23684
spec 23676 51 23677
spec 23953 2940 23954
+ 23641 23891
+ 2470 23894
= 23957 23669
refl 23956
law 23959
subst 23958 23891 23649 23892 23960
+ 23927 1
+ 2470 23705
= 23962 23963
+ 22322 5
+ 23965 1
= 23966 23672
all 23967
spec 23 23641 3199
spec 23968 2940 23969
spec 23964 51 23970
subst 23950 23956 23951 23961 23971
subst 23950 23951 23931 23955 23972
refl 23946
law 23974
subst 23949 23945 23931 23973 23975
+ 23928 1
+ 23658 23962
= 23977 23978
+ 23936 5
+ 23980 1
= 23981 23937
all 23982
spec 23 23640 3199
spec 23983 23642 23984
spec 23979 51 23985
subst 23930 23946 23932 23976 23986
subst 23930 23932 23644 23944 23987
s 23643
= 1 23929
+ 23643 0
s 23991
+ 23928 0
s 23993
= 23994 193
add0 23643
law 23996
refl 23992
law 23998
subst 23995 23991 23643 23997 23999
addS 23643 0
law 24001
subst 23930 23992 23989 24000 24002
refl 23926
law 24004
subst 23990 23926 23989 24003 24005
= 23636 193
= 23635 1
* 1 2940
+ 24009 5
+ 1 24010
* 17 24011
* 5 22300
+ 24013 17
+ 5 24014
* 112 24015
= 24016 1
* 17 24010
+ 70 24018
* 112 24014
+ 148 24020
= 24021 1
+ 23641 24018
+ 2470 24020
= 24024 23669
= 24020 1
* 17 24009
+ 24027 69
* 112 24013
+ 24029 419
= 24030 1
+ 23640 69
+ 23658 419
= 24033 23667
refl 24032
law 24035
subst 24034 69 2940 23914 24036
+ 1 419
= 24030 24038
= 24029 1
* 17 2940
* 1 24041
* 5 23011
= 24043 59
= 23011 1
* 2940 17
spec 23779 17 23780
* 69 17
= 23017 22812
refl 24048
law 24050
subst 24049 69 2940 23914 24051
= 1 23017
* 419 1
* 112 70
= 24054 24055
spec 22555 5 22556
spec 24056 17 24057
subst 24053 24048 24041 24058 24051
subst 24045 24048 24046 24052 24059
subst 24045 24046 23639 24047 24060
refl 24042
law 24062
subst 24044 24041 23639 24061 24063
* 23641 2940
spec 23757 2940 23758
* 70 2940
* 148 22300
= 24068 22301
refl 24067
law 24070
subst 24069 70 23641 23765 24071
= 1 24068
spec 23740 2940 23770
subst 24073 24067 24027 24074 24071
subst 24040 24067 24065 24072 24075
subst 24040 24065 24042 24066 24076
subst 24040 24042 23640 24064 24077
refl 24028
law 24079
subst 24039 24027 23640 24078 24080
subst 24031 24032 23656 24037 24081
+ 24013 1
* 112 24083
+ 24029 324
= 24084 24085
spec 22522 24009 22523
spec 24086 5 24087
subst 24026 24028 23656 24082 24088
refl 24023
law 24090
subst 24025 24018 23656 24089 24091
+ 1 24020
= 24021 24093
refl 24019
law 24095
subst 24094 70 23641 23765 24096
subst 24022 24023 23662 24092 24097
spec 22522 1 22523
spec 21687 24010 24099
subst 24017 24019 23662 24098 24100
subst 24017 23662 23643 23679 24101
= 23635 324
= 23634 1
+ 24010 1
+ 24014 5
= 24106 1
+ 24009 13
+ 24013 8
+ 5 24083
= 24109 24110
* 17 22324
+ 24112 8
+ 24112 1
+ 5 24114
= 24113 24115
all 24116
spec 34 24009 3199
spec 24117 1 24118
spec 24111 5 24119
+ 24009 8
+ 24013 18
= 24122 24083
refl 24121
law 24124
subst 24123 8 13 21879 24125
+ 24014 1
+ 24013 25
= 24127 24128
+ 24112 5
+ 24130 1
= 24131 24113
all 24132
spec 23 24009 3199
spec 24133 5 24134
spec 24129 1 24135
subst 24107 24121 24108 24126 24136
subst 24107 24108 24011 24120 24137
= 23634 13
= 23633 1
* 5 23650
* 17 23653
= 24142 1
+ 5 24009
spec 21012 24009 21013
* 5 23641
+ 21671 24146
* 17 2470
+ 21674 24148
= 24149 1
+ 5 24146
+ 17 24148
= 24152 25
= 24148 1
* 64 17
spec 22625 17 22626
* 59 17
* 69 112
= 24158 22812
refl 24157
law 24160
subst 24159 59 64 23733 24161
= 1 24158
spec 84 17 23743
subst 24163 24157 24146 24164 24161
subst 24154 24157 24155 24162 24165
subst 24154 24155 24009 24156 24166
refl 24151
law 24168
subst 24153 24146 24009 24167 24169
+ 1 24148
= 24149 24171
refl 24147
law 24173
subst 24172 21671 5 21697 24174
subst 24150 24151 24144 24170 24175
spec 21704 23641 21705
subst 24143 24147 24144 24176 24177
subst 24143 24144 24010 24145 24178
= 23633 70
refl 474
law 24181
subst 24180 473 23650 23884 24182
subst 24140 24141 24010 24179 24183
refl 475
law 24185
subst 24139 474 24010 24184 24186
subst 24104 24105 24011 24138 24187
refl 476
law 24189
subst 24103 475 24011 24188 24190
subst 24008 24012 23643 24102 24191
refl 477
law 24193
subst 24007 476 23643 24192 24194
subst 23637 23989 23926 24006 24195
subst 23637 23926 23644 23988 24196
subst 23637 23644 479 23925 24197
gen 24198
gen 24199
gen 24200
mp 483 23631 24201
intro 24202
* 17689 5
* 18934 1
s 24205
= 24204 24206
imp 24207 89
all 24208
imp 24209 89
imp 24210 89
all 24211
imp 24212 89
= 58 435
imp 24214 89
all 24215
spec 19731 193 3199
spec 306 1 3199
mp 306 24217 24218
= 113 127
imp 24220 89
all 24221
imp 24222 89
imp 706 186
imp 19578 24224
spec 17801 17 17802
spec 24225 112 24226
+ 193 5
= 24228 17
spec 492 5 3199
+ 6 17
= 24231 1
+ 51 13
+ 168 5
= 1 24234
= 24234 1
+ 51 17
+ 24237 5
= 24238 1
+ 51 18
= 24240 302
refl 23154
law 24242
subst 24241 8 13 21879 24243
+ 24237 1
+ 51 25
= 24245 24246
spec 23688 5 23689
spec 24247 1 24248
subst 24239 23154 24233 24244 24249
= 24234 13
= 168 1
+ 5 51
spec 21012 51 21013
+ 17 51
= 1 24255
= 24255 1
+ 5 0
s 24258
+ 17 0
s 24260
= 24261 193
add0 5
law 24263
refl 24259
law 24265
subst 24262 24258 5 24264 24266
addS 5 0
law 24268
subst 24257 24259 6 24267 24269
refl 24253
law 24271
subst 24256 24253 6 24270 24272
subst 24252 24253 6900 24254 24273
refl 7
law 24275
subst 24251 6 6900 24274 24276
subst 24236 23686 24233 24250 24277
subst 24235 7 24233 24278 24276
+ 302 5
spec 23688 1 23689
spec 23687 5 24281
= 24231 42
= 6 1
+ 1 51
spec 15 1 3199
spec 14 51 24286
= 1 24253
= 24253 1
+ 1 0
s 24290
= 24259 193
add0 1
law 24293
refl 24291
law 24295
subst 24292 24290 1 24294 24296
addS 1 0
law 24298
subst 24289 24291 193 24297 24299
refl 24285
law 24301
subst 24288 24285 193 24300 24302
subst 24284 24285 302 24287 24303
refl 24228
law 24305
subst 24283 193 302 24304 24306
subst 24232 24280 24233 24282 24307
subst 24232 24233 7 24279 24308
subst 24232 7 17 3199 24309
mp 24229 24230 24310
intro 24311
mp 494 24227 24312
mp 24223 24313 3199
mp 1982 24219 24314
* 19885 5
s 23556
= 24316 24317
imp 24318 89
all 24319
imp 24320 89
imp 24321 89
all 24322
imp 24323 89
* 17689 1
* 17688 17688
* 17688 24326
s 24327
= 24325 24328
imp 24329 89
all 24330
= 302 17688
imp 24332 89
all 24333
imp 24334 89
spec 417 451 3199
spec 16005 435 16006
mp 15995 24337 16008
mp 19778 24338 3199
mp 24335 24336 24339
* 634 761
s 24341
* 24342 5
s 23541
= 24343 24344
imp 24345 89
all 24346
imp 24347 89
imp 24348 89
all 24349
imp 24350 89
* 632 17
* 632 19884
* 24352 24353
+ 24354 5
* 19885 24355
= 24356 24317
imp 24357 89
all 24358
imp 24359 89
* 369 17688
* 16197 24361
+ 24362 1
spec 24349 24363 3199
* 17689 24363
* 18934 24362
s 24366
= 24365 24367
spec 24358 24362 3199
= 24356 1
* 17689 24362
+ 24371 24325
* 19885 24354
+ 24373 24316
= 24374 1
+ 24371 24328
* 19884 19884
* 19884 24377
s 24378
+ 24373 24379
= 24380 1
* 584 24362
s 24382
+ 24371 24383
* 17749 24354
s 24385
+ 24373 24386
= 24387 1
+ 17689 584
* 24389 24362
s 24390
+ 19885 17749
* 24392 24354
s 24393
* 1 24354
s 24395
= 24394 24396
= 1 3069
= 3069 1
+ 369 168
* 24400 583
s 24401
+ 632 369
* 24403 590
s 24404
= 24405 1
+ 17688 584
s 24407
= 1 24392
+ 19885 1
+ 19884 1
s 24411
= 24410 24412
spec 11 17688 3199
spec 24413 584 24414
refl 24389
law 24416
subst 24409 24389 24408 24415 24417
= 24405 193
* 24403 1
+ 642 374
= 24420 24421
+ 634 5
* 24423 1
+ 15875 59
= 24424 24425
all 24426
spec 80 369 3199
spec 24427 168 24428
spec 24422 583 24429
refl 24402
law 24431
subst 24419 24401 24407 24430 24432
subst 24406 24408 24389 24418 24433
* 1 590
s 24435
= 3069 24436
+ 369 17
s 24438
= 1 24403
addS 369 17
law 24441
refl 24400
law 24443
subst 24440 24400 24439 24442 24444
= 634 193
+ 632 112
= 1 24447
refl 24438
law 24449
subst 24448 24438 127 3199 24450
refl 632
law 24452
subst 24446 127 24438 24451 24453
subst 21844 24439 24400 24445 24454
refl 18934
law 24456
subst 24437 632 24400 24455 24457
subst 24399 24402 24389 24434 24458
subst 24398 18934 24389 24459 24457
refl 24391
law 24461
subst 24397 24389 18934 24460 24462
+ 24371 24382
s 24464
+ 24373 24385
s 24466
= 24467 193
= 1 24393
* 24392 1
* 19885 1
* 17749 1
+ 24471 24472
= 24470 24473
+ 24342 5
* 24475 1
* 24342 1
+ 24477 59
= 24476 24478
all 24479
spec 80 17689 3199
spec 24480 584 24481
spec 24474 24362 24482
refl 24390
law 24484
subst 24469 24390 24464 24483 24485
refl 24465
law 24487
subst 24468 24464 24390 24486 24488
addS 24371 24382
law 24490
subst 24388 24465 24391 24489 24491
subst 24388 24391 24367 24463 24492
+ 24373 193
= 24380 24494
= 1 24385
= 24385 1
* 168 16197
* 583 24361
* 24498 24499
* 590 24353
* 1 24501
= 24502 24378
* 369 24352
= 1 24504
= 24504 1
* 369 267
* 632 18157
= 24508 642
refl 24507
law 24510
subst 24509 267 583 3199 24511
+ 24013 2470
+ 2940 24513
+ 5 24514
= 1 24508
= 24508 1
+ 5 2940
* 22464 24518
* 21820 22305
= 24520 1
+ 24518 24513
+ 22305 1
+ 17 23705
= 24523 24524
spec 6862 2940 6863
spec 24525 24513 24526
* 51 24518
* 112 24518
+ 24528 24529
* 51 22305
* 127 22305
+ 24531 24532
= 24533 1
+ 24518 24529
+ 22305 24532
= 24536 24523
= 24532 1
+ 2470 24013
+ 1 22322
= 23673 24540
spec 15 2470 3199
spec 24541 24013 24542
* 112 2940
+ 148 24544
* 127 22300
+ 146 24546
= 24547 1
+ 2470 24544
+ 22322 24546
= 24550 23673
= 24546 1
* 5 419
* 17 1004
= 24554 70
refl 24553
law 24556
subst 24555 419 22300 22717 24557
* 2470 17
* 22322 1
* 17 2471
= 24560 24561
spec 23741 112 23742
spec 24562 17 24563
* 148 17
* 146 112
= 24566 22812
refl 24565
law 24568
subst 24567 148 2470 23052 24569
= 1 24566
* 146 1
* 127 70
= 24572 24573
spec 23027 5 23028
spec 24574 17 24575
subst 24571 24565 24544 24576 24569
subst 24552 24565 24559 24570 24577
subst 24552 24559 24553 24564 24578
subst 24552 24553 24013 24558 24579
refl 24549
law 24581
subst 24551 24544 24013 24580 24582
+ 1 24546
= 24547 24584
refl 24545
law 24586
subst 24585 148 2470 23052 24587
subst 24548 24549 24539 24583 24588
* 127 25
+ 146 2471
= 24590 24591
* 435 8
+ 14389 2111
= 24593 24594
all 24595
spec 74 112 3199
spec 24596 5 24597
spec 24592 2940 24598
subst 24538 24545 24539 24589 24599
subst 24538 24539 24513 24543 24600
refl 24535
law 24602
subst 24537 24529 24513 24601 24603
+ 1 24532
= 24533 24605
= 24531 1
* 51 2940
+ 233 24608
+ 16139 23098
= 24610 1
+ 5 24608
+ 17 23098
= 24613 25
spec 56 2940 3199
refl 24612
law 24616
subst 24614 24608 2940 24615 24617
+ 1 23098
= 24610 24619
refl 24609
law 24621
subst 24620 233 5 23112 24622
subst 24611 24612 24518 24618 24623
spec 23119 2940 23125
subst 24607 24609 24518 24624 24625
refl 24530
law 24627
subst 24606 24528 24518 24626 24628
subst 24534 24535 24522 24604 24629
spec 23220 24518 23221
subst 24521 24530 24522 24630 24631
subst 24521 24522 24515 24527 24632
* 22464 267
* 21820 18157
= 24635 23218
= 18157 1
* 24237 5
* 22464 17
= 24639 1
+ 233 69
+ 16139 419
= 24642 1
+ 5 69
+ 17 419
= 24645 25
refl 24644
law 24647
subst 24646 69 2940 23914 24648
= 24642 24038
refl 24641
law 24651
subst 24650 233 5 23112 24652
subst 24643 24644 24518 24649 24653
= 23199 23202
spec 6904 17 6905
spec 24655 5 24656
subst 24640 24641 24518 24654 24657
= 18157 23641
= 369 1
spec 6946 51 6947
= 1 22671
= 22671 1
= 22676 193
add0 17
law 24665
refl 24261
law 24667
subst 24664 24260 17 24666 24668
addS 17 0
law 24670
subst 24663 24261 168 24669 24671
refl 24255
law 24673
subst 24662 24255 168 24672 24674
subst 24660 24255 24237 24661 24675
refl 267
law 24677
subst 24659 168 24237 24676 24678
subst 24637 24638 24518 24658 24679
refl 24634
law 24681
subst 24636 267 24518 24680 24682
* 1 18157
= 24508 24684
subst 24685 369 22464 22689 24511
subst 24517 24634 24519 24683 24686
subst 24517 24519 24515 24633 24687
subst 24516 24507 24515 24688 24511
+ 5 2470
* 24237 24690
+ 17 22322
* 22464 24692
= 24693 1
+ 2940 24013
+ 24690 24695
+ 22300 24112
+ 24692 24697
= 24698 1
+ 2470 24695
+ 5 24700
+ 22322 24697
+ 17 24702
= 24703 25
= 24702 1
+ 2940 24539
+ 22322 24112
+ 22300 24707
= 24708 23705
refl 24706
law 24710
subst 24709 24539 24513 24543 24711
+ 22322 23705
+ 22300 23673
= 24713 24714
+ 22435 8
+ 22435 1
+ 5 24717
= 24716 24718
all 24719
spec 34 2470 3199
spec 24720 2940 24721
spec 24715 24013 24722
subst 24705 24706 24514 24712 24723
refl 24701
law 24725
subst 24704 24700 24514 24724 24726
+ 24692 1
+ 17 23673
= 24728 24729
spec 6862 2470 6863
spec 24730 24695 24731
subst 24699 24701 24515 24727 24732
* 51 24690
* 17 24690
+ 24734 24735
* 51 24692
* 112 24692
+ 24737 24738
= 24739 1
+ 24690 24735
+ 24692 24738
= 24742 24728
= 24738 1
+ 69 24148
* 112 22322
+ 419 24746
= 24747 1
+ 2940 24148
+ 22300 24746
= 24750 23705
= 24746 1
* 2940 112
spec 23779 112 23780
* 419 127
= 24755 22165
refl 24158
law 24757
subst 24756 69 2940 23914 24758
= 1 24755
spec 24056 112 24057
subst 24760 24158 24148 24761 24758
subst 24752 24158 24753 24759 24762
subst 24752 24753 24013 24754 24763
refl 24749
law 24765
subst 24751 24148 24013 24764 24766
+ 1 24746
= 24747 24768
refl 24745
law 24770
subst 24769 69 2940 23914 24771
subst 24748 24749 24695 24767 24772
* 112 25
+ 419 324
= 24774 24775
spec 22522 5 22523
spec 24776 2470 24777
subst 24744 24745 24695 24773 24778
refl 24741
law 24780
subst 24743 24735 24695 24779 24781
+ 1 24738
= 24739 24783
= 24737 1
+ 233 23816
* 51 22322
+ 16139 24787
= 24788 1
+ 5 23816
+ 17 24787
= 24791 25
spec 56 2470 3199
refl 24790
law 24794
subst 24792 23816 2470 24793 24795
+ 1 24787
= 24788 24797
refl 24786
law 24799
subst 24798 233 5 23112 24800
subst 24789 24790 24690 24796 24801
spec 23119 2470 23125
subst 24785 24786 24690 24802 24803
refl 24736
law 24805
subst 24784 24734 24690 24804 24806
subst 24740 24741 24696 24782 24807
spec 24655 24690 24656
subst 24694 24736 24696 24808 24809
subst 24694 24696 24515 24733 24810
* 24237 16197
* 22464 24352
= 24813 23199
= 24352 1
* 22464 5
* 21820 17
= 24817 1
+ 233 148
+ 16139 146
= 24820 1
+ 5 148
+ 17 146
= 24823 25
refl 24822
law 24825
subst 24824 148 2470 23052 24826
+ 1 146
= 24820 24828
refl 24819
law 24830
subst 24829 233 5 23112 24831
subst 24821 24822 24690 24827 24832
spec 23220 5 23221
subst 24818 24819 24690 24833 24834
= 24352 23641
refl 16197
law 24837
subst 24836 369 22464 22689 24838
subst 24815 24816 24690 24835 24839
refl 24812
law 24841
subst 24814 16197 24690 24840 24842
* 1 24352
= 24504 24844
refl 24498
law 24846
subst 24845 168 24237 24676 24847
subst 24506 24812 24691 24843 24848
subst 24506 24691 24515 24811 24849
subst 24506 24515 24507 24689 24850
subst 24506 24507 17688 24512 24851
subst 24505 24498 17688 24852 24847
* 19884 1
= 24854 24378
= 1 24501
= 24501 1
* 583 369
* 24858 17688
* 590 632
* 24860 19884
* 1 19884
= 24861 24862
* 590 1
= 24864 24435
spec 66 583 3199
spec 24865 369 24866
refl 24859
law 24868
subst 24863 24858 17688 24867 24869
= 1 24861
* 24860 1
* 590 642
= 24872 24873
* 761 5
* 24875 1
* 761 59
= 24876 24877
all 24878
spec 86 583 3199
spec 24879 369 24880
spec 24874 17688 24881
subst 24871 24859 24499 24882 24869
subst 24857 24859 24326 24870 24883
refl 24499
law 24885
subst 24856 24499 24326 24884 24886
refl 24327
law 24888
subst 24855 24326 24499 24887 24889
subst 24503 17688 24498 24853 24890
* 24352 1
* 17749 24892
* 24504 24864
= 24893 24894
* 18918 59
* 761 1
* 639 24897
= 24896 24898
all 24899
* 15889 59
* 1731 70
= 24901 24902
all 24903
all 24904
spec 425 168 3199
spec 24905 583 24906
spec 24900 16197 24907
spec 24895 24361 24908
subst 24497 24500 24327 24891 24909
refl 24382
law 24911
subst 24496 24382 24327 24910 24912
refl 24376
law 24914
subst 24495 24327 24382 24913 24915
subst 24381 24384 24367 24493 24916
+ 24373 1
= 24374 24918
refl 24372
law 24920
subst 24919 24325 24328 3199 24921
subst 24375 24376 24367 24917 24922
+ 24354 1
* 19885 24924
+ 24373 24471
= 24925 24926
* 24342 8
+ 24343 24477
= 24928 24929
all 24930
spec 74 17689 3199
spec 24931 24362 24932
spec 24927 1 24933
subst 24370 24372 24367 24923 24934
mp 24368 24369 24935
intro 24936
mp 24360 24364 24937
intro 24938
mp 24351 3199 24939
intro 24940
gen 24941
mp 24331 24340 24942
intro 24943
dne 24944
mp 24324 3199 24945
intro 24946
gen 24947
mp 24216 24315 24948
intro 24949
dne 24950
mp 24213 3199 24951
intro 24952
gen 24953
mp 449 3199 24954
intro 24955
dne 24956
intro 24957
intro 24958
intro 24959
intro 24960
gen 24961
gen 24962
gen 24963
gen 24964
mp 472 24203 24965
intro 24966
* 1004 69
= 24968 1
* 112 83
* 112 69
* 127 24971
= 24972 1
* 112 22624
* 146 148
= 1 24975
spec 24574 70 24575
refl 421
law 24978
subst 24976 421 24974 24977 24979
= 24972 2471
= 24971 1
* 17 148
= 1 24983
= 24983 1
= 24983 70
refl 22624
law 24987
subst 24986 70 23641 23765 24988
subst 24985 24146 24009 24167 24989
subst 24984 22624 24009 24990 24988
* 17 64
= 24544 1
* 1 69
= 24553 59
refl 24994
law 24996
subst 24995 69 2940 23914 24997
* 23641 5
spec 23757 5 23758
* 70 5
= 24565 23641
refl 25001
law 25003
subst 25002 70 23641 23765 25004
= 1 24565
spec 23740 5 23770
subst 25006 25001 24992 25007 25004
subst 24993 25001 24999 25005 25008
subst 24993 24999 24994 25000 25009
subst 24993 24994 24009 24998 25010
= 24971 324
refl 83
law 25013
subst 25012 59 64 23733 25014
subst 24982 24992 24009 25011 25015
subst 24982 24009 22624 24991 25016
refl 24970
law 25018
subst 24981 83 22624 25017 25019
subst 24973 24974 421 24980 25020
spec 23026 59 23029
subst 24969 24970 421 25021 25022
gen 25023
gen 25024
gen 25025
gen 25026
mp 426 24967 25027
intro 25028
spec 408 1 3199
mp 315 25030 3199
* 17 23638
s 25032
= 1758 25033
imp 25034 89
all 25035
imp 25036 89
s 59
* 6 25038
= 25039 412
spec 25035 25038 3199
s 64
* 193 25042
* 1 1
* 1 25044
s 25045
= 25043 25046
subst 15988 5 193 3199 15990
* 6 5
s 25049
* 18614 25050
= 25051 1
+ 25044 25045
+ 25044 25053
+ 25044 25054
+ 1 25055
+ 1 25056
+ 1 25057
+ 51 25058
+ 51 25059
* 193 193
* 193 25061
s 25062
* 6 6
* 6 25064
s 25065
= 1 25066
= 25066 1
+ 25059 51
+ 410 411
+ 410 25070
+ 410 25071
+ 5 25072
+ 5 25073
+ 5 25074
+ 51 25075
+ 25076 51
= 25077 1
+ 25058 51
+ 51 25079
+ 25075 51
+ 51 25081
= 25082 302
= 25081 1
+ 51 25057
+ 1 25085
spec 23155 25057 23157
+ 25057 51
+ 1 25088
+ 25074 51
+ 5 25090
= 25091 8
= 25090 1
+ 51 25056
+ 1 25094
spec 23155 25056 23157
+ 25056 51
+ 1 25097
+ 25073 51
+ 5 25099
= 25100 8
= 25099 1
+ 51 25055
+ 1 25103
spec 23155 25055 23157
+ 25055 51
+ 1 25106
+ 25072 51
+ 5 25108
= 25109 8
= 25108 1
+ 51 25054
+ 25044 25112
+ 410 302
+ 410 1
+ 51 25115
= 25114 25116
+ 23638 8
+ 23638 1
+ 5 25119
= 25118 25120
all 25121
spec 34 25044 3199
spec 25122 51 25123
spec 25117 25054 25124
+ 25054 51
+ 25044 25126
+ 25071 51
+ 410 25128
= 25129 25115
= 25128 1
+ 51 25053
+ 25044 25132
spec 25117 25053 25124
+ 25053 51
+ 25044 25135
+ 25070 51
+ 410 25137
= 25138 25115
= 25137 1
+ 51 25045
+ 25044 25141
spec 25117 25045 25124
+ 25045 51
+ 25044 25144
+ 411 51
+ 410 25146
= 25147 25115
+ 411 1
+ 1 411
= 25149 25150
spec 15 25045 3199
spec 25151 51 25152
refl 25145
law 25154
subst 25148 25144 25141 25153 25155
+ 25070 1
+ 410 25149
= 25157 25158
+ 23638 5
+ 25160 1
= 25161 25118
all 25162
spec 23 25044 3199
spec 25163 25045 25164
spec 25159 51 25165
subst 25140 25145 25142 25156 25166
subst 25140 25142 25132 25143 25167
refl 25136
law 25169
subst 25139 25135 25132 25168 25170
+ 25071 1
+ 410 25157
= 25172 25173
spec 25163 25053 25164
spec 25174 51 25175
subst 25131 25136 25133 25171 25176
subst 25131 25133 25112 25134 25177
refl 25127
law 25179
subst 25130 25126 25112 25178 25180
+ 25072 1
+ 410 25172
= 25182 25183
spec 25163 25054 25164
spec 25184 51 25185
subst 25111 25127 25113 25181 25186
subst 25111 25113 25103 25125 25187
refl 25107
law 25189
subst 25110 25106 25103 25188 25190
+ 25073 1
+ 5 25182
= 25192 25193
spec 22 25055 21621
spec 25194 51 25195
subst 25102 25107 25104 25191 25196
subst 25102 25104 25094 25105 25197
refl 25098
law 25199
subst 25101 25097 25094 25198 25200
+ 25074 1
+ 5 25192
= 25202 25203
spec 22 25056 21621
spec 25204 51 25205
subst 25093 25098 25095 25201 25206
subst 25093 25095 25085 25096 25207
refl 25089
law 25209
subst 25092 25088 25085 25208 25210
+ 25075 1
+ 5 25202
= 25212 25213
spec 22 25057 21621
spec 25214 51 25215
subst 25084 25089 25086 25211 25216
subst 25084 25086 25059 25087 25217
refl 25080
law 25219
subst 25083 25079 25059 25218 25220
+ 25076 1
+ 51 25212
= 25222 25223
spec 23688 25058 23689
spec 25224 51 25225
subst 25078 25080 25060 25221 25226
s 25059
= 1 25077
+ 25059 0
s 25230
+ 25076 0
s 25232
= 25233 193
add0 25059
law 25235
refl 25231
law 25237
subst 25234 25230 25059 25236 25238
addS 25059 0
law 25240
subst 25078 25231 25228 25239 25241
refl 25069
law 25243
subst 25229 25069 25228 25242 25244
= 25066 193
= 25065 1
+ 1 25044
+ 1 25248
+ 51 25249
* 302 25250
+ 5 410
+ 5 25252
+ 51 25253
* 6900 25254
= 25255 1
+ 1 25054
+ 25250 25257
+ 5 25071
+ 25254 25259
= 25260 1
+ 25249 25257
+ 51 25262
+ 25253 25259
+ 51 25264
= 25265 302
= 25264 1
+ 25248 25257
+ 1 25268
+ 25252 25259
+ 5 25270
= 25271 8
= 25270 1
+ 25044 25257
+ 1 25274
+ 410 25259
+ 5 25276
= 25277 8
+ 410 8
+ 5 25115
= 25279 25280
spec 25122 1 25123
spec 25281 25054 25282
refl 25275
law 25284
subst 25278 25274 25056 25283 25285
+ 25252 1
= 25287 25280
spec 22 25044 21621
spec 25288 25257 25289
subst 25273 25275 25057 25286 25290
refl 25269
law 25292
subst 25272 25268 25057 25291 25293
+ 25253 1
+ 5 25287
= 25295 25296
spec 22 25248 21621
spec 25297 25257 25298
subst 25267 25269 25058 25294 25299
refl 25263
law 25301
subst 25266 25262 25058 25300 25302
+ 25254 1
+ 51 25295
= 25304 25305
spec 23688 25249 23689
spec 25306 25257 25307
subst 25261 25263 25059 25303 25308
* 51 25250
* 1 25250
+ 25310 25311
* 51 25254
* 5 25254
+ 25313 25314
= 25315 1
+ 25250 25311
+ 25254 25314
= 25318 25304
= 25314 1
* 1 25249
+ 52 25321
* 5 25253
+ 21671 25323
= 25324 1
+ 1 25321
+ 5 25323
= 25327 8
= 25323 1
* 1 25248
+ 25044 25330
* 5 25252
+ 410 25332
= 25333 25115
* 5 8
+ 410 59
= 25335 25336
spec 73 1 21725
spec 25337 25044 25338
refl 25331
law 25340
subst 25334 25330 25053 25339 25341
spec 25337 25248 25338
subst 25329 25331 25054 25342 25343
refl 25326
law 25345
subst 25328 25321 25054 25344 25346
+ 1 25323
= 25324 25348
refl 25322
law 25350
subst 25349 52 1 21733 25351
subst 25325 25326 25257 25347 25352
spec 21740 25249 21741
subst 25320 25322 25257 25353 25354
refl 25317
law 25356
subst 25319 25311 25257 25355 25357
+ 1 25314
= 25315 25359
= 25313 1
* 51 25249
+ 23813 25362
* 51 25253
+ 23813 25364
= 25365 1
+ 51 25362
+ 51 25364
= 25368 302
= 25364 1
* 51 25248
+ 55 25371
* 51 25252
+ 233 25373
= 25374 1
+ 1 25371
+ 5 25373
= 25377 8
= 25373 1
* 51 25044
+ 55 25380
* 51 410
+ 233 25382
= 25383 1
+ 1 25380
+ 5 25382
= 25386 8
spec 56 25044 3199
refl 25385
law 25389
subst 25387 25380 25044 25388 25390
+ 1 25382
= 25383 25392
refl 25381
law 25394
subst 25393 55 1 22230 25395
subst 25384 25385 25248 25391 25396
spec 23123 1 23124
spec 23122 25044 25398
subst 25379 25381 25248 25397 25399
refl 25376
law 25401
subst 25378 25371 25248 25400 25402
+ 1 25373
= 25374 25404
refl 25372
law 25406
subst 25405 55 1 22230 25407
subst 25375 25376 25249 25403 25408
spec 23122 25248 25398
subst 25370 25372 25249 25409 25410
refl 25367
law 25412
subst 25369 25362 25249 25411 25413
+ 1 25364
= 25365 25415
refl 25363
law 25417
subst 25416 23813 51 23828 25418
subst 25366 25367 25250 25414 25419
spec 23835 25249 23836
subst 25361 25363 25250 25420 25421
refl 25312
law 25423
subst 25360 25310 25250 25422 25424
subst 25316 25317 25258 25358 25425
spec 6904 1 6905
spec 6903 25250 25427
subst 25256 25312 25258 25426 25428
subst 25256 25258 25059 25309 25429
* 302 25061
* 6900 25064
= 25432 6901
= 25064 1
* 302 302
* 6900 6900
= 25436 1
+ 302 25248
spec 23687 25248 24281
* 1 302
+ 23833 25440
* 51 6900
* 5 6900
+ 25442 25443
= 25444 1
+ 302 25440
+ 6900 25443
= 25447 23686
= 25443 1
+ 52 25044
+ 21671 410
+ 1 410
= 25451 25452
refl 25450
law 25454
subst 25453 52 1 21733 25455
spec 21740 1 21741
subst 25449 25450 25248 25456 25457
refl 25446
law 25459
subst 25448 25440 25248 25458 25460
+ 1 25443
= 25444 25462
= 25442 1
+ 23813 233
= 25465 1
+ 51 55
+ 51 233
= 25468 302
refl 25467
law 25470
subst 25469 55 1 22230 25471
+ 1 233
= 25465 25473
refl 23834
law 25475
subst 25474 23813 51 23828 25476
subst 25466 25467 302 25472 25477
spec 23835 1 23836
subst 25464 23834 302 25478 25479
refl 25441
law 25481
subst 25463 23833 302 25480 25482
subst 25445 25446 25438 25461 25483
spec 6903 302 25427
subst 25437 25441 25438 25484 25485
subst 25437 25438 25250 25439 25486
* 302 193
* 6900 6
= 25489 6901
refl 25488
law 25491
subst 25490 193 302 24304 25492
* 1 6
= 25064 25494
refl 25061
law 25496
subst 25495 193 302 24304 25497
subst 25434 25488 25435 25493 25498
subst 25434 25435 25250 25487 25499
refl 25431
law 25501
subst 25433 25061 25250 25500 25502
* 1 25064
= 25065 25504
refl 25062
law 25506
subst 25505 193 302 24304 25507
subst 25247 25431 25251 25503 25508
subst 25247 25251 25059 25430 25509
refl 25063
law 25511
subst 25246 25062 25059 25510 25512
subst 25068 25228 25069 25245 25513
subst 25068 25069 25060 25227 25514
subst 25067 25063 25060 25515 25512
+ 51 302
+ 51 25248
* 25517 25518
+ 51 6900
+ 51 25252
* 25520 25521
= 25522 1
+ 1 25257
+ 51 25524
+ 25518 25525
+ 5 25259
+ 51 25527
+ 25521 25528
= 25529 1
+ 25248 25525
+ 51 25531
+ 25252 25528
+ 51 25533
= 25534 302
= 25533 1
+ 25044 25525
+ 1 25537
+ 410 25528
+ 5 25539
= 25540 8
= 25539 1
+ 25044 25524
+ 51 25543
+ 410 25527
+ 51 25545
= 25546 302
= 25545 1
spec 25281 25257 25282
subst 25548 25275 25057 25286 25549
refl 25544
law 25551
subst 25547 25543 25057 25550 25552
spec 25117 25524 25124
subst 25542 25544 25085 25553 25554
refl 25538
law 25556
subst 25541 25537 25085 25555 25557
spec 25288 25525 25289
subst 25536 25538 25086 25558 25559
subst 25536 25086 25059 25087 25560
refl 25532
law 25562
subst 25535 25531 25059 25561 25563
+ 25521 1
+ 51 25287
= 25565 25566
spec 23688 25248 23689
spec 25567 25525 25568
subst 25530 25532 25060 25564 25569
* 51 25518
* 302 25518
+ 25571 25572
* 51 25521
* 6900 25521
+ 25574 25575
= 25576 1
+ 25518 25572
+ 25521 25575
= 25579 25565
= 25575 1
+ 1 25053
+ 25518 25582
+ 5 25070
+ 25521 25584
= 25585 1
+ 25248 25582
+ 51 25587
+ 25252 25584
+ 51 25589
= 25590 302
= 25589 1
+ 25044 25582
+ 1 25593
+ 410 25584
+ 5 25595
= 25596 8
spec 25281 25053 25282
refl 25594
law 25599
subst 25597 25593 25257 25598 25600
spec 25288 25582 25289
subst 25592 25594 25524 25601 25602
refl 25588
law 25604
subst 25591 25587 25524 25603 25605
spec 25567 25582 25568
subst 25586 25588 25525 25606 25607
* 1 25518
+ 25571 25609
* 5 25521
+ 25574 25611
= 25612 1
+ 25518 25609
+ 25521 25611
= 25615 25565
= 25611 1
+ 52 25330
+ 21671 25332
= 25619 1
+ 1 25330
+ 5 25332
= 25622 8
refl 25621
law 25624
subst 25623 25330 25053 25339 25625
+ 1 25332
= 25619 25627
refl 25618
law 25629
subst 25628 52 1 21733 25630
subst 25620 25621 25582 25626 25631
spec 21740 25248 21741
subst 25617 25618 25582 25632 25633
refl 25614
law 25635
subst 25616 25609 25582 25634 25636
+ 1 25611
= 25612 25638
= 25574 1
+ 23813 25371
+ 23813 25373
= 25642 1
+ 51 25371
+ 51 25373
= 25645 302
refl 25644
law 25647
subst 25646 25371 25248 25400 25648
= 25642 25404
refl 25641
law 25651
subst 25650 23813 51 23828 25652
subst 25643 25644 25518 25649 25653
spec 23835 25248 23836
subst 25640 25641 25518 25654 25655
refl 25610
law 25657
subst 25639 25571 25518 25656 25658
subst 25613 25614 25583 25637 25659
spec 6903 25518 25427
subst 25581 25610 25583 25660 25661
subst 25581 25583 25525 25608 25662
refl 25578
law 25664
subst 25580 25572 25525 25663 25665
+ 1 25575
= 25576 25667
refl 25573
law 25669
subst 25668 25571 25518 25656 25670
subst 25577 25578 25526 25666 25671
* 25520 1
+ 55 6901
= 25673 25674
spec 6904 302 6905
spec 25675 25518 25676
subst 25523 25573 25526 25672 25677
subst 25523 25526 25060 25570 25678
* 193 1
s 25680
* 25517 25681
* 25520 25050
= 25683 25673
= 25050 1
+ 25248 51
+ 25252 51
= 25687 1
+ 51 25044
+ 1 25689
spec 23155 25044 23157
+ 25044 51
+ 1 25692
+ 410 51
+ 5 25694
= 25695 8
= 25115 25452
spec 15 25044 3199
spec 25697 51 25698
refl 25693
law 25700
subst 25696 25692 25689 25699 25701
spec 25288 51 25289
subst 25688 25693 25690 25702 25703
subst 25688 25690 25518 25691 25704
s 25248
= 1 25687
+ 25248 0
s 25708
+ 25252 0
s 25710
= 25711 193
add0 25248
law 25713
refl 25709
law 25715
subst 25712 25708 25248 25714 25716
addS 25248 0
law 25718
subst 25688 25709 25706 25717 25719
refl 25686
law 25721
subst 25707 25686 25706 25720 25722
= 25050 193
= 25049 1
* 302 1
* 6900 5
= 25727 1
+ 55 25044
+ 233 410
= 25730 25452
refl 25729
law 25732
subst 25731 55 1 22230 25733
spec 6903 1 25427
subst 25728 25729 25248 25734 25735
= 25049 64
refl 25680
law 25738
subst 25737 193 302 24304 25739
subst 25725 25726 25248 25736 25740
refl 25681
law 25742
subst 25724 25680 25248 25741 25743
subst 25685 25706 25686 25723 25744
subst 25685 25686 25518 25705 25745
refl 25682
law 25747
subst 25684 25681 25518 25746 25748
* 1 25050
= 25051 25750
s 193
= 18614 1
+ 302 51
+ 6900 51
= 25755 1
+ 51 24285
+ 51 24253
= 25758 302
refl 25757
law 25760
subst 25759 24285 302 24287 25761
spec 23687 51 24281
subst 25756 25757 25517 25762 25763
s 302
= 1 25755
+ 302 0
s 25767
+ 6900 0
s 25769
= 25770 193
add0 302
law 25772
refl 25768
law 25774
subst 25771 25767 302 25773 25775
addS 302 0
law 25777
subst 25756 25768 25765 25776 25778
refl 25754
law 25780
subst 25766 25754 25765 25779 25781
= 18614 193
refl 25752
law 25784
subst 25783 193 302 24304 25785
subst 25753 25765 25754 25782 25786
subst 25753 25754 25517 25764 25787
* 25752 25681
refl 25789
law 25790
subst 25751 25752 25517 25788 25791
subst 25052 25682 25519 25749 25792
subst 25052 25519 25060 25679 25793
subst 25052 25060 25063 25516 25794
subst 25047 193 5 25048 25795
mp 25040 25041 25796
intro 25797
mp 25037 3199 25798
intro 25799
gen 25800
mp 196 25031 25801
intro 25802
dne 25803
intro 25804
gen 25805
mp 418 25029 25806
intro 25807
spec 198 1 3199
spec 6526 1 6527
mp 315 25810 3199
subst 15720 1 0 3199 15724
mp 6524 25811 25812
intro 25813
mp 192 25809 25814
intro 25815
gen 25816
mp 409 25808 25817
intro 25818
imp 396 89
all 25820
= 20260 17
imp 25822 89
all 25823
imp 25824 89
imp 25825 89
imp 687 25826
imp 25827 89
imp 25828 89
all 25829
imp 25830 89
* 193 5
spec 386 25832 3199
spec 25831 17 25833
imp 695 89
all 25835
imp 25836 89
spec 25835 1 3199
imp 20267 695
* 452 1
+ 25840 5
= 25841 583
imp 25842 89
all 25843
imp 25844 89
imp 25845 89
imp 18122 25846
imp 25847 89
imp 25848 18131
all 25849
= 389 590
imp 25851 89
all 25852
imp 25853 89
imp 25854 89
imp 257 25855
imp 25856 89
= 590 259
imp 25858 89
all 25859
imp 25860 89
imp 25861 89
imp 257 25862
imp 25863 89
imp 25857 25864
all 25865
all 25866
spec 400 112 3199
spec 25867 17 25868
spec 25850 5 25869
spec 25839 1 25870
mp 396 25871 3199
mp 266 25838 25872
intro 25873
mp 25837 3199 25874
intro 25875
gen 25876
mp 25821 25834 25877
intro 25878
dne 25879
gen 25880
gen 25881
gen 25882
mp 407 25819 25883
intro 25884
mp 395 3199 20406
intro 25886
dne 25887
mp 257 3199 25888
mp 393 3199 3199
intro 25890
intro 25891
mp 395 3199 25892
intro 25893
dne 25894
spec 535 1 3199
= 1 20419
subst 25897 389 127 3199 20430
subst 17832 389 259 20431 25898
mp 260 25896 25899
intro 25900
mp 537 3199 25901
intro 25902
gen 25903
mp 392 25895 25904
intro 25905
dne 25906
mp 263 25889 25907
intro 25908
intro 25909
gen 25910
gen 25911
gen 25912
gen 25913
mp 401 25885 25914
intro 25915
= 375 168
imp 25917 89
all 25918
imp 25919 89
imp 25920 89
imp 373 25921
imp 25922 89
imp 25923 89
all 25924
imp 25925 89
imp 385 25926
all 25927
= 7 168
imp 25929 89
all 25930
imp 25931 89
+ 1758 5
= 25933 0
imp 25934 89
all 25935
imp 25936 89
imp 25937 89
imp 25932 25938
imp 25939 89
imp 25940 89
all 25941
imp 25942 89
ind 385
+ 58 0
= 25945 0
imp 25946 89
all 25947
imp 25948 89
imp 25949 89
imp 306 25950
imp 25951 89
spec 25941 0 3199
mp 306 3199 24218
* 193 0
+ 25955 0
= 25956 0
spec 25947 0 3199
* 6 0
+ 25959 0
= 25960 1
mul0 193
law 25962
add0 25955
law 25964
subst 25961 25955 0 25963 25965
mp 25957 25958 25966
intro 25967
mp 25949 25954 25968
intro 25969
mp 25952 25953 25970
intro 25971
mp 25943 25944 25972
+ 642 5
= 25974 369
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
imp 23316 25979
imp 25980 89
imp 25981 89
all 25982
imp 25983 89
mp 379 3199 3199
intro 25985
intro 25986
mp 381 3199 25987
intro 25988
dne 25989
+ 15875 5
= 25991 632
imp 25992 89
all 25993
imp 25994 89
imp 25995 89
imp 917 25996
imp 25997 89
imp 25998 89
all 25999
imp 26000 89
= 6 369
imp 26002 89
= 18334 632
imp 26004 89
all 26005
imp 26006 89
+ 642 168
= 26008 369
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
imp 26007 26013
imp 26014 89
spec 25999 6 3199
imp 24252 89
= 18339 5
imp 26018 89
all 26019
imp 26020 89
imp 26017 26021
imp 16252 26022
spec 210 6 3199
spec 26023 369 26024
mp 19599 26025 3199
mp 26003 26026 3199
mp 26007 3199 26027
+ 374 6
= 26029 168
spec 26010 1 3199
+ 639 168
= 26032 1
s 375
s 20452
= 26035 193
refl 26034
law 26037
subst 26036 375 17 3199 26038
addS 374 5
law 26040
subst 26033 26034 168 26039 26041
mp 26030 26031 26042
intro 26043
mp 26012 26028 26044
intro 26045
mp 26015 26016 26046
intro 26047
mp 26001 3199 26048
intro 26049
+ 642 0
= 26051 369
imp 26052 89
all 26053
imp 26054 89
imp 26055 89
imp 15999 26056
imp 26057 89
spec 25999 0 3199
spec 306 112 3199
mp 15999 3199 26060
* 369 193
+ 26062 0
= 26063 168
spec 26053 193 3199
+ 20893 0
= 26066 1
+ 374 369
= 20734 1
+ 64 1
+ 64 168
= 26070 26071
= 1 632
= 1 168
refl 6
law 26075
subst 26074 6 369 3199 26076
refl 369
law 26078
subst 26073 369 6 26077 26079
+ 58 6
refl 26081
law 26082
subst 26072 6 369 26080 26083
subst 26069 26029 168 26042 26084
mulS 369 1
law 26086
add0 26062
law 26088
subst 26067 26062 26068 26087 26089
subst 26067 26068 168 26085 26090
mp 26064 26065 26091
intro 26092
mp 26055 26061 26093
intro 26094
mp 26058 26059 26095
intro 26096
mp 26001 3199 26097
intro 26098
mp 26003 26050 26099
intro 26100
dne 26101
mp 26001 3199 26102
intro 26103
gen 26104
mp 378 25990 26105
intro 26106
dne 26107
intro 26108
mp 381 3199 20625
intro 26110
dne 26111
mp 373 26109 26112
mp 25984 3199 26113
intro 26114
gen 26115
mp 384 3199 26116
intro 26117
dne 26118
intro 26119
gen 26120
mp 25928 25973 26121
gen 26122
mp 387 25916 26123
intro 26124
= 8 369
imp 26126 89
all 26127
imp 26128 89
imp 26129 354
imp 315 26130
all 26131
imp 26132 358
imp 26133 89
imp 26134 89
imp 315 26135
imp 26136 89
imp 26137 89
all 26138
imp 26139 89
imp 366 26140
all 26141
imp 216 89
all 26143
imp 26144 89
imp 26145 354
imp 315 26146
all 26147
imp 26148 200
imp 26149 89
imp 26150 89
imp 315 26151
imp 26152 89
imp 26153 89
all 26154
imp 26155 89
ind 366
= 59 168
imp 26158 89
all 26159
imp 26160 89
imp 26145 26161
imp 315 26162
all 26163
imp 102 89
imp 26164 26165
imp 26166 89
imp 26167 89
imp 306 26168
imp 26169 89
spec 26154 193 3199
= 302 0
imp 26172 89
all 26173
imp 26174 89
spec 181 0 3199
imp 108 315
imp 311 26177
all 26178
spec 125 51 3199
spec 26179 1 26180
spec 26178 0 26181
mp 315 26182 3199
mp 26145 26183 3199
mp 26175 26176 26184
intro 26185
dne 26186
intro 26187
intro 26188
gen 26189
mp 26164 3199 26190
mp 102 26191 20242
intro 26192
mp 26167 25954 26193
intro 26194
mp 26170 26171 26195
intro 26196
mp 26156 26157 26197
= 8 632
imp 26199 89
all 26200
imp 26201 89
imp 26202 354
imp 315 26203
all 26204
imp 706 89
imp 26205 26206
imp 26207 89
imp 26208 89
imp 315 26209
imp 26210 89
imp 26211 89
all 26212
imp 26213 89
* 5 168
= 302 26215
imp 26216 89
all 26217
imp 26218 89
* 17 369
= 59 26220
imp 26221 89
all 26222
imp 26223 89
imp 26129 26224
imp 315 26225
all 26226
= 113 26215
imp 26228 89
all 26229
imp 26230 89
imp 26231 89
imp 26227 26232
imp 26233 89
imp 26234 89
imp 26219 26235
imp 26236 89
spec 26212 25494 3199
= 302 168
imp 26239 89
all 26240
imp 26241 89
spec 322 1 3199
spec 321 6 26243
mp 315 26244 3199
spec 306 5 3199
mp 26242 26245 26246
mp 26219 3199 26247
imp 26074 89
= 70 112
imp 26250 89
all 26251
imp 26252 89
= 70 148
imp 26254 89
all 26255
imp 26256 89
imp 26253 26257
spec 335 1 3199
spec 334 5 26259
spec 26258 168 26260
imp 434 487
imp 315 26262
spec 26263 1 3199
mp 315 26264 3199
spec 337 17 23522
spec 209 168 20986
mp 26129 26267 3199
mp 26249 26268 3199
mp 373 26266 26269
mp 350 26265 26270
mp 354 26261 26271
mp 26224 3199 26272
intro 26273
= 64 26215
spec 26222 5 3199
= 23641 26220
subst 15720 1 168 3199 15724
* 1 369
= 374 26279
spec 66 168 3199
spec 26280 5 26281
subst 26277 168 1 26278 26282
mp 26275 26276 26283
intro 26284
mp 26224 3199 26285
intro 26286
mp 26249 26274 26287
intro 26288
dne 26289
intro 26290
intro 26291
gen 26292
mp 26227 3199 26293
= 8 26215
imp 26295 89
all 26296
imp 26297 89
spec 19388 1 19389
spec 21149 25494 26299
mp 121 26300 3199
spec 345 1 3199
spec 344 6 26302
mp 26242 26303 26246
mp 26298 26301 26304
mp 26231 26294 26305
intro 26306
mp 26234 26248 26307
intro 26308
mp 26237 26238 26309
intro 26310
intro 26311
mp 121 3199 3199
intro 26313
intro 26314
mp 359 3199 26315
intro 26316
dne 26317
mp 121 26312 26318
intro 26319
mp 357 3199 3199
intro 26321
intro 26322
mp 359 3199 26323
intro 26324
dne 26325
mp 357 26320 26326
intro 26327
mp 360 3199 3199
intro 26329
intro 26330
mp 362 3199 26331
intro 26332
dne 26333
mp 360 26328 26334
intro 26335
mp 362 3199 19556
intro 26337
dne 26338
mp 315 26336 26339
intro 26340
mp 363 26341 3199
mp 26214 3199 26342
intro 26343
gen 26344
mp 365 3199 26345
intro 26346
dne 26347
intro 26348
gen 26349
mp 26142 26198 26350
gen 26351
mp 368 26125 26352
intro 26353
+ 21674 1
= 26355 69
imp 26356 89
all 26357
imp 26358 89
= 25 21674
imp 26360 89
all 26361
imp 26362 89
= 113 22509
imp 26364 89
all 26365
imp 26366 89
+ 22509 1
= 26368 5
imp 26369 89
all 26370
imp 26371 89
imp 26372 121
imp 26367 26373
spec 21150 21671 21151
spec 26374 59 26375
= 5 21671
spec 20993 21671 20994
= 1 21674
refl 21671
law 26380
subst 26379 21671 5 21697 26381
mp 26377 26378 26382
mp 26363 26376 26383
= 26368 148
imp 26385 89
all 26386
imp 26387 89
imp 315 26388
imp 23338 26389
= 147 11624
imp 26391 89
all 26392
imp 26393 89
imp 108 26394
imp 21200 26395
all 26396
= 14703 112
imp 26398 89
all 26399
imp 26400 89
* 435 17
+ 26402 1
= 26403 148
imp 26404 89
all 26405
imp 26406 89
imp 108 26407
imp 26401 26408
all 26409
all 26410
spec 157 5 3199
spec 26411 5 26412
spec 26397 51 26413
spec 26390 1 26414
mp 19591 26415 19593
mp 315 26416 3199
mp 26359 26384 26417
intro 26418
gen 26419
gen 26420
mp 346 26354 26421
intro 26422
+ 24255 1
= 26424 24253
imp 26425 89
all 26426
imp 26427 89
= 22387 18
imp 26429 89
all 26430
imp 26431 89
imp 26432 21147
all 26433
spec 166 5 3199
spec 26434 1 26435
spec 164 51 26436
= 169 24253
imp 26438 89
all 26439
imp 26440 89
= 26424 168
imp 26442 89
all 26443
imp 26444 89
+ 22671 1
= 26446 369
imp 26447 89
all 26448
imp 26449 89
= 26446 5
imp 26451 89
all 26452
imp 26453 89
imp 16252 26454
imp 26450 26455
+ 21845 1
= 26457 17
imp 26458 89
all 26459
imp 26460 89
= 26457 5
imp 26462 89
all 26463
imp 26464 89
imp 108 26465
imp 26461 26466
all 26467
spec 125 24253 3199
spec 26468 6 26469
spec 26456 24285 26470
= 24253 6
imp 24257 26454
spec 110 24253 3199
spec 26473 6 26474
subst 26074 6 6900 24274 26076
subst 24257 6900 6 26476 24254
mp 26472 26475 26477
mp 26445 26471 26478
= 7 24253
imp 26480 89
all 26481
imp 26482 89
= 736 168
imp 26484 89
all 26485
imp 26486 89
imp 186 16252
imp 26487 26488
spec 16265 193 16266
spec 26489 24285 26490
mp 173 26491 3199
= 193 24285
imp 24284 186
spec 110 193 3199
spec 26494 24285 26495
subst 24288 24285 302 24287 24302
subst 24284 302 24285 26497 24304
mp 26493 26496 26498
mp 26483 26492 26499
mp 26441 26479 26500
mp 26428 26437 26501
intro 26502
gen 26503
gen 26504
mp 339 26423 26505
intro 26506
= 2471 419
imp 26508 89
all 26509
imp 26510 89
* 112 64
= 26512 69
spec 26509 64 3199
* 127 2940
= 26515 1
* 324 5
* 11624 17
= 26518 23641
refl 26517
law 26520
subst 26519 324 17 3199 26521
= 1 26518
spec 23027 1 23028
spec 22554 5 26524
subst 26523 26517 26512 26525 26521
subst 26516 26517 69 26522 26526
mp 26513 26514 26527
intro 26528
mp 26511 3199 26529
intro 26530
gen 26531
mp 327 3199 26532
intro 26533
dne 26534
intro 26535
gen 26536
gen 26537
gen 26538
mp 336 26507 26539
intro 26540
+ 23813 1
= 26542 69
imp 26543 89
all 26544
imp 26545 89
= 302 23813
imp 26547 89
all 26548
imp 26549 89
= 26542 5
imp 26551 89
all 26552
imp 26553 89
imp 26554 315
imp 26550 26555
spec 26179 23813 26180
spec 26556 59 26557
= 51 23813
= 51 1
imp 26560 315
spec 110 51 3199
spec 26561 23813 26562
= 1 23813
refl 23813
law 26565
subst 26564 23813 51 23828 26566
mp 26559 26563 26567
mp 26550 26558 26568
= 26542 148
imp 26570 89
all 26571
imp 26572 89
imp 315 26573
imp 564 26574
= 21211 11624
imp 26576 89
all 26577
imp 26578 89
imp 108 26579
imp 430 26580
all 26581
spec 21226 5 21227
spec 26582 51 26583
spec 26575 1 26584
mp 311 26585 3199
mp 315 26586 3199
mp 26546 26569 26587
intro 26588
intro 26589
gen 26590
gen 26591
mp 323 26541 26592
intro 26593
imp 97 306
spec 175 0 3199
spec 26595 1 26596
mp 97 26597 23298
gen 26598
mp 307 26594 26599
intro 26600
= 51 240
imp 26602 89
all 26603
imp 26604 89
imp 26605 89
imp 238 26606
imp 26607 89
= 51 259
imp 26609 89
all 26610
imp 26611 89
imp 26612 89
imp 257 26613
imp 26614 89
= 51 278
imp 26616 89
all 26617
imp 26618 89
imp 26619 89
imp 276 26620
imp 26621 89
imp 26615 26622
imp 251 26623
all 26624
all 26625
imp 26608 89
imp 26626 26627
imp 26628 89
imp 26629 89
imp 26608 26630
imp 26631 89
imp 26632 89
all 26633
imp 26634 89
spec 299 51 3199
s 23813
= 232 26637
imp 26638 89
all 26639
imp 26640 89
* 1 26637
+ 26642 51
= 51 26643
imp 26644 89
all 26645
imp 26646 89
imp 26647 89
imp 26641 26648
imp 26649 89
* 168 51
s 26651
= 7 26652
imp 26653 89
all 26654
imp 26655 89
* 1 26652
+ 26657 5
= 51 26658
imp 26659 89
all 26660
imp 26661 89
imp 26662 89
imp 26656 26663
imp 26664 89
* 270 51
s 26666
= 269 26667
imp 26668 89
all 26669
imp 26670 89
* 1 26667
+ 26672 267
= 51 26673
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
imp 26671 26678
imp 26679 89
imp 26665 26680
imp 251 26681
all 26682
all 26683
imp 26650 89
imp 26684 26685
imp 26686 89
imp 26687 89
imp 26650 26688
imp 26689 89
spec 26633 51 3199
+ 231 0
= 26692 26637
spec 26639 0 3199
= 26692 1
+ 51 51
= 1 26637
= 26637 1
= 1 26696
= 26696 1
+ 51 0
s 26701
= 26702 193
add0 51
law 26704
refl 26702
law 26706
subst 26703 26701 51 26705 26707
addS 51 0
law 26709
subst 26700 26702 231 26708 26710
refl 26696
law 26712
subst 26699 26696 231 26711 26713
= 26637 193
refl 26637
law 26716
subst 26715 23813 51 23828 26717
subst 26698 231 26696 26714 26718
subst 26697 26637 26696 26719 26717
+ 26696 0
add0 26696
law 26722
= 26692 24290
refl 26692
law 26725
subst 26724 231 26696 26714 26726
subst 26695 26721 26696 26723 26727
subst 26695 26696 26637 26720 26728
mp 26693 26694 26729
intro 26730
mp 26641 3199 26731
* 0 26637
+ 26733 51
= 51 26734
spec 26645 0 3199
= 1 26734
= 26734 1
+ 0 51
spec 3 51 3199
= 26734 24285
= 26733 1
* 0 26696
spec 49 26696 3199
= 26733 48
refl 26733
law 26746
subst 26745 26637 26696 26719 26747
subst 26742 26743 0 26744 26748
refl 26734
law 26750
subst 26741 26733 0 26749 26751
subst 26738 26739 51 26740 26752
subst 26737 26734 51 26753 26751
mp 26735 26736 26754
intro 26755
mp 26647 26732 26756
intro 26757
mp 26650 3199 26758
mp 26684 3199 19655
mp 26650 26760 26758
intro 26761
mp 26687 26759 26762
intro 26763
mp 26690 26691 26764
intro 26765
mp 26635 26636 26766
intro 26767
mp 301 26601 26768
intro 26769
imp 117 89
= 221 220
* 112 193
= 220 26773
= 17 112
imp 26774 26775
imp 24223 26776
= 26773 221
= 112 5
imp 26778 26779
imp 21147 26780
all 26781
spec 226 5 3199
spec 26782 17 26783
spec 26777 1 26784
imp 26206 434
spec 206 17 3199
spec 26786 5 26787
mp 26771 26788 3199
mp 446 26785 26789
* 112 6
= 1 26791
refl 220
law 26793
subst 26792 220 221 3199 26794
mp 26772 26790 26795
subst 15988 5 17 26796 15990
mp 37 3199 26797
intro 26798
= 26773 220
imp 26800 15887
imp 132 26801
* 127 193
= 26803 221
= 127 5
imp 26804 26805
imp 19385 26806
all 26807
spec 226 17 3199
spec 26808 5 26809
spec 26802 1 26810
mp 117 26811 3199
mp 222 26812 3199
mp 37 3199 26813
intro 26814
mp 26771 26799 26815
intro 26816
dne 26817
intro 26818
gen 26819
gen 26820
gen 26821
mp 230 26770 26822
intro 26823
= 25494 0
= 127 128
= 1 21849
refl 22675
law 26828
subst 26827 22675 112 22679 26829
subst 26826 0 1 25812 26830
subst 15888 113 17 3199 26831
intro 26832
= 26070 0
= 22340 0
imp 26835 191
spec 218 64 3199
spec 26836 1 26837
+ 2940 5
= 26839 1
= 1 26215
mulS 1 5
law 26842
refl 25494
law 26844
subst 26841 25494 26070 26843 26845
subst 26840 25494 0 3199 26846
mp 26834 26838 26847
mp 191 26833 26848
intro 26849
+ 26791 25494
+ 26791 0
= 26851 26852
+ 1 26215
= 26854 24290
= 26215 0
imp 26855 26856
+ 1 26220
= 26858 13
= 26220 5
imp 26859 26860
all 26861
spec 46 25494 3199
spec 26862 0 26863
spec 26857 26791 26864
* 127 168
+ 26866 26215
= 26867 1
* 113 6
* 6828 168
= 26870 1
* 17 6
* 112 168
= 26873 1
+ 26866 0
= 1 26875
add0 26791
law 26877
refl 26852
law 26879
subst 26876 26852 26791 26878 26880
= 1 26866
refl 26791
law 26883
subst 26882 26791 26872 3199 26884
subst 26874 26791 26852 26881 26885
* 1 168
= 26870 26887
refl 26869
law 26889
subst 26888 113 17 3199 26890
subst 26871 26872 26852 26886 26891
+ 2470 112
+ 64 26893
+ 1 26894
= 1 26870
* 6945 6900
+ 5 127
* 26898 24237
= 26899 1
+ 1 64
+ 26901 26893
+ 24518 1
+ 5 22340
= 26903 26904
spec 22 64 21621
spec 26905 26893 26906
* 1 6900
* 112 6900
+ 26908 26909
* 5 24237
* 127 24237
+ 26911 26912
= 26913 1
+ 26901 26909
+ 24518 26912
= 26916 26903
= 26912 1
+ 112 2470
spec 22068 2470 22069
+ 22509 148
* 127 51
+ 26922 146
= 26923 1
+ 112 148
+ 127 146
= 26926 128
refl 26925
law 26928
subst 26927 148 2470 23052 26929
= 26923 24828
spec 53 112 3199
refl 26921
law 26933
subst 26931 22509 112 26932 26934
subst 26924 26925 26919 26930 26935
* 127 302
+ 26922 2471
= 26937 26938
spec 24596 51 24597
spec 26939 5 26940
subst 26918 26921 26919 26936 26941
subst 26918 26919 26893 26920 26942
refl 26915
law 26944
subst 26917 26909 26893 26943 26945
+ 1 26912
= 26913 26947
= 26911 1
+ 52 64
+ 21671 2940
+ 1 2940
= 26951 26952
refl 26950
law 26954
subst 26953 52 1 21733 26955
spec 21740 5 21741
subst 26949 26950 26901 26956 26957
refl 26910
law 26959
subst 26948 26908 26901 26958 26960
subst 26914 26915 26902 26946 26961
* 26898 1
+ 59 2471
= 26963 26964
spec 79 112 21751
spec 26965 6900 26966
subst 26900 26910 26902 26962 26967
subst 26900 26902 26895 26907 26968
* 6945 6
* 26898 168
= 26971 26963
refl 26970
law 26973
subst 26972 6 6900 24274 26974
spec 22068 1 22069
subst 26888 113 6945 26976 26890
subst 26871 26970 26897 26975 26977
subst 26871 26897 26895 26969 26978
subst 26896 26869 26895 26979 26890
+ 26893 26901
+ 22322 127
+ 26982 24518
= 26983 1
+ 64 112
+ 1 26985
+ 2470 26986
+ 2940 127
+ 5 26988
+ 22322 26989
= 26990 1
+ 2470 26985
+ 1 26992
+ 22322 26988
+ 5 26994
= 26995 8
+ 22322 22340
+ 2940 23673
= 26997 26998
spec 24720 64 24721
spec 26999 112 27000
refl 26993
law 27002
subst 26996 26992 26894 27001 27003
spec 24720 1 24721
spec 23675 26985 27005
subst 26991 26993 26895 27004 27006
+ 112 26901
+ 2470 27008
+ 127 24518
+ 22322 27010
= 27011 23673
= 27010 1
+ 112 64
+ 1 27014
+ 127 2940
+ 5 27016
= 27017 8
spec 22068 64 22069
refl 27015
law 27020
subst 27018 27014 26985 27019 27021
spec 22090 64 22091
subst 27013 27015 26986 27022 27023
refl 27009
law 27025
subst 27012 27008 26986 27024 27026
+ 26982 1
+ 22322 128
= 27028 27029
+ 22435 5
+ 27031 1
= 27032 24716
all 27033
spec 23 2470 3199
spec 27034 112 27035
spec 27030 26901 27036
subst 26984 27009 26987 27027 27037
subst 26984 26987 26895 27007 27038
+ 26893 25494
+ 26982 26215
= 27041 27028
= 26215 1
= 26215 59
subst 27044 6 6900 24274 26845
subst 27043 26908 26901 26958 27045
refl 27040
law 27047
subst 27042 25494 26901 27046 27048
= 26867 26854
= 26866 1
= 26866 2471
subst 27052 6 6900 24274 26884
subst 27051 26909 26893 26943 27053
refl 26851
law 27055
subst 27050 26791 26893 27054 27056
subst 26868 27040 26981 27049 27057
subst 26868 26981 26895 27039 27058
subst 26868 26895 26869 26980 27059
subst 26868 26869 26852 26892 27060
mp 26853 26865 27061
mp 26825 26850 27062
mp 15887 3199 27063
intro 27064
gen 27065
mp 116 3199 27066
intro 27067
dne 27068
intro 27069
intro 27070
gen 27071
gen 27072
gen 27073
mp 227 26824 27074
intro 27075
+ 5 193
= 27077 0
= 193 0
imp 27078 27079
imp 217 27080
all 27081
= 24290 0
= 0 0
imp 27083 27084
ind 217
refl 0
law 27087
intro 27088
mp 27085 27086 27089
= 9 0
nz 8
law 27092
= 1220 1
+ 17 6
= 1 27095
addS 5 1
law 27097
refl 27077
law 27099
subst 27096 27077 9 27098 27100
subst 27094 27077 0 3199 27101
mp 27091 27093 27102
intro 27103
dne 27104
intro 27105
intro 27106
gen 27107
mp 27082 27090 27108
gen 27109
mp 219 27076 27110
intro 27111
spec 16265 1 16266
spec 17800 5 27113
spec 18595 1 18596
mp 108 27115 3199
mp 187 27116 3199
mp 186 27114 27117
mp 204 27118 3199
mp 19636 19637 27119
intro 27120
dne 27121
intro 27122
intro 27123
gen 27124
gen 27125
mp 215 27112 27126
intro 27127
mp 192 25809 3199
= 633 112
imp 27130 89
all 27131
imp 27132 89
spec 27131 1 3199
+ 632 5
= 27135 1
= 1 133
refl 135
law 27138
subst 27137 135 17 3199 27139
subst 15891 17 135 27140 15899
= 27135 128
+ 51 6945
+ 112 193
+ 127 6
= 1 27145
= 27145 1
+ 112 302
+ 127 6900
= 27149 1
+ 51 113
+ 51 6828
= 27152 302
refl 27151
law 27154
subst 27153 113 6945 26976 27155
+ 127 302
+ 51 128
= 27157 27158
spec 22080 51 22081
spec 27159 1 27160
subst 27150 27151 27143 27156 27161
= 27145 128
refl 27144
law 27164
subst 27163 193 302 24304 27165
subst 27147 27148 27143 27162 27166
subst 27146 27144 27143 27167 27165
+ 22464 1
+ 21820 5
= 27170 1
+ 21820 1
= 27172 27158
spec 23688 112 23689
spec 27173 1 27174
subst 27171 27151 27143 27156 27175
= 27135 13
refl 736
law 27178
subst 27177 369 22464 22689 27179
subst 27136 27169 27143 27176 27180
subst 27136 27143 27144 27168 27181
subst 27142 193 5 25048 27182
subst 27136 135 17 27141 27183
mp 17795 27134 27184
intro 27185
mp 27133 3199 27186
intro 27187
gen 27188
mp 196 27129 27189
intro 27190
dne 27191
mp 17798 3199 27192
intro 27193
= 112 113
= 1 22675
refl 24260
law 27197
subst 27196 24260 17 24666 27198
subst 27195 0 1 25812 27199
subst 16548 25 5 3199 27200
mp 37 3199 27201
intro 27202
dne 27203
mp 17798 3199 27204
intro 27205
mp 192 27194 27206
intro 27207
dne 27208
mp 17798 3199 27209
intro 27210
gen 27211
mp 107 3199 27212
intro 27213
dne 27214
intro 27215
intro 27216
gen 27217
gen 27218
mp 211 27128 27219
intro 27220
imp 186 89
= 8 168
imp 27223 89
all 27224
imp 27225 89
imp 27222 27226
all 27227
imp 206 27228
all 27229
imp 97 89
imp 27231 26145
all 27232
ind 206
mp 97 3199 23298
intro 27235
dne 27236
intro 27237
gen 27238
mp 27233 27234 27239
= 25 369
imp 27241 89
all 27242
imp 27243 89
spec 175 1 3199
spec 174 17 27245
spec 26786 1 3199
= 633 6
imp 27248 89
all 27249
imp 27250 89
imp 706 27251
spec 175 17 3199
spec 27252 1 27253
mp 121 27254 3199
subst 16262 193 5 25048 27255
mp 17798 3199 27256
intro 27257
mp 358 27247 27258
mp 350 27246 27259
subst 26202 193 5 25048 27260
mp 27244 3199 27261
intro 27262
gen 27263
mp 196 27129 27264
intro 27265
dne 27266
mp 27226 3199 27267
intro 27268
spec 97 6 3199
subst 26129 0 1 25812 27270
mp 27226 3199 27271
intro 27272
mp 192 27269 27273
intro 27274
dne 27275
intro 27276
gen 27277
intro 27278
gen 27279
mp 27230 27240 27280
mp 207 27221 27281
intro 27282
imp 27079 89
= 6 193
imp 27285 89
all 27286
imp 27287 89
imp 27284 27288
imp 198 27289
all 27290
imp 27084 89
= 0 193
imp 27293 89
all 27294
imp 27295 89
imp 27292 27296
ind 198
mp 27084 3199 27088
intro 27299
dne 27300
intro 27301
mp 27297 27298 27302
= 193 193
spec 27286 1 3199
refl 193
law 27306
mp 27304 27305 27307
intro 27308
intro 27309
intro 27310
gen 27311
mp 27291 27303 27312
mp 199 27283 27313
intro 27314
mp 186 27114 3199
spec 110 1 3199
spec 109 5 27317
subst 15988 5 1 3199 15990
mp 15720 27318 27319
mp 204 27316 27320
mp 19636 19637 27321
intro 27322
intro 27323
gen 27324
gen 27325
mp 190 27315 27326
intro 27327
nz 1
law 27329
= 27077 24258
+ 1 6
= 27332 24290
= 6 0
imp 27333 27334
+ 1 168
= 27336 13
= 168 5
imp 27337 27338
all 27339
spec 46 193 3199
spec 27340 0 27341
spec 27335 5 27342
= 27095 1
= 1 24260
refl 24258
law 27346
subst 27345 24258 5 24264 27347
subst 24236 5 24258 27348 3199
+ 17 6900
= 27350 1
+ 17 302
= 27352 24246
spec 21921 51 21922
spec 27353 1 27354
subst 27351 23154 24233 24244 27355
= 27095 25
subst 27357 193 302 24304 27100
subst 27344 23153 24233 27356 27358
subst 27344 24233 7 24279 27359
subst 27344 7 24258 27349 27360
mp 27331 27343 27361
mp 27079 27330 27362
mp 89 3199 27363
intro 27364
gen 27365
mp 179 3199 27366
intro 27367
dne 27368
intro 27369
gen 27370
mp 182 27328 27371
intro 27372
spec 26485 1 3199
+ 369 5
= 27375 193
= 1 135
refl 25
law 27378
subst 27377 25 5 3199 27379
subst 15988 5 25 27380 15990
= 27375 1
+ 51 42
s 25
s 135
= 1 27385
= 27385 1
+ 42 51
+ 5 112
+ 27389 51
= 27390 1
+ 1 24237
spec 23155 17 23157
+ 1 24255
+ 5 22671
= 27395 8
refl 27394
law 27397
subst 27396 24255 24237 24661 27398
+ 27389 1
= 27400 21919
spec 22 17 21621
spec 27401 51 27402
subst 27391 27394 27392 27399 27403
subst 27391 27392 27383 27393 27404
s 42
= 1 27390
+ 42 0
s 27408
+ 27389 0
s 27410
= 27411 193
add0 42
law 27413
refl 27409
law 27415
subst 27412 27408 42 27414 27416
addS 42 0
law 27418
subst 27391 27409 27406 27417 27419
refl 27388
law 27421
subst 27407 27388 27406 27420 27422
= 27385 193
spec 6946 1 6947
refl 27384
law 27426
subst 27424 25 42 27425 27427
subst 27387 27406 27388 27423 27428
subst 27387 27388 27383 27405 27429
subst 27386 27384 27383 27430 27427
+ 22464 5
= 27432 1
+ 51 135
= 27434 302
refl 24246
law 27436
subst 27435 25 42 27425 27437
= 27169 27151
spec 23688 17 23689
spec 27439 1 27440
subst 27433 24246 27383 27438 27441
= 27375 13
refl 169
law 27444
subst 27443 168 24237 24676 27445
subst 27382 24245 27383 27442 27446
subst 27382 27383 27384 27431 27447
subst 27376 25 5 27381 27448
mp 170 27374 27449
intro 27450
mp 26487 3199 27451
intro 27452
gen 27453
mp 107 3199 27454
intro 27455
dne 27456
intro 27457
gen 27458
gen 27459
mp 176 27373 27460
intro 27461
spec 130 1 3199
+ 113 5
= 27464 18
= 22387 113
= 6828 112
imp 27466 27467
= 19069 8
= 19068 5
imp 27469 27470
all 27471
spec 40 113 3199
spec 27472 17 27473
spec 27468 5 27474
+ 6828 17
= 27476 1
+ 1 27389
+ 133 5
= 1 27479
= 27479 1
+ 17 127
+ 27482 5
= 27483 1
+ 5 6945
spec 32 112 21937
+ 17 6828
= 27487 25
refl 21919
law 27489
subst 27488 113 6945 26976 27490
+ 27482 1
+ 17 128
= 27492 27493
spec 6862 112 6863
spec 27494 1 27495
subst 27484 21919 27485 27491 27496
subst 27484 27485 27478 27486 27497
= 27479 13
spec 22068 5 22069
refl 159
law 27501
subst 27499 135 27389 27500 27502
subst 27481 27400 27478 27498 27503
subst 27480 159 27478 27504 27502
+ 6945 5
+ 26898 17
= 27507 1
+ 1 135
+ 5 133
= 27510 8
refl 27509
law 27512
subst 27511 135 27389 27500 27513
+ 26898 1
= 27515 22089
spec 22 112 21621
spec 27516 5 27517
subst 27508 27509 27478 27514 27518
= 27476 42
refl 27464
law 27521
subst 27520 113 6945 26976 27522
subst 27477 27506 27478 27519 27523
subst 27477 27478 159 27505 27524
subst 27477 159 18 3199 27525
mp 27465 27475 27526
mp 114 27463 27527
intro 27528
mp 132 3199 27529
intro 27530
gen 27531
mp 162 3199 27532
intro 27533
dne 27534
intro 27535
gen 27536
gen 27537
gen 27538
mp 167 27462 27539
intro 27540
* 435 112
+ 27542 1
= 27543 146
imp 27544 89
all 27545
imp 27546 89
* 583 127
+ 27548 1
= 27549 27542
imp 27550 89
all 27551
imp 27552 89
+ 2470 2471
+ 27542 27554
= 27555 146
spec 27551 27554 3199
+ 22322 64
+ 27548 27558
= 27559 22812
= 1 21465
refl 546
law 27562
subst 27561 546 127 3199 27563
subst 20421 127 546 27564 20423
* 21465 5
+ 22322 27566
+ 27548 27567
* 21465 1
= 27568 27569
= 1 6828
refl 113
law 27572
subst 27571 113 17 3199 27573
subst 15891 17 113 27574 15899
= 27568 1
+ 2470 22435
+ 21506 27577
+ 64 27578
* 546 113
* 21465 6828
= 1 27581
= 27581 1
+ 5 435
* 27584 6945
+ 17 583
* 27586 26898
= 27587 1
+ 64 2470
+ 21506 22435
+ 27589 27590
+ 2940 22322
* 127 583
+ 21525 27593
+ 27592 27594
= 27595 1
+ 2470 27590
+ 64 27597
+ 22322 27594
+ 2940 27599
= 27600 22340
+ 22322 21552
+ 21525 23673
= 27602 27603
spec 24720 21506 24721
spec 27604 22435 27605
refl 27598
law 27607
subst 27601 27597 27578 27606 27608
+ 27592 1
= 27610 26998
spec 22455 2470 22456
spec 27611 27590 27612
subst 27596 27598 27579 27609 27613
* 5 6945
* 435 6945
+ 27615 27616
* 17 26898
* 583 26898
+ 27618 27619
= 27620 1
+ 27589 27616
+ 27592 27619
= 27623 27610
= 27619 1
+ 2111 27542
+ 14443 27548
= 27627 1
+ 21506 27542
+ 21525 27548
= 27630 21552
spec 22153 112 22154
refl 27629
law 27633
subst 27631 27542 22435 27632 27634
+ 1 27548
= 27627 27636
refl 27626
law 27638
subst 27637 2111 21506 22155 27639
subst 27628 27629 27590 27635 27640
* 583 8
+ 14443 14974
= 27642 27643
* 590 8
* 590 5
+ 27646 24864
= 27645 27647
all 27648
spec 74 435 3199
spec 27649 1 27650
spec 27644 112 27651
subst 27625 27626 27590 27641 27652
refl 27622
law 27654
subst 27624 27616 27590 27653 27655
+ 1 27619
= 27620 27657
= 27618 1
+ 59 2470
+ 69 22322
= 27661 24540
refl 27660
law 27663
subst 27662 59 64 23733 27664
spec 21688 1 21689
spec 72 112 27666
subst 27659 27660 27589 27665 27667
refl 27617
law 27669
subst 27658 27615 27589 27668 27670
subst 27621 27622 27591 27656 27671
* 27586 1
+ 70 14974
= 27673 27674
spec 6846 435 6847
spec 27675 6945 27676
subst 27588 27617 27591 27672 27677
subst 27588 27591 27579 27614 27678
* 27584 113
* 27586 6828
= 27681 27673
refl 27680
law 27683
subst 27682 113 6945 26976 27684
* 1 6828
= 27581 27686
spec 21782 5 21783
refl 27580
law 27689
subst 27687 546 27584 27688 27690
subst 27583 27680 27585 27685 27691
subst 27583 27585 27579 27679 27692
subst 27582 27580 27579 27693 27690
+ 21506 2470
+ 64 27695
+ 22435 27696
+ 21525 22322
+ 2940 27698
+ 27593 27699
= 27700 1
+ 22435 27695
+ 64 27702
+ 27593 27698
+ 2940 27704
= 27705 22340
= 27704 1
+ 22435 2470
+ 21506 27708
+ 27593 22322
+ 21525 27710
= 27711 21552
+ 27593 1
+ 1 27593
= 27713 27714
spec 15 22435 3199
spec 27715 2470 27716
refl 27709
law 27718
subst 27712 27708 27577 27717 27719
+ 27593 21552
+ 21525 27713
= 27721 27722
* 435 590
+ 27724 8
+ 27724 1
+ 5 27726
= 27725 27727
all 27728
spec 34 22435 3199
spec 27729 21506 27730
spec 27723 2470 27731
subst 27707 27709 27578 27720 27732
refl 27703
law 27734
subst 27706 27702 27578 27733 27735
+ 27593 22340
+ 2940 27713
= 27737 27738
spec 27729 64 27730
spec 27739 27695 27740
subst 27701 27703 27579 27736 27741
+ 2470 14695
+ 22435 27743
+ 27593 27567
= 27745 27713
= 27567 1
+ 64 21506
+ 2470 27748
+ 2940 21525
+ 22322 27750
= 27751 1
+ 2470 21506
+ 64 27753
+ 22322 21525
+ 2940 27755
= 27756 22340
spec 24541 21506 24542
refl 27754
law 27759
subst 27757 27753 27695 27758 27760
spec 26999 21506 27000
subst 27752 27754 27696 27761 27762
= 27567 23673
= 27566 1
* 27584 1
* 27586 5
= 27767 1
+ 59 2111
+ 69 14443
= 27770 1
+ 64 2111
+ 2940 14443
= 27773 22340
refl 27772
law 27775
subst 27774 2111 21506 22155 27776
= 27770 22159
refl 27769
law 27779
subst 27778 59 64 23733 27780
subst 27771 27772 27748 27777 27781
spec 27675 1 27676
subst 27768 27769 27748 27782 27783
= 27566 64
refl 14695
law 27786
subst 27785 546 27584 27688 27787
subst 27765 27766 27748 27784 27788
refl 27743
law 27790
subst 27764 14695 27748 27789 27791
subst 27747 27749 27696 27763 27792
refl 27744
law 27794
subst 27746 27743 27696 27793 27795
+ 1 27567
= 27568 27797
+ 27542 27743
refl 27799
law 27800
subst 27798 27542 22435 27632 27801
subst 27576 27744 27697 27796 27802
subst 27576 27697 27579 27742 27803
subst 27576 27579 27580 27694 27804
subst 27570 113 17 27575 27805
subst 27560 546 127 27565 27806
mp 27556 27557 27807
intro 27808
mp 27553 3199 27809
intro 27810
gen 27811
mp 116 3199 27812
intro 27813
dne 27814
mp 27547 3199 27815
intro 27816
gen 27817
mp 131 3199 27818
intro 27819
dne 27820
intro 27821
intro 27822
gen 27823
gen 27824
gen 27825
gen 27826
mp 158 27541 27827
intro 27828
+ 435 112
+ 27830 1
= 27831 133
imp 27832 89
all 27833
imp 27834 89
+ 583 127
+ 27836 1
= 27837 27830
imp 27838 89
all 27839
imp 27840 89
+ 27830 8
= 27842 133
spec 27839 8 3199
+ 27836 18
= 27845 6945
+ 21465 1
= 27845 27847
= 27845 1
+ 112 435
+ 5 27850
+ 1 27851
+ 546 113
+ 21465 6828
= 1 27854
= 27854 1
+ 27584 6945
+ 27586 26898
= 27858 1
+ 1 27850
+ 5 27860
spec 32 27850 21937
+ 435 6945
+ 5 27863
+ 583 26898
+ 17 27865
= 27866 25
= 27865 1
+ 1 27830
+ 5 27836
= 27870 8
spec 21782 112 21783
refl 27869
law 27873
subst 27871 27830 27850 27872 27874
+ 583 8
+ 5 12330
= 27876 27877
+ 590 8
+ 5 12404
= 27879 27880
all 27881
spec 34 435 3199
spec 27882 1 27883
spec 27878 112 27884
subst 27868 27869 27860 27875 27885
refl 27864
law 27887
subst 27867 27863 27860 27886 27888
+ 27586 1
+ 17 12330
= 27890 27891
spec 6862 435 6863
spec 27892 6945 27893
subst 27859 27864 27861 27889 27894
subst 27859 27861 27852 27862 27895
+ 27584 113
+ 27586 6828
= 27898 27890
refl 27897
law 27900
subst 27899 113 6945 26976 27901
+ 1 6828
= 27854 27903
refl 27853
law 27905
subst 27904 546 27584 27688 27906
subst 27856 27897 27857 27902 27907
subst 27856 27857 27852 27896 27908
subst 27855 27853 27852 27909 27906
+ 27850 13
+ 127 583
+ 27912 6854
= 27913 1
+ 1 27584
+ 112 27915
+ 5 27586
+ 127 27917
= 27918 1
+ 112 27584
+ 1 27920
+ 127 27586
+ 5 27922
= 27923 8
+ 127 25
= 27925 27493
spec 22080 5 22081
spec 27926 435 27927
refl 27921
law 27929
subst 27924 27920 27851 27928 27930
spec 22090 27584 22091
subst 27919 27921 27852 27931 27932
+ 435 13
+ 112 27934
+ 583 6854
+ 127 27936
= 27937 128
= 27936 1
+ 1 546
+ 5 21465
= 27941 8
refl 27940
law 27943
subst 27942 546 27584 27688 27944
spec 27878 5 27884
subst 27939 27940 27915 27945 27946
refl 27935
law 27948
subst 27938 27934 27915 27947 27949
+ 27912 1
+ 127 12330
= 27951 27952
+ 546 1
= 27954 22077
all 27955
spec 23 112 3199
spec 27956 435 27957
spec 27953 13 27958
subst 27914 27935 27916 27950 27959
subst 27914 27916 27852 27933 27960
+ 27850 8
+ 27912 18
= 27963 27951
refl 27962
law 27965
subst 27964 8 13 21879 27966
+ 1 18
= 27845 27968
refl 27842
law 27970
subst 27969 27830 27850 27872 27971
subst 27849 27962 27911 27967 27972
subst 27849 27911 27852 27961 27973
subst 27849 27852 27853 27910 27974
subst 27848 113 17 27575 27975
subst 27846 546 127 27565 27976
mp 27843 27844 27977
intro 27978
mp 27841 3199 27979
intro 27980
gen 27981
mp 116 3199 27982
intro 27983
dne 27984
mp 27835 3199 27985
intro 27986
gen 27987
mp 131 3199 27988
intro 27989
dne 27990
intro 27991
intro 27992
gen 27993
gen 27994
gen 27995
gen 27996
mp 145 27829 27997
intro 27998
= 22088 17
spec 26399 8 3199
+ 435 18
= 28002 1
= 28002 13
= 1 19068
subst 28005 6828 112 3199 19206
refl 112
law 28007
subst 23481 112 6828 28006 28008
+ 1 26898
+ 19068 5
= 1 28011
= 28011 1
+ 19392 5
= 28014 1
+ 5 20454
spec 32 127 21937
+ 17 546
= 28018 25
spec 14705 1 14706
refl 22089
law 28021
subst 28019 128 20454 28020 28022
+ 19392 1
+ 17 14703
= 28024 28025
spec 6862 127 6863
spec 28026 1 28027
subst 28015 22089 28016 28023 28028
subst 28015 28016 28010 28017 28029
= 28011 13
spec 14705 5 14706
refl 22387
law 28033
subst 28031 6828 26898 28032 28034
subst 28013 27515 28010 28030 28035
subst 28012 22387 28010 28036 28034
+ 127 13
+ 435 6854
= 28039 1
+ 5 19068
= 28041 8
refl 27903
law 28043
subst 28042 6828 26898 28032 28044
all 27878
spec 34 127 3199
spec 28046 1 28047
spec 22079 5 28048
subst 28040 27903 28010 28045 28049
= 28002 14703
refl 22088
law 28052
subst 28051 8 13 21879 28053
subst 28003 28038 28010 28050 28054
subst 28003 28010 22387 28037 28055
subst 28004 6828 112 28009 28056
subst 28003 113 17 27575 28057
mp 28000 28001 28058
intro 28059
mp 26401 3199 28060
intro 28061
gen 28062
mp 116 3199 28063
intro 28064
dne 28065
mp 21147 3199 28066
intro 28067
gen 28068
mp 116 3199 28069
intro 28070
dne 28071
intro 28072
intro 28073
gen 28074
gen 28075
gen 28076
mp 126 27999 28077
intro 28078
= 24258 1
spec 106 0 3199
= 24260 1
subst 28082 5 1 3199 24264
mp 28080 28081 28083
intro 28084
intro 28085
gen 28086
gen 28087
mp 111 28079 28088
intro 28089
= 24285 193
spec 100 51 3199
= 1 6
subst 28093 193 302 24304 27307
subst 24289 302 193 28094 24287
mp 28091 28092 28095
intro 28096
gen 28097
mp 103 28090 28098
intro 28099
spec 95 1 3199
spec 3 1 3199
mp 3 28101 28102
intro 28103
gen 28104
mp 98 28100 28105
intro 28106
= 24290 1
spec 90 0 3199
mp 28108 28109 24294
intro 28110
gen 28111
mp 93 28107 28112
intro 28113
* 69 193
* 17 221
= 28115 28116
imp 84 28117
all 28118
* 59 0
* 1 0
* 5 28121
= 28120 28122
ind 84
* 69 0
= 28125 1
* 5 0
* 17 0
= 28128 70
= 1 28127
mul0 1
law 28131
refl 28121
law 28133
subst 28130 28121 0 28132 28134
refl 28127
law 28136
subst 28129 0 28121 28135 28137
= 1 28128
mul0 5
law 28140
subst 28139 28127 0 28141 28137
subst 6524 28127 28122 28138 28142
mul0 59
law 28144
subst 28126 0 28122 28143 28145
mp 28123 28124 28146
* 419 6
= 28148 1
+ 82 69
* 419 5
+ 28151 419
= 28152 1
+ 83 69
+ 24971 419
= 28155 1
+ 59 5
* 17 28157
+ 69 17
* 112 28159
= 28160 324
= 1 26872
mulS 5 1
law 28163
refl 221
law 28165
subst 28162 221 28157 28164 28166
refl 28158
law 28168
subst 28161 28157 221 28167 28169
= 1 28160
+ 69 1
* 112 28172
+ 24971 324
= 28173 28174
spec 22522 59 22523
spec 28175 5 28176
subst 28171 28158 28154 28177 28169
subst 28156 28158 28116 28170 28178
= 28152 24038
refl 28150
law 28181
subst 28180 82 83 3199 28182
subst 28153 28154 28116 28179 28183
mulS 69 1
law 28185
subst 28149 28150 28116 28184 28186
intro 28187
gen 28188
mp 28119 28147 28189
gen 28190
gen 28191
mp 87 28114 28192
intro 28193
* 6677 5
= 28195 1
* 1 18
* 5 6677
= 28198 1
+ 23641 64
+ 2470 2940
= 28201 1
+ 70 64
+ 148 2940
+ 148 1
= 28204 28205
spec 66 1 3199
spec 65 5 28207
refl 28203
law 28209
subst 28206 64 59 28208 28210
= 28201 26952
spec 65 17 28207
refl 28200
law 28214
subst 28212 23641 70 28213 28215
subst 28202 28203 77 28211 28216
* 5 113
+ 2470 59
= 28218 28219
spec 73 17 21725
spec 28220 5 28221
subst 28199 28200 77 28217 28222
* 6677 1
* 1 6677
= 28224 28225
spec 66 18 3199
spec 28226 1 28227
subst 28196 28197 77 28223 28228
gen 28229
gen 28230
gen 28231
mp 81 28194 28232
intro 28233
* 17 27077
+ 69 220
= 28235 28236
imp 72 28237
all 28238
* 5 24290
+ 59 28127
= 28240 28241
ind 72
* 17 24258
= 28244 1
= 69 1
+ 59 0
+ 69 0
= 28248 28172
refl 28247
law 28250
subst 28249 0 28127 28142 28251
= 1 28248
add0 59
law 28254
subst 28253 28247 59 28255 28251
subst 28246 28247 28241 28252 28256
= 28244 70
refl 28240
law 28259
subst 28258 24290 1 24294 28260
subst 28245 59 28241 28257 28261
mp 28242 28243 28262
* 112 27095
= 28264 1
* 17 9
* 112 1220
= 28267 1
+ 68 17
* 112 18
+ 28270 112
= 28271 1
+ 71 17
+ 419 148
+ 28274 112
= 28275 1
+ 70 17
+ 69 28277
+ 148 112
+ 419 28279
= 28280 1983
mulS 17 1
law 28282
subst 26792 220 28277 28283 26794
refl 28278
law 28285
subst 28281 28277 220 28284 28286
+ 28274 1
+ 419 28205
= 28288 28289
+ 1004 5
+ 28291 1
+ 1004 8
= 28292 28293
all 28294
spec 23 69 3199
spec 28295 70 28296
spec 28290 17 28297
subst 28276 28278 28236 28287 28298
= 28271 6945
refl 28269
law 28301
subst 28300 68 71 3199 28302
subst 28272 28273 28236 28299 28303
mulS 17 8
law 28305
subst 28268 28269 28236 28304 28306
= 28264 324
refl 28235
law 28309
subst 28308 27077 9 27098 28310
subst 28265 28266 28236 28307 28311
intro 28312
gen 28313
mp 28239 28263 28314
gen 28315
gen 28316
mp 75 28234 28317
intro 28318
= 221 25832
imp 65 28320
all 28321
= 28121 48
ind 65
= 28127 1
* 0 5
= 1 28326
spec 49 1 3199
refl 48
law 28329
subst 28327 48 0 28328 28330
subst 28325 0 48 28331 28132
mp 28323 28324 28332
= 26872 1
= 28159 1
+ 64 5
= 1 18611
spec 62 1 3199
spec 61 5 28338
refl 25832
law 28340
subst 28337 25832 28336 28339 28341
= 28159 42
refl 28157
law 28344
subst 28343 59 64 3199 28345
subst 28335 28336 25832 28342 28346
subst 28334 28157 25832 28347 28164
intro 28348
gen 28349
mp 28322 28333 28350
gen 28351
mp 67 28319 28352
intro 28353
* 6 193
+ 221 193
= 28355 28356
imp 61 28357
all 28358
+ 28121 0
= 25955 28360
ind 61
= 25959 1
+ 28127 0
= 1 28364
add0 28121
law 28366
refl 28360
law 28368
subst 28365 28360 28121 28367 28369
subst 6524 28121 28360 28370 28135
subst 28363 0 28360 28371 25963
mp 28361 28362 28372
* 168 6
= 28374 1
+ 267 168
= 28376 1
+ 60 6
+ 69 5
+ 28379 168
= 28380 1
+ 60 5
s 28382
+ 28379 17
s 28384
= 28385 1
+ 28157 1
s 28387
+ 28159 5
s 28389
= 28390 1
+ 28157 193
+ 28159 6
= 28393 27332
refl 28392
law 28395
subst 28394 28157 221 28167 28396
= 1 28393
addS 28157 1
law 28399
subst 28398 28392 28388 28400 28396
subst 28391 28392 28356 28397 28401
= 28385 193
+ 28379 1
+ 28172 5
= 28404 28405
+ 516 1
+ 1983 5
= 28407 28408
all 28409
spec 29 59 3199
spec 28410 1 28411
spec 28406 5 28412
refl 28383
law 28414
subst 28403 28382 28387 28413 28415
subst 28386 28388 28356 28402 28416
addS 60 5
law 28418
subst 28381 28383 28356 28417 28419
= 28376 27336
subst 28421 58 60 3199 26083
subst 28377 28378 28356 28420 28422
mulS 6 1
law 28424
subst 28375 26081 28356 28423 28425
intro 28426
gen 28427
mp 28359 28373 28428
gen 28429
mp 63 28354 28430
intro 28431
* 51 193
= 28433 193
imp 56 28434
all 28435
* 51 0
= 28437 0
ind 56
mul0 51
law 28440
mp 28438 28439 28441
* 51 6
= 28443 1
+ 55 51
+ 233 51
= 28446 1
+ 55 0
s 28448
+ 233 0
s 28450
= 28451 1
s 55
= 234 193
refl 28453
law 28455
subst 28454 55 1 3199 28456
= 28451 193
add0 55
law 28459
refl 28449
law 28461
subst 28458 28448 55 28460 28462
subst 28452 28453 193 28457 28463
addS 55 0
law 28465
subst 28447 28449 193 28464 28466
mulS 51 1
law 28468
subst 28444 28445 193 28467 28469
intro 28470
gen 28471
mp 28436 28442 28472
mp 57 28432 28473
intro 28474
= 21671 1
+ 28121 1
+ 28127 5
= 28478 1
= 28478 13
refl 28477
law 28481
subst 28480 28121 0 28132 28482
subst 28479 2 1 28102 28483
mulS 1 0
law 28485
subst 28476 28477 1 28484 28486
gen 28487
mp 54 28475 28488
intro 28489
* 0 193
= 28491 0
imp 49 28492
all 28493
* 0 0
= 28495 0
ind 49
mul0 0
law 28498
mp 28496 28497 28499
* 0 6
= 28501 1
+ 48 0
+ 28326 0
= 28504 1
add0 48
law 28506
subst 28505 48 0 3199 28507
mulS 0 1
law 28509
subst 28502 28503 0 28508 28510
intro 28511
gen 28512
mp 28494 28500 28513
mp 50 28490 28514
intro 28515
= 113 25
imp 28517 15887
= 128 8
imp 28519 26805
all 28520
spec 40 17 3199
spec 28521 5 28522
spec 28518 1 28523
= 135 1
= 27389 1
spec 14 5 24286
subst 28526 13 8 28527 3199
subst 28525 42 8 28528 27425
mp 36 28524 28529
intro 28530
gen 28531
gen 28532
gen 28533
mp 47 28516 28534
intro 28535
+ 17 193
= 28537 27077
imp 28538 37
imp 38 28539
all 28540
= 24258 24290
imp 28542 104
ind 38
subst 28082 24290 1 24294 3199
subst 15719 24258 1 28545 27348
intro 28546
mp 28543 28544 28547
= 27384 9
inj 25 8
law 28550
+ 112 6
= 28552 1
subst 28553 27077 9 27098 3199
= 1 28552
addS 17 1
law 28556
refl 28537
law 28558
subst 28555 28537 27384 28557 28559
subst 27387 28537 9 28554 28560
mp 28549 28551 28561
mp 36 3199 28562
intro 28563
intro 28564
gen 28565
mp 28541 28548 28566
gen 28567
gen 28568
mp 41 28536 28569
intro 28570
+ 112 18
= 28572 1
+ 6677 5
= 28574 1
+ 6854 1
spec 6859 1 6864
= 28574 13
refl 19
law 28579
subst 28578 18 6854 6948 28580
subst 28575 28576 31 28577 28581
= 1 28574
+ 6677 1
= 28584 15167
spec 22389 5 22390
spec 28585 1 28586
subst 28583 19 20 28587 28580
subst 28573 19 31 28582 28588
gen 28589
gen 28590
gen 28591
mp 35 28571 28592
intro 28593
+ 17 13
+ 135 17
= 1 28596
spec 22389 1 22390
spec 6861 5 28598
refl 26
law 28600
subst 28597 26 28595 28599 28601
= 28572 113
refl 20
law 28604
subst 28603 8 13 21879 28605
subst 28573 28595 26 28602 28606
subst 28575 20 26 28607 28587
gen 28608
gen 28609
gen 28610
mp 30 28594 28611
intro 28612
+ 18 193
+ 17 27077
= 28614 28615
imp 21 28616
all 28617
+ 8 0
+ 5 24290
= 28619 28620
ind 21
+ 18 0
= 28623 1
= 18 25
= 1 24258
refl 24290
law 28627
subst 28626 24290 1 24294 28628
refl 8
law 28630
subst 28625 1 24290 28629 28631
add0 8
law 28633
subst 28624 8 28620 28632 28634
mp 28621 28622 28635
+ 6677 6
= 28637 1
s 19
s 28574
= 28640 1
s 20
s 28572
= 28643 1
+ 17 9
+ 112 1220
= 28646 113
refl 28645
law 28648
subst 28647 9 27077 27101 28649
= 1 28646
addS 17 8
law 28652
subst 28651 28645 28642 28653 28649
subst 28644 28645 28615 28650 28654
= 28640 193
refl 28639
law 28657
subst 28656 19 20 3199 28658
subst 28641 28642 28615 28655 28659
addS 18 1
law 28661
subst 28638 28639 28615 28660 28662
intro 28663
gen 28664
mp 28618 28636 28665
gen 28666
gen 28667
mp 24 28613 28668
intro 28669
= 27077 24228
imp 14 28671
all 28672
= 24290 2
ind 14
+ 0 5
= 1 28676
refl 2
law 28678
subst 28677 2 1 28102 28679
subst 28080 1 2 28680 24294
mp 28674 28675 28681
s 13
= 1 24231
spec 11 1 3199
spec 10 5 28685
subst 28684 24228 28683 28686 24306
= 1220 193
refl 9
law 28689
subst 28688 8 13 3199 28690
subst 27094 28683 24228 28687 28691
subst 27344 9 24228 28692 27098
intro 28693
gen 28694
mp 28673 28682 28695
gen 28696
mp 16 28670 28697
intro 28698
+ 6 193
s 27077
= 28700 28701
imp 10 28702
all 28703
+ 193 0
= 28705 24291
ind 10
+ 6 0
= 28708 1
subst 27285 1 24290 28629 27307
add0 193
law 28711
subst 28709 193 24291 28710 28712
mp 28706 28707 28713
+ 168 6
= 28715 1
s 7
s 24234
= 28718 1
s 9
s 1220
= 28721 193
refl 28720
law 28723
subst 28722 9 27077 27101 28724
= 28718 193
refl 28717
law 28727
subst 28726 7 9 3199 28728
subst 28719 28720 28701 28725 28729
addS 6 1
law 28731
subst 28716 28717 28701 28730 28732
intro 28733
gen 28734
mp 28704 28714 28735
gen 28736
mp 12 28699 28737
intro 28738
+ 0 193
= 28740 193
imp 3 28741
all 28742
+ 0 0
= 28744 0
ind 3
add0 0
law 28747
mp 28745 28746 28748
+ 0 6
= 28750 1
s 2
s 28676
= 28753 193
refl 28752
law 28755
subst 28754 2 1 3199 28756
addS 0 1
law 28758
subst 28751 28752 193 28757 28759
intro 28760
gen 28761
mp 28743 28749 28762
mp 4 28739 28763"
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
