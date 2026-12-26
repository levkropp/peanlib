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
= 12 1
+ 2 263
= 4 1917
imp 1916 1918
imp 1916 8
imp 1920 1683
imp 1921 8
imp 1919 1922
imp 1923 8
imp 1915 1924
imp 1855 1925
imp 1700 1926
all 1927
all 1928
all 1929
= 50 66
imp 1931 8
all 1932
imp 1933 8
* 4 1695
s 1935
+ 1936 2
= 1937 170
imp 1938 8
all 1939
imp 1940 8
+ 175 1935
= 25 1942
imp 1943 8
all 1944
imp 1945 8
imp 1946 8
imp 1941 1947
imp 1948 8
imp 164 1949
imp 1934 1950
all 1951
all 1952
* 744 4
s 1954
= 189 1955
imp 1956 8
all 1957
imp 1958 8
* 2 1955
+ 1960 44
= 12 1961
imp 1962 8
all 1963
imp 1964 8
imp 1965 8
imp 1959 1966
imp 1967 8
imp 1968 8
imp 1953 1969
imp 1970 8
imp 1971 8
imp 144 1972
imp 1973 8
imp 1974 8
all 1975
imp 1976 8
imp 1977 8
all 1978
imp 1979 8
s 744
* 1981 4
s 1982
= 227 1983
imp 1984 8
all 1985
imp 1986 8
* 2 1983
+ 1988 25
= 12 1989
imp 1990 8
all 1991
imp 1992 8
imp 1993 8
imp 1987 1994
imp 1995 8
= 43 1696
imp 1997 8
all 1998
imp 1999 8
s 485
* 2001 4
s 2002
= 24 2003
imp 2004 8
all 2005
imp 2006 8
* 2 2003
+ 2008 22
= 12 2009
imp 2010 8
all 2011
imp 2012 8
imp 2013 8
imp 2007 2014
imp 2015 8
= 43 380
imp 2017 8
all 2018
imp 2019 8
= 624 1736
imp 2021 8
all 2022
imp 2023 8
= 330 1323
imp 2025 8
all 2026
imp 2027 8
= 633 119
imp 2028 2029
imp 1545 114
imp 2031 8
imp 2030 2032
imp 2033 8
s 1323
+ 2035 2
= 2036 88
imp 2037 8
all 2038
imp 2039 8
imp 2040 125
s 1330
= 335 2042
s 1332
= 50 2044
imp 2045 8
all 2046
imp 2047 8
imp 2048 184
all 2049
all 2050
s 1341
* 2052 4
s 2053
= 189 2054
imp 2055 8
all 2056
imp 2057 8
* 2 2054
+ 2059 44
= 12 2060
imp 2061 8
all 2062
imp 2063 8
imp 2064 8
imp 2058 2065
imp 2066 8
imp 2067 8
imp 2051 2068
imp 2069 8
imp 2070 8
imp 144 2071
imp 2072 8
imp 2073 8
all 2074
imp 2075 8
imp 2076 8
all 2077
imp 2078 8
imp 2079 652
imp 2080 8
imp 2081 8
imp 2043 2082
imp 2083 8
imp 2084 8
all 2085
imp 2086 8
imp 2087 8
all 2088
imp 2089 8
imp 2090 8
all 2091
imp 2092 8
imp 2093 8
all 2094
imp 2095 8
imp 2028 2096
imp 2097 8
imp 2041 2098
imp 2099 8
* 744 1330
s 2101
= 43 2102
imp 2103 8
all 2104
imp 2105 8
v n25
* 2 2102
+ 2108 4
= 2107 2109
imp 2110 8
all 2111
imp 2112 8
imp 2113 8
imp 2106 2114
imp 2115 8
imp 2116 506
imp 2117 8
imp 2118 8
imp 1582 2119
imp 2120 8
imp 2121 8
imp 707 2122
imp 2123 8
imp 2124 8
imp 2100 2125
imp 2126 8
imp 2127 8
imp 2034 2128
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
imp 2139 8
all 2140
imp 2141 8
imp 2142 8
all 2143
imp 2144 8
imp 2024 2145
imp 2024 8
imp 2147 538
imp 2148 8
imp 2146 2149
imp 2150 8
imp 2151 562
imp 2152 8
imp 2153 8
imp 65 2154
imp 2155 8
imp 2156 8
all 2157
imp 2158 8
imp 2159 8
all 2160
imp 2161 8
imp 2020 2162
all 2163
imp 2164 8
imp 2016 2165
imp 2166 8
imp 2167 8
imp 21 2168
imp 2169 8
imp 2170 8
all 2171
imp 2172 8
imp 2173 8
all 2174
imp 2175 8
imp 2176 562
imp 2177 8
imp 2178 8
imp 65 2179
imp 2180 8
imp 2181 8
all 2182
imp 2183 8
imp 2184 8
all 2185
imp 2186 8
imp 2000 2187
all 2188
imp 2189 8
imp 1996 2190
imp 2191 8
imp 2192 8
imp 21 2193
imp 2194 8
imp 2195 8
all 2196
imp 2197 8
imp 2198 8
all 2199
imp 2200 8
= 24 1983
imp 2202 8
all 2203
imp 2204 8
+ 1988 22
= 12 2206
imp 2207 8
all 2208
imp 2209 8
imp 2210 8
imp 2205 2211
imp 2212 8
imp 2100 1606
imp 2214 8
imp 2215 8
imp 2034 2216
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
imp 2227 8
all 2228
imp 2229 8
imp 2230 8
all 2231
imp 2232 8
imp 2024 2233
imp 2234 2149
imp 2235 8
imp 2236 562
imp 2237 8
imp 2238 8
imp 65 2239
imp 2240 8
imp 2241 8
all 2242
imp 2243 8
imp 2244 8
all 2245
imp 2246 8
imp 2020 2247
all 2248
imp 2249 8
imp 2016 2250
imp 2251 8
imp 2252 8
imp 21 2253
imp 2254 8
imp 2255 8
all 2256
imp 2257 8
imp 2258 8
all 2259
imp 2260 8
imp 2261 562
imp 2262 8
imp 2263 8
imp 65 2264
imp 2265 8
imp 2266 8
all 2267
imp 2268 8
imp 2269 8
all 2270
imp 2271 8
imp 2000 2272
all 2273
imp 2274 8
imp 2213 2275
imp 2276 8
imp 2277 8
imp 21 2278
imp 2279 8
imp 2280 8
all 2281
imp 2282 8
imp 2283 8
all 2284
imp 2285 8
* 188 22
* 2287 12
+ 2 2288
= 4 2289
imp 2286 2290
imp 2201 2291
imp 1980 2292
imp 1930 2293
all 2294
all 2295
all 2296
all 2297
all 2298
all 2299
all 2300
all 2301
all 2302
all 2303
= 1694 188
imp 2305 8
all 2306
imp 2307 8
* 188 92
s 2309
= 50 2310
imp 2311 8
all 2312
imp 2313 8
* 2 2310
+ 2315 12
= 127 2316
imp 2317 8
all 2318
imp 2319 8
imp 2320 8
imp 2314 2321
imp 2322 8
imp 2323 1822
imp 2324 8
imp 2325 8
all 2326
imp 2327 8
imp 2328 8
all 2329
imp 2330 8
imp 2331 562
imp 2332 8
imp 2333 8
imp 65 2334
imp 2335 8
imp 2336 8
all 2337
imp 2338 8
imp 2339 8
all 2340
imp 2341 8
imp 1287 2342
all 2343
imp 2344 8
imp 1283 2345
imp 2346 8
imp 2347 8
imp 21 2348
imp 2349 8
imp 2350 8
all 2351
imp 2352 8
imp 2353 8
all 2354
imp 2355 8
* 188 97
s 2357
= 50 2358
imp 2359 8
all 2360
imp 2361 8
* 2 2358
+ 2363 12
= 379 2364
imp 2365 8
all 2366
imp 2367 8
imp 2368 8
imp 2362 2369
imp 2370 8
imp 2371 1822
imp 2372 8
imp 2373 8
all 2374
imp 2375 8
imp 2376 8
all 2377
imp 2378 8
imp 2379 562
imp 2380 8
imp 2381 8
imp 65 2382
imp 2383 8
imp 2384 8
all 2385
imp 2386 8
imp 2387 8
all 2388
imp 2389 8
imp 1287 2390
all 2391
imp 2392 8
imp 1867 2393
imp 2394 8
imp 2395 8
imp 21 2396
imp 2397 8
imp 2398 8
all 2399
imp 2400 8
imp 2401 8
all 2402
imp 2403 8
+ 2 22
= 4 2405
imp 1916 2406
imp 2407 1922
imp 2408 8
imp 2404 2409
imp 2356 2410
imp 2308 2411
all 2412
all 2413
all 2414
+ 854 2
s 67
* 2417 4
s 2418
= 2416 2419
imp 2420 8
all 2421
imp 2422 8
* 2 2419
+ 2424 293
= 12 2425
imp 2426 8
all 2427
imp 2428 8
imp 2429 8
imp 2423 2430
imp 2431 8
= 43 344
imp 2433 8
all 2434
imp 2435 8
= 874 1107
imp 2437 8
all 2438
imp 2439 8
= 879 1736
imp 2440 2441
+ 1107 2
= 2443 293
imp 2444 8
all 2445
imp 2446 8
imp 2447 125
imp 2448 8
imp 2442 2449
imp 2450 8
* 854 99
s 2452
= 24 2453
imp 2454 8
all 2455
imp 2456 8
* 2 2453
+ 2458 22
= 219 2459
imp 2460 8
all 2461
imp 2462 8
imp 2463 8
imp 2457 2464
imp 2465 8
s 1107
+ 2467 2
= 2468 293
imp 2469 8
all 2470
imp 2471 8
imp 2472 911
= 913 119
s 2107
= 50 2475
imp 2476 8
all 2477
imp 2478 8
imp 2479 184
all 2480
all 2481
s 129
s 2483
* 2484 4
s 2485
= 189 2486
imp 2487 8
all 2488
imp 2489 8
* 2 2486
+ 2491 44
= 12 2492
imp 2493 8
all 2494
imp 2495 8
imp 2496 8
imp 2490 2497
imp 2498 8
imp 2499 8
imp 2482 2500
imp 2501 8
imp 2502 8
imp 144 2503
imp 2504 8
imp 2505 8
all 2506
imp 2507 8
imp 2508 8
all 2509
imp 2510 8
imp 2511 991
imp 2512 8
imp 2513 8
imp 2474 2514
imp 2515 8
imp 2516 8
all 2517
imp 2518 8
imp 2519 8
all 2520
imp 2521 8
imp 2522 8
all 2523
imp 2524 8
imp 2525 8
all 2526
imp 2527 8
imp 2440 2528
imp 2529 8
imp 2473 2530
imp 2531 8
* 4 106
s 2533
+ 2534 2
= 2535 170
imp 2536 8
all 2537
imp 2538 8
+ 175 2533
= 25 2540
imp 2541 8
all 2542
imp 2543 8
imp 2544 8
imp 2539 2545
imp 2546 8
imp 164 2547
imp 259 2548
all 2549
all 2550
imp 2551 280
imp 2552 8
imp 2553 8
imp 144 2554
imp 2555 8
imp 2556 8
all 2557
imp 2558 8
imp 2559 8
all 2560
imp 2561 8
imp 2562 1046
imp 2563 8
imp 2564 8
imp 2532 2565
imp 2566 8
imp 2567 8
imp 2466 2568
imp 2569 8
imp 2570 8
imp 2451 2571
imp 2572 8
imp 2573 8
all 2574
imp 2575 8
imp 2576 8
all 2577
imp 2578 8
imp 2579 8
all 2580
imp 2581 8
imp 2582 8
all 2583
imp 2584 8
imp 2585 562
imp 2586 8
imp 2587 8
imp 65 2588
imp 2589 8
imp 2590 8
all 2591
imp 2592 8
imp 2593 8
all 2594
imp 2595 8
imp 2436 2596
all 2597
imp 2598 8
imp 2432 2599
imp 2600 8
imp 2601 8
imp 21 2602
imp 2603 8
imp 2604 8
all 2605
imp 2606 8
imp 2607 8
all 2608
imp 2609 8
+ 264 2
= 2611 2419
imp 2612 8
all 2613
imp 2614 8
+ 2424 263
= 12 2616
imp 2617 8
all 2618
imp 2619 8
imp 2620 8
imp 2615 2621
imp 2622 8
* 854 1728
s 2624
= 24 2625
imp 2626 8
all 2627
imp 2628 8
* 2 2625
+ 2630 22
= 106 2631
imp 2632 8
all 2633
imp 2634 8
imp 2635 8
imp 2629 2636
imp 2637 8
imp 2638 2568
imp 2639 8
imp 2640 8
imp 2451 2641
imp 2642 8
imp 2643 8
all 2644
imp 2645 8
imp 2646 8
all 2647
imp 2648 8
imp 2649 8
all 2650
imp 2651 8
imp 2652 8
all 2653
imp 2654 8
imp 2655 562
imp 2656 8
imp 2657 8
imp 65 2658
imp 2659 8
imp 2660 8
all 2661
imp 2662 8
imp 2663 8
all 2664
imp 2665 8
imp 2436 2666
all 2667
imp 2668 8
imp 2623 2669
imp 2670 8
imp 2671 8
imp 21 2672
imp 2673 8
imp 2674 8
all 2675
imp 2676 8
imp 2677 8
all 2678
imp 2679 8
= 189 2419
imp 2681 8
all 2682
imp 2683 8
+ 2424 44
= 12 2685
imp 2686 8
all 2687
imp 2688 8
imp 2689 8
imp 2684 2690
imp 2691 8
* 4 228
s 2693
+ 2694 2
= 2695 170
imp 2696 8
all 2697
imp 2698 8
+ 175 2693
= 25 2700
imp 2701 8
all 2702
imp 2703 8
imp 2704 8
imp 2699 2705
imp 2706 8
imp 164 2707
imp 259 2708
all 2709
all 2710
imp 2711 280
imp 2712 8
imp 2713 8
imp 144 2714
imp 2715 8
imp 2716 8
all 2717
imp 2718 8
imp 2719 8
all 2720
imp 2721 8
imp 2722 1046
imp 2723 8
imp 2724 8
imp 2532 2725
imp 2726 8
imp 2727 8
imp 2466 2728
imp 2729 8
imp 2730 8
imp 2451 2731
imp 2732 8
imp 2733 8
all 2734
imp 2735 8
imp 2736 8
all 2737
imp 2738 8
imp 2739 8
all 2740
imp 2741 8
imp 2742 8
all 2743
imp 2744 8
imp 2745 562
imp 2746 8
imp 2747 8
imp 65 2748
imp 2749 8
imp 2750 8
all 2751
imp 2752 8
imp 2753 8
all 2754
imp 2755 8
imp 2436 2756
all 2757
imp 2758 8
imp 2692 2759
imp 2760 8
imp 2761 8
imp 21 2762
imp 2763 8
imp 2764 8
all 2765
imp 2766 8
imp 2767 8
all 2768
imp 2769 8
= 227 2419
imp 2771 8
all 2772
imp 2773 8
+ 2424 25
= 12 2775
imp 2776 8
all 2777
imp 2778 8
imp 2779 8
imp 2774 2780
imp 2781 8
imp 2638 2728
imp 2783 8
imp 2784 8
imp 2451 2785
imp 2786 8
imp 2787 8
all 2788
imp 2789 8
imp 2790 8
all 2791
imp 2792 8
imp 2793 8
all 2794
imp 2795 8
imp 2796 8
all 2797
imp 2798 8
imp 2799 562
imp 2800 8
imp 2801 8
imp 65 2802
imp 2803 8
imp 2804 8
all 2805
imp 2806 8
imp 2807 8
all 2808
imp 2809 8
imp 2436 2810
all 2811
imp 2812 8
imp 2782 2813
imp 2814 8
imp 2815 8
imp 21 2816
imp 2817 8
imp 2818 8
all 2819
imp 2820 8
imp 2821 8
all 2822
imp 2823 8
* 4 66
s 2825
+ 2826 2
= 2827 170
imp 2828 8
all 2829
imp 2830 8
+ 175 2825
= 25 2832
imp 2833 8
all 2834
imp 2835 8
imp 2836 8
imp 2831 2837
imp 2838 8
imp 164 2839
imp 441 2840
all 2841
all 2842
imp 82 8
imp 2843 2844
imp 2845 8
imp 2846 8
imp 144 2847
imp 2848 8
imp 2849 8
all 2850
imp 2851 8
imp 2852 8
all 2853
imp 2854 8
+ 12 22
+ 4 25
* 854 263
* 2858 2
+ 2857 2859
= 2856 2860
imp 2855 2861
imp 2824 2862
imp 2770 2863
imp 2680 2864
imp 2610 2865
all 2866
all 2867
all 2868
all 2869
all 2870
all 2871
imp 2415 2872
all 2873
all 2874
all 2875
all 2876
all 2877
all 2878
imp 2304 2879
imp 1693 2880
imp 1268 2881
imp 853 2882
imp 621 2883"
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
= 17 39
+ 1 329
= 5 1982
imp 1981 1983
imp 1981 77
imp 1985 1747
imp 1986 77
imp 1984 1987
imp 1988 77
imp 1980 1989
imp 1920 1990
imp 1765 1991
all 1992
all 1993
all 1994
= 116 132
imp 1996 77
all 1997
imp 1998 77
* 5 1760
s 2000
+ 2001 1
= 2002 236
imp 2003 77
all 2004
imp 2005 77
+ 241 2000
= 93 2007
imp 2008 77
all 2009
imp 2010 77
imp 2011 77
imp 2006 2012
imp 2013 77
imp 230 2014
imp 1999 2015
all 2016
all 2017
* 809 5
s 2019
= 255 2020
imp 2021 77
all 2022
imp 2023 77
* 1 2020
+ 2025 110
= 17 2026
imp 2027 77
all 2028
imp 2029 77
imp 2030 77
imp 2024 2031
imp 2032 77
imp 2033 77
imp 2018 2034
imp 2035 77
imp 2036 77
imp 210 2037
imp 2038 77
imp 2039 77
all 2040
imp 2041 77
imp 2042 77
all 2043
imp 2044 77
s 809
* 2046 5
s 2047
= 293 2048
imp 2049 77
all 2050
imp 2051 77
* 1 2048
+ 2053 93
= 17 2054
imp 2055 77
all 2056
imp 2057 77
imp 2058 77
imp 2052 2059
imp 2060 77
= 7 1761
imp 2062 77
all 2063
imp 2064 77
s 550
* 2066 5
s 2067
= 92 2068
imp 2069 77
all 2070
imp 2071 77
* 1 2068
+ 2073 90
= 17 2074
imp 2075 77
all 2076
imp 2077 77
imp 2078 77
imp 2072 2079
imp 2080 77
= 7 445
imp 2082 77
all 2083
imp 2084 77
= 689 1801
imp 2086 77
all 2087
imp 2088 77
= 395 1387
imp 2090 77
all 2091
imp 2092 77
= 698 185
imp 2093 2094
imp 1609 180
imp 2096 77
imp 2095 2097
imp 2098 77
s 1387
+ 2100 1
= 2101 154
imp 2102 77
all 2103
imp 2104 77
imp 2105 191
s 1394
= 400 2107
s 1396
= 116 2109
imp 2110 77
all 2111
imp 2112 77
imp 2113 250
all 2114
all 2115
s 1405
* 2117 5
s 2118
= 255 2119
imp 2120 77
all 2121
imp 2122 77
* 1 2119
+ 2124 110
= 17 2125
imp 2126 77
all 2127
imp 2128 77
imp 2129 77
imp 2123 2130
imp 2131 77
imp 2132 77
imp 2116 2133
imp 2134 77
imp 2135 77
imp 210 2136
imp 2137 77
imp 2138 77
all 2139
imp 2140 77
imp 2141 77
all 2142
imp 2143 77
imp 2144 717
imp 2145 77
imp 2146 77
imp 2108 2147
imp 2148 77
imp 2149 77
all 2150
imp 2151 77
imp 2152 77
all 2153
imp 2154 77
imp 2155 77
all 2156
imp 2157 77
imp 2158 77
all 2159
imp 2160 77
imp 2093 2161
imp 2162 77
imp 2106 2163
imp 2164 77
* 809 1394
s 2166
= 7 2167
imp 2168 77
all 2169
imp 2170 77
v n25
* 1 2167
+ 2173 5
= 2172 2174
imp 2175 77
all 2176
imp 2177 77
imp 2178 77
imp 2171 2179
imp 2180 77
imp 2181 571
imp 2182 77
imp 2183 77
imp 1646 2184
imp 2185 77
imp 2186 77
imp 772 2187
imp 2188 77
imp 2189 77
imp 2165 2190
imp 2191 77
imp 2192 77
imp 2099 2193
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
imp 2204 77
all 2205
imp 2206 77
imp 2207 77
all 2208
imp 2209 77
imp 2089 2210
imp 2089 77
imp 2212 603
imp 2213 77
imp 2211 2214
imp 2215 77
imp 2216 626
imp 2217 77
imp 2218 77
imp 131 2219
imp 2220 77
imp 2221 77
all 2222
imp 2223 77
imp 2224 77
all 2225
imp 2226 77
imp 2085 2227
all 2228
imp 2229 77
imp 2081 2230
imp 2231 77
imp 2232 77
imp 89 2233
imp 2234 77
imp 2235 77
all 2236
imp 2237 77
imp 2238 77
all 2239
imp 2240 77
imp 2241 626
imp 2242 77
imp 2243 77
imp 131 2244
imp 2245 77
imp 2246 77
all 2247
imp 2248 77
imp 2249 77
all 2250
imp 2251 77
imp 2065 2252
all 2253
imp 2254 77
imp 2061 2255
imp 2256 77
imp 2257 77
imp 89 2258
imp 2259 77
imp 2260 77
all 2261
imp 2262 77
imp 2263 77
all 2264
imp 2265 77
= 92 2048
imp 2267 77
all 2268
imp 2269 77
+ 2053 90
= 17 2271
imp 2272 77
all 2273
imp 2274 77
imp 2275 77
imp 2270 2276
imp 2277 77
imp 2165 1670
imp 2279 77
imp 2280 77
imp 2099 2281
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
imp 2292 77
all 2293
imp 2294 77
imp 2295 77
all 2296
imp 2297 77
imp 2089 2298
imp 2299 2214
imp 2300 77
imp 2301 626
imp 2302 77
imp 2303 77
imp 131 2304
imp 2305 77
imp 2306 77
all 2307
imp 2308 77
imp 2309 77
all 2310
imp 2311 77
imp 2085 2312
all 2313
imp 2314 77
imp 2081 2315
imp 2316 77
imp 2317 77
imp 89 2318
imp 2319 77
imp 2320 77
all 2321
imp 2322 77
imp 2323 77
all 2324
imp 2325 77
imp 2326 626
imp 2327 77
imp 2328 77
imp 131 2329
imp 2330 77
imp 2331 77
all 2332
imp 2333 77
imp 2334 77
all 2335
imp 2336 77
imp 2065 2337
all 2338
imp 2339 77
imp 2278 2340
imp 2341 77
imp 2342 77
imp 89 2343
imp 2344 77
imp 2345 77
all 2346
imp 2347 77
imp 2348 77
all 2349
imp 2350 77
* 254 90
* 2352 17
+ 1 2353
= 5 2354
imp 2351 2355
imp 2266 2356
imp 2045 2357
imp 1995 2358
all 2359
all 2360
all 2361
all 2362
all 2363
all 2364
all 2365
all 2366
all 2367
all 2368
imp 2369 2369
s 409
* 2371 5
s 2372
= 92 2373
imp 2374 77
all 2375
imp 2376 77
* 1 2373
+ 2378 90
= 17 2379
imp 2380 77
all 2381
imp 2382 77
imp 2383 77
imp 2377 2384
imp 2385 77
= 7 1262
imp 2387 77
all 2388
imp 2389 77
s 1801
* 2391 5
s 2392
= 92 2393
imp 2394 77
all 2395
imp 2396 77
* 1 2393
+ 2398 90
= 17 2399
imp 2400 77
all 2401
imp 2402 77
imp 2403 77
imp 2397 2404
imp 2405 77
= 7 1171
imp 2407 77
all 2408
imp 2409 77
= 157 294
imp 2411 77
all 2412
imp 2413 77
= 164 2107
imp 2415 77
all 2416
imp 2417 77
s 195
= 171 2419
imp 2418 2420
+ 2107 1
= 2422 163
imp 2423 77
all 2424
imp 2425 77
imp 2426 180
imp 2427 77
imp 2421 2428
imp 2429 77
s 2107
+ 2431 1
= 2432 163
imp 2433 77
all 2434
imp 2435 77
imp 2436 191
= 194 1405
v n32
s 2439
= 116 2440
imp 2441 77
all 2442
imp 2443 77
imp 2444 250
all 2445
all 2446
v n30
s 2448
s 2449
* 2450 5
s 2451
= 255 2452
imp 2453 77
all 2454
imp 2455 77
* 1 2452
+ 2457 110
= 17 2458
imp 2459 77
all 2460
imp 2461 77
imp 2462 77
imp 2456 2463
imp 2464 77
imp 2465 77
imp 2447 2466
imp 2467 77
imp 2468 77
imp 210 2469
imp 2470 77
imp 2471 77
all 2472
imp 2473 77
imp 2474 77
all 2475
imp 2476 77
imp 2477 367
imp 2478 77
imp 2479 77
imp 2438 2480
imp 2481 77
imp 2482 77
all 2483
imp 2484 77
imp 2485 77
all 2486
imp 2487 77
imp 2488 77
all 2489
imp 2490 77
imp 2491 77
all 2492
imp 2493 77
imp 2418 2494
imp 2495 77
imp 2437 2496
imp 2497 77
* 5 256
s 2499
+ 2500 1
= 2501 236
imp 2502 77
all 2503
imp 2504 77
+ 241 2499
= 93 2506
imp 2507 77
all 2508
imp 2509 77
imp 2510 77
imp 2505 2511
imp 2512 77
imp 230 2513
imp 506 2514
all 2515
all 2516
imp 2517 538
imp 2518 77
imp 2519 77
imp 210 2520
imp 2521 77
imp 2522 77
all 2523
imp 2524 77
imp 2525 77
all 2526
imp 2527 77
* 550 1404
s 2529
= 7 2530
imp 2531 77
all 2532
imp 2533 77
* 1 2530
+ 2535 5
= 211 2536
imp 2537 77
all 2538
imp 2539 77
imp 2540 77
imp 2534 2541
imp 2542 77
imp 2543 571
imp 2544 77
imp 2545 77
imp 2528 2546
imp 2547 77
imp 2548 77
imp 502 2549
imp 2550 77
imp 2551 77
imp 2498 2552
imp 2553 77
imp 2554 77
imp 2430 2555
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
imp 2566 77
all 2567
imp 2568 77
imp 2569 77
all 2570
imp 2571 77
imp 2414 2572
imp 2414 77
imp 2574 603
imp 2575 77
imp 2573 2576
imp 2577 77
imp 2578 626
imp 2579 77
imp 2580 77
imp 131 2581
imp 2582 77
imp 2583 77
all 2584
imp 2585 77
imp 2586 77
all 2587
imp 2588 77
imp 2410 2589
all 2590
imp 2591 77
imp 2406 2592
imp 2593 77
imp 2594 77
imp 89 2595
imp 2596 77
imp 2597 77
all 2598
imp 2599 77
imp 2600 77
all 2601
imp 2602 77
imp 2603 626
imp 2604 77
imp 2605 77
imp 131 2606
imp 2607 77
imp 2608 77
all 2609
imp 2610 77
imp 2611 77
all 2612
imp 2613 77
imp 2390 2614
all 2615
imp 2616 77
imp 2386 2617
imp 2618 77
imp 2619 77
imp 89 2620
imp 2621 77
imp 2622 77
all 2623
imp 2624 77
imp 2625 77
all 2626
imp 2627 77
imp 2628 77
all 2629
s 1171
* 2631 5
s 2632
= 92 2633
imp 2634 77
all 2635
imp 2636 77
* 1 2633
+ 2638 90
= 17 2639
imp 2640 77
all 2641
imp 2642 77
imp 2643 77
imp 2637 2644
imp 2645 77
s 1793
= 7 2647
imp 2648 77
all 2649
imp 2650 77
= 157 185
imp 2652 77
all 2653
imp 2654 77
s 2172
= 164 2656
imp 2657 77
all 2658
imp 2659 77
= 171 2107
imp 2660 2661
+ 2656 1
= 2663 163
imp 2664 77
all 2665
imp 2666 77
imp 2667 180
imp 2668 77
imp 2662 2669
imp 2670 77
s 2656
+ 2672 1
= 2673 163
imp 2674 77
all 2675
imp 2676 77
imp 2677 191
s 211
= 194 2679
v n33
s 2681
= 116 2682
imp 2683 77
all 2684
imp 2685 77
imp 2686 250
all 2687
all 2688
v n31
s 2690
s 2691
* 2692 5
s 2693
= 255 2694
imp 2695 77
all 2696
imp 2697 77
* 1 2694
+ 2699 110
= 17 2700
imp 2701 77
all 2702
imp 2703 77
imp 2704 77
imp 2698 2705
imp 2706 77
imp 2707 77
imp 2689 2708
imp 2709 77
imp 2710 77
imp 210 2711
imp 2712 77
imp 2713 77
all 2714
imp 2715 77
imp 2716 77
all 2717
imp 2718 77
imp 2719 367
imp 2720 77
imp 2721 77
imp 2680 2722
imp 2723 77
imp 2724 77
all 2725
imp 2726 77
imp 2727 77
all 2728
imp 2729 77
imp 2730 77
all 2731
imp 2732 77
imp 2733 77
all 2734
imp 2735 77
imp 2660 2736
imp 2737 77
imp 2678 2738
imp 2739 77
* 5 1404
s 2741
+ 2742 1
= 2743 236
imp 2744 77
all 2745
imp 2746 77
+ 241 2741
= 93 2748
imp 2749 77
all 2750
imp 2751 77
imp 2752 77
imp 2747 2753
imp 2754 77
imp 230 2755
imp 506 2756
all 2757
all 2758
imp 2759 538
imp 2760 77
imp 2761 77
imp 210 2762
imp 2763 77
imp 2764 77
all 2765
imp 2766 77
imp 2767 77
all 2768
imp 2769 77
* 550 211
s 2771
= 7 2772
imp 2773 77
all 2774
imp 2775 77
* 1 2772
+ 2777 5
= 1396 2778
imp 2779 77
all 2780
imp 2781 77
imp 2782 77
imp 2776 2783
imp 2784 77
imp 2785 571
imp 2786 77
imp 2787 77
imp 2770 2788
imp 2789 77
imp 2790 77
imp 502 2791
imp 2792 77
imp 2793 77
imp 2740 2794
imp 2795 77
imp 2796 77
imp 2671 2797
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
imp 2808 77
all 2809
imp 2810 77
imp 2811 77
all 2812
imp 2813 77
imp 2655 2814
imp 2655 77
imp 2816 603
imp 2817 77
imp 2815 2818
imp 2819 77
imp 2820 626
imp 2821 77
imp 2822 77
imp 131 2823
imp 2824 77
imp 2825 77
all 2826
imp 2827 77
imp 2828 77
all 2829
imp 2830 77
imp 2651 2831
all 2832
imp 2833 77
imp 2646 2834
imp 2835 77
imp 2836 77
imp 89 2837
imp 2838 77
imp 2839 77
all 2840
imp 2841 77
imp 2842 77
all 2843
imp 2844 77
imp 2845 626
imp 2846 77
imp 2847 77
imp 131 2848
imp 2849 77
imp 2850 77
all 2851
imp 2852 77
imp 2853 77
all 2854
imp 2855 77
imp 114 2856
all 2857
imp 2858 77
imp 109 2859
imp 2860 77
imp 2861 77
imp 89 2862
imp 2863 77
imp 2864 77
all 2865
imp 2866 77
imp 2867 77
all 2868
imp 2869 77
imp 2870 77
all 2871
imp 2872 77
= 157 1387
imp 2874 77
all 2875
imp 2876 77
= 164 257
imp 2878 77
all 2879
imp 2880 77
= 171 2656
imp 2881 2882
+ 257 1
= 2884 163
imp 2885 77
all 2886
imp 2887 77
imp 2888 180
imp 2889 77
imp 2883 2890
imp 2891 77
s 257
+ 2893 1
= 2894 163
imp 2895 77
all 2896
imp 2897 77
imp 2898 191
= 194 2109
v n34
s 2901
= 116 2902
imp 2903 77
all 2904
imp 2905 77
imp 2906 250
all 2907
all 2908
s 2440
* 2910 5
s 2911
= 255 2912
imp 2913 77
all 2914
imp 2915 77
* 1 2912
+ 2917 110
= 17 2918
imp 2919 77
all 2920
imp 2921 77
imp 2922 77
imp 2916 2923
imp 2924 77
imp 2925 77
imp 2909 2926
imp 2927 77
imp 2928 77
imp 210 2929
imp 2930 77
imp 2931 77
all 2932
imp 2933 77
imp 2934 77
all 2935
imp 2936 77
imp 2937 367
imp 2938 77
imp 2939 77
imp 2900 2940
imp 2941 77
imp 2942 77
all 2943
imp 2944 77
imp 2945 77
all 2946
imp 2947 77
imp 2948 77
all 2949
imp 2950 77
imp 2951 77
all 2952
imp 2953 77
imp 2881 2954
imp 2955 77
imp 2899 2956
imp 2957 77
* 5 211
s 2959
+ 2960 1
= 2961 236
imp 2962 77
all 2963
imp 2964 77
+ 241 2959
= 93 2966
imp 2967 77
all 2968
imp 2969 77
imp 2970 77
imp 2965 2971
imp 2972 77
imp 230 2973
imp 506 2974
all 2975
all 2976
imp 2977 538
imp 2978 77
imp 2979 77
imp 210 2980
imp 2981 77
imp 2982 77
all 2983
imp 2984 77
imp 2985 77
all 2986
imp 2987 77
* 550 1396
s 2989
= 7 2990
imp 2991 77
all 2992
imp 2993 77
* 1 2990
+ 2995 5
= 2448 2996
imp 2997 77
all 2998
imp 2999 77
imp 3000 77
imp 2994 3001
imp 3002 77
imp 3003 571
imp 3004 77
imp 3005 77
imp 2988 3006
imp 3007 77
imp 3008 77
imp 502 3009
imp 3010 77
imp 3011 77
imp 2958 3012
imp 3013 77
imp 3014 77
imp 2892 3015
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
imp 3026 77
all 3027
imp 3028 77
imp 3029 77
all 3030
imp 3031 77
imp 2877 3032
imp 2877 77
imp 3034 603
imp 3035 77
imp 3033 3036
imp 3037 77
imp 3038 626
imp 3039 77
imp 3040 77
imp 131 3041
imp 3042 77
imp 3043 77
all 3044
imp 3045 77
imp 3046 77
all 3047
imp 3048 77
imp 153 3049
all 3050
imp 3051 77
imp 148 3052
imp 3053 77
imp 3054 77
imp 89 3055
imp 3056 77
imp 3057 77
all 3058
imp 3059 77
imp 3060 77
all 3061
imp 3062 77
imp 3063 626
imp 3064 77
imp 3065 77
imp 131 3066
imp 3067 77
imp 3068 77
all 3069
imp 3070 77
imp 3071 77
all 3072
imp 3073 77
imp 114 3074
all 3075
imp 3076 77
imp 109 3077
imp 3078 77
imp 3079 77
imp 89 3080
imp 3081 77
imp 3082 77
all 3083
imp 3084 77
imp 3085 77
all 3086
imp 3087 77
imp 3088 77
all 3089
imp 3090 77
all 3091
s 557
= 157 3093
imp 3094 77
all 3095
imp 3096 77
= 164 1405
imp 3098 77
all 3099
imp 3100 77
= 171 257
imp 3101 3102
+ 1405 1
= 3104 163
imp 3105 77
all 3106
imp 3107 77
imp 3108 180
imp 3109 77
imp 3103 3110
imp 3111 77
+ 2117 1
= 3113 163
imp 3114 77
all 3115
imp 3116 77
imp 3117 191
= 194 2449
v n35
s 3120
= 116 3121
imp 3122 77
all 3123
imp 3124 77
imp 3125 250
all 3126
all 3127
s 2682
* 3129 5
s 3130
= 255 3131
imp 3132 77
all 3133
imp 3134 77
* 1 3131
+ 3136 110
= 17 3137
imp 3138 77
all 3139
imp 3140 77
imp 3141 77
imp 3135 3142
imp 3143 77
imp 3144 77
imp 3128 3145
imp 3146 77
imp 3147 77
imp 210 3148
imp 3149 77
imp 3150 77
all 3151
imp 3152 77
imp 3153 77
all 3154
imp 3155 77
imp 3156 367
imp 3157 77
imp 3158 77
imp 3119 3159
imp 3160 77
imp 3161 77
all 3162
imp 3163 77
imp 3164 77
all 3165
imp 3166 77
imp 3167 77
all 3168
imp 3169 77
imp 3170 77
all 3171
imp 3172 77
imp 3101 3173
imp 3174 77
imp 3118 3175
imp 3176 77
* 550 2448
s 3178
= 7 3179
imp 3180 77
all 3181
imp 3182 77
* 1 3179
+ 3184 5
= 2690 3185
imp 3186 77
all 3187
imp 3188 77
imp 3189 77
imp 3183 3190
imp 3191 77
imp 3192 571
imp 3193 77
imp 3194 77
imp 549 3195
imp 3196 77
imp 3197 77
imp 502 3198
imp 3199 77
imp 3200 77
imp 3177 3201
imp 3202 77
imp 3203 77
imp 3112 3204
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
imp 3215 77
all 3216
imp 3217 77
imp 3218 77
all 3219
imp 3220 77
imp 3097 3221
imp 3097 77
imp 3223 603
imp 3224 77
imp 3222 3225
imp 3226 77
imp 3227 626
imp 3228 77
imp 3229 77
imp 131 3230
imp 3231 77
imp 3232 77
all 3233
imp 3234 77
imp 3235 77
all 3236
imp 3237 77
imp 153 3238
all 3239
imp 3240 77
imp 148 3241
imp 3242 77
imp 3243 77
imp 89 3244
imp 3245 77
imp 3246 77
all 3247
imp 3248 77
imp 3249 77
all 3250
imp 3251 77
imp 3252 626
imp 3253 77
imp 3254 77
imp 131 3255
imp 3256 77
imp 3257 77
all 3258
imp 3259 77
imp 3260 77
all 3261
imp 3262 77
imp 114 3263
all 3264
imp 3265 77
imp 109 3266
imp 3267 77
imp 3268 77
imp 89 3269
imp 3270 77
imp 3271 77
all 3272
imp 3273 77
imp 3274 77
all 3275
imp 3276 77
imp 3277 77
all 3278
imp 3279 77
all 3280
all 3281
* 550 2690
s 3283
= 7 3284
imp 3285 77
all 3286
imp 3287 77
* 1 3284
+ 3289 5
= 2439 3290
imp 3291 77
all 3292
imp 3293 77
imp 3294 77
imp 3288 3295
imp 3296 77
imp 3297 571
imp 3298 77
imp 3299 77
imp 549 3300
imp 3301 77
imp 3302 77
imp 502 3303
imp 3304 77
imp 3305 77
imp 388 3306
imp 3307 77
imp 3308 77
imp 184 3309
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
imp 3320 77
all 3321
imp 3322 77
imp 3323 77
all 3324
imp 3325 77
imp 162 3326
imp 3327 605
imp 3328 77
imp 3329 626
imp 3330 77
imp 3331 77
imp 131 3332
imp 3333 77
imp 3334 77
all 3335
imp 3336 77
imp 3337 77
all 3338
imp 3339 77
imp 153 3340
all 3341
imp 3342 77
imp 148 3343
imp 3344 77
imp 3345 77
imp 89 3346
imp 3347 77
imp 3348 77
all 3349
imp 3350 77
imp 3351 77
all 3352
imp 3353 77
imp 3354 626
imp 3355 77
imp 3356 77
imp 131 3357
imp 3358 77
imp 3359 77
all 3360
imp 3361 77
imp 3362 77
all 3363
imp 3364 77
imp 114 3365
all 3366
imp 3367 77
imp 109 3368
imp 3369 77
imp 3370 77
imp 89 3371
imp 3372 77
imp 3373 77
all 3374
imp 3375 77
imp 3376 77
all 3377
imp 3378 77
imp 3379 77
all 3380
imp 3381 77
all 3382
all 3383
all 3384
= 2681 559
imp 3386 77
all 3387
imp 3388 77
imp 3389 77
imp 556 3390
imp 3391 77
imp 3392 571
imp 3393 77
imp 3394 77
imp 549 3395
imp 3396 77
imp 3397 77
imp 502 3398
imp 3399 77
imp 3400 77
imp 388 3401
imp 3402 77
imp 3403 77
imp 184 3404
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
imp 3415 77
all 3416
imp 3417 77
imp 3418 77
all 3419
imp 3420 77
imp 162 3421
imp 3422 605
imp 3423 77
imp 3424 626
imp 3425 77
imp 3426 77
imp 131 3427
imp 3428 77
imp 3429 77
all 3430
imp 3431 77
imp 3432 77
all 3433
imp 3434 77
imp 153 3435
all 3436
imp 3437 77
imp 148 3438
imp 3439 77
imp 3440 77
imp 89 3441
imp 3442 77
imp 3443 77
all 3444
imp 3445 77
imp 3446 77
all 3447
imp 3448 77
imp 3449 626
imp 3450 77
imp 3451 77
imp 131 3452
imp 3453 77
imp 3454 77
all 3455
imp 3456 77
imp 3457 77
all 3458
imp 3459 77
imp 114 3460
all 3461
imp 3462 77
imp 109 3463
imp 3464 77
imp 3465 77
imp 89 3466
imp 3467 77
imp 3468 77
all 3469
imp 3470 77
imp 3471 77
all 3472
imp 3473 77
imp 3474 77
all 3475
imp 3476 77
all 3477
all 3478
all 3479
all 3480
hyp
mp 685 3482 3482
spec 684 149 3483
spec 3481 132 3484
spec 3385 920 3485
spec 3282 110 3486
spec 3092 920 3487
spec 2873 920 3488
+ 90 93
+ 17 110
* 809 358
* 3492 5
+ 3491 3493
= 3490 3494
s 1262
* 3496 5
s 3497
= 92 3498
imp 3499 77
all 3500
imp 3501 77
* 1 3498
+ 3503 90
= 17 3504
imp 3505 77
all 3506
imp 3507 77
imp 3508 77
imp 3502 3509
imp 3510 77
= 7 550
imp 3512 77
all 3513
imp 3514 77
* 550 256
s 3516
= 7 3517
imp 3518 77
all 3519
imp 3520 77
* 1 3517
+ 3522 5
= 1404 3523
imp 3524 77
all 3525
imp 3526 77
imp 3527 77
imp 3521 3528
imp 3529 77
imp 3530 571
imp 3531 77
imp 3532 77
imp 2770 3533
imp 3534 77
imp 3535 77
imp 502 3536
imp 3537 77
imp 3538 77
imp 2740 3539
imp 3540 77
imp 3541 77
imp 2671 3542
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
imp 3553 77
all 3554
imp 3555 77
imp 3556 77
all 3557
imp 3558 77
imp 2655 3559
imp 3560 2818
imp 3561 77
imp 3562 626
imp 3563 77
imp 3564 77
imp 131 3565
imp 3566 77
imp 3567 77
all 3568
imp 3569 77
imp 3570 77
all 3571
imp 3572 77
imp 2651 3573
all 3574
imp 3575 77
imp 2646 3576
imp 3577 77
imp 3578 77
imp 89 3579
imp 3580 77
imp 3581 77
all 3582
imp 3583 77
imp 3584 77
all 3585
imp 3586 77
imp 3587 626
imp 3588 77
imp 3589 77
imp 131 3590
imp 3591 77
imp 3592 77
all 3593
imp 3594 77
imp 3595 77
all 3596
imp 3597 77
imp 3515 3598
all 3599
imp 3600 77
imp 3511 3601
imp 3602 77
imp 3603 77
imp 89 3604
imp 3605 77
imp 3606 77
all 3607
imp 3608 77
imp 3609 77
all 3610
imp 3611 77
imp 3612 77
all 3613
s 2647
* 3615 5
s 3616
= 92 3617
imp 3618 77
all 3619
imp 3620 77
* 1 3617
+ 3622 90
= 17 3623
imp 3624 77
all 3625
imp 3626 77
imp 3627 77
imp 3621 3628
imp 3629 77
= 7 294
imp 3631 77
all 3632
imp 3633 77
imp 2988 2546
imp 3635 77
imp 3636 77
imp 502 3637
imp 3638 77
imp 3639 77
imp 2958 3640
imp 3641 77
imp 3642 77
imp 2892 3643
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
imp 3654 77
all 3655
imp 3656 77
imp 3657 77
all 3658
imp 3659 77
imp 2877 3660
imp 3661 3036
imp 3662 77
imp 3663 626
imp 3664 77
imp 3665 77
imp 131 3666
imp 3667 77
imp 3668 77
all 3669
imp 3670 77
imp 3671 77
all 3672
imp 3673 77
imp 3634 3674
all 3675
imp 3676 77
imp 3630 3677
imp 3678 77
imp 3679 77
imp 89 3680
imp 3681 77
imp 3682 77
all 3683
imp 3684 77
imp 3685 77
all 3686
imp 3687 77
imp 3688 626
imp 3689 77
imp 3690 77
imp 131 3691
imp 3692 77
imp 3693 77
all 3694
imp 3695 77
imp 3696 77
all 3697
imp 3698 77
imp 114 3699
all 3700
imp 3701 77
imp 109 3702
imp 3703 77
imp 3704 77
imp 89 3705
imp 3706 77
imp 3707 77
all 3708
imp 3709 77
imp 3710 77
all 3711
imp 3712 77
imp 3713 77
all 3714
imp 3715 77
* 5 1396
s 3717
+ 3718 1
= 3719 236
imp 3720 77
all 3721
imp 3722 77
+ 241 3717
= 93 3724
imp 3725 77
all 3726
imp 3727 77
imp 3728 77
imp 3723 3729
imp 3730 77
imp 230 3731
imp 506 3732
all 3733
all 3734
imp 3735 538
imp 3736 77
imp 3737 77
imp 210 3738
imp 3739 77
imp 3740 77
all 3741
imp 3742 77
imp 3743 77
all 3744
imp 3745 77
imp 3746 2788
imp 3747 77
imp 3748 77
imp 502 3749
imp 3750 77
imp 3751 77
imp 3177 3752
imp 3753 77
imp 3754 77
imp 3112 3755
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
imp 3766 77
all 3767
imp 3768 77
imp 3769 77
all 3770
imp 3771 77
imp 3097 3772
imp 3773 3225
imp 3774 77
imp 3775 626
imp 3776 77
imp 3777 77
imp 131 3778
imp 3779 77
imp 3780 77
all 3781
imp 3782 77
imp 3783 77
all 3784
imp 3785 77
imp 153 3786
all 3787
imp 3788 77
imp 148 3789
imp 3790 77
imp 3791 77
imp 89 3792
imp 3793 77
imp 3794 77
all 3795
imp 3796 77
imp 3797 77
all 3798
imp 3799 77
imp 3800 626
imp 3801 77
imp 3802 77
imp 131 3803
imp 3804 77
imp 3805 77
all 3806
imp 3807 77
imp 3808 77
all 3809
imp 3810 77
imp 114 3811
all 3812
imp 3813 77
imp 109 3814
imp 3815 77
imp 3816 77
imp 89 3817
imp 3818 77
imp 3819 77
all 3820
imp 3821 77
imp 3822 77
all 3823
imp 3824 77
imp 3825 77
all 3826
imp 3827 77
all 3828
= 157 2419
imp 3830 77
all 3831
imp 3832 77
= 164 2679
imp 3834 77
all 3835
imp 3836 77
= 171 1405
imp 3837 3838
+ 2679 1
= 3840 163
imp 3841 77
all 3842
imp 3843 77
imp 3844 180
imp 3845 77
imp 3839 3846
imp 3847 77
s 2679
+ 3849 1
= 3850 163
imp 3851 77
all 3852
imp 3853 77
imp 3854 191
= 194 2691
v n36
s 3857
= 116 3858
imp 3859 77
all 3860
imp 3861 77
imp 3862 250
all 3863
all 3864
s 2902
* 3866 5
s 3867
= 255 3868
imp 3869 77
all 3870
imp 3871 77
* 1 3868
+ 3873 110
= 17 3874
imp 3875 77
all 3876
imp 3877 77
imp 3878 77
imp 3872 3879
imp 3880 77
imp 3881 77
imp 3865 3882
imp 3883 77
imp 3884 77
imp 210 3885
imp 3886 77
imp 3887 77
all 3888
imp 3889 77
imp 3890 77
all 3891
imp 3892 77
imp 3893 367
imp 3894 77
imp 3895 77
imp 3856 3896
imp 3897 77
imp 3898 77
all 3899
imp 3900 77
imp 3901 77
all 3902
imp 3903 77
imp 3904 77
all 3905
imp 3906 77
imp 3907 77
all 3908
imp 3909 77
imp 3837 3910
imp 3911 77
imp 3855 3912
imp 3913 77
imp 549 3006
imp 3915 77
imp 3916 77
imp 502 3917
imp 3918 77
imp 3919 77
imp 3914 3920
imp 3921 77
imp 3922 77
imp 3848 3923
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
imp 3934 77
all 3935
imp 3936 77
imp 3937 77
all 3938
imp 3939 77
imp 3833 3940
imp 3833 77
imp 3942 603
imp 3943 77
imp 3941 3944
imp 3945 77
imp 3946 626
imp 3947 77
imp 3948 77
imp 131 3949
imp 3950 77
imp 3951 77
all 3952
imp 3953 77
imp 3954 77
all 3955
imp 3956 77
imp 153 3957
all 3958
imp 3959 77
imp 148 3960
imp 3961 77
imp 3962 77
imp 89 3963
imp 3964 77
imp 3965 77
all 3966
imp 3967 77
imp 3968 77
all 3969
imp 3970 77
imp 3971 626
imp 3972 77
imp 3973 77
imp 131 3974
imp 3975 77
imp 3976 77
all 3977
imp 3978 77
imp 3979 77
all 3980
imp 3981 77
imp 114 3982
all 3983
imp 3984 77
imp 109 3985
imp 3986 77
imp 3987 77
imp 89 3988
imp 3989 77
imp 3990 77
all 3991
imp 3992 77
imp 3993 77
all 3994
imp 3995 77
imp 3996 77
all 3997
imp 3998 77
all 3999
all 4000
imp 388 3201
imp 4002 77
imp 4003 77
imp 184 4004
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
imp 4015 77
all 4016
imp 4017 77
imp 4018 77
all 4019
imp 4020 77
imp 162 4021
imp 4022 605
imp 4023 77
imp 4024 626
imp 4025 77
imp 4026 77
imp 131 4027
imp 4028 77
imp 4029 77
all 4030
imp 4031 77
imp 4032 77
all 4033
imp 4034 77
imp 153 4035
all 4036
imp 4037 77
imp 148 4038
imp 4039 77
imp 4040 77
imp 89 4041
imp 4042 77
imp 4043 77
all 4044
imp 4045 77
imp 4046 77
all 4047
imp 4048 77
imp 4049 626
imp 4050 77
imp 4051 77
imp 131 4052
imp 4053 77
imp 4054 77
all 4055
imp 4056 77
imp 4057 77
all 4058
imp 4059 77
imp 114 4060
all 4061
imp 4062 77
imp 109 4063
imp 4064 77
imp 4065 77
imp 89 4066
imp 4067 77
imp 4068 77
all 4069
imp 4070 77
imp 4071 77
all 4072
imp 4073 77
imp 4074 77
all 4075
imp 4076 77
all 4077
all 4078
all 4079
= 2439 559
imp 4081 77
all 4082
imp 4083 77
imp 4084 77
imp 556 4085
imp 4086 77
imp 4087 571
imp 4088 77
imp 4089 77
imp 549 4090
imp 4091 77
imp 4092 77
imp 502 4093
imp 4094 77
imp 4095 77
imp 388 4096
imp 4097 77
imp 4098 77
imp 184 4099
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
imp 4110 77
all 4111
imp 4112 77
imp 4113 77
all 4114
imp 4115 77
imp 162 4116
imp 4117 605
imp 4118 77
imp 4119 626
imp 4120 77
imp 4121 77
imp 131 4122
imp 4123 77
imp 4124 77
all 4125
imp 4126 77
imp 4127 77
all 4128
imp 4129 77
imp 153 4130
all 4131
imp 4132 77
imp 148 4133
imp 4134 77
imp 4135 77
imp 89 4136
imp 4137 77
imp 4138 77
all 4139
imp 4140 77
imp 4141 77
all 4142
imp 4143 77
imp 4144 626
imp 4145 77
imp 4146 77
imp 131 4147
imp 4148 77
imp 4149 77
all 4150
imp 4151 77
imp 4152 77
all 4153
imp 4154 77
imp 114 4155
all 4156
imp 4157 77
imp 109 4158
imp 4159 77
imp 4160 77
imp 89 4161
imp 4162 77
imp 4163 77
all 4164
imp 4165 77
imp 4166 77
all 4167
imp 4168 77
imp 4169 77
all 4170
imp 4171 77
all 4172
all 4173
all 4174
all 4175
spec 684 132 3483
spec 4176 1760 4177
spec 4080 809 4178
spec 4001 329 4179
spec 3829 809 4180
spec 3716 809 4181
+ 93 110
+ 90 329
* 1761 154
* 4185 17
+ 4184 4186
= 4183 4187
= 689 1387
imp 4189 77
all 4190
imp 4191 77
= 395 257
imp 4193 77
all 4194
imp 4195 77
= 698 2656
imp 4196 4197
= 2884 154
imp 4199 77
all 4200
imp 4201 77
imp 4202 180
imp 4203 77
imp 4198 4204
imp 4205 77
= 2894 154
imp 4207 77
all 4208
imp 4209 77
imp 4210 191
= 400 2109
imp 2937 717
imp 4213 77
imp 4214 77
imp 4212 4215
imp 4216 77
imp 4217 77
all 4218
imp 4219 77
imp 4220 77
all 4221
imp 4222 77
imp 4223 77
all 4224
imp 4225 77
imp 4226 77
all 4227
imp 4228 77
imp 4196 4229
imp 4230 77
imp 4211 4231
imp 4232 77
imp 777 2974
all 4234
all 4235
imp 4236 797
imp 4237 77
imp 4238 77
imp 210 4239
imp 4240 77
imp 4241 77
all 4242
imp 4243 77
imp 4244 77
all 4245
imp 4246 77
* 809 1396
s 4248
= 7 4249
imp 4250 77
all 4251
imp 4252 77
* 1 4249
+ 4254 5
= 2448 4255
imp 4256 77
all 4257
imp 4258 77
imp 4259 77
imp 4253 4260
imp 4261 77
imp 4262 571
imp 4263 77
imp 4264 77
imp 4247 4265
imp 4266 77
imp 4267 77
imp 772 4268
imp 4269 77
imp 4270 77
imp 4233 4271
imp 4272 77
imp 4273 77
imp 4206 4274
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
imp 4285 77
all 4286
imp 4287 77
imp 4288 77
all 4289
imp 4290 77
imp 4192 4291
imp 4192 77
imp 4293 603
imp 4294 77
imp 4292 4295
imp 4296 77
imp 4297 626
imp 4298 77
imp 4299 77
imp 131 4300
imp 4301 77
imp 4302 77
all 4303
imp 4304 77
imp 4305 77
all 4306
imp 4307 77
imp 3634 4308
all 4309
imp 4310 77
imp 3630 4311
imp 4312 77
imp 4313 77
imp 89 4314
imp 4315 77
imp 4316 77
all 4317
imp 4318 77
imp 4319 77
all 4320
imp 4321 77
imp 4322 626
imp 4323 77
imp 4324 77
imp 131 4325
imp 4326 77
imp 4327 77
all 4328
imp 4329 77
imp 4330 77
all 4331
imp 4332 77
imp 2085 4333
all 4334
imp 4335 77
imp 2081 4336
imp 4337 77
imp 4338 77
imp 89 4339
imp 4340 77
imp 4341 77
all 4342
imp 4343 77
imp 4344 77
all 4345
imp 4346 77
imp 4347 77
all 4348
s 294
* 4350 5
s 4351
= 92 4352
imp 4353 77
all 4354
imp 4355 77
* 1 4352
+ 4357 90
= 17 4358
imp 4359 77
all 4360
imp 4361 77
imp 4362 77
imp 4356 4363
imp 4364 77
= 7 185
imp 4366 77
all 4367
imp 4368 77
= 689 3093
imp 4370 77
all 4371
imp 4372 77
= 395 1405
imp 4374 77
all 4375
imp 4376 77
= 698 257
imp 4377 4378
= 3104 154
imp 4380 77
all 4381
imp 4382 77
imp 4383 180
imp 4384 77
imp 4379 4385
imp 4386 77
= 3113 154
imp 4388 77
all 4389
imp 4390 77
imp 4391 191
= 400 2449
imp 3156 717
imp 4394 77
imp 4395 77
imp 4393 4396
imp 4397 77
imp 4398 77
all 4399
imp 4400 77
imp 4401 77
all 4402
imp 4403 77
imp 4404 77
all 4405
imp 4406 77
imp 4407 77
all 4408
imp 4409 77
imp 4377 4410
imp 4411 77
imp 4392 4412
imp 4413 77
imp 777 3732
all 4415
all 4416
imp 4417 797
imp 4418 77
imp 4419 77
imp 210 4420
imp 4421 77
imp 4422 77
all 4423
imp 4424 77
imp 4425 77
all 4426
imp 4427 77
* 809 2448
s 4429
= 7 4430
imp 4431 77
all 4432
imp 4433 77
* 1 4430
+ 4435 5
= 2690 4436
imp 4437 77
all 4438
imp 4439 77
imp 4440 77
imp 4434 4441
imp 4442 77
imp 4443 571
imp 4444 77
imp 4445 77
imp 4428 4446
imp 4447 77
imp 4448 77
imp 772 4449
imp 4450 77
imp 4451 77
imp 4414 4452
imp 4453 77
imp 4454 77
imp 4387 4455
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
imp 4466 77
all 4467
imp 4468 77
imp 4469 77
all 4470
imp 4471 77
imp 4373 4472
imp 4373 77
imp 4474 603
imp 4475 77
imp 4473 4476
imp 4477 77
imp 4478 626
imp 4479 77
imp 4480 77
imp 131 4481
imp 4482 77
imp 4483 77
all 4484
imp 4485 77
imp 4486 77
all 4487
imp 4488 77
imp 4369 4489
all 4490
imp 4491 77
imp 4365 4492
imp 4493 77
imp 4494 77
imp 89 4495
imp 4496 77
imp 4497 77
all 4498
imp 4499 77
imp 4500 77
all 4501
imp 4502 77
imp 4503 626
imp 4504 77
imp 4505 77
imp 131 4506
imp 4507 77
imp 4508 77
all 4509
imp 4510 77
imp 4511 77
all 4512
imp 4513 77
imp 114 4514
all 4515
imp 4516 77
imp 109 4517
imp 4518 77
imp 4519 77
imp 89 4520
imp 4521 77
imp 4522 77
all 4523
imp 4524 77
imp 4525 77
all 4526
imp 4527 77
imp 4528 77
all 4529
imp 4530 77
= 689 2419
imp 4532 77
all 4533
imp 4534 77
= 395 2679
imp 4536 77
all 4537
imp 4538 77
= 698 1405
imp 4539 4540
= 3840 154
imp 4542 77
all 4543
imp 4544 77
imp 4545 180
imp 4546 77
imp 4541 4547
imp 4548 77
= 3850 154
imp 4550 77
all 4551
imp 4552 77
imp 4553 191
= 400 2691
imp 3893 717
imp 4556 77
imp 4557 77
imp 4555 4558
imp 4559 77
imp 4560 77
all 4561
imp 4562 77
imp 4563 77
all 4564
imp 4565 77
imp 4566 77
all 4567
imp 4568 77
imp 4569 77
all 4570
imp 4571 77
imp 4539 4572
imp 4573 77
imp 4554 4574
imp 4575 77
* 5 2448
s 4577
+ 4578 1
= 4579 236
imp 4580 77
all 4581
imp 4582 77
+ 241 4577
= 93 4584
imp 4585 77
all 4586
imp 4587 77
imp 4588 77
imp 4583 4589
imp 4590 77
imp 230 4591
imp 777 4592
all 4593
all 4594
imp 4595 797
imp 4596 77
imp 4597 77
imp 210 4598
imp 4599 77
imp 4600 77
all 4601
imp 4602 77
imp 4603 77
all 4604
imp 4605 77
* 809 2690
s 4607
= 7 4608
imp 4609 77
all 4610
imp 4611 77
* 1 4608
+ 4613 5
= 2439 4614
imp 4615 77
all 4616
imp 4617 77
imp 4618 77
imp 4612 4619
imp 4620 77
imp 4621 571
imp 4622 77
imp 4623 77
imp 4606 4624
imp 4625 77
imp 4626 77
imp 772 4627
imp 4628 77
imp 4629 77
imp 4576 4630
imp 4631 77
imp 4632 77
imp 4549 4633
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
imp 4644 77
all 4645
imp 4646 77
imp 4647 77
all 4648
imp 4649 77
imp 4535 4650
imp 4535 77
imp 4652 603
imp 4653 77
imp 4651 4654
imp 4655 77
imp 4656 626
imp 4657 77
imp 4658 77
imp 131 4659
imp 4660 77
imp 4661 77
all 4662
imp 4663 77
imp 4664 77
all 4665
imp 4666 77
imp 153 4667
all 4668
imp 4669 77
imp 148 4670
imp 4671 77
imp 4672 77
imp 89 4673
imp 4674 77
imp 4675 77
all 4676
imp 4677 77
imp 4678 77
all 4679
imp 4680 77
imp 4681 626
imp 4682 77
imp 4683 77
imp 131 4684
imp 4685 77
imp 4686 77
all 4687
imp 4688 77
imp 4689 77
all 4690
imp 4691 77
imp 114 4692
all 4693
imp 4694 77
imp 109 4695
imp 4696 77
imp 4697 77
imp 89 4698
imp 4699 77
imp 4700 77
all 4701
imp 4702 77
imp 4703 77
all 4704
imp 4705 77
imp 4706 77
all 4707
imp 4708 77
all 4709
= 689 2107
imp 4711 77
all 4712
imp 4713 77
= 395 2109
imp 4715 77
all 4716
imp 4717 77
= 698 2679
imp 4718 4719
+ 2109 1
= 4721 154
imp 4722 77
all 4723
imp 4724 77
imp 4725 180
imp 4726 77
imp 4720 4727
imp 4728 77
s 2109
+ 4730 1
= 4731 154
imp 4732 77
all 4733
imp 4734 77
imp 4735 191
= 400 2440
v n37
s 4738
= 116 4739
imp 4740 77
all 4741
imp 4742 77
imp 4743 250
all 4744
all 4745
s 3121
* 4747 5
s 4748
= 255 4749
imp 4750 77
all 4751
imp 4752 77
* 1 4749
+ 4754 110
= 17 4755
imp 4756 77
all 4757
imp 4758 77
imp 4759 77
imp 4753 4760
imp 4761 77
imp 4762 77
imp 4746 4763
imp 4764 77
imp 4765 77
imp 210 4766
imp 4767 77
imp 4768 77
all 4769
imp 4770 77
imp 4771 77
all 4772
imp 4773 77
imp 4774 717
imp 4775 77
imp 4776 77
imp 4737 4777
imp 4778 77
imp 4779 77
all 4780
imp 4781 77
imp 4782 77
all 4783
imp 4784 77
imp 4785 77
all 4786
imp 4787 77
imp 4788 77
all 4789
imp 4790 77
imp 4718 4791
imp 4792 77
imp 4736 4793
imp 4794 77
* 809 2439
s 4796
= 7 4797
imp 4798 77
all 4799
imp 4800 77
* 1 4797
+ 4802 5
= 2681 4803
imp 4804 77
all 4805
imp 4806 77
imp 4807 77
imp 4801 4808
imp 4809 77
imp 4810 571
imp 4811 77
imp 4812 77
imp 808 4813
imp 4814 77
imp 4815 77
imp 772 4816
imp 4817 77
imp 4818 77
imp 4795 4819
imp 4820 77
imp 4821 77
imp 4729 4822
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
imp 4833 77
all 4834
imp 4835 77
imp 4836 77
all 4837
imp 4838 77
imp 4714 4839
imp 4714 77
imp 4841 603
imp 4842 77
imp 4840 4843
imp 4844 77
imp 4845 626
imp 4846 77
imp 4847 77
imp 131 4848
imp 4849 77
imp 4850 77
all 4851
imp 4852 77
imp 4853 77
all 4854
imp 4855 77
imp 153 4856
all 4857
imp 4858 77
imp 148 4859
imp 4860 77
imp 4861 77
imp 89 4862
imp 4863 77
imp 4864 77
all 4865
imp 4866 77
imp 4867 77
all 4868
imp 4869 77
imp 4870 626
imp 4871 77
imp 4872 77
imp 131 4873
imp 4874 77
imp 4875 77
all 4876
imp 4877 77
imp 4878 77
all 4879
imp 4880 77
imp 114 4881
all 4882
imp 4883 77
imp 109 4884
imp 4885 77
imp 4886 77
imp 89 4887
imp 4888 77
imp 4889 77
all 4890
imp 4891 77
imp 4892 77
all 4893
imp 4894 77
imp 4895 77
all 4896
imp 4897 77
all 4898
all 4899
* 809 2681
s 4901
= 7 4902
imp 4903 77
all 4904
imp 4905 77
* 1 4902
+ 4907 5
= 2901 4908
imp 4909 77
all 4910
imp 4911 77
imp 4912 77
imp 4906 4913
imp 4914 77
imp 4915 571
imp 4916 77
imp 4917 77
imp 808 4918
imp 4919 77
imp 4920 77
imp 772 4921
imp 4922 77
imp 4923 77
imp 738 4924
imp 4925 77
imp 4926 77
imp 708 4927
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
imp 4938 77
all 4939
imp 4940 77
imp 4941 77
all 4942
imp 4943 77
imp 693 4944
imp 4945 857
imp 4946 77
imp 4947 626
imp 4948 77
imp 4949 77
imp 131 4950
imp 4951 77
imp 4952 77
all 4953
imp 4954 77
imp 4955 77
all 4956
imp 4957 77
imp 153 4958
all 4959
imp 4960 77
imp 148 4961
imp 4962 77
imp 4963 77
imp 89 4964
imp 4965 77
imp 4966 77
all 4967
imp 4968 77
imp 4969 77
all 4970
imp 4971 77
imp 4972 626
imp 4973 77
imp 4974 77
imp 131 4975
imp 4976 77
imp 4977 77
all 4978
imp 4979 77
imp 4980 77
all 4981
imp 4982 77
imp 114 4983
all 4984
imp 4985 77
imp 109 4986
imp 4987 77
imp 4988 77
imp 89 4989
imp 4990 77
imp 4991 77
all 4992
imp 4993 77
imp 4994 77
all 4995
imp 4996 77
imp 4997 77
all 4998
imp 4999 77
all 5000
all 5001
all 5002
= 3120 817
imp 5004 77
all 5005
imp 5006 77
imp 5007 77
imp 815 5008
imp 5009 77
imp 5010 571
imp 5011 77
imp 5012 77
imp 808 5013
imp 5014 77
imp 5015 77
imp 772 5016
imp 5017 77
imp 5018 77
imp 738 5019
imp 5020 77
imp 5021 77
imp 708 5022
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
imp 5033 77
all 5034
imp 5035 77
imp 5036 77
all 5037
imp 5038 77
imp 693 5039
imp 5040 857
imp 5041 77
imp 5042 626
imp 5043 77
imp 5044 77
imp 131 5045
imp 5046 77
imp 5047 77
all 5048
imp 5049 77
imp 5050 77
all 5051
imp 5052 77
imp 153 5053
all 5054
imp 5055 77
imp 148 5056
imp 5057 77
imp 5058 77
imp 89 5059
imp 5060 77
imp 5061 77
all 5062
imp 5063 77
imp 5064 77
all 5065
imp 5066 77
imp 5067 626
imp 5068 77
imp 5069 77
imp 131 5070
imp 5071 77
imp 5072 77
all 5073
imp 5074 77
imp 5075 77
all 5076
imp 5077 77
imp 114 5078
all 5079
imp 5080 77
imp 109 5081
imp 5082 77
imp 5083 77
imp 89 5084
imp 5085 77
imp 5086 77
all 5087
imp 5088 77
imp 5089 77
all 5090
imp 5091 77
imp 5092 77
all 5093
imp 5094 77
all 5095
all 5096
all 5097
all 5098
mp 918 3482 3482
spec 917 163 5100
spec 5099 170 5101
spec 5003 1761 5102
spec 4900 358 5103
spec 4710 1761 5104
spec 4531 1761 5105
+ 110 329
+ 93 358
* 133 1760
* 5109 90
+ 5108 5110
= 5107 5111
s 445
* 5113 5
s 5114
= 92 5115
imp 5116 77
all 5117
imp 5118 77
* 1 5115
+ 5120 90
= 17 5121
imp 5122 77
all 5123
imp 5124 77
imp 5125 77
imp 5119 5126
imp 5127 77
= 7 781
imp 5129 77
all 5130
imp 5131 77
* 809 211
s 5133
= 7 5134
imp 5135 77
all 5136
imp 5137 77
* 1 5134
+ 5139 5
= 1396 5140
imp 5141 77
all 5142
imp 5143 77
imp 5144 77
imp 5138 5145
imp 5146 77
imp 5147 571
imp 5148 77
imp 5149 77
imp 4428 5150
imp 5151 77
imp 5152 77
imp 772 5153
imp 5154 77
imp 5155 77
imp 4414 5156
imp 5157 77
imp 5158 77
imp 4387 5159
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
imp 5170 77
all 5171
imp 5172 77
imp 5173 77
all 5174
imp 5175 77
imp 4373 5176
imp 5177 4476
imp 5178 77
imp 5179 626
imp 5180 77
imp 5181 77
imp 131 5182
imp 5183 77
imp 5184 77
all 5185
imp 5186 77
imp 5187 77
all 5188
imp 5189 77
imp 4369 5190
all 5191
imp 5192 77
imp 4365 5193
imp 5194 77
imp 5195 77
imp 89 5196
imp 5197 77
imp 5198 77
all 5199
imp 5200 77
imp 5201 77
all 5202
imp 5203 77
imp 5204 626
imp 5205 77
imp 5206 77
imp 131 5207
imp 5208 77
imp 5209 77
all 5210
imp 5211 77
imp 5212 77
all 5213
imp 5214 77
imp 5132 5215
all 5216
imp 5217 77
imp 5128 5218
imp 5219 77
imp 5220 77
imp 89 5221
imp 5222 77
imp 5223 77
all 5224
imp 5225 77
imp 5226 77
all 5227
imp 5228 77
imp 5229 77
all 5230
s 185
* 5232 5
s 5233
= 92 5234
imp 5235 77
all 5236
imp 5237 77
* 1 5234
+ 5239 90
= 17 5240
imp 5241 77
all 5242
imp 5243 77
imp 5244 77
imp 5238 5245
imp 5246 77
= 7 1387
imp 5248 77
all 5249
imp 5250 77
imp 4606 4265
imp 5252 77
imp 5253 77
imp 772 5254
imp 5255 77
imp 5256 77
imp 4576 5257
imp 5258 77
imp 5259 77
imp 4549 5260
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
imp 5271 77
all 5272
imp 5273 77
imp 5274 77
all 5275
imp 5276 77
imp 4535 5277
imp 5278 4654
imp 5279 77
imp 5280 626
imp 5281 77
imp 5282 77
imp 131 5283
imp 5284 77
imp 5285 77
all 5286
imp 5287 77
imp 5288 77
all 5289
imp 5290 77
imp 5251 5291
all 5292
imp 5293 77
imp 5247 5294
imp 5295 77
imp 5296 77
imp 89 5297
imp 5298 77
imp 5299 77
all 5300
imp 5301 77
imp 5302 77
all 5303
imp 5304 77
imp 5305 626
imp 5306 77
imp 5307 77
imp 131 5308
imp 5309 77
imp 5310 77
all 5311
imp 5312 77
imp 5313 77
all 5314
imp 5315 77
imp 114 5316
all 5317
imp 5318 77
imp 109 5319
imp 5320 77
imp 5321 77
imp 89 5322
imp 5323 77
imp 5324 77
all 5325
imp 5326 77
imp 5327 77
all 5328
imp 5329 77
imp 5330 77
all 5331
imp 5332 77
* 5 2690
s 5334
+ 5335 1
= 5336 236
imp 5337 77
all 5338
imp 5339 77
+ 241 5334
= 93 5341
imp 5342 77
all 5343
imp 5344 77
imp 5345 77
imp 5340 5346
imp 5347 77
imp 230 5348
imp 777 5349
all 5350
all 5351
imp 5352 797
imp 5353 77
imp 5354 77
imp 210 5355
imp 5356 77
imp 5357 77
all 5358
imp 5359 77
imp 5360 77
all 5361
imp 5362 77
imp 5363 4446
imp 5364 77
imp 5365 77
imp 772 5366
imp 5367 77
imp 5368 77
imp 4795 5369
imp 5370 77
imp 5371 77
imp 4729 5372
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
imp 5383 77
all 5384
imp 5385 77
imp 5386 77
all 5387
imp 5388 77
imp 4714 5389
imp 5390 4843
imp 5391 77
imp 5392 626
imp 5393 77
imp 5394 77
imp 131 5395
imp 5396 77
imp 5397 77
all 5398
imp 5399 77
imp 5400 77
all 5401
imp 5402 77
imp 153 5403
all 5404
imp 5405 77
imp 148 5406
imp 5407 77
imp 5408 77
imp 89 5409
imp 5410 77
imp 5411 77
all 5412
imp 5413 77
imp 5414 77
all 5415
imp 5416 77
imp 5417 626
imp 5418 77
imp 5419 77
imp 131 5420
imp 5421 77
imp 5422 77
all 5423
imp 5424 77
imp 5425 77
all 5426
imp 5427 77
imp 114 5428
all 5429
imp 5430 77
imp 109 5431
imp 5432 77
imp 5433 77
imp 89 5434
imp 5435 77
imp 5436 77
all 5437
imp 5438 77
imp 5439 77
all 5440
imp 5441 77
imp 5442 77
all 5443
imp 5444 77
all 5445
= 689 2656
imp 5447 77
all 5448
imp 5449 77
= 395 2449
imp 5451 77
all 5452
imp 5453 77
= 698 2109
imp 5454 5455
+ 2449 1
= 5457 154
imp 5458 77
all 5459
imp 5460 77
imp 5461 180
imp 5462 77
imp 5456 5463
imp 5464 77
+ 2450 1
= 5466 154
imp 5467 77
all 5468
imp 5469 77
imp 5470 191
= 400 2682
v n38
s 5473
= 116 5474
imp 5475 77
all 5476
imp 5477 77
imp 5478 250
all 5479
all 5480
s 3858
* 5482 5
s 5483
= 255 5484
imp 5485 77
all 5486
imp 5487 77
* 1 5484
+ 5489 110
= 17 5490
imp 5491 77
all 5492
imp 5493 77
imp 5494 77
imp 5488 5495
imp 5496 77
imp 5497 77
imp 5481 5498
imp 5499 77
imp 5500 77
imp 210 5501
imp 5502 77
imp 5503 77
all 5504
imp 5505 77
imp 5506 77
all 5507
imp 5508 77
imp 5509 717
imp 5510 77
imp 5511 77
imp 5472 5512
imp 5513 77
imp 5514 77
all 5515
imp 5516 77
imp 5517 77
all 5518
imp 5519 77
imp 5520 77
all 5521
imp 5522 77
imp 5523 77
all 5524
imp 5525 77
imp 5454 5526
imp 5527 77
imp 5471 5528
imp 5529 77
imp 808 4624
imp 5531 77
imp 5532 77
imp 772 5533
imp 5534 77
imp 5535 77
imp 5530 5536
imp 5537 77
imp 5538 77
imp 5465 5539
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
imp 5550 77
all 5551
imp 5552 77
imp 5553 77
all 5554
imp 5555 77
imp 5450 5556
imp 5450 77
imp 5558 603
imp 5559 77
imp 5557 5560
imp 5561 77
imp 5562 626
imp 5563 77
imp 5564 77
imp 131 5565
imp 5566 77
imp 5567 77
all 5568
imp 5569 77
imp 5570 77
all 5571
imp 5572 77
imp 153 5573
all 5574
imp 5575 77
imp 148 5576
imp 5577 77
imp 5578 77
imp 89 5579
imp 5580 77
imp 5581 77
all 5582
imp 5583 77
imp 5584 77
all 5585
imp 5586 77
imp 5587 626
imp 5588 77
imp 5589 77
imp 131 5590
imp 5591 77
imp 5592 77
all 5593
imp 5594 77
imp 5595 77
all 5596
imp 5597 77
imp 114 5598
all 5599
imp 5600 77
imp 109 5601
imp 5602 77
imp 5603 77
imp 89 5604
imp 5605 77
imp 5606 77
all 5607
imp 5608 77
imp 5609 77
all 5610
imp 5611 77
imp 5612 77
all 5613
imp 5614 77
all 5615
all 5616
imp 738 4819
imp 5618 77
imp 5619 77
imp 708 5620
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
imp 5631 77
all 5632
imp 5633 77
imp 5634 77
all 5635
imp 5636 77
imp 693 5637
imp 5638 857
imp 5639 77
imp 5640 626
imp 5641 77
imp 5642 77
imp 131 5643
imp 5644 77
imp 5645 77
all 5646
imp 5647 77
imp 5648 77
all 5649
imp 5650 77
imp 153 5651
all 5652
imp 5653 77
imp 148 5654
imp 5655 77
imp 5656 77
imp 89 5657
imp 5658 77
imp 5659 77
all 5660
imp 5661 77
imp 5662 77
all 5663
imp 5664 77
imp 5665 626
imp 5666 77
imp 5667 77
imp 131 5668
imp 5669 77
imp 5670 77
all 5671
imp 5672 77
imp 5673 77
all 5674
imp 5675 77
imp 114 5676
all 5677
imp 5678 77
imp 109 5679
imp 5680 77
imp 5681 77
imp 89 5682
imp 5683 77
imp 5684 77
all 5685
imp 5686 77
imp 5687 77
all 5688
imp 5689 77
imp 5690 77
all 5691
imp 5692 77
all 5693
all 5694
all 5695
= 2901 817
imp 5697 77
all 5698
imp 5699 77
imp 5700 77
imp 815 5701
imp 5702 77
imp 5703 571
imp 5704 77
imp 5705 77
imp 808 5706
imp 5707 77
imp 5708 77
imp 772 5709
imp 5710 77
imp 5711 77
imp 738 5712
imp 5713 77
imp 5714 77
imp 708 5715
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
imp 5726 77
all 5727
imp 5728 77
imp 5729 77
all 5730
imp 5731 77
imp 693 5732
imp 5733 857
imp 5734 77
imp 5735 626
imp 5736 77
imp 5737 77
imp 131 5738
imp 5739 77
imp 5740 77
all 5741
imp 5742 77
imp 5743 77
all 5744
imp 5745 77
imp 153 5746
all 5747
imp 5748 77
imp 148 5749
imp 5750 77
imp 5751 77
imp 89 5752
imp 5753 77
imp 5754 77
all 5755
imp 5756 77
imp 5757 77
all 5758
imp 5759 77
imp 5760 626
imp 5761 77
imp 5762 77
imp 131 5763
imp 5764 77
imp 5765 77
all 5766
imp 5767 77
imp 5768 77
all 5769
imp 5770 77
imp 114 5771
all 5772
imp 5773 77
imp 109 5774
imp 5775 77
imp 5776 77
imp 89 5777
imp 5778 77
imp 5779 77
all 5780
imp 5781 77
imp 5782 77
all 5783
imp 5784 77
imp 5785 77
all 5786
imp 5787 77
all 5788
all 5789
all 5790
all 5791
spec 917 170 5100
spec 5792 149 5793
spec 5696 133 5794
spec 5617 154 5795
spec 5446 133 5796
spec 5333 133 5797
+ 329 358
+ 110 154
* 409 132
* 5801 93
+ 5800 5802
= 5799 5803
+ 358 154
= 5805 1
+ 155 358
+ 1760 93
+ 5808 154
= 5809 1
+ 154 5
+ 5811 358
+ 1760 17
+ 5813 154
= 5814 1
+ 1 5802
+ 154 5816
+ 5817 358
* 1262 149
* 5819 110
+ 5 5820
+ 1760 5821
+ 5822 154
= 5823 1
+ 358 17
+ 5825 154
+ 5826 5802
+ 1 1760
+ 5828 5820
+ 329 1760
+ 5830 5820
= 5829 5831
= 1 155
= 1 329
= 255 5115
imp 5835 77
all 5836
imp 5837 77
+ 5120 110
= 17 5839
imp 5840 77
all 5841
imp 5842 77
imp 5843 77
imp 5838 5844
imp 5845 77
imp 4369 3786
all 5847
imp 5848 77
imp 4365 5849
imp 5850 77
imp 5851 77
imp 89 5852
imp 5853 77
imp 5854 77
all 5855
imp 5856 77
imp 5857 77
all 5858
imp 5859 77
imp 5860 626
imp 5861 77
imp 5862 77
imp 131 5863
imp 5864 77
imp 5865 77
all 5866
imp 5867 77
imp 5868 77
all 5869
imp 5870 77
imp 5132 5871
all 5872
imp 5873 77
imp 5846 5874
imp 5875 77
imp 5876 77
imp 89 5877
imp 5878 77
imp 5879 77
all 5880
imp 5881 77
imp 5882 77
all 5883
imp 5884 77
+ 809 1
= 5886 5115
imp 5887 77
all 5888
imp 5889 77
+ 5120 154
= 17 5891
imp 5892 77
all 5893
imp 5894 77
imp 5895 77
imp 5890 5896
imp 5897 77
= 940 1387
imp 5899 77
all 5900
imp 5901 77
= 945 185
imp 5902 5903
= 1388 358
imp 5905 77
all 5906
imp 5907 77
imp 5908 191
imp 5909 77
imp 5904 5910
imp 5911 77
* 920 557
s 5913
= 92 5914
imp 5915 77
all 5916
imp 5917 77
* 1 5914
+ 5919 90
= 195 5920
imp 5921 77
all 5922
imp 5923 77
imp 5924 77
imp 5918 5925
imp 5926 77
= 2101 358
imp 5928 77
all 5929
imp 5930 77
imp 5931 977
= 979 2107
imp 2144 1057
imp 5934 77
imp 5935 77
imp 5933 5936
imp 5937 77
imp 5938 77
all 5939
imp 5940 77
imp 5941 77
all 5942
imp 5943 77
imp 5944 77
all 5945
imp 5946 77
imp 5947 77
all 5948
imp 5949 77
imp 5902 5950
imp 5951 77
imp 5932 5952
imp 5953 77
* 5 2419
s 5955
+ 5956 1
= 5957 236
imp 5958 77
all 5959
imp 5960 77
+ 241 5955
= 93 5962
imp 5963 77
all 5964
imp 5965 77
imp 5966 77
imp 5961 5967
imp 5968 77
imp 230 5969
imp 325 5970
all 5971
all 5972
imp 5973 346
imp 5974 77
imp 5975 77
imp 210 5976
imp 5977 77
imp 5978 77
all 5979
imp 5980 77
imp 5981 77
all 5982
imp 5983 77
imp 5984 1110
imp 5985 77
imp 5986 77
imp 5954 5987
imp 5988 77
imp 5989 77
imp 5927 5990
imp 5991 77
imp 5992 77
imp 5912 5993
imp 5994 77
imp 5995 77
all 5996
imp 5997 77
imp 5998 77
all 5999
imp 6000 77
imp 6001 77
all 6002
imp 6003 77
imp 6004 77
all 6005
imp 6006 77
imp 6007 626
imp 6008 77
imp 6009 77
imp 131 6010
imp 6011 77
imp 6012 77
all 6013
imp 6014 77
imp 6015 77
all 6016
imp 6017 77
imp 5132 6018
all 6019
imp 6020 77
imp 5898 6021
imp 6022 77
imp 6023 77
imp 89 6024
imp 6025 77
imp 6026 77
all 6027
imp 6028 77
imp 6029 77
all 6030
imp 6031 77
= 1781 5115
imp 6033 77
all 6034
imp 6035 77
+ 5120 132
= 17 6037
imp 6038 77
all 6039
imp 6040 77
imp 6041 77
imp 6036 6042
imp 6043 77
imp 325 522
all 6045
all 6046
imp 6047 346
imp 6048 77
imp 6049 77
imp 210 6050
imp 6051 77
imp 6052 77
all 6053
imp 6054 77
imp 6055 77
all 6056
imp 6057 77
imp 6058 1110
imp 6059 77
imp 6060 77
imp 5954 6061
imp 6062 77
imp 6063 77
imp 5927 6064
imp 6065 77
imp 6066 77
imp 5912 6067
imp 6068 77
imp 6069 77
all 6070
imp 6071 77
imp 6072 77
all 6073
imp 6074 77
imp 6075 77
all 6076
imp 6077 77
imp 6078 77
all 6079
imp 6080 77
imp 6081 626
imp 6082 77
imp 6083 77
imp 131 6084
imp 6085 77
imp 6086 77
all 6087
imp 6088 77
imp 6089 77
all 6090
imp 6091 77
imp 5132 6092
all 6093
imp 6094 77
imp 6044 6095
imp 6096 77
imp 6097 77
imp 89 6098
imp 6099 77
imp 6100 77
all 6101
imp 6102 77
imp 6103 77
all 6104
imp 6105 77
+ 409 1
s 781
* 6108 5
s 6109
= 6107 6110
imp 6111 77
all 6112
imp 6113 77
* 1 6110
+ 6115 149
= 17 6116
imp 6117 77
all 6118
imp 6119 77
imp 6120 77
imp 6114 6121
imp 6122 77
= 7 1801
imp 6124 77
all 6125
imp 6126 77
= 940 3093
imp 6128 77
all 6129
imp 6130 77
= 945 1387
imp 6131 6132
+ 3093 1
= 6134 358
imp 6135 77
all 6136
imp 6137 77
imp 6138 191
imp 6139 77
imp 6133 6140
imp 6141 77
* 920 195
s 6143
= 92 6144
imp 6145 77
all 6146
imp 6147 77
* 1 6144
+ 6149 90
= 1394 6150
imp 6151 77
all 6152
imp 6153 77
imp 6154 77
imp 6148 6155
imp 6156 77
s 3093
+ 6158 1
= 6159 358
imp 6160 77
all 6161
imp 6162 77
imp 6163 977
= 979 2656
= 116 2449
imp 6166 77
all 6167
imp 6168 77
imp 6169 250
all 6170
all 6171
* 3849 5
s 6173
= 255 6174
imp 6175 77
all 6176
imp 6177 77
* 1 6174
+ 6179 110
= 17 6180
imp 6181 77
all 6182
imp 6183 77
imp 6184 77
imp 6178 6185
imp 6186 77
imp 6187 77
imp 6172 6188
imp 6189 77
imp 6190 77
imp 210 6191
imp 6192 77
imp 6193 77
all 6194
imp 6195 77
imp 6196 77
all 6197
imp 6198 77
imp 6199 1057
imp 6200 77
imp 6201 77
imp 6165 6202
imp 6203 77
imp 6204 77
all 6205
imp 6206 77
imp 6207 77
all 6208
imp 6209 77
imp 6210 77
all 6211
imp 6212 77
imp 6213 77
all 6214
imp 6215 77
imp 6131 6216
imp 6217 77
imp 6164 6218
imp 6219 77
imp 325 1469
all 6221
all 6222
imp 6223 346
imp 6224 77
imp 6225 77
imp 210 6226
imp 6227 77
imp 6228 77
all 6229
imp 6230 77
imp 6231 77
all 6232
imp 6233 77
imp 6234 1110
imp 6235 77
imp 6236 77
imp 6220 6237
imp 6238 77
imp 6239 77
imp 6157 6240
imp 6241 77
imp 6242 77
imp 6142 6243
imp 6244 77
imp 6245 77
all 6246
imp 6247 77
imp 6248 77
all 6249
imp 6250 77
imp 6251 77
all 6252
imp 6253 77
imp 6254 77
all 6255
imp 6256 77
imp 6257 626
imp 6258 77
imp 6259 77
imp 131 6260
imp 6261 77
imp 6262 77
all 6263
imp 6264 77
imp 6265 77
all 6266
imp 6267 77
imp 6127 6268
all 6269
imp 6270 77
imp 6123 6271
imp 6272 77
imp 6273 77
imp 89 6274
imp 6275 77
imp 6276 77
all 6277
imp 6278 77
imp 6279 77
all 6280
imp 6281 77
+ 1761 1
= 6283 6110
imp 6284 77
all 6285
imp 6286 77
+ 6115 1760
= 17 6288
imp 6289 77
all 6290
imp 6291 77
imp 6292 77
imp 6287 6293
imp 6294 77
* 5 2107
s 6296
+ 6297 1
= 6298 236
imp 6299 77
all 6300
imp 6301 77
+ 241 6296
= 93 6303
imp 6304 77
all 6305
imp 6306 77
imp 6307 77
imp 6302 6308
imp 6309 77
imp 230 6310
imp 325 6311
all 6312
all 6313
imp 6314 346
imp 6315 77
imp 6316 77
imp 210 6317
imp 6318 77
imp 6319 77
all 6320
imp 6321 77
imp 6322 77
all 6323
imp 6324 77
imp 6325 1110
imp 6326 77
imp 6327 77
imp 6220 6328
imp 6329 77
imp 6330 77
imp 6157 6331
imp 6332 77
imp 6333 77
imp 6142 6334
imp 6335 77
imp 6336 77
all 6337
imp 6338 77
imp 6339 77
all 6340
imp 6341 77
imp 6342 77
all 6343
imp 6344 77
imp 6345 77
all 6346
imp 6347 77
imp 6348 626
imp 6349 77
imp 6350 77
imp 131 6351
imp 6352 77
imp 6353 77
all 6354
imp 6355 77
imp 6356 77
all 6357
imp 6358 77
imp 6127 6359
all 6360
imp 6361 77
imp 6295 6362
imp 6363 77
imp 6364 77
imp 89 6365
imp 6366 77
imp 6367 77
all 6368
imp 6369 77
imp 6370 77
all 6371
imp 6372 77
= 92 6110
imp 6374 77
all 6375
imp 6376 77
+ 6115 90
= 17 6378
imp 6379 77
all 6380
imp 6381 77
imp 6382 77
imp 6377 6383
imp 6384 77
imp 506 4592
all 6386
all 6387
imp 6388 538
imp 6389 77
imp 6390 77
imp 210 6391
imp 6392 77
imp 6393 77
all 6394
imp 6395 77
imp 6396 77
all 6397
imp 6398 77
imp 6399 3006
imp 6400 77
imp 6401 77
imp 502 6402
imp 6403 77
imp 6404 77
imp 3914 6405
imp 6406 77
imp 6407 77
imp 3848 6408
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
imp 6419 77
all 6420
imp 6421 77
imp 6422 77
all 6423
imp 6424 77
imp 3833 6425
imp 6426 3944
imp 6427 77
imp 6428 626
imp 6429 77
imp 6430 77
imp 131 6431
imp 6432 77
imp 6433 77
all 6434
imp 6435 77
imp 6436 77
all 6437
imp 6438 77
imp 5251 6439
all 6440
imp 6441 77
imp 5247 6442
imp 6443 77
imp 6444 77
imp 89 6445
imp 6446 77
imp 6447 77
all 6448
imp 6449 77
imp 6450 77
all 6451
imp 6452 77
imp 6453 626
imp 6454 77
imp 6455 77
imp 131 6456
imp 6457 77
imp 6458 77
all 6459
imp 6460 77
imp 6461 77
all 6462
imp 6463 77
imp 6127 6464
all 6465
imp 6466 77
imp 6385 6467
imp 6468 77
imp 6469 77
imp 89 6470
imp 6471 77
imp 6472 77
all 6473
imp 6474 77
imp 6475 77
all 6476
imp 6477 77
= 329 395
imp 6478 6479
imp 6373 6480
imp 6282 6481
+ 1262 1
= 6483 2393
imp 6484 77
all 6485
imp 6486 77
+ 2398 170
= 17 6488
imp 6489 77
all 6490
imp 6491 77
imp 6492 77
imp 6487 6493
imp 6494 77
= 940 2419
imp 6496 77
all 6497
imp 6498 77
= 945 3093
imp 6499 6500
+ 2419 1
= 6502 358
imp 6503 77
all 6504
imp 6505 77
imp 6506 191
imp 6507 77
imp 6501 6508
imp 6509 77
* 920 1394
s 6511
= 92 6512
imp 6513 77
all 6514
imp 6515 77
* 1 6512
+ 6517 90
= 2172 6518
imp 6519 77
all 6520
imp 6521 77
imp 6522 77
imp 6516 6523
imp 6524 77
s 2419
+ 6526 1
= 6527 358
imp 6528 77
all 6529
imp 6530 77
imp 6531 977
= 979 257
= 116 2691
imp 6534 77
all 6535
imp 6536 77
imp 6537 250
all 6538
all 6539
* 4730 5
s 6541
= 255 6542
imp 6543 77
all 6544
imp 6545 77
* 1 6542
+ 6547 110
= 17 6548
imp 6549 77
all 6550
imp 6551 77
imp 6552 77
imp 6546 6553
imp 6554 77
imp 6555 77
imp 6540 6556
imp 6557 77
imp 6558 77
imp 210 6559
imp 6560 77
imp 6561 77
all 6562
imp 6563 77
imp 6564 77
all 6565
imp 6566 77
imp 6567 1057
imp 6568 77
imp 6569 77
imp 6533 6570
imp 6571 77
imp 6572 77
all 6573
imp 6574 77
imp 6575 77
all 6576
imp 6577 77
imp 6578 77
all 6579
imp 6580 77
imp 6581 77
all 6582
imp 6583 77
imp 6499 6584
imp 6585 77
imp 6532 6586
imp 6587 77
* 5 2172
s 6589
+ 6590 1
= 6591 236
imp 6592 77
all 6593
imp 6594 77
+ 241 6589
= 93 6596
imp 6597 77
all 6598
imp 6599 77
imp 6600 77
imp 6595 6601
imp 6602 77
imp 230 6603
imp 325 6604
all 6605
all 6606
imp 6607 346
imp 6608 77
imp 6609 77
imp 210 6610
imp 6611 77
imp 6612 77
all 6613
imp 6614 77
imp 6615 77
all 6616
imp 6617 77
imp 6618 1110
imp 6619 77
imp 6620 77
imp 6588 6621
imp 6622 77
imp 6623 77
imp 6525 6624
imp 6625 77
imp 6626 77
imp 6510 6627
imp 6628 77
imp 6629 77
all 6630
imp 6631 77
imp 6632 77
all 6633
imp 6634 77
imp 6635 77
all 6636
imp 6637 77
imp 6638 77
all 6639
imp 6640 77
imp 6641 626
imp 6642 77
imp 6643 77
imp 131 6644
imp 6645 77
imp 6646 77
all 6647
imp 6648 77
imp 6649 77
all 6650
imp 6651 77
imp 2410 6652
all 6653
imp 6654 77
imp 6495 6655
imp 6656 77
imp 6657 77
imp 89 6658
imp 6659 77
imp 6660 77
all 6661
imp 6662 77
imp 6663 77
all 6664
imp 6665 77
= 293 2393
imp 6667 77
all 6668
imp 6669 77
+ 2398 93
= 17 6671
imp 6672 77
all 6673
imp 6674 77
imp 6675 77
imp 6670 6676
imp 6677 77
* 5 2656
s 6679
+ 6680 1
= 6681 236
imp 6682 77
all 6683
imp 6684 77
+ 241 6679
= 93 6686
imp 6687 77
all 6688
imp 6689 77
imp 6690 77
imp 6685 6691
imp 6692 77
imp 230 6693
imp 325 6694
all 6695
all 6696
imp 6697 346
imp 6698 77
imp 6699 77
imp 210 6700
imp 6701 77
imp 6702 77
all 6703
imp 6704 77
imp 6705 77
all 6706
imp 6707 77
imp 6708 1110
imp 6709 77
imp 6710 77
imp 6588 6711
imp 6712 77
imp 6713 77
imp 6525 6714
imp 6715 77
imp 6716 77
imp 6510 6717
imp 6718 77
imp 6719 77
all 6720
imp 6721 77
imp 6722 77
all 6723
imp 6724 77
imp 6725 77
all 6726
imp 6727 77
imp 6728 77
all 6729
imp 6730 77
imp 6731 626
imp 6732 77
imp 6733 77
imp 131 6734
imp 6735 77
imp 6736 77
all 6737
imp 6738 77
imp 6739 77
all 6740
imp 6741 77
imp 2410 6742
all 6743
imp 6744 77
imp 6678 6745
imp 6746 77
imp 6747 77
imp 89 6748
imp 6749 77
imp 6750 77
all 6751
imp 6752 77
imp 6753 77
all 6754
imp 6755 77
* 2100 5
s 6757
= 92 6758
imp 6759 77
all 6760
imp 6761 77
* 1 6758
+ 6763 90
= 17 6764
imp 6765 77
all 6766
imp 6767 77
imp 6768 77
imp 6762 6769
imp 6770 77
= 7 3093
imp 6772 77
all 6773
imp 6774 77
= 157 2107
imp 6776 77
all 6777
imp 6778 77
= 164 2109
imp 6780 77
all 6781
imp 6782 77
= 171 2679
imp 6783 6784
= 4721 163
imp 6786 77
all 6787
imp 6788 77
imp 6789 180
imp 6790 77
imp 6785 6791
imp 6792 77
= 4731 163
imp 6794 77
all 6795
imp 6796 77
imp 6797 191
= 194 2440
imp 4774 367
imp 6800 77
imp 6801 77
imp 6799 6802
imp 6803 77
imp 6804 77
all 6805
imp 6806 77
imp 6807 77
all 6808
imp 6809 77
imp 6810 77
all 6811
imp 6812 77
imp 6813 77
all 6814
imp 6815 77
imp 6783 6816
imp 6817 77
imp 6798 6818
imp 6819 77
imp 506 5349
all 6821
all 6822
imp 6823 538
imp 6824 77
imp 6825 77
imp 210 6826
imp 6827 77
imp 6828 77
all 6829
imp 6830 77
imp 6831 77
all 6832
imp 6833 77
imp 6834 3195
imp 6835 77
imp 6836 77
imp 502 6837
imp 6838 77
imp 6839 77
imp 6820 6840
imp 6841 77
imp 6842 77
imp 6793 6843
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
imp 6854 77
all 6855
imp 6856 77
imp 6857 77
all 6858
imp 6859 77
imp 6779 6860
imp 6779 77
imp 6862 603
imp 6863 77
imp 6861 6864
imp 6865 77
imp 6866 626
imp 6867 77
imp 6868 77
imp 131 6869
imp 6870 77
imp 6871 77
all 6872
imp 6873 77
imp 6874 77
all 6875
imp 6876 77
imp 6775 6877
all 6878
imp 6879 77
imp 6771 6880
imp 6881 77
imp 6882 77
imp 89 6883
imp 6884 77
imp 6885 77
all 6886
imp 6887 77
imp 6888 77
all 6889
imp 6890 77
imp 6891 626
imp 6892 77
imp 6893 77
imp 131 6894
imp 6895 77
imp 6896 77
all 6897
imp 6898 77
imp 6899 77
all 6900
imp 6901 77
imp 2410 6902
all 6903
imp 6904 77
imp 2406 6905
imp 6906 77
imp 6907 77
imp 89 6908
imp 6909 77
imp 6910 77
all 6911
imp 6912 77
imp 6913 77
all 6914
imp 6915 77
+ 1760 1
= 5 6917
imp 6916 6918
imp 6756 6919
imp 6666 6920
all 6921
= 255 2633
imp 6923 77
all 6924
imp 6925 77
+ 2638 110
= 17 6927
imp 6928 77
all 6929
imp 6930 77
imp 6931 77
imp 6926 6932
imp 6933 77
= 940 2107
imp 6935 77
all 6936
imp 6937 77
= 945 2419
imp 6938 6939
= 2422 358
imp 6941 77
all 6942
imp 6943 77
imp 6944 191
imp 6945 77
imp 6940 6946
imp 6947 77
* 920 2172
s 6949
= 92 6950
imp 6951 77
all 6952
imp 6953 77
* 1 6950
+ 6955 90
= 256 6956
imp 6957 77
all 6958
imp 6959 77
imp 6960 77
imp 6954 6961
imp 6962 77
= 2432 358
imp 6964 77
all 6965
imp 6966 77
imp 6967 977
= 979 1405
imp 2477 1057
imp 6970 77
imp 6971 77
imp 6969 6972
imp 6973 77
imp 6974 77
all 6975
imp 6976 77
imp 6977 77
all 6978
imp 6979 77
imp 6980 77
all 6981
imp 6982 77
imp 6983 77
all 6984
imp 6985 77
imp 6938 6986
imp 6987 77
imp 6968 6988
imp 6989 77
imp 325 2514
all 6991
all 6992
imp 6993 346
imp 6994 77
imp 6995 77
imp 210 6996
imp 6997 77
imp 6998 77
all 6999
imp 7000 77
imp 7001 77
all 7002
imp 7003 77
imp 7004 1110
imp 7005 77
imp 7006 77
imp 6990 7007
imp 7008 77
imp 7009 77
imp 6963 7010
imp 7011 77
imp 7012 77
imp 6948 7013
imp 7014 77
imp 7015 77
all 7016
imp 7017 77
imp 7018 77
all 7019
imp 7020 77
imp 7021 77
all 7022
imp 7023 77
imp 7024 77
all 7025
imp 7026 77
imp 7027 626
imp 7028 77
imp 7029 77
imp 131 7030
imp 7031 77
imp 7032 77
all 7033
imp 7034 77
imp 7035 77
all 7036
imp 7037 77
imp 2651 7038
all 7039
imp 7040 77
imp 6934 7041
imp 7042 77
imp 7043 77
imp 89 7044
imp 7045 77
imp 7046 77
all 7047
imp 7048 77
imp 7049 77
all 7050
imp 7051 77
= 293 2633
imp 7053 77
all 7054
imp 7055 77
+ 2638 93
= 17 7057
imp 7058 77
all 7059
imp 7060 77
imp 7061 77
imp 7056 7062
imp 7063 77
* 5 257
s 7065
+ 7066 1
= 7067 236
imp 7068 77
all 7069
imp 7070 77
+ 241 7065
= 93 7072
imp 7073 77
all 7074
imp 7075 77
imp 7076 77
imp 7071 7077
imp 7078 77
imp 230 7079
imp 325 7080
all 7081
all 7082
imp 7083 346
imp 7084 77
imp 7085 77
imp 210 7086
imp 7087 77
imp 7088 77
all 7089
imp 7090 77
imp 7091 77
all 7092
imp 7093 77
imp 7094 1110
imp 7095 77
imp 7096 77
imp 6990 7097
imp 7098 77
imp 7099 77
imp 6963 7100
imp 7101 77
imp 7102 77
imp 6948 7103
imp 7104 77
imp 7105 77
all 7106
imp 7107 77
imp 7108 77
all 7109
imp 7110 77
imp 7111 77
all 7112
imp 7113 77
imp 7114 77
all 7115
imp 7116 77
imp 7117 626
imp 7118 77
imp 7119 77
imp 131 7120
imp 7121 77
imp 7122 77
all 7123
imp 7124 77
imp 7125 77
all 7126
imp 7127 77
imp 2651 7128
all 7129
imp 7130 77
imp 7064 7131
imp 7132 77
imp 7133 77
imp 89 7134
imp 7135 77
imp 7136 77
all 7137
imp 7138 77
imp 7139 77
all 7140
imp 7141 77
* 6158 5
s 7143
= 92 7144
imp 7145 77
all 7146
imp 7147 77
* 1 7144
+ 7149 90
= 17 7150
imp 7151 77
all 7152
imp 7153 77
imp 7154 77
imp 7148 7155
imp 7156 77
= 7 2419
imp 7158 77
all 7159
imp 7160 77
= 157 2656
imp 7162 77
all 7163
imp 7164 77
= 164 2449
imp 7166 77
all 7167
imp 7168 77
= 171 2109
imp 7169 7170
= 5457 163
imp 7172 77
all 7173
imp 7174 77
imp 7175 180
imp 7176 77
imp 7171 7177
imp 7178 77
= 5466 163
imp 7180 77
all 7181
imp 7182 77
imp 7183 191
= 194 2682
imp 5509 367
imp 7186 77
imp 7187 77
imp 7185 7188
imp 7189 77
imp 7190 77
all 7191
imp 7192 77
imp 7193 77
all 7194
imp 7195 77
imp 7196 77
all 7197
imp 7198 77
imp 7199 77
all 7200
imp 7201 77
imp 7169 7202
imp 7203 77
imp 7184 7204
imp 7205 77
* 5 2439
s 7207
+ 7208 1
= 7209 236
imp 7210 77
all 7211
imp 7212 77
+ 241 7207
= 93 7214
imp 7215 77
all 7216
imp 7217 77
imp 7218 77
imp 7213 7219
imp 7220 77
imp 230 7221
imp 506 7222
all 7223
all 7224
imp 7225 538
imp 7226 77
imp 7227 77
imp 210 7228
imp 7229 77
imp 7230 77
all 7231
imp 7232 77
imp 7233 77
all 7234
imp 7235 77
imp 7236 3300
imp 7237 77
imp 7238 77
imp 502 7239
imp 7240 77
imp 7241 77
imp 7206 7242
imp 7243 77
imp 7244 77
imp 7179 7245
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
imp 7256 77
all 7257
imp 7258 77
imp 7259 77
all 7260
imp 7261 77
imp 7165 7262
imp 7165 77
imp 7264 603
imp 7265 77
imp 7263 7266
imp 7267 77
imp 7268 626
imp 7269 77
imp 7270 77
imp 131 7271
imp 7272 77
imp 7273 77
all 7274
imp 7275 77
imp 7276 77
all 7277
imp 7278 77
imp 7161 7279
all 7280
imp 7281 77
imp 7157 7282
imp 7283 77
imp 7284 77
imp 89 7285
imp 7286 77
imp 7287 77
all 7288
imp 7289 77
imp 7290 77
all 7291
imp 7292 77
imp 7293 626
imp 7294 77
imp 7295 77
imp 131 7296
imp 7297 77
imp 7298 77
all 7299
imp 7300 77
imp 7301 77
all 7302
imp 7303 77
imp 2651 7304
all 7305
imp 7306 77
imp 2646 7307
imp 7308 77
imp 7309 77
imp 89 7310
imp 7311 77
imp 7312 77
all 7313
imp 7314 77
imp 7315 77
all 7316
imp 7317 77
imp 7318 1321
imp 7142 7319
imp 7052 7320
all 7321
all 7322
= 255 3617
imp 7324 77
all 7325
imp 7326 77
+ 3622 110
= 17 7328
imp 7329 77
all 7330
imp 7331 77
imp 7332 77
imp 7327 7333
imp 7334 77
= 940 2656
imp 7336 77
all 7337
imp 7338 77
= 945 2107
imp 7339 7340
= 2663 358
imp 7342 77
all 7343
imp 7344 77
imp 7345 191
imp 7346 77
imp 7341 7347
imp 7348 77
* 920 256
s 7350
= 92 7351
imp 7352 77
all 7353
imp 7354 77
* 1 7351
+ 7356 90
= 1404 7357
imp 7358 77
all 7359
imp 7360 77
imp 7361 77
imp 7355 7362
imp 7363 77
= 2673 358
imp 7365 77
all 7366
imp 7367 77
imp 7368 977
= 979 2679
imp 2719 1057
imp 7371 77
imp 7372 77
imp 7370 7373
imp 7374 77
imp 7375 77
all 7376
imp 7377 77
imp 7378 77
all 7379
imp 7380 77
imp 7381 77
all 7382
imp 7383 77
imp 7384 77
all 7385
imp 7386 77
imp 7339 7387
imp 7388 77
imp 7369 7389
imp 7390 77
imp 7391 1113
imp 7392 77
imp 7393 77
imp 7364 7394
imp 7395 77
imp 7396 77
imp 7349 7397
imp 7398 77
imp 7399 77
all 7400
imp 7401 77
imp 7402 77
all 7403
imp 7404 77
imp 7405 77
all 7406
imp 7407 77
imp 7408 77
all 7409
imp 7410 77
imp 7411 626
imp 7412 77
imp 7413 77
imp 131 7414
imp 7415 77
imp 7416 77
all 7417
imp 7418 77
imp 7419 77
all 7420
imp 7421 77
imp 3634 7422
all 7423
imp 7424 77
imp 7335 7425
imp 7426 77
imp 7427 77
imp 89 7428
imp 7429 77
imp 7430 77
all 7431
imp 7432 77
imp 7433 77
all 7434
imp 7435 77
= 293 3617
imp 7437 77
all 7438
imp 7439 77
+ 3622 93
= 17 7441
imp 7442 77
all 7443
imp 7444 77
imp 7445 77
imp 7440 7446
imp 7447 77
imp 7391 1204
imp 7449 77
imp 7450 77
imp 7364 7451
imp 7452 77
imp 7453 77
imp 7349 7454
imp 7455 77
imp 7456 77
all 7457
imp 7458 77
imp 7459 77
all 7460
imp 7461 77
imp 7462 77
all 7463
imp 7464 77
imp 7465 77
all 7466
imp 7467 77
imp 7468 626
imp 7469 77
imp 7470 77
imp 131 7471
imp 7472 77
imp 7473 77
all 7474
imp 7475 77
imp 7476 77
all 7477
imp 7478 77
imp 3634 7479
all 7480
imp 7481 77
imp 7448 7482
imp 7483 77
imp 7484 77
imp 89 7485
imp 7486 77
imp 7487 77
all 7488
imp 7489 77
imp 7490 77
all 7491
imp 7492 77
* 6526 5
s 7494
= 92 7495
imp 7496 77
all 7497
imp 7498 77
* 1 7495
+ 7500 90
= 17 7501
imp 7502 77
all 7503
imp 7504 77
imp 7505 77
imp 7499 7506
imp 7507 77
= 7 2107
imp 7509 77
all 7510
imp 7511 77
= 157 257
imp 7513 77
all 7514
imp 7515 77
= 164 2691
imp 7517 77
all 7518
imp 7519 77
= 171 2449
imp 7520 7521
+ 2691 1
= 7523 163
imp 7524 77
all 7525
imp 7526 77
imp 7527 180
imp 7528 77
imp 7522 7529
imp 7530 77
+ 2692 1
= 7532 163
imp 7533 77
all 7534
imp 7535 77
imp 7536 191
= 194 2902
v n39
s 7539
= 116 7540
imp 7541 77
all 7542
imp 7543 77
imp 7544 250
all 7545
all 7546
s 4739
* 7548 5
s 7549
= 255 7550
imp 7551 77
all 7552
imp 7553 77
* 1 7550
+ 7555 110
= 17 7556
imp 7557 77
all 7558
imp 7559 77
imp 7560 77
imp 7554 7561
imp 7562 77
imp 7563 77
imp 7547 7564
imp 7565 77
imp 7566 77
imp 210 7567
imp 7568 77
imp 7569 77
all 7570
imp 7571 77
imp 7572 77
all 7573
imp 7574 77
imp 7575 367
imp 7576 77
imp 7577 77
imp 7538 7578
imp 7579 77
imp 7580 77
all 7581
imp 7582 77
imp 7583 77
all 7584
imp 7585 77
imp 7586 77
all 7587
imp 7588 77
imp 7589 77
all 7590
imp 7591 77
imp 7520 7592
imp 7593 77
imp 7537 7594
imp 7595 77
* 550 2439
s 7597
= 7 7598
imp 7599 77
all 7600
imp 7601 77
* 1 7598
+ 7603 5
= 2681 7604
imp 7605 77
all 7606
imp 7607 77
imp 7608 77
imp 7602 7609
imp 7610 77
imp 7611 571
imp 7612 77
imp 7613 77
imp 549 7614
imp 7615 77
imp 7616 77
imp 502 7617
imp 7618 77
imp 7619 77
imp 7596 7620
imp 7621 77
imp 7622 77
imp 7531 7623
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
imp 7634 77
all 7635
imp 7636 77
imp 7637 77
all 7638
imp 7639 77
imp 7516 7640
imp 7516 77
imp 7642 603
imp 7643 77
imp 7641 7644
imp 7645 77
imp 7646 626
imp 7647 77
imp 7648 77
imp 131 7649
imp 7650 77
imp 7651 77
all 7652
imp 7653 77
imp 7654 77
all 7655
imp 7656 77
imp 7512 7657
all 7658
imp 7659 77
imp 7508 7660
imp 7661 77
imp 7662 77
imp 89 7663
imp 7664 77
imp 7665 77
all 7666
imp 7667 77
imp 7668 77
all 7669
imp 7670 77
imp 7671 626
imp 7672 77
imp 7673 77
imp 131 7674
imp 7675 77
imp 7676 77
all 7677
imp 7678 77
imp 7679 77
all 7680
imp 7681 77
imp 3634 7682
all 7683
imp 7684 77
imp 3630 7685
imp 7686 77
imp 7687 77
imp 89 7688
imp 7689 77
imp 7690 77
all 7691
imp 7692 77
imp 7693 77
all 7694
imp 7695 77
imp 7696 1321
imp 7493 7697
imp 7436 7698
all 7699
all 7700
all 7701
* 920 1404
s 7703
= 92 7704
imp 7705 77
all 7706
imp 7707 77
* 1 7704
+ 7709 90
= 211 7710
imp 7711 77
all 7712
imp 7713 77
imp 7714 77
imp 7708 7715
imp 7716 77
imp 7717 1116
imp 7718 77
imp 7719 77
imp 956 7720
imp 7721 77
imp 7722 77
all 7723
imp 7724 77
imp 7725 77
all 7726
imp 7727 77
imp 7728 77
all 7729
imp 7730 77
imp 7731 77
all 7732
imp 7733 77
imp 7734 626
imp 7735 77
imp 7736 77
imp 131 7737
imp 7738 77
imp 7739 77
all 7740
imp 7741 77
imp 7742 77
all 7743
imp 7744 77
imp 939 7745
all 7746
imp 7747 77
imp 935 7748
imp 7749 77
imp 7750 77
imp 89 7751
imp 7752 77
imp 7753 77
all 7754
imp 7755 77
imp 7756 77
all 7757
imp 7758 77
imp 7717 1207
imp 7760 77
imp 7761 77
imp 956 7762
imp 7763 77
imp 7764 77
all 7765
imp 7766 77
imp 7767 77
all 7768
imp 7769 77
imp 7770 77
all 7771
imp 7772 77
imp 7773 77
all 7774
imp 7775 77
imp 7776 626
imp 7777 77
imp 7778 77
imp 131 7779
imp 7780 77
imp 7781 77
all 7782
imp 7783 77
imp 7784 77
all 7785
imp 7786 77
imp 939 7787
all 7788
imp 7789 77
imp 1170 7790
imp 7791 77
imp 7792 77
imp 89 7793
imp 7794 77
imp 7795 77
all 7796
imp 7797 77
imp 7798 77
all 7799
imp 7800 77
* 550 2681
s 7802
= 7 7803
imp 7804 77
all 7805
imp 7806 77
* 1 7803
+ 7808 5
= 2901 7809
imp 7810 77
all 7811
imp 7812 77
imp 7813 77
imp 7807 7814
imp 7815 77
imp 7816 571
imp 7817 77
imp 7818 77
imp 549 7819
imp 7820 77
imp 7821 77
imp 502 7822
imp 7823 77
imp 7824 77
imp 388 7825
imp 7826 77
imp 7827 77
imp 184 7828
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
imp 7839 77
all 7840
imp 7841 77
imp 7842 77
all 7843
imp 7844 77
imp 162 7845
imp 7846 605
imp 7847 77
imp 7848 626
imp 7849 77
imp 7850 77
imp 131 7851
imp 7852 77
imp 7853 77
all 7854
imp 7855 77
imp 7856 77
all 7857
imp 7858 77
imp 1281 7859
all 7860
imp 7861 77
imp 1277 7862
imp 7863 77
imp 7864 77
imp 89 7865
imp 7866 77
imp 7867 77
all 7868
imp 7869 77
imp 7870 77
all 7871
imp 7872 77
imp 7873 626
imp 7874 77
imp 7875 77
imp 131 7876
imp 7877 77
imp 7878 77
all 7879
imp 7880 77
imp 7881 77
all 7882
imp 7883 77
imp 939 7884
all 7885
imp 7886 77
imp 1261 7887
imp 7888 77
imp 7889 77
imp 89 7890
imp 7891 77
imp 7892 77
all 7893
imp 7894 77
imp 7895 77
all 7896
imp 7897 77
imp 7898 1321
imp 7801 7899
imp 7759 7900
all 7901
all 7902
all 7903
all 7904
= 1396 964
imp 7906 77
all 7907
imp 7908 77
imp 7909 77
imp 962 7910
imp 7911 77
imp 7912 1116
imp 7913 77
imp 7914 77
imp 956 7915
imp 7916 77
imp 7917 77
all 7918
imp 7919 77
imp 7920 77
all 7921
imp 7922 77
imp 7923 77
all 7924
imp 7925 77
imp 7926 77
all 7927
imp 7928 77
imp 7929 626
imp 7930 77
imp 7931 77
imp 131 7932
imp 7933 77
imp 7934 77
all 7935
imp 7936 77
imp 7937 77
all 7938
imp 7939 77
imp 939 7940
all 7941
imp 7942 77
imp 935 7943
imp 7944 77
imp 7945 77
imp 89 7946
imp 7947 77
imp 7948 77
all 7949
imp 7950 77
imp 7951 77
all 7952
imp 7953 77
imp 7912 1207
imp 7955 77
imp 7956 77
imp 956 7957
imp 7958 77
imp 7959 77
all 7960
imp 7961 77
imp 7962 77
all 7963
imp 7964 77
imp 7965 77
all 7966
imp 7967 77
imp 7968 77
all 7969
imp 7970 77
imp 7971 626
imp 7972 77
imp 7973 77
imp 131 7974
imp 7975 77
imp 7976 77
all 7977
imp 7978 77
imp 7979 77
all 7980
imp 7981 77
imp 939 7982
all 7983
imp 7984 77
imp 1170 7985
imp 7986 77
imp 7987 77
imp 89 7988
imp 7989 77
imp 7990 77
all 7991
imp 7992 77
imp 7993 77
all 7994
imp 7995 77
= 3120 559
imp 7997 77
all 7998
imp 7999 77
imp 8000 77
imp 556 8001
imp 8002 77
imp 8003 571
imp 8004 77
imp 8005 77
imp 549 8006
imp 8007 77
imp 8008 77
imp 502 8009
imp 8010 77
imp 8011 77
imp 388 8012
imp 8013 77
imp 8014 77
imp 184 8015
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
imp 8026 77
all 8027
imp 8028 77
imp 8029 77
all 8030
imp 8031 77
imp 162 8032
imp 8033 605
imp 8034 77
imp 8035 626
imp 8036 77
imp 8037 77
imp 131 8038
imp 8039 77
imp 8040 77
all 8041
imp 8042 77
imp 8043 77
all 8044
imp 8045 77
imp 1281 8046
all 8047
imp 8048 77
imp 1277 8049
imp 8050 77
imp 8051 77
imp 89 8052
imp 8053 77
imp 8054 77
all 8055
imp 8056 77
imp 8057 77
all 8058
imp 8059 77
imp 8060 626
imp 8061 77
imp 8062 77
imp 131 8063
imp 8064 77
imp 8065 77
all 8066
imp 8067 77
imp 8068 77
all 8069
imp 8070 77
imp 939 8071
all 8072
imp 8073 77
imp 1261 8074
imp 8075 77
imp 8076 77
imp 89 8077
imp 8078 77
imp 8079 77
all 8080
imp 8081 77
imp 8082 77
all 8083
imp 8084 77
imp 8085 1321
imp 7996 8086
imp 7954 8087
all 8088
all 8089
all 8090
all 8091
all 8092
mp 1331 3482 3482
spec 1330 163 8094
spec 8093 170 8095
spec 7905 409 8096
spec 7702 1760 8097
spec 7323 358 8098
spec 6922 110 8099
spec 6482 17 8100
mp 6106 8101 3482
mp 6032 8102 3482
mp 5885 8103 3482
refl 110
law 8105
subst 5834 110 5825 8104 8106
refl 5825
law 8108
subst 5833 5825 110 8107 8109
refl 5803
law 8111
subst 5832 110 5825 8110 8112
+ 1 5820
+ 1760 8114
+ 8115 154
+ 155 1760
+ 8117 5820
= 8116 8118
= 1 5
= 1 90
+ 330 1
= 8122 6110
imp 8123 77
all 8124
imp 8125 77
+ 6115 329
= 17 8127
imp 8128 77
all 8129
imp 8130 77
imp 8131 77
imp 8126 8132
imp 8133 77
imp 8134 6467
imp 8135 77
imp 8136 77
imp 89 8137
imp 8138 77
imp 8139 77
all 8140
imp 8141 77
imp 8142 77
all 8143
imp 8144 77
imp 6127 5316
all 8146
imp 8147 77
imp 6385 8148
imp 8149 77
imp 8150 77
imp 89 8151
imp 8152 77
imp 8153 77
all 8154
imp 8155 77
imp 8156 77
all 8157
imp 8158 77
= 90 1
imp 8159 8160
imp 8145 8161
imp 6678 6905
imp 8163 77
imp 8164 77
imp 89 8165
imp 8166 77
imp 8167 77
all 8168
imp 8169 77
imp 8170 77
all 8171
imp 8172 77
imp 6775 5403
all 8174
imp 8175 77
imp 6771 8176
imp 8177 77
imp 8178 77
imp 89 8179
imp 8180 77
imp 8181 77
all 8182
imp 8183 77
imp 8184 77
all 8185
imp 8186 77
imp 8187 626
imp 8188 77
imp 8189 77
imp 131 8190
imp 8191 77
imp 8192 77
all 8193
imp 8194 77
imp 8195 77
all 8196
imp 8197 77
imp 2410 8198
all 8199
imp 8200 77
imp 2406 8201
imp 8202 77
imp 8203 77
imp 89 8204
imp 8205 77
imp 8206 77
all 8207
imp 8208 77
imp 8209 77
all 8210
imp 8211 77
imp 8212 1747
imp 8173 8213
all 8214
imp 1351 7304
all 8216
imp 8217 77
imp 1347 8218
imp 8219 77
imp 8220 77
imp 89 8221
imp 8222 77
imp 8223 77
all 8224
imp 8225 77
imp 8226 77
all 8227
imp 8228 77
imp 777 7222
all 8230
all 8231
imp 8232 797
imp 8233 77
imp 8234 77
imp 210 8235
imp 8236 77
imp 8237 77
all 8238
imp 8239 77
imp 8240 77
all 8241
imp 8242 77
imp 8243 4624
imp 8244 77
imp 8245 77
imp 772 8246
imp 8247 77
imp 8248 77
imp 5530 8249
imp 8250 77
imp 8251 77
imp 5465 8252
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
imp 8263 77
all 8264
imp 8265 77
imp 8266 77
all 8267
imp 8268 77
imp 5450 8269
imp 8270 5560
imp 8271 77
imp 8272 626
imp 8273 77
imp 8274 77
imp 131 8275
imp 8276 77
imp 8277 77
all 8278
imp 8279 77
imp 8280 77
all 8281
imp 8282 77
imp 153 8283
all 8284
imp 8285 77
imp 148 8286
imp 8287 77
imp 8288 77
imp 89 8289
imp 8290 77
imp 8291 77
all 8292
imp 8293 77
imp 8294 77
all 8295
imp 8296 77
imp 8297 626
imp 8298 77
imp 8299 77
imp 131 8300
imp 8301 77
imp 8302 77
all 8303
imp 8304 77
imp 8305 77
all 8306
imp 8307 77
imp 2651 8308
all 8309
imp 8310 77
imp 2646 8311
imp 8312 77
imp 8313 77
imp 89 8314
imp 8315 77
imp 8316 77
all 8317
imp 8318 77
imp 8319 77
all 8320
imp 8321 77
imp 8322 1747
imp 8229 8323
all 8324
all 8325
* 5 2681
s 8327
+ 8328 1
= 8329 236
imp 8330 77
all 8331
imp 8332 77
+ 241 8327
= 93 8334
imp 8335 77
all 8336
imp 8337 77
imp 8338 77
imp 8333 8339
imp 8340 77
imp 230 8341
imp 506 8342
all 8343
all 8344
imp 8345 538
imp 8346 77
imp 8347 77
imp 210 8348
imp 8349 77
imp 8350 77
all 8351
imp 8352 77
imp 8353 77
all 8354
imp 8355 77
imp 8356 7614
imp 8357 77
imp 8358 77
imp 502 8359
imp 8360 77
imp 8361 77
imp 7596 8362
imp 8363 77
imp 8364 77
imp 7531 8365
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
imp 8376 77
all 8377
imp 8378 77
imp 8379 77
all 8380
imp 8381 77
imp 7516 8382
imp 8383 7644
imp 8384 77
imp 8385 626
imp 8386 77
imp 8387 77
imp 131 8388
imp 8389 77
imp 8390 77
all 8391
imp 8392 77
imp 8393 77
all 8394
imp 8395 77
imp 1367 8396
all 8397
imp 8398 77
imp 1363 8399
imp 8400 77
imp 8401 77
imp 89 8402
imp 8403 77
imp 8404 77
all 8405
imp 8406 77
imp 8407 77
all 8408
imp 8409 77
imp 8410 626
imp 8411 77
imp 8412 77
imp 131 8413
imp 8414 77
imp 8415 77
all 8416
imp 8417 77
imp 8418 77
all 8419
imp 8420 77
imp 1351 8421
all 8422
imp 8423 77
imp 1347 8424
imp 8425 77
imp 8426 77
imp 89 8427
imp 8428 77
imp 8429 77
all 8430
imp 8431 77
imp 8432 77
all 8433
imp 8434 77
= 689 257
imp 8436 77
all 8437
imp 8438 77
= 395 2691
imp 8440 77
all 8441
imp 8442 77
= 698 2449
imp 8443 8444
= 7523 154
imp 8446 77
all 8447
imp 8448 77
imp 8449 180
imp 8450 77
imp 8445 8451
imp 8452 77
= 7532 154
imp 8454 77
all 8455
imp 8456 77
imp 8457 191
= 400 2902
imp 7575 717
imp 8460 77
imp 8461 77
imp 8459 8462
imp 8463 77
imp 8464 77
all 8465
imp 8466 77
imp 8467 77
all 8468
imp 8469 77
imp 8470 77
all 8471
imp 8472 77
imp 8473 77
all 8474
imp 8475 77
imp 8443 8476
imp 8477 77
imp 8458 8478
imp 8479 77
imp 777 8342
all 8481
all 8482
imp 8483 797
imp 8484 77
imp 8485 77
imp 210 8486
imp 8487 77
imp 8488 77
all 8489
imp 8490 77
imp 8491 77
all 8492
imp 8493 77
imp 8494 4813
imp 8495 77
imp 8496 77
imp 772 8497
imp 8498 77
imp 8499 77
imp 8480 8500
imp 8501 77
imp 8502 77
imp 8453 8503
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
imp 8514 77
all 8515
imp 8516 77
imp 8517 77
all 8518
imp 8519 77
imp 8439 8520
imp 8439 77
imp 8522 603
imp 8523 77
imp 8521 8524
imp 8525 77
imp 8526 626
imp 8527 77
imp 8528 77
imp 131 8529
imp 8530 77
imp 8531 77
all 8532
imp 8533 77
imp 8534 77
all 8535
imp 8536 77
imp 153 8537
all 8538
imp 8539 77
imp 148 8540
imp 8541 77
imp 8542 77
imp 89 8543
imp 8544 77
imp 8545 77
all 8546
imp 8547 77
imp 8548 77
all 8549
imp 8550 77
imp 8551 626
imp 8552 77
imp 8553 77
imp 131 8554
imp 8555 77
imp 8556 77
all 8557
imp 8558 77
imp 8559 77
all 8560
imp 8561 77
imp 1587 8562
all 8563
imp 8564 77
imp 345 8565
imp 8566 77
imp 8567 77
imp 89 8568
imp 8569 77
imp 8570 77
all 8571
imp 8572 77
imp 8573 77
all 8574
imp 8575 77
imp 8576 1747
imp 8435 8577
all 8578
all 8579
all 8580
= 157 1405
imp 8582 77
all 8583
imp 8584 77
= 164 2440
imp 8586 77
all 8587
imp 8588 77
= 171 2691
imp 8589 8590
+ 2440 1
= 8592 163
imp 8593 77
all 8594
imp 8595 77
imp 8596 180
imp 8597 77
imp 8591 8598
imp 8599 77
+ 2910 1
= 8601 163
imp 8602 77
all 8603
imp 8604 77
imp 8605 191
= 194 3121
v n40
s 8608
= 116 8609
imp 8610 77
all 8611
imp 8612 77
imp 8613 250
all 8614
all 8615
s 5474
* 8617 5
s 8618
= 255 8619
imp 8620 77
all 8621
imp 8622 77
* 1 8619
+ 8624 110
= 17 8625
imp 8626 77
all 8627
imp 8628 77
imp 8629 77
imp 8623 8630
imp 8631 77
imp 8632 77
imp 8616 8633
imp 8634 77
imp 8635 77
imp 210 8636
imp 8637 77
imp 8638 77
all 8639
imp 8640 77
imp 8641 77
all 8642
imp 8643 77
imp 8644 367
imp 8645 77
imp 8646 77
imp 8607 8647
imp 8648 77
imp 8649 77
all 8650
imp 8651 77
imp 8652 77
all 8653
imp 8654 77
imp 8655 77
all 8656
imp 8657 77
imp 8658 77
all 8659
imp 8660 77
imp 8589 8661
imp 8662 77
imp 8606 8663
imp 8664 77
imp 1483 7819
imp 8666 77
imp 8667 77
imp 502 8668
imp 8669 77
imp 8670 77
imp 8665 8671
imp 8672 77
imp 8673 77
imp 8600 8674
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
imp 8685 77
all 8686
imp 8687 77
imp 8688 77
all 8689
imp 8690 77
imp 8585 8691
imp 8585 77
imp 8693 603
imp 8694 77
imp 8692 8695
imp 8696 77
imp 8697 626
imp 8698 77
imp 8699 77
imp 131 8700
imp 8701 77
imp 8702 77
all 8703
imp 8704 77
imp 8705 77
all 8706
imp 8707 77
imp 1367 8708
all 8709
imp 8710 77
imp 1363 8711
imp 8712 77
imp 8713 77
imp 89 8714
imp 8715 77
imp 8716 77
all 8717
imp 8718 77
imp 8719 77
all 8720
imp 8721 77
imp 8722 626
imp 8723 77
imp 8724 77
imp 131 8725
imp 8726 77
imp 8727 77
all 8728
imp 8729 77
imp 8730 77
all 8731
imp 8732 77
imp 1351 8733
all 8734
imp 8735 77
imp 1347 8736
imp 8737 77
imp 8738 77
imp 89 8739
imp 8740 77
imp 8741 77
all 8742
imp 8743 77
imp 8744 77
all 8745
imp 8746 77
= 689 1405
imp 8748 77
all 8749
imp 8750 77
= 395 2440
imp 8752 77
all 8753
imp 8754 77
= 698 2691
imp 8755 8756
= 8592 154
imp 8758 77
all 8759
imp 8760 77
imp 8761 180
imp 8762 77
imp 8757 8763
imp 8764 77
= 8601 154
imp 8766 77
all 8767
imp 8768 77
imp 8769 191
= 400 3121
imp 8644 717
imp 8772 77
imp 8773 77
imp 8771 8774
imp 8775 77
imp 8776 77
all 8777
imp 8778 77
imp 8779 77
all 8780
imp 8781 77
imp 8782 77
all 8783
imp 8784 77
imp 8785 77
all 8786
imp 8787 77
imp 8755 8788
imp 8789 77
imp 8770 8790
imp 8791 77
imp 1646 4918
imp 8793 77
imp 8794 77
imp 772 8795
imp 8796 77
imp 8797 77
imp 8792 8798
imp 8799 77
imp 8800 77
imp 8765 8801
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
imp 8812 77
all 8813
imp 8814 77
imp 8815 77
all 8816
imp 8817 77
imp 8751 8818
imp 8751 77
imp 8820 603
imp 8821 77
imp 8819 8822
imp 8823 77
imp 8824 626
imp 8825 77
imp 8826 77
imp 131 8827
imp 8828 77
imp 8829 77
all 8830
imp 8831 77
imp 8832 77
all 8833
imp 8834 77
imp 153 8835
all 8836
imp 8837 77
imp 148 8838
imp 8839 77
imp 8840 77
imp 89 8841
imp 8842 77
imp 8843 77
all 8844
imp 8845 77
imp 8846 77
all 8847
imp 8848 77
imp 8849 626
imp 8850 77
imp 8851 77
imp 131 8852
imp 8853 77
imp 8854 77
all 8855
imp 8856 77
imp 8857 77
all 8858
imp 8859 77
imp 1587 8860
all 8861
imp 8862 77
imp 345 8863
imp 8864 77
imp 8865 77
imp 89 8866
imp 8867 77
imp 8868 77
all 8869
imp 8870 77
imp 8871 77
all 8872
imp 8873 77
imp 8874 1747
imp 8747 8875
all 8876
all 8877
all 8878
all 8879
* 550 2901
s 8881
= 7 8882
imp 8883 77
all 8884
imp 8885 77
* 1 8882
+ 8887 5
= 3120 8888
imp 8889 77
all 8890
imp 8891 77
imp 8892 77
imp 8886 8893
imp 8894 77
imp 8895 571
imp 8896 77
imp 8897 77
imp 1483 8898
imp 8899 77
imp 8900 77
imp 502 8901
imp 8902 77
imp 8903 77
imp 1453 8904
imp 8905 77
imp 8906 77
imp 1386 8907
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
imp 8918 77
all 8919
imp 8920 77
imp 8921 77
all 8922
imp 8923 77
imp 1371 8924
imp 8925 1531
imp 8926 77
imp 8927 626
imp 8928 77
imp 8929 77
imp 131 8930
imp 8931 77
imp 8932 77
all 8933
imp 8934 77
imp 8935 77
all 8936
imp 8937 77
imp 1367 8938
all 8939
imp 8940 77
imp 1363 8941
imp 8942 77
imp 8943 77
imp 89 8944
imp 8945 77
imp 8946 77
all 8947
imp 8948 77
imp 8949 77
all 8950
imp 8951 77
imp 8952 626
imp 8953 77
imp 8954 77
imp 131 8955
imp 8956 77
imp 8957 77
all 8958
imp 8959 77
imp 8960 77
all 8961
imp 8962 77
imp 1351 8963
all 8964
imp 8965 77
imp 1347 8966
imp 8967 77
imp 8968 77
imp 89 8969
imp 8970 77
imp 8971 77
all 8972
imp 8973 77
imp 8974 77
all 8975
imp 8976 77
* 809 2901
s 8978
= 7 8979
imp 8980 77
all 8981
imp 8982 77
* 1 8979
+ 8984 5
= 3120 8985
imp 8986 77
all 8987
imp 8988 77
imp 8989 77
imp 8983 8990
imp 8991 77
imp 8992 571
imp 8993 77
imp 8994 77
imp 1646 8995
imp 8996 77
imp 8997 77
imp 772 8998
imp 8999 77
imp 9000 77
imp 1632 9001
imp 9002 77
imp 9003 77
imp 1605 9004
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
imp 9015 77
all 9016
imp 9017 77
imp 9018 77
all 9019
imp 9020 77
imp 1591 9021
imp 9022 1694
imp 9023 77
imp 9024 626
imp 9025 77
imp 9026 77
imp 131 9027
imp 9028 77
imp 9029 77
all 9030
imp 9031 77
imp 9032 77
all 9033
imp 9034 77
imp 153 9035
all 9036
imp 9037 77
imp 148 9038
imp 9039 77
imp 9040 77
imp 89 9041
imp 9042 77
imp 9043 77
all 9044
imp 9045 77
imp 9046 77
all 9047
imp 9048 77
imp 9049 626
imp 9050 77
imp 9051 77
imp 131 9052
imp 9053 77
imp 9054 77
all 9055
imp 9056 77
imp 9057 77
all 9058
imp 9059 77
imp 1587 9060
all 9061
imp 9062 77
imp 345 9063
imp 9064 77
imp 9065 77
imp 89 9066
imp 9067 77
imp 9068 77
all 9069
imp 9070 77
imp 9071 77
all 9072
imp 9073 77
imp 9074 1747
imp 8977 9075
all 9076
all 9077
all 9078
all 9079
all 9080
= 3857 1491
imp 9082 77
all 9083
imp 9084 77
imp 9085 77
imp 1489 9086
imp 9087 77
imp 9088 571
imp 9089 77
imp 9090 77
imp 1483 9091
imp 9092 77
imp 9093 77
imp 502 9094
imp 9095 77
imp 9096 77
imp 1453 9097
imp 9098 77
imp 9099 77
imp 1386 9100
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
imp 9111 77
all 9112
imp 9113 77
imp 9114 77
all 9115
imp 9116 77
imp 1371 9117
imp 9118 1531
imp 9119 77
imp 9120 626
imp 9121 77
imp 9122 77
imp 131 9123
imp 9124 77
imp 9125 77
all 9126
imp 9127 77
imp 9128 77
all 9129
imp 9130 77
imp 1367 9131
all 9132
imp 9133 77
imp 1363 9134
imp 9135 77
imp 9136 77
imp 89 9137
imp 9138 77
imp 9139 77
all 9140
imp 9141 77
imp 9142 77
all 9143
imp 9144 77
imp 9145 626
imp 9146 77
imp 9147 77
imp 131 9148
imp 9149 77
imp 9150 77
all 9151
imp 9152 77
imp 9153 77
all 9154
imp 9155 77
imp 1351 9156
all 9157
imp 9158 77
imp 1347 9159
imp 9160 77
imp 9161 77
imp 89 9162
imp 9163 77
imp 9164 77
all 9165
imp 9166 77
imp 9167 77
all 9168
imp 9169 77
= 3857 1654
imp 9171 77
all 9172
imp 9173 77
imp 9174 77
imp 1652 9175
imp 9176 77
imp 9177 571
imp 9178 77
imp 9179 77
imp 1646 9180
imp 9181 77
imp 9182 77
imp 772 9183
imp 9184 77
imp 9185 77
imp 1632 9186
imp 9187 77
imp 9188 77
imp 1605 9189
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
imp 9200 77
all 9201
imp 9202 77
imp 9203 77
all 9204
imp 9205 77
imp 1591 9206
imp 9207 1694
imp 9208 77
imp 9209 626
imp 9210 77
imp 9211 77
imp 131 9212
imp 9213 77
imp 9214 77
all 9215
imp 9216 77
imp 9217 77
all 9218
imp 9219 77
imp 153 9220
all 9221
imp 9222 77
imp 148 9223
imp 9224 77
imp 9225 77
imp 89 9226
imp 9227 77
imp 9228 77
all 9229
imp 9230 77
imp 9231 77
all 9232
imp 9233 77
imp 9234 626
imp 9235 77
imp 9236 77
imp 131 9237
imp 9238 77
imp 9239 77
all 9240
imp 9241 77
imp 9242 77
all 9243
imp 9244 77
imp 1587 9245
all 9246
imp 9247 77
imp 345 9248
imp 9249 77
imp 9250 77
imp 89 9251
imp 9252 77
imp 9253 77
all 9254
imp 9255 77
imp 9256 77
all 9257
imp 9258 77
imp 9259 1747
imp 9170 9260
all 9261
all 9262
all 9263
all 9264
all 9265
all 9266
mp 1757 3482 3482
spec 1756 163 9268
spec 9267 170 9269
spec 9081 409 9270
spec 8880 1760 9271
spec 8581 409 9272
spec 8326 409 9273
spec 8215 17 9274
spec 8162 1 9275
mp 5885 9276 3482
mp 5229 9277 3482
refl 17
law 9279
subst 8121 17 1 9278 9280
refl 1
law 9282
subst 8120 1 17 9281 9283
+ 90 5820
+ 1760 9285
+ 9286 154
= 9287 1
* 93 132
* 132 149
* 93 9290
+ 9291 5805
+ 9289 9292
+ 17 9293
= 1 8118
= 8118 1
+ 17 5805
+ 9289 9291
+ 9297 9298
+ 154 1760
+ 90 9300
* 110 149
* 149 170
* 110 9303
+ 9302 9304
+ 9301 9305
= 9306 1
+ 5805 9298
+ 17 9308
+ 9300 9305
+ 90 9310
= 9311 1759
= 9310 1
+ 9291 154
+ 9289 9314
+ 358 9315
+ 9304 1760
+ 9302 9317
+ 154 9318
= 9319 1
+ 358 9314
+ 9289 9321
+ 154 9317
+ 9302 9323
+ 9302 1
= 9324 9325
+ 9304 1
+ 154 9327
+ 9304 395
= 9328 9329
+ 1760 8
+ 5 6917
= 9331 9332
all 9333
spec 34 358 3482
spec 9334 9291 9335
spec 9330 154 9336
refl 9322
law 9338
subst 9326 9321 9292 9337 9339
+ 154 9325
+ 9302 395
= 9341 9342
spec 9334 9289 9335
spec 9343 9314 9344
subst 9320 9322 9293 9340 9345
+ 154 9298
+ 358 9347
+ 1760 9305
+ 154 9349
= 9350 395
= 9349 1
+ 154 9291
+ 9289 9353
+ 1760 9304
+ 9302 9355
= 9356 9325
= 6917 5828
spec 15 154 3482
spec 9358 9291 9359
refl 9354
law 9361
subst 9357 9353 9314 9360 9362
+ 1760 9325
+ 9302 6917
= 9364 9365
+ 132 8
+ 132 1
+ 5 9368
= 9367 9369
all 9370
spec 34 154 3482
spec 9371 9289 9372
spec 9366 9291 9373
subst 9352 9354 9315 9363 9374
refl 9348
law 9376
subst 9351 9347 9315 9375 9377
+ 9300 1
+ 154 6917
= 9379 9380
+ 1760 5
+ 9382 1
= 9383 9331
all 9384
spec 23 358 3482
spec 9385 154 9386
spec 9381 9298 9387
subst 9313 9348 9316 9378 9388
subst 9313 9316 9293 9346 9389
refl 9309
law 9391
subst 9312 9308 9293 9390 9392
+ 9301 1
+ 90 9379
= 9394 9395
+ 93 5
+ 9397 1
+ 93 8
= 9398 9399
all 9400
spec 23 17 3482
spec 9401 5805 9402
spec 9396 9298 9403
subst 9307 9309 9294 9393 9404
+ 9297 5802
+ 9301 5820
= 9407 9394
= 5820 1
+ 132 9290
* 9410 93
+ 149 9303
* 9412 110
= 9413 1
* 132 93
* 9290 93
+ 9415 9416
* 149 110
* 9303 110
+ 9418 9419
= 9420 1
+ 9289 9416
+ 9302 9419
= 9423 9325
= 9419 1
* 93 149
* 132 9426
* 110 170
* 149 9428
= 9429 1
* 9289 149
* 9302 1
* 149 1
* 110 9433
= 9432 9434
* 329 5
* 9436 1
* 329 44
= 9437 9438
all 9439
spec 71 93 3482
spec 9440 132 9441
spec 9435 149 9442
* 9415 149
* 9418 170
* 1 170
= 9445 9446
* 1 149
= 9433 9448
spec 51 132 3482
spec 9449 93 9450
refl 9444
law 9452
subst 9447 9415 9289 9451 9453
= 1 9445
* 9418 1
* 110 1
* 149 9457
= 9456 9458
* 170 5
* 9460 1
* 170 44
= 9461 9462
all 9463
spec 71 132 3482
spec 9464 93 9465
spec 9459 149 9466
subst 9455 9444 9427 9467 9453
subst 9430 9444 9431 9454 9468
subst 9430 9431 9291 9443 9469
* 149 93
* 132 9471
* 170 110
* 149 9473
= 9474 9433
* 170 1
= 9476 9446
spec 51 149 3482
spec 9477 93 9478
refl 9472
law 9480
subst 9475 9471 9426 9479 9481
* 9303 1
* 149 9476
= 9483 9484
spec 9464 149 9465
spec 9485 93 9486
subst 9425 9472 9427 9482 9487
subst 9425 9427 9291 9470 9488
refl 9422
law 9490
subst 9424 9416 9291 9489 9491
+ 1 9419
= 9420 9493
refl 9417
law 9495
subst 9494 9415 9289 9451 9496
subst 9421 9422 9298 9492 9497
* 9412 1
+ 9433 9483
= 9499 9500
+ 170 5
* 9502 1
+ 9476 44
= 9503 9504
all 9505
spec 65 132 3482
spec 9506 9290 9507
spec 9501 93 9508
subst 9414 9417 9298 9498 9509
* 1 110
= 5820 9511
= 5819 1
+ 39 149
* 9514 132
+ 39 170
* 9516 149
= 9517 1
* 39 132
* 149 132
+ 9519 9520
* 39 149
* 170 149
+ 9522 9523
= 9524 1
+ 132 9520
+ 149 9523
+ 149 1
= 9527 9528
spec 9477 132 9478
refl 9526
law 9531
subst 9529 9520 9290 9530 9532
+ 1 9523
= 9524 9534
spec 41 132 3482
refl 9521
law 9537
subst 9535 9519 132 9536 9538
subst 9525 9526 9410 9533 9539
* 9516 1
+ 40 9476
= 9541 9542
+ 39 5
* 9544 1
+ 40 44
= 9545 9546
all 9547
spec 65 39 3482
spec 9548 149 9549
spec 9543 132 9550
subst 9518 9521 9410 9540 9551
= 5819 9448
= 1262 1
+ 149 39
+ 170 1
+ 1 170
= 9556 9557
spec 15 149 3482
spec 9558 39 9559
+ 170 39
= 1 9561
= 9561 1
+ 149 0
s 9564
+ 170 0
s 9566
s 1
= 9567 9568
add0 149
law 9570
refl 9565
law 9572
subst 9569 9564 149 9571 9573
addS 149 0
law 9575
subst 9563 9565 409 9574 9576
refl 9555
law 9578
subst 9562 9555 409 9577 9579
subst 9554 9555 9514 9560 9580
refl 5801
law 9582
subst 9553 409 9514 9581 9583
subst 9513 9515 9410 9552 9584
refl 5802
law 9586
subst 9512 5801 9410 9585 9587
subst 9409 9411 9298 9510 9588
refl 9406
law 9590
subst 9408 5802 9298 9589 9591
= 8118 8114
= 8117 1
+ 17 358
+ 9595 154
+ 687 1
+ 90 395
= 9597 9598
spec 9401 358 9402
spec 9599 154 9600
= 8117 5828
+ 1 154
= 395 9603
spec 15 358 3482
spec 9604 17 9605
refl 5826
law 9607
subst 9602 5825 9595 9606 9608
subst 9594 9596 9297 9601 9609
refl 5827
law 9611
subst 9593 5826 9297 9610 9612
subst 9296 9406 9299 9592 9613
subst 9296 9299 9294 9405 9614
subst 9295 5827 9294 9615 9612
+ 17 9315
+ 9617 358
+ 90 9318
+ 9619 154
= 9620 1
+ 9315 358
+ 17 9622
+ 9318 154
+ 90 9624
= 9625 1759
= 9624 1
+ 9314 358
+ 9289 9628
+ 9317 154
+ 9302 9630
= 9631 9325
= 9630 1
+ 154 358
+ 9291 9634
+ 1760 154
+ 9304 9636
= 9637 9327
spec 9358 358 9359
refl 9635
law 9640
subst 9638 9634 5805 9639 9641
+ 9317 1
+ 9304 6917
= 9643 9644
* 170 163
* 329 9646
+ 9647 5
+ 9648 1
+ 9647 8
= 9649 9650
all 9651
spec 23 9291 3482
spec 9652 154 9653
spec 9645 358 9654
subst 9633 9635 9292 9642 9655
refl 9629
law 9657
subst 9632 9628 9292 9656 9658
+ 9318 1
+ 9302 9643
= 9660 9661
* 329 170
+ 9663 5
+ 9664 1
+ 9663 8
= 9665 9666
all 9667
spec 23 9289 3482
spec 9668 9314 9669
spec 9662 358 9670
subst 9627 9629 9293 9659 9671
refl 9623
law 9673
subst 9626 9622 9293 9672 9674
+ 9619 1
+ 90 9660
= 9676 9677
spec 9401 9315 9402
spec 9678 358 9679
subst 9621 9623 9294 9675 9680
= 9287 9603
+ 17 5802
+ 154 9683
= 9286 1
+ 17 9298
+ 154 9686
+ 90 9305
+ 1760 9688
= 9689 1
+ 17 9347
+ 90 9349
= 9692 1759
refl 9691
law 9694
subst 9693 9347 9315 9375 9695
+ 1760 1759
+ 90 6917
= 9697 9698
spec 9371 17 9372
spec 9699 9298 9700
subst 9690 9691 9617 9696 9701
= 9286 6917
= 9285 1759
refl 9683
law 9705
subst 9704 5802 9298 9589 9706
refl 9684
law 9708
subst 9703 9683 9686 9707 9709
subst 9685 9687 9617 9702 9710
+ 9684 358
refl 9712
law 9713
subst 9682 9684 9617 9711 9714
subst 9288 9618 9294 9681 9715
subst 9288 9294 5827 9616 9716
subst 8119 17 1 9284 9717
subst 5824 5827 5803 8113 9718
+ 6917 154
= 9720 5823
= 1 17
= 293 5115
imp 9723 77
all 9724
imp 9725 77
+ 5120 93
= 17 9727
imp 9728 77
all 9729
imp 9730 77
imp 9731 77
imp 9726 9732
imp 9733 77
imp 5132 4514
all 9735
imp 9736 77
imp 9734 9737
imp 9738 77
imp 9739 77
imp 89 9740
imp 9741 77
imp 9742 77
all 9743
imp 9744 77
imp 9745 77
all 9746
imp 9747 77
* 5 444
s 9749
+ 9750 1
= 9751 236
imp 9752 77
all 9753
imp 9754 77
+ 241 9749
= 93 9756
imp 9757 77
all 9758
imp 9759 77
imp 9760 77
imp 9755 9761
imp 9762 77
imp 230 9763
imp 440 9764
all 9765
all 9766
+ 920 1
= 9768 447
imp 9769 77
all 9770
imp 9771 77
+ 452 358
= 17 9773
imp 9774 77
all 9775
imp 9776 77
imp 9777 77
imp 9772 9778
imp 9779 77
imp 9780 77
imp 9767 9781
imp 9782 77
imp 9783 77
imp 210 9784
imp 9785 77
imp 9786 77
all 9787
imp 9788 77
imp 9789 77
all 9790
imp 9791 77
= 1759 781
imp 9793 77
all 9794
imp 9795 77
* 254 2172
s 9797
= 116 9798
imp 9799 77
all 9800
imp 9801 77
* 1 9798
+ 9803 17
= 256 9804
imp 9805 77
all 9806
imp 9807 77
imp 9808 77
imp 9802 9809
imp 9810 77
imp 9811 1887
imp 9812 77
imp 9813 77
all 9814
imp 9815 77
imp 9816 77
all 9817
imp 9818 77
imp 9819 626
imp 9820 77
imp 9821 77
imp 131 9822
imp 9823 77
imp 9824 77
all 9825
imp 9826 77
imp 9827 77
all 9828
imp 9829 77
imp 1351 9830
all 9831
imp 9832 77
imp 1347 9833
imp 9834 77
imp 9835 77
imp 89 9836
imp 9837 77
imp 9838 77
all 9839
imp 9840 77
imp 9841 77
all 9842
imp 9843 77
* 254 195
s 9845
= 116 9846
imp 9847 77
all 9848
imp 9849 77
* 1 9846
+ 9851 17
= 1394 9852
imp 9853 77
all 9854
imp 9855 77
imp 9856 77
imp 9850 9857
imp 9858 77
imp 9859 1887
imp 9860 77
imp 9861 77
all 9862
imp 9863 77
imp 9864 77
all 9865
imp 9866 77
imp 9867 626
imp 9868 77
imp 9869 77
imp 131 9870
imp 9871 77
imp 9872 77
all 9873
imp 9874 77
imp 9875 77
all 9876
imp 9877 77
imp 1351 9878
all 9879
imp 9880 77
imp 1932 9881
imp 9882 77
imp 9883 77
imp 89 9884
imp 9885 77
imp 9886 77
all 9887
imp 9888 77
imp 9889 77
all 9890
imp 9891 77
+ 1 163
= 5 9893
imp 1981 9894
imp 9895 1987
imp 9896 77
imp 9892 9897
imp 9844 9898
imp 9796 9899
all 9900
all 9901
all 9902
= 1759 1801
imp 9904 77
all 9905
imp 9906 77
* 254 256
s 9908
= 116 9909
imp 9910 77
all 9911
imp 9912 77
* 1 9909
+ 9914 17
= 1404 9915
imp 9916 77
all 9917
imp 9918 77
imp 9919 77
imp 9913 9920
imp 9921 77
imp 9922 1887
imp 9923 77
imp 9924 77
all 9925
imp 9926 77
imp 9927 77
all 9928
imp 9929 77
imp 9930 626
imp 9931 77
imp 9932 77
imp 131 9933
imp 9934 77
imp 9935 77
all 9936
imp 9937 77
imp 9938 77
all 9939
imp 9940 77
imp 1351 9941
all 9942
imp 9943 77
imp 1347 9944
imp 9945 77
imp 9946 77
imp 89 9947
imp 9948 77
imp 9949 77
all 9950
imp 9951 77
imp 9952 77
all 9953
imp 9954 77
* 254 1394
s 9956
= 116 9957
imp 9958 77
all 9959
imp 9960 77
* 1 9957
+ 9962 17
= 2172 9963
imp 9964 77
all 9965
imp 9966 77
imp 9967 77
imp 9961 9968
imp 9969 77
imp 9970 1887
imp 9971 77
imp 9972 77
all 9973
imp 9974 77
imp 9975 77
all 9976
imp 9977 77
imp 9978 626
imp 9979 77
imp 9980 77
imp 131 9981
imp 9982 77
imp 9983 77
all 9984
imp 9985 77
imp 9986 77
all 9987
imp 9988 77
imp 1351 9989
all 9990
imp 9991 77
imp 1932 9992
imp 9993 77
imp 9994 77
imp 89 9995
imp 9996 77
imp 9997 77
all 9998
imp 9999 77
imp 10000 77
all 10001
imp 10002 77
+ 1 444
= 5 10004
imp 1981 10005
imp 10006 1987
imp 10007 77
imp 10003 10008
imp 9955 10009
imp 9907 10010
all 10011
all 10012
all 10013
* 5 158
s 10015
+ 10016 1
= 10017 236
imp 10018 77
all 10019
imp 10020 77
+ 241 10015
= 93 10022
imp 10023 77
all 10024
imp 10025 77
imp 10026 77
imp 10021 10027
imp 10028 77
imp 230 10029
imp 777 10030
all 10031
all 10032
= 5886 783
imp 10034 77
all 10035
imp 10036 77
+ 788 154
= 17 10038
imp 10039 77
all 10040
imp 10041 77
imp 10042 77
imp 10037 10043
imp 10044 77
imp 10045 77
imp 10033 10046
imp 10047 77
imp 10048 77
imp 210 10049
imp 10050 77
imp 10051 77
all 10052
imp 10053 77
imp 10054 77
all 10055
imp 10056 77
= 255 6110
imp 10058 77
all 10059
imp 10060 77
+ 6115 110
= 17 10062
imp 10063 77
all 10064
imp 10065 77
imp 10066 77
imp 10061 10067
imp 10068 77
imp 5251 4667
all 10070
imp 10071 77
imp 5247 10072
imp 10073 77
imp 10074 77
imp 89 10075
imp 10076 77
imp 10077 77
all 10078
imp 10079 77
imp 10080 77
all 10081
imp 10082 77
imp 10083 626
imp 10084 77
imp 10085 77
imp 131 10086
imp 10087 77
imp 10088 77
all 10089
imp 10090 77
imp 10091 77
all 10092
imp 10093 77
imp 6127 10094
all 10095
imp 10096 77
imp 10069 10097
imp 10098 77
imp 10099 77
imp 89 10100
imp 10101 77
imp 10102 77
all 10103
imp 10104 77
imp 10105 77
all 10106
imp 10107 77
= 17 8114
imp 8159 10109
imp 10108 10110
imp 10057 10111
imp 10014 10112
= 1759 1171
imp 10114 77
all 10115
imp 10116 77
* 254 1404
s 10118
= 116 10119
imp 10120 77
all 10121
imp 10122 77
* 1 10119
+ 10124 17
= 211 10125
imp 10126 77
all 10127
imp 10128 77
imp 10129 77
imp 10123 10130
imp 10131 77
imp 10132 1887
imp 10133 77
imp 10134 77
all 10135
imp 10136 77
imp 10137 77
all 10138
imp 10139 77
imp 10140 626
imp 10141 77
imp 10142 77
imp 131 10143
imp 10144 77
imp 10145 77
all 10146
imp 10147 77
imp 10148 77
all 10149
imp 10150 77
imp 1351 10151
all 10152
imp 10153 77
imp 1347 10154
imp 10155 77
imp 10156 77
imp 89 10157
imp 10158 77
imp 10159 77
all 10160
imp 10161 77
imp 10162 77
all 10163
imp 10164 77
imp 1932 9833
imp 10166 77
imp 10167 77
imp 89 10168
imp 10169 77
imp 10170 77
all 10171
imp 10172 77
imp 10173 77
all 10174
imp 10175 77
+ 1 158
= 5 10177
imp 1981 10178
imp 10179 1987
imp 10180 77
imp 10176 10181
imp 10165 10182
imp 10117 10183
all 10184
all 10185
all 10186
* 5 193
s 10188
+ 10189 1
= 10190 236
imp 10191 77
all 10192
imp 10193 77
+ 241 10188
= 93 10195
imp 10196 77
all 10197
imp 10198 77
imp 10199 77
imp 10194 10200
imp 10201 77
imp 230 10202
imp 1797 10203
all 10204
all 10205
= 6283 1803
imp 10207 77
all 10208
imp 10209 77
+ 1808 1760
= 17 10211
imp 10212 77
all 10213
imp 10214 77
imp 10215 77
imp 10210 10216
imp 10217 77
imp 10218 77
imp 10206 10219
imp 10220 77
imp 10221 77
imp 210 10222
imp 10223 77
imp 10224 77
all 10225
imp 10226 77
imp 10227 77
all 10228
imp 10229 77
imp 5363 4813
imp 10231 77
imp 10232 77
imp 772 10233
imp 10234 77
imp 10235 77
imp 4795 10236
imp 10237 77
imp 10238 77
imp 4729 10239
imp 10240 77
imp 10241 77
all 10242
imp 10243 77
imp 10244 77
all 10245
imp 10246 77
imp 10247 77
all 10248
imp 10249 77
imp 10250 77
all 10251
imp 10252 77
imp 10253 77
all 10254
imp 10255 77
imp 4714 10256
imp 10257 4843
imp 10258 77
imp 10259 626
imp 10260 77
imp 10261 77
imp 131 10262
imp 10263 77
imp 10264 77
all 10265
imp 10266 77
imp 10267 77
all 10268
imp 10269 77
imp 6775 10270
all 10271
imp 10272 77
imp 6771 10273
imp 10274 77
imp 10275 77
imp 89 10276
imp 10277 77
imp 10278 77
all 10279
imp 10280 77
imp 10281 77
all 10282
imp 10283 77
imp 10284 626
imp 10285 77
imp 10286 77
imp 131 10287
imp 10288 77
imp 10289 77
all 10290
imp 10291 77
imp 10292 77
all 10293
imp 10294 77
imp 2410 10295
all 10296
imp 10297 77
imp 6678 10298
imp 10299 77
imp 10300 77
imp 89 10301
imp 10302 77
imp 10303 77
all 10304
imp 10305 77
imp 10306 77
all 10307
imp 10308 77
* 550 170
* 10310 329
+ 1 10311
= 5 10312
imp 8212 10313
imp 10309 10314
imp 10230 10315
imp 10187 10316
all 10317
= 1759 2647
imp 10319 77
all 10320
imp 10321 77
* 254 211
s 10323
= 116 10324
imp 10325 77
all 10326
imp 10327 77
* 1 10324
+ 10329 17
= 1396 10330
imp 10331 77
all 10332
imp 10333 77
imp 10334 77
imp 10328 10335
imp 10336 77
imp 10337 1887
imp 10338 77
imp 10339 77
all 10340
imp 10341 77
imp 10342 77
all 10343
imp 10344 77
imp 10345 626
imp 10346 77
imp 10347 77
imp 131 10348
imp 10349 77
imp 10350 77
all 10351
imp 10352 77
imp 10353 77
all 10354
imp 10355 77
imp 1351 10356
all 10357
imp 10358 77
imp 1347 10359
imp 10360 77
imp 10361 77
imp 89 10362
imp 10363 77
imp 10364 77
all 10365
imp 10366 77
imp 10367 77
all 10368
imp 10369 77
imp 1932 9944
imp 10371 77
imp 10372 77
imp 89 10373
imp 10374 77
imp 10375 77
all 10376
imp 10377 77
imp 10378 77
all 10379
imp 10380 77
+ 1 193
= 5 10382
imp 1981 10383
imp 10384 1987
imp 10385 77
imp 10381 10386
imp 10370 10387
imp 10322 10388
all 10389
all 10390
all 10391
= 116 172
imp 10393 77
all 10394
imp 10395 77
imp 10396 1094
all 10397
all 10398
* 1171 5
s 10400
= 255 10401
imp 10402 77
all 10403
imp 10404 77
* 1 10401
+ 10406 110
= 17 10407
imp 10408 77
all 10409
imp 10410 77
imp 10411 77
imp 10405 10412
imp 10413 77
imp 10414 77
imp 10399 10415
imp 10416 77
imp 10417 77
imp 210 10418
imp 10419 77
imp 10420 77
all 10421
imp 10422 77
imp 10423 77
all 10424
imp 10425 77
imp 8243 4918
imp 10427 77
imp 10428 77
imp 772 10429
imp 10430 77
imp 10431 77
imp 5530 10432
imp 10433 77
imp 10434 77
imp 5465 10435
imp 10436 77
imp 10437 77
all 10438
imp 10439 77
imp 10440 77
all 10441
imp 10442 77
imp 10443 77
all 10444
imp 10445 77
imp 10446 77
all 10447
imp 10448 77
imp 10449 77
all 10450
imp 10451 77
imp 5450 10452
imp 10453 5560
imp 10454 77
imp 10455 626
imp 10456 77
imp 10457 77
imp 131 10458
imp 10459 77
imp 10460 77
all 10461
imp 10462 77
imp 10463 77
all 10464
imp 10465 77
imp 7161 10466
all 10467
imp 10468 77
imp 7157 10469
imp 10470 77
imp 10471 77
imp 89 10472
imp 10473 77
imp 10474 77
all 10475
imp 10476 77
imp 10477 77
all 10478
imp 10479 77
imp 10480 626
imp 10481 77
imp 10482 77
imp 131 10483
imp 10484 77
imp 10485 77
all 10486
imp 10487 77
imp 10488 77
all 10489
imp 10490 77
imp 2651 10491
all 10492
imp 10493 77
imp 7064 10494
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
imp 7161 8283
all 10506
imp 10507 77
imp 7157 10508
imp 10509 77
imp 10510 77
imp 89 10511
imp 10512 77
imp 10513 77
all 10514
imp 10515 77
imp 10516 77
all 10517
imp 10518 77
imp 10519 626
imp 10520 77
imp 10521 77
imp 131 10522
imp 10523 77
imp 10524 77
all 10525
imp 10526 77
imp 10527 77
all 10528
imp 10529 77
imp 2651 10530
all 10531
imp 10532 77
imp 2646 10533
imp 10534 77
imp 10535 77
imp 89 10536
imp 10537 77
imp 10538 77
all 10539
imp 10540 77
imp 10541 77
all 10542
imp 10543 77
* 445 163
* 10545 17
+ 1 10546
= 5 10547
imp 10544 10548
imp 10505 10549
imp 10426 10550
imp 10392 10551
all 10552
all 10553
= 1759 294
imp 10555 77
all 10556
imp 10557 77
* 254 1396
s 10559
= 116 10560
imp 10561 77
all 10562
imp 10563 77
* 1 10560
+ 10565 17
= 2448 10566
imp 10567 77
all 10568
imp 10569 77
imp 10570 77
imp 10564 10571
imp 10572 77
imp 10573 1887
imp 10574 77
imp 10575 77
all 10576
imp 10577 77
imp 10578 77
all 10579
imp 10580 77
imp 10581 626
imp 10582 77
imp 10583 77
imp 131 10584
imp 10585 77
imp 10586 77
all 10587
imp 10588 77
imp 10589 77
all 10590
imp 10591 77
imp 1351 10592
all 10593
imp 10594 77
imp 1347 10595
imp 10596 77
imp 10597 77
imp 89 10598
imp 10599 77
imp 10600 77
all 10601
imp 10602 77
imp 10603 77
all 10604
imp 10605 77
imp 1932 10154
imp 10607 77
imp 10608 77
imp 89 10609
imp 10610 77
imp 10611 77
all 10612
imp 10613 77
imp 10614 77
all 10615
imp 10616 77
imp 10617 1989
imp 10606 10618
imp 10558 10619
all 10620
all 10621
all 10622
= 116 165
imp 10624 77
all 10625
imp 10626 77
* 5 1793
s 10628
+ 10629 1
= 10630 236
imp 10631 77
all 10632
imp 10633 77
+ 241 10628
= 93 10635
imp 10636 77
all 10637
imp 10638 77
imp 10639 77
imp 10634 10640
imp 10641 77
imp 230 10642
imp 10627 10643
all 10644
all 10645
* 2647 5
s 10647
= 255 10648
imp 10649 77
all 10650
imp 10651 77
* 1 10648
+ 10653 110
= 17 10654
imp 10655 77
all 10656
imp 10657 77
imp 10658 77
imp 10652 10659
imp 10660 77
imp 10661 77
imp 10646 10662
imp 10663 77
imp 10664 77
imp 210 10665
imp 10666 77
imp 10667 77
all 10668
imp 10669 77
imp 10670 77
all 10671
imp 10672 77
imp 8494 8995
imp 10674 77
imp 10675 77
imp 772 10676
imp 10677 77
imp 10678 77
imp 8480 10679
imp 10680 77
imp 10681 77
imp 8453 10682
imp 10683 77
imp 10684 77
all 10685
imp 10686 77
imp 10687 77
all 10688
imp 10689 77
imp 10690 77
all 10691
imp 10692 77
imp 10693 77
all 10694
imp 10695 77
imp 10696 77
all 10697
imp 10698 77
imp 8439 10699
imp 10700 8524
imp 10701 77
imp 10702 626
imp 10703 77
imp 10704 77
imp 131 10705
imp 10706 77
imp 10707 77
all 10708
imp 10709 77
imp 10710 77
all 10711
imp 10712 77
imp 7512 10713
all 10714
imp 10715 77
imp 7508 10716
imp 10717 77
imp 10718 77
imp 89 10719
imp 10720 77
imp 10721 77
all 10722
imp 10723 77
imp 10724 77
all 10725
imp 10726 77
imp 10727 626
imp 10728 77
imp 10729 77
imp 131 10730
imp 10731 77
imp 10732 77
all 10733
imp 10734 77
imp 10735 77
all 10736
imp 10737 77
imp 3634 10738
all 10739
imp 10740 77
imp 7448 10741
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
imp 7512 8537
all 10753
imp 10754 77
imp 7508 10755
imp 10756 77
imp 10757 77
imp 89 10758
imp 10759 77
imp 10760 77
all 10761
imp 10762 77
imp 10763 77
all 10764
imp 10765 77
imp 10766 626
imp 10767 77
imp 10768 77
imp 131 10769
imp 10770 77
imp 10771 77
all 10772
imp 10773 77
imp 10774 77
all 10775
imp 10776 77
imp 3634 10777
all 10778
imp 10779 77
imp 3630 10780
imp 10781 77
imp 10782 77
imp 89 10783
imp 10784 77
imp 10785 77
all 10786
imp 10787 77
imp 10788 77
all 10789
imp 10790 77
* 781 90
* 10792 17
+ 1 10793
= 5 10794
imp 10791 10795
imp 10752 10796
imp 10673 10797
imp 10623 10798
all 10799
all 10800
all 10801
= 1759 185
imp 10803 77
all 10804
imp 10805 77
* 254 2448
s 10807
= 116 10808
imp 10809 77
all 10810
imp 10811 77
* 1 10808
+ 10813 17
= 2690 10814
imp 10815 77
all 10816
imp 10817 77
imp 10818 77
imp 10812 10819
imp 10820 77
imp 10821 1887
imp 10822 77
imp 10823 77
all 10824
imp 10825 77
imp 10826 77
all 10827
imp 10828 77
imp 10829 626
imp 10830 77
imp 10831 77
imp 131 10832
imp 10833 77
imp 10834 77
all 10835
imp 10836 77
imp 10837 77
all 10838
imp 10839 77
imp 1351 10840
all 10841
imp 10842 77
imp 1347 10843
imp 10844 77
imp 10845 77
imp 89 10846
imp 10847 77
imp 10848 77
all 10849
imp 10850 77
imp 10851 77
all 10852
imp 10853 77
imp 1932 10359
imp 10855 77
imp 10856 77
imp 89 10857
imp 10858 77
imp 10859 77
all 10860
imp 10861 77
imp 10862 77
all 10863
imp 10864 77
imp 10865 1989
imp 10854 10866
imp 10806 10867
all 10868
all 10869
all 10870
imp 289 2015
all 10872
all 10873
= 255 296
imp 10875 77
all 10876
imp 10877 77
+ 301 110
= 17 10879
imp 10880 77
all 10881
imp 10882 77
imp 10883 77
imp 10878 10884
imp 10885 77
imp 10886 77
imp 10874 10887
imp 10888 77
imp 10889 77
imp 210 10890
imp 10891 77
imp 10892 77
all 10893
imp 10894 77
imp 10895 77
all 10896
imp 10897 77
= 293 4352
imp 10899 77
all 10900
imp 10901 77
+ 4357 93
= 17 10903
imp 10904 77
all 10905
imp 10906 77
imp 10907 77
imp 10902 10908
imp 10909 77
* 2431 5
s 10911
= 92 10912
imp 10913 77
all 10914
imp 10915 77
* 1 10912
+ 10917 90
= 17 10918
imp 10919 77
all 10920
imp 10921 77
imp 10922 77
imp 10916 10923
imp 10924 77
= 7 2656
imp 10926 77
all 10927
imp 10928 77
* 809 3120
s 10930
= 7 10931
imp 10932 77
all 10933
imp 10934 77
* 1 10931
+ 10936 5
= 3857 10937
imp 10938 77
all 10939
imp 10940 77
imp 10941 77
imp 10935 10942
imp 10943 77
imp 10944 571
imp 10945 77
imp 10946 77
imp 1646 10947
imp 10948 77
imp 10949 77
imp 772 10950
imp 10951 77
imp 10952 77
imp 8792 10953
imp 10954 77
imp 10955 77
imp 8765 10956
imp 10957 77
imp 10958 77
all 10959
imp 10960 77
imp 10961 77
all 10962
imp 10963 77
imp 10964 77
all 10965
imp 10966 77
imp 10967 77
all 10968
imp 10969 77
imp 10970 77
all 10971
imp 10972 77
imp 8751 10973
imp 10974 8822
imp 10975 77
imp 10976 626
imp 10977 77
imp 10978 77
imp 131 10979
imp 10980 77
imp 10981 77
all 10982
imp 10983 77
imp 10984 77
all 10985
imp 10986 77
imp 10929 10987
all 10988
imp 10989 77
imp 10925 10990
imp 10991 77
imp 10992 77
imp 89 10993
imp 10994 77
imp 10995 77
all 10996
imp 10997 77
imp 10998 77
all 10999
imp 11000 77
imp 11001 626
imp 11002 77
imp 11003 77
imp 131 11004
imp 11005 77
imp 11006 77
all 11007
imp 11008 77
imp 11009 77
all 11010
imp 11011 77
imp 4369 11012
all 11013
imp 11014 77
imp 10910 11015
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
imp 10929 8835
all 11027
imp 11028 77
imp 10925 11029
imp 11030 77
imp 11031 77
imp 89 11032
imp 11033 77
imp 11034 77
all 11035
imp 11036 77
imp 11037 77
all 11038
imp 11039 77
imp 11040 626
imp 11041 77
imp 11042 77
imp 131 11043
imp 11044 77
imp 11045 77
all 11046
imp 11047 77
imp 11048 77
all 11049
imp 11050 77
imp 4369 11051
all 11052
imp 11053 77
imp 4365 11054
imp 11055 77
imp 11056 77
imp 89 11057
imp 11058 77
imp 11059 77
all 11060
imp 11061 77
imp 11062 77
all 11063
imp 11064 77
* 1801 90
* 11066 17
+ 1 11067
= 5 11068
imp 11065 11069
imp 11026 11070
imp 10898 11071
imp 10871 11072
all 11073
all 11074
all 11075
all 11076
* 254 2690
s 11078
= 116 11079
imp 11080 77
all 11081
imp 11082 77
* 1 11079
+ 11084 17
= 2439 11085
imp 11086 77
all 11087
imp 11088 77
imp 11089 77
imp 11083 11090
imp 11091 77
imp 11092 1887
imp 11093 77
imp 11094 77
all 11095
imp 11096 77
imp 11097 77
all 11098
imp 11099 77
imp 11100 626
imp 11101 77
imp 11102 77
imp 131 11103
imp 11104 77
imp 11105 77
all 11106
imp 11107 77
imp 11108 77
all 11109
imp 11110 77
imp 1351 11111
all 11112
imp 11113 77
imp 1347 11114
imp 11115 77
imp 11116 77
imp 89 11117
imp 11118 77
imp 11119 77
all 11120
imp 11121 77
imp 11122 77
all 11123
imp 11124 77
imp 1932 10595
imp 11126 77
imp 11127 77
imp 89 11128
imp 11129 77
imp 11130 77
all 11131
imp 11132 77
imp 11133 77
all 11134
imp 11135 77
imp 11136 1989
imp 11125 11137
imp 1765 11138
all 11139
all 11140
all 11141
* 809 3857
s 11143
= 7 11144
imp 11145 77
all 11146
imp 11147 77
* 1 11144
+ 11149 5
= 4738 11150
imp 11151 77
all 11152
imp 11153 77
imp 11154 77
imp 11148 11155
imp 11156 77
imp 11157 571
imp 11158 77
imp 11159 77
imp 1646 11160
imp 11161 77
imp 11162 77
imp 772 11163
imp 11164 77
imp 11165 77
imp 2165 11166
imp 11167 77
imp 11168 77
imp 2099 11169
imp 11170 77
imp 11171 77
all 11172
imp 11173 77
imp 11174 77
all 11175
imp 11176 77
imp 11177 77
all 11178
imp 11179 77
imp 11180 77
all 11181
imp 11182 77
imp 11183 77
all 11184
imp 11185 77
imp 2089 11186
imp 11187 2214
imp 11188 77
imp 11189 626
imp 11190 77
imp 11191 77
imp 131 11192
imp 11193 77
imp 11194 77
all 11195
imp 11196 77
imp 11197 77
all 11198
imp 11199 77
imp 2085 11200
all 11201
imp 11202 77
imp 2081 11203
imp 11204 77
imp 11205 77
imp 89 11206
imp 11207 77
imp 11208 77
all 11209
imp 11210 77
imp 11211 77
all 11212
imp 11213 77
imp 11214 626
imp 11215 77
imp 11216 77
imp 131 11217
imp 11218 77
imp 11219 77
all 11220
imp 11221 77
imp 11222 77
all 11223
imp 11224 77
imp 2065 11225
all 11226
imp 11227 77
imp 2061 11228
imp 11229 77
imp 11230 77
imp 89 11231
imp 11232 77
imp 11233 77
all 11234
imp 11235 77
imp 11236 77
all 11237
imp 11238 77
imp 2165 9001
imp 11240 77
imp 11241 77
imp 2099 11242
imp 11243 77
imp 11244 77
all 11245
imp 11246 77
imp 11247 77
all 11248
imp 11249 77
imp 11250 77
all 11251
imp 11252 77
imp 11253 77
all 11254
imp 11255 77
imp 11256 77
all 11257
imp 11258 77
imp 2089 11259
imp 11260 2214
imp 11261 77
imp 11262 626
imp 11263 77
imp 11264 77
imp 131 11265
imp 11266 77
imp 11267 77
all 11268
imp 11269 77
imp 11270 77
all 11271
imp 11272 77
imp 2085 11273
all 11274
imp 11275 77
imp 2081 11276
imp 11277 77
imp 11278 77
imp 89 11279
imp 11280 77
imp 11281 77
all 11282
imp 11283 77
imp 11284 77
all 11285
imp 11286 77
imp 11287 626
imp 11288 77
imp 11289 77
imp 131 11290
imp 11291 77
imp 11292 77
all 11293
imp 11294 77
imp 11295 77
all 11296
imp 11297 77
imp 2065 11298
all 11299
imp 11300 77
imp 2278 11301
imp 11302 77
imp 11303 77
imp 89 11304
imp 11305 77
imp 11306 77
all 11307
imp 11308 77
imp 11309 77
all 11310
imp 11311 77
imp 11312 2355
imp 11239 11313
imp 2045 11314
imp 11142 11315
all 11316
all 11317
all 11318
all 11319
all 11320
* 254 2439
s 11322
= 116 11323
imp 11324 77
all 11325
imp 11326 77
* 1 11323
+ 11328 17
= 2681 11329
imp 11330 77
all 11331
imp 11332 77
imp 11333 77
imp 11327 11334
imp 11335 77
imp 11336 1887
imp 11337 77
imp 11338 77
all 11339
imp 11340 77
imp 11341 77
all 11342
imp 11343 77
imp 11344 626
imp 11345 77
imp 11346 77
imp 131 11347
imp 11348 77
imp 11349 77
all 11350
imp 11351 77
imp 11352 77
all 11353
imp 11354 77
imp 1351 11355
all 11356
imp 11357 77
imp 1347 11358
imp 11359 77
imp 11360 77
imp 89 11361
imp 11362 77
imp 11363 77
all 11364
imp 11365 77
imp 11366 77
all 11367
imp 11368 77
= 2690 1940
imp 11370 77
all 11371
imp 11372 77
imp 11373 77
imp 1938 11374
imp 11375 77
imp 11376 1887
imp 11377 77
imp 11378 77
all 11379
imp 11380 77
imp 11381 77
all 11382
imp 11383 77
imp 11384 626
imp 11385 77
imp 11386 77
imp 131 11387
imp 11388 77
imp 11389 77
all 11390
imp 11391 77
imp 11392 77
all 11393
imp 11394 77
imp 1351 11395
all 11396
imp 11397 77
imp 1932 11398
imp 11399 77
imp 11400 77
imp 89 11401
imp 11402 77
imp 11403 77
all 11404
imp 11405 77
imp 11406 77
all 11407
imp 11408 77
imp 11409 1989
imp 11369 11410
imp 1765 11411
all 11412
all 11413
all 11414
* 809 4738
s 11416
= 7 11417
imp 11418 77
all 11419
imp 11420 77
* 1 11417
+ 11422 5
= 5473 11423
imp 11424 77
all 11425
imp 11426 77
imp 11427 77
imp 11421 11428
imp 11429 77
imp 11430 571
imp 11431 77
imp 11432 77
imp 1646 11433
imp 11434 77
imp 11435 77
imp 772 11436
imp 11437 77
imp 11438 77
imp 2165 11439
imp 11440 77
imp 11441 77
imp 2099 11442
imp 11443 77
imp 11444 77
all 11445
imp 11446 77
imp 11447 77
all 11448
imp 11449 77
imp 11450 77
all 11451
imp 11452 77
imp 11453 77
all 11454
imp 11455 77
imp 11456 77
all 11457
imp 11458 77
imp 2089 11459
imp 11460 2214
imp 11461 77
imp 11462 626
imp 11463 77
imp 11464 77
imp 131 11465
imp 11466 77
imp 11467 77
all 11468
imp 11469 77
imp 11470 77
all 11471
imp 11472 77
imp 2085 11473
all 11474
imp 11475 77
imp 2081 11476
imp 11477 77
imp 11478 77
imp 89 11479
imp 11480 77
imp 11481 77
all 11482
imp 11483 77
imp 11484 77
all 11485
imp 11486 77
imp 11487 626
imp 11488 77
imp 11489 77
imp 131 11490
imp 11491 77
imp 11492 77
all 11493
imp 11494 77
imp 11495 77
all 11496
imp 11497 77
imp 2065 11498
all 11499
imp 11500 77
imp 2061 11501
imp 11502 77
imp 11503 77
imp 89 11504
imp 11505 77
imp 11506 77
all 11507
imp 11508 77
imp 11509 77
all 11510
imp 11511 77
imp 2165 9186
imp 11513 77
imp 11514 77
imp 2099 11515
imp 11516 77
imp 11517 77
all 11518
imp 11519 77
imp 11520 77
all 11521
imp 11522 77
imp 11523 77
all 11524
imp 11525 77
imp 11526 77
all 11527
imp 11528 77
imp 11529 77
all 11530
imp 11531 77
imp 2089 11532
imp 11533 2214
imp 11534 77
imp 11535 626
imp 11536 77
imp 11537 77
imp 131 11538
imp 11539 77
imp 11540 77
all 11541
imp 11542 77
imp 11543 77
all 11544
imp 11545 77
imp 2085 11546
all 11547
imp 11548 77
imp 2081 11549
imp 11550 77
imp 11551 77
imp 89 11552
imp 11553 77
imp 11554 77
all 11555
imp 11556 77
imp 11557 77
all 11558
imp 11559 77
imp 11560 626
imp 11561 77
imp 11562 77
imp 131 11563
imp 11564 77
imp 11565 77
all 11566
imp 11567 77
imp 11568 77
all 11569
imp 11570 77
imp 2065 11571
all 11572
imp 11573 77
imp 2278 11574
imp 11575 77
imp 11576 77
imp 89 11577
imp 11578 77
imp 11579 77
all 11580
imp 11581 77
imp 11582 77
all 11583
imp 11584 77
imp 11585 2355
imp 11512 11586
imp 2045 11587
imp 11415 11588
all 11589
all 11590
all 11591
all 11592
all 11593
all 11594
* 254 2681
s 11596
= 116 11597
imp 11598 77
all 11599
imp 11600 77
* 1 11597
+ 11602 17
= 2901 11603
imp 11604 77
all 11605
imp 11606 77
imp 11607 77
imp 11601 11608
imp 11609 77
imp 11610 1887
imp 11611 77
imp 11612 77
all 11613
imp 11614 77
imp 11615 77
all 11616
imp 11617 77
imp 11618 626
imp 11619 77
imp 11620 77
imp 131 11621
imp 11622 77
imp 11623 77
all 11624
imp 11625 77
imp 11626 77
all 11627
imp 11628 77
imp 1351 11629
all 11630
imp 11631 77
imp 1347 11632
imp 11633 77
imp 11634 77
imp 89 11635
imp 11636 77
imp 11637 77
all 11638
imp 11639 77
imp 11640 77
all 11641
imp 11642 77
imp 11643 1990
imp 1765 11644
all 11645
all 11646
all 11647
* 809 5473
s 11649
= 7 11650
imp 11651 77
all 11652
imp 11653 77
* 1 11650
+ 11655 5
= 7539 11656
imp 11657 77
all 11658
imp 11659 77
imp 11660 77
imp 11654 11661
imp 11662 77
imp 11663 571
imp 11664 77
imp 11665 77
imp 1646 11666
imp 11667 77
imp 11668 77
imp 772 11669
imp 11670 77
imp 11671 77
imp 2165 11672
imp 11673 77
imp 11674 77
imp 2099 11675
imp 11676 77
imp 11677 77
all 11678
imp 11679 77
imp 11680 77
all 11681
imp 11682 77
imp 11683 77
all 11684
imp 11685 77
imp 11686 77
all 11687
imp 11688 77
imp 11689 77
all 11690
imp 11691 77
imp 2089 11692
imp 11693 2214
imp 11694 77
imp 11695 626
imp 11696 77
imp 11697 77
imp 131 11698
imp 11699 77
imp 11700 77
all 11701
imp 11702 77
imp 11703 77
all 11704
imp 11705 77
imp 2085 11706
all 11707
imp 11708 77
imp 2081 11709
imp 11710 77
imp 11711 77
imp 89 11712
imp 11713 77
imp 11714 77
all 11715
imp 11716 77
imp 11717 77
all 11718
imp 11719 77
imp 11720 626
imp 11721 77
imp 11722 77
imp 131 11723
imp 11724 77
imp 11725 77
all 11726
imp 11727 77
imp 11728 77
all 11729
imp 11730 77
imp 2065 11731
all 11732
imp 11733 77
imp 2061 11734
imp 11735 77
imp 11736 77
imp 89 11737
imp 11738 77
imp 11739 77
all 11740
imp 11741 77
imp 11742 77
all 11743
imp 11744 77
imp 11745 2356
imp 2045 11746
imp 11648 11747
all 11748
all 11749
all 11750
all 11751
all 11752
all 11753
all 11754
= 3120 1773
imp 11756 77
all 11757
imp 11758 77
imp 11759 77
imp 1771 11760
imp 11761 77
imp 11762 1887
imp 11763 77
imp 11764 77
all 11765
imp 11766 77
imp 11767 77
all 11768
imp 11769 77
imp 11770 626
imp 11771 77
imp 11772 77
imp 131 11773
imp 11774 77
imp 11775 77
all 11776
imp 11777 77
imp 11778 77
all 11779
imp 11780 77
imp 1351 11781
all 11782
imp 11783 77
imp 1347 11784
imp 11785 77
imp 11786 77
imp 89 11787
imp 11788 77
imp 11789 77
all 11790
imp 11791 77
imp 11792 77
all 11793
imp 11794 77
imp 11795 1990
imp 1765 11796
all 11797
all 11798
all 11799
= 8608 2174
imp 11801 77
all 11802
imp 11803 77
imp 11804 77
imp 2171 11805
imp 11806 77
imp 11807 571
imp 11808 77
imp 11809 77
imp 1646 11810
imp 11811 77
imp 11812 77
imp 772 11813
imp 11814 77
imp 11815 77
imp 2165 11816
imp 11817 77
imp 11818 77
imp 2099 11819
imp 11820 77
imp 11821 77
all 11822
imp 11823 77
imp 11824 77
all 11825
imp 11826 77
imp 11827 77
all 11828
imp 11829 77
imp 11830 77
all 11831
imp 11832 77
imp 11833 77
all 11834
imp 11835 77
imp 2089 11836
imp 11837 2214
imp 11838 77
imp 11839 626
imp 11840 77
imp 11841 77
imp 131 11842
imp 11843 77
imp 11844 77
all 11845
imp 11846 77
imp 11847 77
all 11848
imp 11849 77
imp 2085 11850
all 11851
imp 11852 77
imp 2081 11853
imp 11854 77
imp 11855 77
imp 89 11856
imp 11857 77
imp 11858 77
all 11859
imp 11860 77
imp 11861 77
all 11862
imp 11863 77
imp 11864 626
imp 11865 77
imp 11866 77
imp 131 11867
imp 11868 77
imp 11869 77
all 11870
imp 11871 77
imp 11872 77
all 11873
imp 11874 77
imp 2065 11875
all 11876
imp 11877 77
imp 2061 11878
imp 11879 77
imp 11880 77
imp 89 11881
imp 11882 77
imp 11883 77
all 11884
imp 11885 77
imp 11886 77
all 11887
imp 11888 77
imp 11889 2356
imp 2045 11890
imp 11800 11891
all 11892
all 11893
all 11894
all 11895
all 11896
all 11897
all 11898
all 11899
mp 2369 3482 3482
spec 2368 158 11901
spec 11900 444 11902
spec 11755 163 11903
spec 11595 170 11904
spec 11321 149 11905
spec 11077 1760 11906
spec 10802 132 11907
spec 10554 93 11908
spec 10318 5 11909
spec 10113 1 11910
mp 9903 11911 3482
mp 9792 11912 3482
mp 9748 11913 3482
mp 5229 11914 3482
refl 5
law 11916
subst 9722 5 5816 11915 11917
refl 5818
law 11919
subst 9721 5816 5 11918 11920
subst 5815 5818 5803 9719 11921
= 9720 5814
= 1 93
= 8122 5115
imp 11925 77
all 11926
imp 11927 77
+ 5120 329
= 17 11929
imp 11930 77
all 11931
imp 11932 77
imp 11933 77
imp 11928 11934
imp 11935 77
imp 3746 3195
imp 11937 77
imp 11938 77
imp 502 11939
imp 11940 77
imp 11941 77
imp 3177 11942
imp 11943 77
imp 11944 77
imp 3112 11945
imp 11946 77
imp 11947 77
all 11948
imp 11949 77
imp 11950 77
all 11951
imp 11952 77
imp 11953 77
all 11954
imp 11955 77
imp 11956 77
all 11957
imp 11958 77
imp 11959 77
all 11960
imp 11961 77
imp 3097 11962
imp 11963 3225
imp 11964 77
imp 11965 626
imp 11966 77
imp 11967 77
imp 131 11968
imp 11969 77
imp 11970 77
all 11971
imp 11972 77
imp 11973 77
all 11974
imp 11975 77
imp 4369 11976
all 11977
imp 11978 77
imp 4365 11979
imp 11980 77
imp 11981 77
imp 89 11982
imp 11983 77
imp 11984 77
all 11985
imp 11986 77
imp 11987 77
all 11988
imp 11989 77
imp 11990 626
imp 11991 77
imp 11992 77
imp 131 11993
imp 11994 77
imp 11995 77
all 11996
imp 11997 77
imp 11998 77
all 11999
imp 12000 77
imp 5132 12001
all 12002
imp 12003 77
imp 11936 12004
imp 12005 77
imp 12006 77
imp 89 12007
imp 12008 77
imp 12009 77
all 12010
imp 12011 77
imp 12012 77
all 12013
imp 12014 77
= 9768 6110
imp 12016 77
all 12017
imp 12018 77
+ 6115 358
= 17 12020
imp 12021 77
all 12022
imp 12023 77
imp 12024 77
imp 12019 12025
imp 12026 77
imp 6399 3300
imp 12028 77
imp 12029 77
imp 502 12030
imp 12031 77
imp 12032 77
imp 3914 12033
imp 12034 77
imp 12035 77
imp 3848 12036
imp 12037 77
imp 12038 77
all 12039
imp 12040 77
imp 12041 77
all 12042
imp 12043 77
imp 12044 77
all 12045
imp 12046 77
imp 12047 77
all 12048
imp 12049 77
imp 12050 77
all 12051
imp 12052 77
imp 3833 12053
imp 12054 3944
imp 12055 77
imp 12056 626
imp 12057 77
imp 12058 77
imp 131 12059
imp 12060 77
imp 12061 77
all 12062
imp 12063 77
imp 12064 77
all 12065
imp 12066 77
imp 5251 12067
all 12068
imp 12069 77
imp 5247 12070
imp 12071 77
imp 12072 77
imp 89 12073
imp 12074 77
imp 12075 77
all 12076
imp 12077 77
imp 12078 77
all 12079
imp 12080 77
imp 12081 626
imp 12082 77
imp 12083 77
imp 131 12084
imp 12085 77
imp 12086 77
all 12087
imp 12088 77
imp 12089 77
all 12090
imp 12091 77
imp 6127 12092
all 12093
imp 12094 77
imp 12027 12095
imp 12096 77
imp 12097 77
imp 89 12098
imp 12099 77
imp 12100 77
all 12101
imp 12102 77
imp 12103 77
all 12104
imp 12105 77
imp 6385 10097
imp 12107 77
imp 12108 77
imp 89 12109
imp 12110 77
imp 12111 77
all 12112
imp 12113 77
imp 12114 77
all 12115
imp 12116 77
= 93 1
imp 12117 12118
imp 12106 12119
imp 6834 7614
imp 12121 77
imp 12122 77
imp 502 12123
imp 12124 77
imp 12125 77
imp 6820 12126
imp 12127 77
imp 12128 77
imp 6793 12129
imp 12130 77
imp 12131 77
all 12132
imp 12133 77
imp 12134 77
all 12135
imp 12136 77
imp 12137 77
all 12138
imp 12139 77
imp 12140 77
all 12141
imp 12142 77
imp 12143 77
all 12144
imp 12145 77
imp 6779 12146
imp 12147 6864
imp 12148 77
imp 12149 626
imp 12150 77
imp 12151 77
imp 131 12152
imp 12153 77
imp 12154 77
all 12155
imp 12156 77
imp 12157 77
all 12158
imp 12159 77
imp 6775 12160
all 12161
imp 12162 77
imp 6771 12163
imp 12164 77
imp 12165 77
imp 89 12166
imp 12167 77
imp 12168 77
all 12169
imp 12170 77
imp 12171 77
all 12172
imp 12173 77
imp 12174 626
imp 12175 77
imp 12176 77
imp 131 12177
imp 12178 77
imp 12179 77
all 12180
imp 12181 77
imp 12182 77
all 12183
imp 12184 77
imp 2410 12185
all 12186
imp 12187 77
imp 6678 12188
imp 12189 77
imp 12190 77
imp 89 12191
imp 12192 77
imp 12193 77
all 12194
imp 12195 77
imp 12196 77
all 12197
imp 12198 77
imp 2406 10298
imp 12200 77
imp 12201 77
imp 89 12202
imp 12203 77
imp 12204 77
all 12205
imp 12206 77
imp 12207 77
all 12208
imp 12209 77
imp 12210 1747
imp 12199 12211
all 12212
imp 7236 7819
imp 12214 77
imp 12215 77
imp 502 12216
imp 12217 77
imp 12218 77
imp 7206 12219
imp 12220 77
imp 12221 77
imp 7179 12222
imp 12223 77
imp 12224 77
all 12225
imp 12226 77
imp 12227 77
all 12228
imp 12229 77
imp 12230 77
all 12231
imp 12232 77
imp 12233 77
all 12234
imp 12235 77
imp 12236 77
all 12237
imp 12238 77
imp 7165 12239
imp 12240 7266
imp 12241 77
imp 12242 626
imp 12243 77
imp 12244 77
imp 131 12245
imp 12246 77
imp 12247 77
all 12248
imp 12249 77
imp 12250 77
all 12251
imp 12252 77
imp 7161 12253
all 12254
imp 12255 77
imp 7157 12256
imp 12257 77
imp 12258 77
imp 89 12259
imp 12260 77
imp 12261 77
all 12262
imp 12263 77
imp 12264 77
all 12265
imp 12266 77
imp 12267 626
imp 12268 77
imp 12269 77
imp 131 12270
imp 12271 77
imp 12272 77
all 12273
imp 12274 77
imp 12275 77
all 12276
imp 12277 77
imp 1351 12278
all 12279
imp 12280 77
imp 1347 12281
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
imp 153 10466
all 12293
imp 12294 77
imp 148 12295
imp 12296 77
imp 12297 77
imp 89 12298
imp 12299 77
imp 12300 77
all 12301
imp 12302 77
imp 12303 77
all 12304
imp 12305 77
imp 12306 626
imp 12307 77
imp 12308 77
imp 131 12309
imp 12310 77
imp 12311 77
all 12312
imp 12313 77
imp 12314 77
all 12315
imp 12316 77
imp 2651 12317
all 12318
imp 12319 77
imp 2646 12320
imp 12321 77
imp 12322 77
imp 89 12323
imp 12324 77
imp 12325 77
all 12326
imp 12327 77
imp 12328 77
all 12329
imp 12330 77
imp 12331 1747
imp 12292 12332
all 12333
all 12334
imp 8356 8898
imp 12336 77
imp 12337 77
imp 502 12338
imp 12339 77
imp 12340 77
imp 7596 12341
imp 12342 77
imp 12343 77
imp 7531 12344
imp 12345 77
imp 12346 77
all 12347
imp 12348 77
imp 12349 77
all 12350
imp 12351 77
imp 12352 77
all 12353
imp 12354 77
imp 12355 77
all 12356
imp 12357 77
imp 12358 77
all 12359
imp 12360 77
imp 7516 12361
imp 12362 7644
imp 12363 77
imp 12364 626
imp 12365 77
imp 12366 77
imp 131 12367
imp 12368 77
imp 12369 77
all 12370
imp 12371 77
imp 12372 77
all 12373
imp 12374 77
imp 1367 12375
all 12376
imp 12377 77
imp 1363 12378
imp 12379 77
imp 12380 77
imp 89 12381
imp 12382 77
imp 12383 77
all 12384
imp 12385 77
imp 12386 77
all 12387
imp 12388 77
imp 12389 626
imp 12390 77
imp 12391 77
imp 131 12392
imp 12393 77
imp 12394 77
all 12395
imp 12396 77
imp 12397 77
all 12398
imp 12399 77
imp 1351 12400
all 12401
imp 12402 77
imp 1347 12403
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
imp 153 10713
all 12415
imp 12416 77
imp 148 12417
imp 12418 77
imp 12419 77
imp 89 12420
imp 12421 77
imp 12422 77
all 12423
imp 12424 77
imp 12425 77
all 12426
imp 12427 77
imp 12428 626
imp 12429 77
imp 12430 77
imp 131 12431
imp 12432 77
imp 12433 77
all 12434
imp 12435 77
imp 12436 77
all 12437
imp 12438 77
imp 1587 12439
all 12440
imp 12441 77
imp 345 12442
imp 12443 77
imp 12444 77
imp 89 12445
imp 12446 77
imp 12447 77
all 12448
imp 12449 77
imp 12450 77
all 12451
imp 12452 77
imp 12453 1747
imp 12414 12454
all 12455
all 12456
all 12457
* 550 3120
s 12459
= 7 12460
imp 12461 77
all 12462
imp 12463 77
* 1 12460
+ 12465 5
= 3857 12466
imp 12467 77
all 12468
imp 12469 77
imp 12470 77
imp 12464 12471
imp 12472 77
imp 12473 571
imp 12474 77
imp 12475 77
imp 1483 12476
imp 12477 77
imp 12478 77
imp 502 12479
imp 12480 77
imp 12481 77
imp 8665 12482
imp 12483 77
imp 12484 77
imp 8600 12485
imp 12486 77
imp 12487 77
all 12488
imp 12489 77
imp 12490 77
all 12491
imp 12492 77
imp 12493 77
all 12494
imp 12495 77
imp 12496 77
all 12497
imp 12498 77
imp 12499 77
all 12500
imp 12501 77
imp 8585 12502
imp 12503 8695
imp 12504 77
imp 12505 626
imp 12506 77
imp 12507 77
imp 131 12508
imp 12509 77
imp 12510 77
all 12511
imp 12512 77
imp 12513 77
all 12514
imp 12515 77
imp 1367 12516
all 12517
imp 12518 77
imp 1363 12519
imp 12520 77
imp 12521 77
imp 89 12522
imp 12523 77
imp 12524 77
all 12525
imp 12526 77
imp 12527 77
all 12528
imp 12529 77
imp 12530 626
imp 12531 77
imp 12532 77
imp 131 12533
imp 12534 77
imp 12535 77
all 12536
imp 12537 77
imp 12538 77
all 12539
imp 12540 77
imp 1351 12541
all 12542
imp 12543 77
imp 1347 12544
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
imp 153 10987
all 12556
imp 12557 77
imp 148 12558
imp 12559 77
imp 12560 77
imp 89 12561
imp 12562 77
imp 12563 77
all 12564
imp 12565 77
imp 12566 77
all 12567
imp 12568 77
imp 12569 626
imp 12570 77
imp 12571 77
imp 131 12572
imp 12573 77
imp 12574 77
all 12575
imp 12576 77
imp 12577 77
all 12578
imp 12579 77
imp 1587 12580
all 12581
imp 12582 77
imp 345 12583
imp 12584 77
imp 12585 77
imp 89 12586
imp 12587 77
imp 12588 77
all 12589
imp 12590 77
imp 12591 77
all 12592
imp 12593 77
imp 12594 1747
imp 12555 12595
all 12596
all 12597
all 12598
all 12599
* 550 3857
s 12601
= 7 12602
imp 12603 77
all 12604
imp 12605 77
* 1 12602
+ 12607 5
= 4738 12608
imp 12609 77
all 12610
imp 12611 77
imp 12612 77
imp 12606 12613
imp 12614 77
imp 12615 571
imp 12616 77
imp 12617 77
imp 1483 12618
imp 12619 77
imp 12620 77
imp 502 12621
imp 12622 77
imp 12623 77
imp 1453 12624
imp 12625 77
imp 12626 77
imp 1386 12627
imp 12628 77
imp 12629 77
all 12630
imp 12631 77
imp 12632 77
all 12633
imp 12634 77
imp 12635 77
all 12636
imp 12637 77
imp 12638 77
all 12639
imp 12640 77
imp 12641 77
all 12642
imp 12643 77
imp 1371 12644
imp 12645 1531
imp 12646 77
imp 12647 626
imp 12648 77
imp 12649 77
imp 131 12650
imp 12651 77
imp 12652 77
all 12653
imp 12654 77
imp 12655 77
all 12656
imp 12657 77
imp 1367 12658
all 12659
imp 12660 77
imp 1363 12661
imp 12662 77
imp 12663 77
imp 89 12664
imp 12665 77
imp 12666 77
all 12667
imp 12668 77
imp 12669 77
all 12670
imp 12671 77
imp 12672 626
imp 12673 77
imp 12674 77
imp 131 12675
imp 12676 77
imp 12677 77
all 12678
imp 12679 77
imp 12680 77
all 12681
imp 12682 77
imp 1351 12683
all 12684
imp 12685 77
imp 1347 12686
imp 12687 77
imp 12688 77
imp 89 12689
imp 12690 77
imp 12691 77
all 12692
imp 12693 77
imp 12694 77
all 12695
imp 12696 77
imp 1632 11166
imp 12698 77
imp 12699 77
imp 1605 12700
imp 12701 77
imp 12702 77
all 12703
imp 12704 77
imp 12705 77
all 12706
imp 12707 77
imp 12708 77
all 12709
imp 12710 77
imp 12711 77
all 12712
imp 12713 77
imp 12714 77
all 12715
imp 12716 77
imp 1591 12717
imp 12718 1694
imp 12719 77
imp 12720 626
imp 12721 77
imp 12722 77
imp 131 12723
imp 12724 77
imp 12725 77
all 12726
imp 12727 77
imp 12728 77
all 12729
imp 12730 77
imp 153 12731
all 12732
imp 12733 77
imp 148 12734
imp 12735 77
imp 12736 77
imp 89 12737
imp 12738 77
imp 12739 77
all 12740
imp 12741 77
imp 12742 77
all 12743
imp 12744 77
imp 12745 626
imp 12746 77
imp 12747 77
imp 131 12748
imp 12749 77
imp 12750 77
all 12751
imp 12752 77
imp 12753 77
all 12754
imp 12755 77
imp 1587 12756
all 12757
imp 12758 77
imp 345 12759
imp 12760 77
imp 12761 77
imp 89 12762
imp 12763 77
imp 12764 77
all 12765
imp 12766 77
imp 12767 77
all 12768
imp 12769 77
imp 12770 1747
imp 12697 12771
all 12772
all 12773
all 12774
all 12775
all 12776
= 5473 1491
imp 12778 77
all 12779
imp 12780 77
imp 12781 77
imp 1489 12782
imp 12783 77
imp 12784 571
imp 12785 77
imp 12786 77
imp 1483 12787
imp 12788 77
imp 12789 77
imp 502 12790
imp 12791 77
imp 12792 77
imp 1453 12793
imp 12794 77
imp 12795 77
imp 1386 12796
imp 12797 77
imp 12798 77
all 12799
imp 12800 77
imp 12801 77
all 12802
imp 12803 77
imp 12804 77
all 12805
imp 12806 77
imp 12807 77
all 12808
imp 12809 77
imp 12810 77
all 12811
imp 12812 77
imp 1371 12813
imp 12814 1531
imp 12815 77
imp 12816 626
imp 12817 77
imp 12818 77
imp 131 12819
imp 12820 77
imp 12821 77
all 12822
imp 12823 77
imp 12824 77
all 12825
imp 12826 77
imp 1367 12827
all 12828
imp 12829 77
imp 1363 12830
imp 12831 77
imp 12832 77
imp 89 12833
imp 12834 77
imp 12835 77
all 12836
imp 12837 77
imp 12838 77
all 12839
imp 12840 77
imp 12841 626
imp 12842 77
imp 12843 77
imp 131 12844
imp 12845 77
imp 12846 77
all 12847
imp 12848 77
imp 12849 77
all 12850
imp 12851 77
imp 1351 12852
all 12853
imp 12854 77
imp 1347 12855
imp 12856 77
imp 12857 77
imp 89 12858
imp 12859 77
imp 12860 77
all 12861
imp 12862 77
imp 12863 77
all 12864
imp 12865 77
= 5473 1654
imp 12867 77
all 12868
imp 12869 77
imp 12870 77
imp 1652 12871
imp 12872 77
imp 12873 571
imp 12874 77
imp 12875 77
imp 1646 12876
imp 12877 77
imp 12878 77
imp 772 12879
imp 12880 77
imp 12881 77
imp 1632 12882
imp 12883 77
imp 12884 77
imp 1605 12885
imp 12886 77
imp 12887 77
all 12888
imp 12889 77
imp 12890 77
all 12891
imp 12892 77
imp 12893 77
all 12894
imp 12895 77
imp 12896 77
all 12897
imp 12898 77
imp 12899 77
all 12900
imp 12901 77
imp 1591 12902
imp 12903 1694
imp 12904 77
imp 12905 626
imp 12906 77
imp 12907 77
imp 131 12908
imp 12909 77
imp 12910 77
all 12911
imp 12912 77
imp 12913 77
all 12914
imp 12915 77
imp 153 12916
all 12917
imp 12918 77
imp 148 12919
imp 12920 77
imp 12921 77
imp 89 12922
imp 12923 77
imp 12924 77
all 12925
imp 12926 77
imp 12927 77
all 12928
imp 12929 77
imp 12930 626
imp 12931 77
imp 12932 77
imp 131 12933
imp 12934 77
imp 12935 77
all 12936
imp 12937 77
imp 12938 77
all 12939
imp 12940 77
imp 1587 12941
all 12942
imp 12943 77
imp 345 12944
imp 12945 77
imp 12946 77
imp 89 12947
imp 12948 77
imp 12949 77
all 12950
imp 12951 77
imp 12952 77
all 12953
imp 12954 77
imp 12955 1747
imp 12866 12956
all 12957
all 12958
all 12959
all 12960
all 12961
all 12962
spec 1756 158 9268
spec 12963 444 12964
spec 12777 409 12965
spec 12600 1760 12966
spec 12458 409 12967
spec 12335 409 12968
spec 12213 90 12969
spec 12120 5 12970
mp 12015 12971 3482
mp 9748 12972 3482
refl 90
law 12974
subst 11924 90 5 12973 12975
refl 5812
law 12977
subst 11923 5 90 12976 12978
subst 5810 5812 5803 11922 12979
= 9603 5809
= 1 358
= 6283 5115
imp 12983 77
all 12984
imp 12985 77
+ 5120 1760
= 17 12987
imp 12988 77
all 12989
imp 12990 77
imp 12991 77
imp 12986 12992
imp 12993 77
imp 6525 5990
imp 12995 77
imp 12996 77
imp 5912 12997
imp 12998 77
imp 12999 77
all 13000
imp 13001 77
imp 13002 77
all 13003
imp 13004 77
imp 13005 77
all 13006
imp 13007 77
imp 13008 77
all 13009
imp 13010 77
imp 13011 626
imp 13012 77
imp 13013 77
imp 131 13014
imp 13015 77
imp 13016 77
all 13017
imp 13018 77
imp 13019 77
all 13020
imp 13021 77
imp 5132 13022
all 13023
imp 13024 77
imp 12994 13025
imp 13026 77
imp 13027 77
imp 89 13028
imp 13029 77
imp 13030 77
all 13031
imp 13032 77
imp 13033 77
all 13034
imp 13035 77
= 6107 5115
imp 13037 77
all 13038
imp 13039 77
+ 5120 149
= 17 13041
imp 13042 77
all 13043
imp 13044 77
imp 13045 77
imp 13040 13046
imp 13047 77
imp 6525 6064
imp 13049 77
imp 13050 77
imp 5912 13051
imp 13052 77
imp 13053 77
all 13054
imp 13055 77
imp 13056 77
all 13057
imp 13058 77
imp 13059 77
all 13060
imp 13061 77
imp 13062 77
all 13063
imp 13064 77
imp 13065 626
imp 13066 77
imp 13067 77
imp 131 13068
imp 13069 77
imp 13070 77
all 13071
imp 13072 77
imp 13073 77
all 13074
imp 13075 77
imp 5132 13076
all 13077
imp 13078 77
imp 13048 13079
imp 13080 77
imp 13081 77
imp 89 13082
imp 13083 77
imp 13084 77
all 13085
imp 13086 77
imp 13087 77
all 13088
imp 13089 77
= 6483 6110
imp 13091 77
all 13092
imp 13093 77
+ 6115 170
= 17 13095
imp 13096 77
all 13097
imp 13098 77
imp 13099 77
imp 13094 13100
imp 13101 77
imp 6963 6240
imp 13103 77
imp 13104 77
imp 6142 13105
imp 13106 77
imp 13107 77
all 13108
imp 13109 77
imp 13110 77
all 13111
imp 13112 77
imp 13113 77
all 13114
imp 13115 77
imp 13116 77
all 13117
imp 13118 77
imp 13119 626
imp 13120 77
imp 13121 77
imp 131 13122
imp 13123 77
imp 13124 77
all 13125
imp 13126 77
imp 13127 77
all 13128
imp 13129 77
imp 6127 13130
all 13131
imp 13132 77
imp 13102 13133
imp 13134 77
imp 13135 77
imp 89 13136
imp 13137 77
imp 13138 77
all 13139
imp 13140 77
imp 13141 77
all 13142
imp 13143 77
= 1781 6110
imp 13145 77
all 13146
imp 13147 77
+ 6115 132
= 17 13149
imp 13150 77
all 13151
imp 13152 77
imp 13153 77
imp 13148 13154
imp 13155 77
imp 6963 6331
imp 13157 77
imp 13158 77
imp 6142 13159
imp 13160 77
imp 13161 77
all 13162
imp 13163 77
imp 13164 77
all 13165
imp 13166 77
imp 13167 77
all 13168
imp 13169 77
imp 13170 77
all 13171
imp 13172 77
imp 13173 626
imp 13174 77
imp 13175 77
imp 131 13176
imp 13177 77
imp 13178 77
all 13179
imp 13180 77
imp 13181 77
all 13182
imp 13183 77
imp 6127 13184
all 13185
imp 13186 77
imp 13156 13187
imp 13188 77
imp 13189 77
imp 89 13190
imp 13191 77
imp 13192 77
all 13193
imp 13194 77
imp 13195 77
all 13196
imp 13197 77
imp 6385 12095
imp 13199 77
imp 13200 77
imp 89 13201
imp 13202 77
imp 13203 77
all 13204
imp 13205 77
imp 13206 77
all 13207
imp 13208 77
= 358 6917
imp 13209 13210
imp 13198 13211
imp 13144 13212
+ 550 1
= 13214 2393
imp 13215 77
all 13216
imp 13217 77
+ 2398 163
= 17 13219
imp 13220 77
all 13221
imp 13222 77
imp 13223 77
imp 13218 13224
imp 13225 77
imp 7364 6624
imp 13227 77
imp 13228 77
imp 6510 13229
imp 13230 77
imp 13231 77
all 13232
imp 13233 77
imp 13234 77
all 13235
imp 13236 77
imp 13237 77
all 13238
imp 13239 77
imp 13240 77
all 13241
imp 13242 77
imp 13243 626
imp 13244 77
imp 13245 77
imp 131 13246
imp 13247 77
imp 13248 77
all 13249
imp 13250 77
imp 13251 77
all 13252
imp 13253 77
imp 2410 13254
all 13255
imp 13256 77
imp 13226 13257
imp 13258 77
imp 13259 77
imp 89 13260
imp 13261 77
imp 13262 77
all 13263
imp 13264 77
imp 13265 77
all 13266
imp 13267 77
imp 7364 6714
imp 13269 77
imp 13270 77
imp 6510 13271
imp 13272 77
imp 13273 77
all 13274
imp 13275 77
imp 13276 77
all 13277
imp 13278 77
imp 13279 77
all 13280
imp 13281 77
imp 13282 77
all 13283
imp 13284 77
imp 13285 626
imp 13286 77
imp 13287 77
imp 131 13288
imp 13289 77
imp 13290 77
all 13291
imp 13292 77
imp 13293 77
all 13294
imp 13295 77
imp 2410 13296
all 13297
imp 13298 77
imp 6678 13299
imp 13300 77
imp 13301 77
imp 89 13302
imp 13303 77
imp 13304 77
all 13305
imp 13306 77
imp 13307 77
all 13308
imp 13309 77
imp 2406 12188
imp 13311 77
imp 13312 77
imp 89 13313
imp 13314 77
imp 13315 77
all 13316
imp 13317 77
imp 13318 77
all 13319
imp 13320 77
= 5 9368
imp 13321 13322
imp 13310 13323
imp 13268 13324
all 13325
imp 7717 7010
imp 13327 77
imp 13328 77
imp 6948 13329
imp 13330 77
imp 13331 77
all 13332
imp 13333 77
imp 13334 77
all 13335
imp 13336 77
imp 13337 77
all 13338
imp 13339 77
imp 13340 77
all 13341
imp 13342 77
imp 13343 626
imp 13344 77
imp 13345 77
imp 131 13346
imp 13347 77
imp 13348 77
all 13349
imp 13350 77
imp 13351 77
all 13352
imp 13353 77
imp 2651 13354
all 13355
imp 13356 77
imp 6934 13357
imp 13358 77
imp 13359 77
imp 89 13360
imp 13361 77
imp 13362 77
all 13363
imp 13364 77
imp 13365 77
all 13366
imp 13367 77
imp 7717 7100
imp 13369 77
imp 13370 77
imp 6948 13371
imp 13372 77
imp 13373 77
all 13374
imp 13375 77
imp 13376 77
all 13377
imp 13378 77
imp 13379 77
all 13380
imp 13381 77
imp 13382 77
all 13383
imp 13384 77
imp 13385 626
imp 13386 77
imp 13387 77
imp 131 13388
imp 13389 77
imp 13390 77
all 13391
imp 13392 77
imp 13393 77
all 13394
imp 13395 77
imp 2651 13396
all 13397
imp 13398 77
imp 7064 13399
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
imp 2651 12278
all 13411
imp 13412 77
imp 2646 13413
imp 13414 77
imp 13415 77
imp 89 13416
imp 13417 77
imp 13418 77
all 13419
imp 13420 77
imp 13421 77
all 13422
imp 13423 77
imp 13424 1321
imp 13410 13425
imp 13368 13426
all 13427
all 13428
* 920 211
s 13430
= 92 13431
imp 13432 77
all 13433
imp 13434 77
* 1 13431
+ 13436 90
= 1396 13437
imp 13438 77
all 13439
imp 13440 77
imp 13441 77
imp 13435 13442
imp 13443 77
imp 13444 7394
imp 13445 77
imp 13446 77
imp 7349 13447
imp 13448 77
imp 13449 77
all 13450
imp 13451 77
imp 13452 77
all 13453
imp 13454 77
imp 13455 77
all 13456
imp 13457 77
imp 13458 77
all 13459
imp 13460 77
imp 13461 626
imp 13462 77
imp 13463 77
imp 131 13464
imp 13465 77
imp 13466 77
all 13467
imp 13468 77
imp 13469 77
all 13470
imp 13471 77
imp 3634 13472
all 13473
imp 13474 77
imp 7335 13475
imp 13476 77
imp 13477 77
imp 89 13478
imp 13479 77
imp 13480 77
all 13481
imp 13482 77
imp 13483 77
all 13484
imp 13485 77
imp 13444 7451
imp 13487 77
imp 13488 77
imp 7349 13489
imp 13490 77
imp 13491 77
all 13492
imp 13493 77
imp 13494 77
all 13495
imp 13496 77
imp 13497 77
all 13498
imp 13499 77
imp 13500 77
all 13501
imp 13502 77
imp 13503 626
imp 13504 77
imp 13505 77
imp 131 13506
imp 13507 77
imp 13508 77
all 13509
imp 13510 77
imp 13511 77
all 13512
imp 13513 77
imp 3634 13514
all 13515
imp 13516 77
imp 7448 13517
imp 13518 77
imp 13519 77
imp 89 13520
imp 13521 77
imp 13522 77
all 13523
imp 13524 77
imp 13525 77
all 13526
imp 13527 77
imp 549 8898
imp 13529 77
imp 13530 77
imp 502 13531
imp 13532 77
imp 13533 77
imp 7596 13534
imp 13535 77
imp 13536 77
imp 7531 13537
imp 13538 77
imp 13539 77
all 13540
imp 13541 77
imp 13542 77
all 13543
imp 13544 77
imp 13545 77
all 13546
imp 13547 77
imp 13548 77
all 13549
imp 13550 77
imp 13551 77
all 13552
imp 13553 77
imp 7516 13554
imp 13555 7644
imp 13556 77
imp 13557 626
imp 13558 77
imp 13559 77
imp 131 13560
imp 13561 77
imp 13562 77
all 13563
imp 13564 77
imp 13565 77
all 13566
imp 13567 77
imp 7512 13568
all 13569
imp 13570 77
imp 7508 13571
imp 13572 77
imp 13573 77
imp 89 13574
imp 13575 77
imp 13576 77
all 13577
imp 13578 77
imp 13579 77
all 13580
imp 13581 77
imp 13582 626
imp 13583 77
imp 13584 77
imp 131 13585
imp 13586 77
imp 13587 77
all 13588
imp 13589 77
imp 13590 77
all 13591
imp 13592 77
imp 3634 13593
all 13594
imp 13595 77
imp 3630 13596
imp 13597 77
imp 13598 77
imp 89 13599
imp 13600 77
imp 13601 77
all 13602
imp 13603 77
imp 13604 77
all 13605
imp 13606 77
imp 13607 1321
imp 13528 13608
imp 13486 13609
all 13610
all 13611
all 13612
* 920 1396
s 13614
= 92 13615
imp 13616 77
all 13617
imp 13618 77
* 1 13615
+ 13620 90
= 2448 13621
imp 13622 77
all 13623
imp 13624 77
imp 13625 77
imp 13619 13626
imp 13627 77
imp 13628 1116
imp 13629 77
imp 13630 77
imp 956 13631
imp 13632 77
imp 13633 77
all 13634
imp 13635 77
imp 13636 77
all 13637
imp 13638 77
imp 13639 77
all 13640
imp 13641 77
imp 13642 77
all 13643
imp 13644 77
imp 13645 626
imp 13646 77
imp 13647 77
imp 131 13648
imp 13649 77
imp 13650 77
all 13651
imp 13652 77
imp 13653 77
all 13654
imp 13655 77
imp 939 13656
all 13657
imp 13658 77
imp 935 13659
imp 13660 77
imp 13661 77
imp 89 13662
imp 13663 77
imp 13664 77
all 13665
imp 13666 77
imp 13667 77
all 13668
imp 13669 77
imp 13628 1207
imp 13671 77
imp 13672 77
imp 956 13673
imp 13674 77
imp 13675 77
all 13676
imp 13677 77
imp 13678 77
all 13679
imp 13680 77
imp 13681 77
all 13682
imp 13683 77
imp 13684 77
all 13685
imp 13686 77
imp 13687 626
imp 13688 77
imp 13689 77
imp 131 13690
imp 13691 77
imp 13692 77
all 13693
imp 13694 77
imp 13695 77
all 13696
imp 13697 77
imp 939 13698
all 13699
imp 13700 77
imp 1170 13701
imp 13702 77
imp 13703 77
imp 89 13704
imp 13705 77
imp 13706 77
all 13707
imp 13708 77
imp 13709 77
all 13710
imp 13711 77
imp 549 12476
imp 13713 77
imp 13714 77
imp 502 13715
imp 13716 77
imp 13717 77
imp 388 13718
imp 13719 77
imp 13720 77
imp 184 13721
imp 13722 77
imp 13723 77
all 13724
imp 13725 77
imp 13726 77
all 13727
imp 13728 77
imp 13729 77
all 13730
imp 13731 77
imp 13732 77
all 13733
imp 13734 77
imp 13735 77
all 13736
imp 13737 77
imp 162 13738
imp 13739 605
imp 13740 77
imp 13741 626
imp 13742 77
imp 13743 77
imp 131 13744
imp 13745 77
imp 13746 77
all 13747
imp 13748 77
imp 13749 77
all 13750
imp 13751 77
imp 1281 13752
all 13753
imp 13754 77
imp 1277 13755
imp 13756 77
imp 13757 77
imp 89 13758
imp 13759 77
imp 13760 77
all 13761
imp 13762 77
imp 13763 77
all 13764
imp 13765 77
imp 13766 626
imp 13767 77
imp 13768 77
imp 131 13769
imp 13770 77
imp 13771 77
all 13772
imp 13773 77
imp 13774 77
all 13775
imp 13776 77
imp 939 13777
all 13778
imp 13779 77
imp 1261 13780
imp 13781 77
imp 13782 77
imp 89 13783
imp 13784 77
imp 13785 77
all 13786
imp 13787 77
imp 13788 77
all 13789
imp 13790 77
imp 13791 1321
imp 13712 13792
imp 13670 13793
all 13794
all 13795
all 13796
all 13797
= 2690 964
imp 13799 77
all 13800
imp 13801 77
imp 13802 77
imp 962 13803
imp 13804 77
imp 13805 1116
imp 13806 77
imp 13807 77
imp 956 13808
imp 13809 77
imp 13810 77
all 13811
imp 13812 77
imp 13813 77
all 13814
imp 13815 77
imp 13816 77
all 13817
imp 13818 77
imp 13819 77
all 13820
imp 13821 77
imp 13822 626
imp 13823 77
imp 13824 77
imp 131 13825
imp 13826 77
imp 13827 77
all 13828
imp 13829 77
imp 13830 77
all 13831
imp 13832 77
imp 939 13833
all 13834
imp 13835 77
imp 935 13836
imp 13837 77
imp 13838 77
imp 89 13839
imp 13840 77
imp 13841 77
all 13842
imp 13843 77
imp 13844 77
all 13845
imp 13846 77
imp 13805 1207
imp 13848 77
imp 13849 77
imp 956 13850
imp 13851 77
imp 13852 77
all 13853
imp 13854 77
imp 13855 77
all 13856
imp 13857 77
imp 13858 77
all 13859
imp 13860 77
imp 13861 77
all 13862
imp 13863 77
imp 13864 626
imp 13865 77
imp 13866 77
imp 131 13867
imp 13868 77
imp 13869 77
all 13870
imp 13871 77
imp 13872 77
all 13873
imp 13874 77
imp 939 13875
all 13876
imp 13877 77
imp 1170 13878
imp 13879 77
imp 13880 77
imp 89 13881
imp 13882 77
imp 13883 77
all 13884
imp 13885 77
imp 13886 77
all 13887
imp 13888 77
= 4738 559
imp 13890 77
all 13891
imp 13892 77
imp 13893 77
imp 556 13894
imp 13895 77
imp 13896 571
imp 13897 77
imp 13898 77
imp 549 13899
imp 13900 77
imp 13901 77
imp 502 13902
imp 13903 77
imp 13904 77
imp 388 13905
imp 13906 77
imp 13907 77
imp 184 13908
imp 13909 77
imp 13910 77
all 13911
imp 13912 77
imp 13913 77
all 13914
imp 13915 77
imp 13916 77
all 13917
imp 13918 77
imp 13919 77
all 13920
imp 13921 77
imp 13922 77
all 13923
imp 13924 77
imp 162 13925
imp 13926 605
imp 13927 77
imp 13928 626
imp 13929 77
imp 13930 77
imp 131 13931
imp 13932 77
imp 13933 77
all 13934
imp 13935 77
imp 13936 77
all 13937
imp 13938 77
imp 1281 13939
all 13940
imp 13941 77
imp 1277 13942
imp 13943 77
imp 13944 77
imp 89 13945
imp 13946 77
imp 13947 77
all 13948
imp 13949 77
imp 13950 77
all 13951
imp 13952 77
imp 13953 626
imp 13954 77
imp 13955 77
imp 131 13956
imp 13957 77
imp 13958 77
all 13959
imp 13960 77
imp 13961 77
all 13962
imp 13963 77
imp 939 13964
all 13965
imp 13966 77
imp 1261 13967
imp 13968 77
imp 13969 77
imp 89 13970
imp 13971 77
imp 13972 77
all 13973
imp 13974 77
imp 13975 77
all 13976
imp 13977 77
imp 13978 1321
imp 13889 13979
imp 13847 13980
all 13981
all 13982
all 13983
all 13984
all 13985
spec 1330 158 8094
spec 13986 444 13987
spec 13798 409 13988
spec 13613 1760 13989
spec 13429 154 13990
spec 13326 329 13991
spec 13213 90 13992
mp 13090 13993 3482
mp 13036 13994 3482
mp 12015 13995 3482
refl 329
law 13997
subst 12982 329 155 13996 13998
refl 5807
law 14000
subst 12981 155 329 13999 14001
subst 5806 5807 5803 12980 14002
mp 5804 3482 14003
intro 14004
gen 14005
mp 5231 5798 14006
intro 14007
dne 14008
mp 5112 3482 14009
intro 14010
gen 14011
mp 4349 5106 14012
intro 14013
dne 14014
mp 4188 3482 14015
intro 14016
gen 14017
mp 3614 4182 14018
intro 14019
dne 14020
mp 3495 3482 14021
intro 14022
gen 14023
mp 2630 3489 14024
intro 14025
dne 14026
intro 14027
intro 14028
intro 14029
intro 14030
intro 14031
gen 14032
gen 14033
gen 14034
gen 14035
gen 14036
gen 14037
intro 14038
gen 14039
gen 14040
gen 14041
gen 14042
gen 14043
gen 14044
intro 14045
intro 14046
intro 14047
intro 14048
intro 14049
intro 14050
intro 3482
mp 2370 14051 14052
intro 14053
mp 1758 14054 14052
intro 14055
mp 1332 14056 14052
intro 14057
mp 919 14058 14052
intro 14059
mp 686 14060 14052
intro 14061
* 54 9568
* 5 9568
* 17 14064
= 14063 14065
imp 69 14066
all 14067
* 44 0
* 1 0
* 5 14070
= 14069 14071
ind 69
* 54 0
= 14074 1
= 0 1
* 5 0
* 17 0
= 14078 55
= 1 14077
mul0 1
law 14081
refl 14070
law 14083
subst 14080 14070 0 14082 14084
refl 14077
law 14086
subst 14079 0 14070 14085 14087
= 1 14078
mul0 5
law 14090
subst 14089 14077 0 14091 14087
subst 14076 14077 14071 14088 14092
mul0 44
law 14094
subst 14075 0 14071 14093 14095
mp 14072 14073 14096
* 567 6
= 14098 1
+ 67 54
+ 568 567
= 14101 1
+ 68 54
* 90 54
+ 14104 567
= 14105 1
+ 44 5
* 17 14107
+ 54 17
* 90 14109
* 90 1
= 14110 14111
* 17 6
= 1 14113
mulS 5 1
law 14115
refl 14064
law 14117
subst 14114 14064 14107 14116 14118
refl 14108
law 14120
subst 14112 14107 14064 14119 14121
= 1 14110
+ 54 1
* 90 14124
+ 14104 14111
= 14125 14126
* 93 8
* 93 5
* 93 1
+ 14129 14130
= 14128 14131
all 14132
spec 59 17 3482
spec 14133 44 14134
spec 14127 5 14135
subst 14123 14108 14103 14136 14121
subst 14106 14108 14065 14122 14137
+ 1 567
= 14101 14139
refl 14100
law 14141
subst 14140 67 68 3482 14142
subst 14102 14103 14065 14138 14143
mulS 54 1
law 14145
subst 14099 14100 14065 14144 14146
intro 14147
gen 14148
mp 14068 14097 14149
gen 14150
gen 14151
mp 72 14062 14152
intro 14153
+ 90 17
* 14155 5
= 14156 1
* 1 18
* 5 14155
= 14159 1
* 1 17
+ 14161 49
* 5 90
* 5 17
+ 14163 14164
= 14165 1
+ 55 49
* 90 5
+ 14168 14164
+ 14168 1
= 14169 14170
spec 51 1 3482
spec 50 5 14172
refl 14167
law 14174
subst 14171 49 44 14173 14175
+ 1 14164
= 14165 14177
spec 50 17 14172
refl 14162
law 14180
subst 14178 14161 55 14179 14181
subst 14166 14167 62 14176 14182
* 5 1759
+ 14163 44
= 14184 14185
spec 59 1 3482
spec 58 17 14187
spec 14186 5 14188
subst 14160 14162 62 14183 14189
* 14155 1
* 1 14155
= 14191 14192
spec 51 18 3482
spec 14193 1 14194
subst 14157 14158 62 14190 14195
gen 14196
gen 14197
gen 14198
mp 66 14154 14199
intro 14200
+ 5 9568
* 17 14202
* 17 9568
+ 54 14204
= 14203 14205
imp 57 14206
all 14207
+ 1 0
* 5 14209
+ 44 14077
= 14210 14211
ind 57
+ 5 0
* 17 14214
= 14215 1
= 54 1
+ 44 0
+ 54 0
= 14219 14124
refl 14218
law 14221
subst 14220 0 14077 14092 14222
= 1 14219
add0 44
law 14225
subst 14224 14218 44 14226 14222
subst 14217 14218 14211 14223 14227
= 14215 55
add0 1
law 14230
refl 14210
law 14232
subst 14229 14209 1 14231 14233
subst 14216 44 14211 14228 14234
mp 14212 14213 14235
+ 17 6
* 90 14237
= 14238 1
* 17 9
* 90 608
= 14241 1
+ 53 17
* 90 18
+ 14244 90
= 14245 1
+ 56 17
+ 567 14168
+ 14248 90
= 14249 1
+ 55 17
+ 54 14251
+ 14168 90
+ 567 14253
+ 567 1
= 14254 14255
* 90 6
= 1 14257
mulS 17 1
law 14259
refl 14204
law 14261
subst 14258 14204 14251 14260 14262
refl 14252
law 14264
subst 14256 14251 14204 14263 14265
+ 14248 1
+ 567 14170
= 14267 14268
* 93 90
+ 14270 5
+ 14271 1
+ 14270 8
= 14272 14273
all 14274
spec 23 54 3482
spec 14275 55 14276
spec 14269 17 14277
subst 14250 14252 14205 14266 14278
+ 1 90
= 14245 14280
refl 14243
law 14282
subst 14281 53 56 3482 14283
subst 14246 14247 14205 14279 14284
mulS 17 8
law 14286
subst 14242 14243 14205 14285 14287
= 14238 14111
addS 5 1
law 14290
refl 14203
law 14292
subst 14289 14202 9 14291 14293
subst 14239 14240 14205 14288 14294
intro 14295
gen 14296
mp 14208 14236 14297
gen 14298
gen 14299
mp 60 14201 14300
intro 14301
* 9568 5
= 14064 14303
imp 50 14304
all 14305
= 14070 36
ind 50
= 14077 1
* 0 5
= 1 14310
spec 37 1 3482
refl 36
law 14313
subst 14311 36 0 14312 14314
subst 14309 0 36 14315 14082
mp 14307 14308 14316
= 14113 1
= 14109 1
+ 49 5
* 6 17
= 1 14321
spec 47 1 3482
spec 46 5 14323
refl 14303
law 14325
subst 14322 14303 14320 14324 14326
+ 1 17
= 14109 14328
refl 14107
law 14330
subst 14329 44 49 3482 14331
subst 14319 14320 14303 14327 14332
subst 14318 14107 14303 14333 14116
intro 14334
gen 14335
mp 14306 14317 14336
gen 14337
mp 52 14302 14338
intro 14339
* 6 9568
+ 14064 9568
= 14341 14342
imp 46 14343
all 14344
* 9568 0
+ 14070 0
= 14346 14347
ind 46
* 6 0
= 14350 1
+ 14077 0
= 1 14352
add0 14070
law 14354
refl 14347
law 14356
subst 14353 14347 14070 14355 14357
subst 14076 14070 14347 14358 14085
mul0 9568
law 14360
subst 14351 0 14347 14359 14361
mp 14348 14349 14362
* 115 6
= 14364 1
+ 43 6
+ 231 115
= 14367 1
+ 45 6
+ 54 5
+ 14370 115
= 14371 1
+ 45 5
s 14373
+ 14370 17
s 14375
= 14376 1
+ 14107 1
s 14378
+ 14109 5
s 14380
= 14381 1
+ 14107 9568
+ 14109 6
+ 1 6
= 14384 14385
refl 14383
law 14387
subst 14386 14107 14064 14119 14388
= 1 14384
addS 14107 1
law 14391
subst 14390 14383 14379 14392 14388
subst 14382 14383 14342 14389 14393
= 14376 9568
+ 14370 1
+ 14124 5
= 14396 14397
+ 567 5
+ 14399 1
+ 14255 5
= 14400 14401
all 14402
spec 29 44 3482
spec 14403 1 14404
spec 14398 5 14405
refl 14374
law 14407
subst 14395 14373 14378 14406 14408
subst 14377 14379 14342 14394 14409
addS 45 5
law 14411
subst 14372 14374 14342 14410 14412
+ 1 115
= 14367 14414
refl 14366
law 14416
subst 14415 43 45 3482 14417
subst 14368 14369 14342 14413 14418
mulS 6 1
law 14420
subst 14365 14366 14342 14419 14421
intro 14422
gen 14423
mp 14345 14363 14424
gen 14425
mp 48 14340 14426
intro 14427
* 39 9568
= 14429 9568
imp 41 14430
all 14431
* 39 0
= 14433 0
ind 41
mul0 39
law 14436
mp 14434 14435 14437
* 39 6
= 14439 1
+ 40 39
+ 74 39
= 14442 1
+ 40 0
s 14444
+ 74 0
s 14446
= 14447 1
s 40
= 75 9568
refl 14449
law 14451
subst 14450 40 1 3482 14452
= 14447 9568
add0 40
law 14455
refl 14445
law 14457
subst 14454 14444 40 14456 14458
subst 14448 14449 9568 14453 14459
addS 40 0
law 14461
subst 14443 14445 9568 14460 14462
mulS 39 1
law 14464
subst 14440 14441 9568 14463 14465
intro 14466
gen 14467
mp 14432 14438 14468
mp 42 14428 14469
intro 14470
* 0 9568
= 14472 0
imp 37 14473
all 14474
* 0 0
= 14476 0
ind 37
mul0 0
law 14479
mp 14477 14478 14480
* 0 6
= 14482 1
+ 36 0
+ 14310 0
= 14485 1
add0 36
law 14487
subst 14486 36 0 3482 14488
mulS 0 1
law 14490
subst 14483 14484 0 14489 14491
intro 14492
gen 14493
mp 14475 14481 14494
mp 38 14471 14495
intro 14496
+ 90 18
= 14498 1
+ 14155 5
= 14500 1
+ 5 17
+ 14502 1
+ 17 90
+ 14504 1
+ 17 1759
= 14505 14506
+ 90 5
+ 14508 1
+ 90 8
= 14509 14510
all 14511
spec 23 5 3482
spec 14512 17 14513
spec 14507 1 14514
= 14500 13
= 1759 14280
spec 15 17 3482
spec 14517 5 14518
refl 19
law 14520
subst 14516 18 14502 14519 14521
subst 14501 14503 31 14515 14522
= 1 14500
+ 14155 1
+ 90 25
= 14525 14526
spec 9401 5 9402
spec 14527 1 14528
subst 14524 19 20 14529 14521
subst 14499 19 31 14523 14530
gen 14531
gen 14532
gen 14533
mp 35 14497 14534
intro 14535
+ 17 13
+ 14508 17
= 1 14538
spec 9401 1 9402
spec 14511 5 14540
refl 26
law 14542
subst 14539 26 14537 14541 14543
= 14498 1759
= 25 14328
spec 15 5 3482
spec 14546 1 14547
refl 20
law 14549
subst 14545 8 13 14548 14550
subst 14499 14537 26 14544 14551
subst 14501 20 26 14552 14529
gen 14553
gen 14554
gen 14555
mp 30 14536 14556
intro 14557
+ 18 9568
+ 17 14202
= 14559 14560
imp 21 14561
all 14562
+ 8 0
+ 5 14209
= 14564 14565
ind 21
+ 18 0
= 14568 1
= 18 25
= 1 14214
refl 14209
law 14572
subst 14571 14209 1 14231 14573
refl 8
law 14575
subst 14570 1 14209 14574 14576
add0 8
law 14578
subst 14569 8 14565 14577 14579
mp 14566 14567 14580
+ 14155 6
= 14582 1
s 19
s 14500
= 14585 1
s 20
s 14498
= 14588 1
+ 17 9
+ 90 608
= 14591 1759
= 1 14237
refl 14202
law 14594
subst 14593 14202 9 14291 14595
refl 14590
law 14597
subst 14592 9 14202 14596 14598
= 1 14591
addS 17 8
law 14601
subst 14600 14590 14587 14602 14598
subst 14589 14590 14560 14599 14603
= 14585 9568
refl 14584
law 14606
subst 14605 19 20 3482 14607
subst 14586 14587 14560 14604 14608
addS 18 1
law 14610
subst 14583 14584 14560 14609 14611
intro 14612
gen 14613
mp 14563 14581 14614
gen 14615
gen 14616
mp 24 14558 14617
intro 14618
+ 9568 5
= 14202 14620
imp 14 14621
all 14622
= 14209 2
ind 14
= 14214 1
+ 0 5
= 1 14627
spec 3 1 3482
refl 2
law 14630
subst 14628 2 1 14629 14631
subst 14626 1 2 14632 14231
mp 14624 14625 14633
= 14237 1
= 608 1
s 13
+ 6 17
= 1 14638
spec 11 1 3482
spec 10 5 14640
refl 14620
law 14642
subst 14639 14620 14637 14641 14643
= 608 9568
refl 9
law 14646
subst 14645 8 13 3482 14647
subst 14636 14637 14620 14644 14648
subst 14635 9 14620 14649 14291
intro 14650
gen 14651
mp 14623 14634 14652
gen 14653
mp 16 14619 14654
intro 14655
+ 6 9568
s 14202
= 14657 14658
imp 10 14659
all 14660
+ 9568 0
s 14209
= 14662 14663
ind 10
+ 6 0
= 14666 1
= 6 9568
refl 9568
law 14669
subst 14668 1 14209 14574 14670
add0 9568
law 14672
subst 14667 9568 14663 14671 14673
mp 14664 14665 14674
+ 115 6
= 14676 1
s 7
+ 115 5
s 14679
= 14680 1
s 9
s 608
= 14683 9568
refl 14682
law 14685
subst 14684 9 14202 14596 14686
= 14680 9568
refl 14678
law 14689
subst 14688 7 9 3482 14690
subst 14681 14682 14658 14687 14691
addS 6 1
law 14693
subst 14677 14678 14658 14692 14694
intro 14695
gen 14696
mp 14661 14675 14697
gen 14698
mp 12 14656 14699
intro 14700
+ 0 9568
= 14702 9568
imp 3 14703
all 14704
+ 0 0
= 14706 0
ind 3
add0 0
law 14709
mp 14707 14708 14710
+ 0 6
= 14712 1
s 2
s 14627
= 14715 9568
refl 14714
law 14717
subst 14716 2 1 3482 14718
addS 0 1
law 14720
subst 14713 14714 9568 14719 14721
intro 14722
gen 14723
mp 14705 14711 14724
mp 4 14701 14725"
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
